import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133057014022256) (lf 90119) (lf 90119)) (lf 11611234445) (lf 132505178595533) (lf 68727262249020)) (node (lf 1728667) (lf 16308986035) (lf 103972048106303450790821912) (lf 113259361976336)) (node (lf 120409073901723) (lf 32989308665898) (lf 133606435250403) (lf 14630469667)) (node (lf 123708011454623) (lf 117661570236615) (lf 1974385) (lf 14630469699))) (node (node (lf 95118293082253) (lf 97318524477583) (lf 63228026216531) (lf 3277079)) (node (lf 47832447000599) (lf 1499191) (lf 9150593986187708924056) (lf 113259898847256)) (node (lf 121508719730829) (lf 35738222026781) (lf 128108608643239) (lf 128654538260526)) (node (lf 1482921) (lf 14564270217) (lf 134706483585203) (lf 136353267253326))) (node (node (lf 113811198713999) (lf 62126769446929) (lf 14832804051) (lf 3178821)) (node (lf 84122774184073) (lf 1515577) (lf 68725718605853) (lf 10469531676)) (node (lf 87971601760398) (lf 851282596235411612) (lf 8855486620552901755048) (lf 131953610063926)) (node (lf 1384489) (lf 15906480331) (lf 1117027414004498644) (lf 128657491050586))) (node (node (lf 114910844559497) (lf 8855234388183685070992) (lf 119311441649815) (lf 3285391)) (node (lf 7969822190145161560200) (lf 106115288719513) (lf 1843297) (lf 10603749406)) (node (lf 35736342732817) (lf 614467) (lf 129758144315562) (lf 136351925076026)) (node (lf 58827026571307) (lf 114912858300559) (lf 8121131065) (lf 16108003440)))) (node (node (node (node (lf 4764852231) (lf 16241361010) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 114912858284177) (lf 2040033)) (node (lf 10537345173) (lf 4094107701) (lf 123709622509769) (lf 126453501706256)) (node (lf 33537319477275) (lf 103916399648939) (lf 827491) (lf 16643981347)) (node (lf 106113677893777) (lf 5973286983) (lf 62129655382064) (lf 16107044931))) (node (node (lf 112161730035853) (lf 96768768655502) (lf 14430150867) (lf 3195173)) (node (lf 10671562903) (lf 3691405351) (lf 50583642390554) (lf 15369175064)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 127558852821158) (lf 11677958190)) (node (lf 1876149) (lf 99740291233316286277107722) (lf 134156727763122) (lf 14362124374))) (node (node (lf 113261375783055) (lf 106114751783081) (lf 14564368533) (lf 3293509)) (node (lf 119309428007063) (lf 66524816023607) (lf 123709890978005) (lf 123155772080156)) (node (lf 18144022470673) (lf 35737953509409) (lf 59930564976683) (lf 105565599039546)) (node (lf 11879653543) (lf 14027432077) (lf 991335) (lf 14630748250))) (node (node (lf 7674638247921714299016) (lf 63225878470707) (lf 118761685827734) (lf 3309943)) (node (lf 50031738724379) (lf 136901614297241) (lf 53332220182560) (lf 123155906297886)) (node (lf 53328528744465) (lf 1679561) (lf 62129722712141) (lf 117660629778496)) (node (lf 90068884532266470469812234) (lf 114363102445710) (lf 66528305946681) (lf 16644874360)))) (node (node (node (lf 110511187435657) (lf 8707709976289488486540) (lf 123709085556881) (lf 1843393)) (node (lf 14295474325) (lf 12685058227) (lf 119311441666201) (lf 136349106503696)) (node (lf 103914386186389) (lf 846779546229620890) (lf 1908965) (lf 105564793733166)) (node (lf 8265006124671624773776) (lf 14027399367) (lf 132506789224625) (lf 117661569302606))) (node (node (lf 43433863553039) (lf 62125695688749) (lf 14698602707) (lf 3162407)) (node (lf 118208171548823) (lf 101717107859607) (lf 120960977617050) (lf 133051108442136)) (node (lf 17594266632214) (lf 106115557187741) (lf 66528037642343) (lf 113261912113206)) (node (lf 88859811120682653817520134) (lf 129207314800843) (lf 68727597867123) (lf 131955757547606))) (node (node (lf 97316511015053) (lf 132504104607919) (lf 9003002018649834406036) (lf 3342667)) (node (lf 119309428007061) (lf 35737953443865) (lf 121510733389981) (lf 131951865233436)) (node (lf 35736342749209) (lf 35737886392352) (lf 58830449360938) (lf 119859250413626)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 942167) (lf 131956428636256))) (node (node (lf 1237141) (lf 12282405043) (lf 53332287348809) (lf 83572547584016)) (node (lf 10671595675) (lf 136901614182553) (lf 15101272273) (lf 131951999451166)) (node (lf 88521357631633) (lf 1876181) (lf 132507057873101) (lf 126456722931776)) (node (lf 129205167055019) (lf 53331750412361) (lf 136905641238713) (lf 131956831289446)))) (node (node (node (lf 2885804043) (lf 26391433527310) (lf 8855446076609906966728) (lf 3260675)) (node (lf 1237015) (lf 16443187381) (lf 123709622395033) (lf 95667712540696)) (node (lf 103914654638221) (lf 102816283967642) (lf 7047274595) (lf 119858445107246)) (node (lf 417827) (lf 14564335817) (lf 7852679219) (lf 126457662455886))) (node (node (lf 43432789794823) (lf 62126769446959) (lf 6241820755) (lf 3277107)) (node (lf 14429905047) (lf 101167352135830) (lf 53332555817045) (lf 95667980976156)) (node (lf 720663361889681550) (lf 106115557073053) (lf 132506789404873) (lf 12214640694)) (node (lf 127005875364007) (lf 128657491869899) (lf 112434528969722038816768052) (lf 123159932829786))) (node (node (lf 114908697059465) (lf 106114751733905) (lf 5973401623) (lf 3162467)) (node (lf 7969714099905612644488) (lf 106115288719541) (lf 1008927827197329564) (lf 95668115193886)) (node (lf 53330676293663) (lf 12953526449) (lf 129207851638955) (lf 126456320278586)) (node (lf 15637881001) (lf 43985767317518) (lf 712759) (lf 15435874405))) (node (node (lf 1269911) (lf 16308936883) (lf 53332287332377) (lf 100065222246416)) (node (lf 14698127515) (lf 9150449853405433495704) (lf 63229100089443) (lf 12214255651)) (node (lf 106113677910169) (lf 118211393167559) (lf 1080994218402152652) (lf 136352327729216)) (node (lf 128655344124075) (lf 62128917192781) (lf 16711884985) (lf 131957099724906))))) (node (node (node (node (node (lf 1161964990027087878) (lf 136355548954736) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 15906218155) (lf 114912858316945) (lf 68727262117948)) (node (lf 1728691) (lf 1482805) (lf 123709622509781) (lf 117657408552976)) (node (lf 14698373275) (lf 32989308665882) (lf 128658297356515) (lf 15435874339)) (node (lf 88521223381137) (lf 126457663258823) (lf 62129454063665) (lf 15033172035))) (node (node (lf 112710479126669) (lf 96218744414351) (lf 12470512451469814947906) (lf 3293463)) (node (lf 30238650327047) (lf 3825655859) (lf 1794139) (lf 117657945423896)) (node (lf 6936696433977169445004) (lf 68723839311931) (lf 128108608413863) (lf 131953073193006)) (node (lf 1876137) (lf 1663051) (lf 133605898215603) (lf 13825441870))) (node (node (lf 113811198828687) (lf 106114751783085) (lf 16443416787) (lf 3195205)) (node (lf 101715094462613) (lf 35737953558581) (lf 68725987057749) (lf 113260167282716)) (node (lf 87421510402190) (lf 864795044384964764) (lf 9150634525732254580904) (lf 133053121708086)) (node (lf 3825541159) (lf 13758980237) (lf 1103514964915290292) (lf 131956025983066))) (node (node (lf 114910844690577) (lf 8855301943827363070096) (lf 118211661586583) (lf 3309941)) (node (lf 1269787) (lf 136902151184567) (lf 53332488683600) (lf 113260301500446)) (node (lf 53328528777233) (lf 680003) (lf 129207784521898) (lf 12483264570)) (node (lf 58827831894059) (lf 113813078204559) (lf 8121032793) (lf 16241279077)))) (node (node (node (node (lf 2617434119) (lf 16644014200) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 132506252353743) (lf 2040001)) (node (lf 12147957909) (lf 7852204085) (lf 136904298930391) (lf 128652524994576)) (node (lf 3394471143134332141588) (lf 103916399648923) (lf 860261) (lf 1015843)) (node (lf 123705863938193) (lf 5973352521) (lf 62129386946608) (lf 16241279043))) (node (node (lf 1171471) (lf 96218677297294) (lf 133605361361107) (lf 3227941)) (node (lf 12282175639) (lf 252231819058266134) (lf 50033282596890) (lf 126454038577176)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 127558852591782) (lf 102266795671606)) (node (lf 125356406571176) (lf 120410416455883) (lf 1099011914909499570) (lf 15369683030))) (node (node (lf 113261375897743) (lf 97318524493969) (lf 16443482325) (lf 3342661)) (node (lf 119307817394325) (lf 66524279136281) (lf 123709890977997) (lf 15369207836)) (node (lf 35736342749213) (lf 35738154893360) (lf 59380809351242) (lf 12482797626)) (node (lf 12416524455) (lf 15906611405) (lf 991319) (lf 15369764960))) (node (node (lf 7674638256168252850316) (lf 11289920813158069854242) (lf 118211594469526) (lf 3342711)) (node (lf 32437673615371) (lf 106115288703129) (lf 436899747296051232) (lf 15369224222)) (node (lf 53330676293657) (lf 1745097) (lf 68726792478765) (lf 119859653066816)) (node (lf 102816082665643) (lf 113813011087502) (lf 16712114409) (lf 1015909)))) (node (node (node (lf 109962438246537) (lf 1433647) (lf 132505178579089) (lf 136355549806784)) (node (lf 99516339658901) (lf 16443154611) (lf 136903762043033) (lf 9664692240)) (node (lf 121506572230797) (lf 103366643826858) (lf 1941733) (lf 11677491246)) (node (lf 8265006124671490523280) (lf 14564270279) (lf 1085497268139327664) (lf 119860592590926))) (node (node (lf 25840603750411) (lf 35737416622121) (lf 16309215443) (lf 3326247)) (node (lf 118209782161559) (lf 100617327796375) (lf 120960977551514) (lf 136349643374616)) (node (lf 17594266632206) (lf 103916399665309) (lf 62129453998121) (lf 117659958689846)) (node (lf 100617059377319) (lf 119860593524939) (lf 68727329415221) (lf 133055269191766))) (node (node (lf 114908697059469) (lf 132503030849681) (lf 1761367) (lf 3342675)) (node (lf 119309428072601) (lf 66524816023593) (lf 123709890928797) (lf 133051376877596)) (node (lf 53328528793625) (lf 292766964886405152) (lf 130307900334283) (lf 123157785346106)) (node (lf 11879653513) (lf 1695823) (lf 942135) (lf 133055940280416))) (node (node (lf 1269909) (lf 133602945179827) (lf 66526963769431) (lf 85771570872336)) (node (lf 102815008792731) (lf 9150449853405433594024) (lf 15101272225) (lf 133051511095326)) (node (lf 106113677910173) (lf 125358554317000) (lf 132507057873069) (lf 128655746220096)) (node (lf 102266259734699) (lf 62128917192783) (lf 136905641107641) (lf 133056342933606)))) (node (node (node (lf 5033287691) (lf 26391433494542) (lf 8265082710607389065360) (lf 3293443)) (node (lf 17044108140551) (lf 12685058197) (lf 136904298930329) (lf 100065759117336)) (node (lf 121508719763613) (lf 1548349) (lf 7047274535) (lf 123156980039726)) (node (lf 811043) (lf 15638077641) (lf 7718330419) (lf 128656685744206))) (node (node (lf 43433863667727) (lf 62125695688721) (lf 6241853525) (lf 3309875)) (node (lf 118209782210711) (lf 828762948696850582) (lf 53332555817037) (lf 100066027552796)) (node (lf 720663361889681550) (lf 864795044787683500) (lf 132506789404841) (lf 15369420854)) (node (lf 100067236446375) (lf 5436448843) (lf 136905641320661) (lf 14630559834))) (node (node (lf 97316510998665) (lf 132503030800529) (lf 5839151127) (lf 3342691)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 1008927827197264028) (lf 100066161770526)) (node (lf 18143888220177) (lf 12953526433) (lf 129758144512202) (lf 128655343566906)) (node (lf 8560118009301034123400) (lf 43985767284750) (lf 13798705061769037660214) (lf 15436914790))) (node (node (lf 1466519) (lf 12550856883) (lf 66526963769417) (lf 102264245534736)) (node (lf 120409073885339) (lf 9150449853405299277976) (lf 106993846205060452603936802) (lf 12482723875)) (node (lf 123705863954585) (lf 127007486189767) (lf 1080994218402152620) (lf 12885917760)) (node (lf 1417261) (lf 62128917192777) (lf 136904835801273) (lf 133056611369066))))) (node (node (node (node (node (lf 1543626759) (lf 16107143280) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 123709085573321) (lf 68726725247036)) (node (lf 945853788618670228) (lf 3825639475) (lf 136903762043093) (lf 119856431841296)) (node (lf 981886983952629915) (lf 32989308600346) (lf 133056343867619) (lf 16107044899)) (node (lf 106113677893785) (lf 126458200129735) (lf 62129655578704) (lf 15435874371))) (node (node (lf 112711552868493) (lf 96768768688294) (lf 120410953392339) (lf 3293467)) (node (lf 47832447049751) (lf 3825655847) (lf 50583642456138) (lf 119856968712216)) (node (lf 8117288054694580748428) (lf 68723570860061) (lf 127008828350631) (lf 133052584837166)) (node (lf 1482925) (lf 58829979639883) (lf 134156727894226) (lf 119861129461846))) (node (node (lf 95668115996815) (lf 97318524526737) (lf 14832836821) (lf 3227973)) (node (lf 119307817394327) (lf 35737953558569) (lf 68725987057741) (lf 117658213859356)) (node (lf 1318945) (lf 1581121) (lf 9150666052578913616040) (lf 136351656640566)) (node (lf 7046766631) (lf 14832771277) (lf 1117027413064843444) (lf 133055537627226))) (node (node (lf 6493974569610265067656) (lf 1466419) (lf 118761685926086) (lf 3252619)) (node (lf 32437673631771) (lf 101717107875993) (lf 53332488683552) (lf 117658348077086)) (node (lf 53330676293661) (lf 811075) (lf 1941613) (lf 12885450816)) (node (lf 58827026554891) (lf 114363102478534) (lf 8121032761) (lf 16242221170)))) (node (node (node (lf 4764917767) (lf 15906349229) (lf 123709085573265) (lf 1974497)) (node (lf 14295441557) (lf 7852236853) (lf 123709622509721) (lf 131951059927056)) (node (lf 121506840682651) (lf 103916399583387) (lf 958565) (lf 100067235512366)) (node (lf 106113677861009) (lf 7047094345) (lf 16175177905) (lf 16643981379))) (node (node (lf 25840603766799) (lf 1450033) (lf 16309199059) (lf 3309861)) (node (lf 14429659287) (lf 101717107957927) (lf 121510733373595) (lf 128653061865496)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 127008761233574) (lf 105565330604086)) (node (lf 1368103) (lf 129206509478091) (lf 133605831098546) (lf 126458199326806))) (node (node (lf 1187857) (lf 132503030849705) (lf 14832803989) (lf 3211591)) (node (lf 101715094446217) (lf 35737953542169) (lf 123709890977949) (lf 126454307012636)) (node (lf 53328528793629) (lf 35738154893344) (lf 59380809351210) (lf 113262180548666)) (node (lf 11342766217) (lf 14832738445) (lf 991287) (lf 126458870415456))) (node (node (lf 7674638256168252850312) (lf 11289920815357093109794) (lf 1777753) (lf 3187075)) (node (lf 50031738740763) (lf 136901614280857) (lf 15101305049) (lf 126454441230366)) (node (lf 53330676293649) (lf 1745101) (lf 68727060930637) (lf 123158187999296)) (node (lf 129204361732267) (lf 1712209) (lf 16712114393) (lf 1876092)))) (node (node (node (lf 109962438312073) (lf 26941189316623) (lf 123709085524113) (lf 3162371)) (node (lf 117108525703317) (lf 12685090997) (lf 123709622493337) (lf 85772107743256)) (node (lf 121508719730843) (lf 103366643826842) (lf 2007269) (lf 113261375242286)) (node (lf 319523) (lf 15638012103) (lf 1990771) (lf 123159127523406))) (node (node (lf 43432789794827) (lf 62125695688745) (lf 16309248211) (lf 3244331)) (node (lf 12282224791) (lf 828762948696850582) (lf 120410617757850) (lf 10201563160)) (node (lf 17594266599438) (lf 103916399599773) (lf 108807751456828358694338600) (lf 119858981978166)) (node (lf 127005338443943) (lf 128656686547147) (lf 68727597867093) (lf 136353804124246))) (node (node (lf 88520417992841) (lf 106114751766673) (lf 5973401683) (lf 3211609)) (node (lf 119309428007049) (lf 66524816023577) (lf 123709890863261) (lf 136349911810076)) (node (lf 35736342749201) (lf 12953559225) (lf 130307900334251) (lf 12483076154)) (node (lf 15637815465) (lf 44535523139599) (lf 843863) (lf 136354475212896))) (node (node (lf 1466517) (lf 12550840499) (lf 53332287348761) (lf 86871082516496)) (node (lf 120407194837147) (lf 9150449853405433594008) (lf 1013430876934635680) (lf 136350046027806)) (node (lf 123705863954589) (lf 1630279) (lf 130307900154029) (lf 131954281152576)) (node (lf 128654538801323) (lf 53331750412305) (lf 16712016089) (lf 136354877866086)))) (node (node (node (lf 2885902347) (lf 25841342136334) (lf 8855446076609772716176) (lf 3326211)) (node (lf 30238650343447) (lf 16443220149) (lf 136903761928345) (lf 102264782405656)) (node (lf 121506572181645) (lf 35738222026805) (lf 6913024039) (lf 15369355310)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 134706483716307) (lf 131955220676686))) (node (node (lf 96217938927759) (lf 62126769446957) (lf 7852466261) (lf 3211577)) (node (lf 1253401) (lf 101167352037526) (lf 68725987057755) (lf 102265050841116)) (node (lf 87971601793174) (lf 864795044787683484) (lf 136904835915977) (lf 126456051843126)) (node (lf 126455515512999) (lf 14027432139) (lf 136905641320629) (lf 15369715802))) (node (node (lf 114908697043081) (lf 132504104607889) (lf 396364601467912214) (lf 3309929)) (node (lf 7969822186296669536392) (lf 136901614297269) (lf 995415378645057692) (lf 102265185058846)) (node (lf 35736342732825) (lf 869298094524989600) (lf 129758144512170) (lf 131953878499386)) (node (lf 1400875) (lf 43435675926542) (lf 2039929) (lf 15705350250))) (node (node (lf 1728663) (lf 133603213631667) (lf 53332287234073) (lf 105562780467216)) (node (lf 12550660251) (lf 1531963) (lf 106994141352965631956762658) (lf 13825064995)) (node (lf 106113677910161) (lf 127008023060679) (lf 1067481769849749676) (lf 13825065027)) (node (lf 11879686315) (lf 62128917192721) (lf 1121530463204868280) (lf 136355146301546))))) (node (node (node (node (node (lf 2617368583) (lf 136355683172466) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 132505178595529) (lf 2040049)) (node (lf 1220629) (lf 7852171315) (lf 119311441764505) (lf 123154966773776)) (node (lf 1286173) (lf 32438948806682) (lf 133056612303075) (lf 16241279011)) (node (lf 123705863938201) (lf 1646665) (lf 62129655578672) (lf 15704342595))) (node (node (lf 112161729937549) (lf 96768768688270) (lf 133605092925651) (lf 3178789)) (node (lf 10256777044238889312262) (lf 3825655831) (lf 50583642456090) (lf 123155503644696)) (node (lf 8117414157133615939732) (lf 68723839311925) (lf 127558852821190) (lf 136351119769646)) (node (lf 1876141) (lf 99740291179273090748661770) (lf 134156727894194) (lf 123159664394326))) (node (node (lf 113260302041231) (lf 132503030849709) (lf 16443449557) (lf 3260741)) (node (lf 101715094462601) (lf 35737953558553) (lf 68725987057693) (lf 119857237147676)) (node (lf 18144022470681) (lf 35738222010417) (lf 1925227) (lf 12214829110)) (node (lf 7046897705) (lf 15906513101) (lf 991347) (lf 136354072559706))) (node (node (lf 7674566190327676371080) (lf 32439284441139) (lf 118761685926038) (lf 3277175)) (node (lf 50029859676187) (lf 136901614297257) (lf 53332488618016) (lf 119857371365406)) (node (lf 35736342700049) (lf 11953940565911115726914) (lf 68727060930667) (lf 113262583201856)) (node (lf 90068884478223274941366282) (lf 114363102478478) (lf 8120901689) (lf 16643981413)))) (node (node (node (lf 92919001391241) (lf 15906218125) (lf 132505178595473) (lf 1974465)) (node (lf 12147990677) (lf 12416622771) (lf 136903762043081) (lf 133050571571216)) (node (lf 86322065875085) (lf 102816351084699) (lf 1876195) (lf 102266258800686)) (node (lf 123705863905425) (lf 7047159881) (lf 16175145137) (lf 1015875))) (node (node (lf 43432789811215) (lf 35737416622125) (lf 133605361377491) (lf 3326245)) (node (lf 100615985504407) (lf 101717107957911) (lf 120960977617098) (lf 131951596797976)) (node (lf 1302559) (lf 106115557187757) (lf 1908841) (lf 12214362166)) (node (lf 56628540203047) (lf 129207314784459) (lf 2007157) (lf 128657222615126))) (node (node (lf 79724190736521) (lf 106114751783057) (lf 16443416725) (lf 3244363)) (node (lf 119307280490633) (lf 66524816023605) (lf 121510733455517) (lf 128653330300956)) (node (lf 18144022437905) (lf 35738154827808) (lf 59380809154602) (lf 117660227125306)) (node (lf 15637749927) (lf 15906480269) (lf 942183) (lf 128657893703776))) (node (node (lf 7674638256168252833928) (lf 102816619602099) (lf 53332287348821) (lf 3219847)) (node (lf 10404369013426366930954) (lf 106115288604825) (lf 15101304993) (lf 128653464518686)) (node (lf 88521357631641) (lf 1876173) (lf 68727060930605) (lf 15369502784)) (node (lf 129205167038635) (lf 53331750412365) (lf 16712114361) (lf 128658296356966)))) (node (node (node (lf 1812062219) (lf 26391433527334) (lf 132505178546321) (lf 3187075)) (node (lf 954862087519273109) (lf 12416622741) (lf 136903762026649) (lf 86871619387416)) (node (lf 103914654638229) (lf 103366643761306) (lf 1892455) (lf 117659421818926)) (node (lf 352291) (lf 13490512009) (lf 7852679267) (lf 15369617486))) (node (node (lf 25840603750407) (lf 35737416622097) (lf 5973385299) (lf 3326251)) (node (lf 14429708439) (lf 101167352135846) (lf 1810525) (lf 86871887822876)) (node (lf 17044175241230) (lf 106115557138589) (lf 136905372803303) (lf 123157516910646)) (node (lf 127005875314855) (lf 128657491853515) (lf 68727597867061) (lf 14362312790))) (node (node (lf 97316511015049) (lf 132503030833297) (lf 5973401671) (lf 3318163)) (node (lf 6789122479188201341064) (lf 94300641405253634983526424) (lf 1008927827197329612) (lf 10469998620)) (node (lf 53328528793617) (lf 12953559217) (lf 130307900137643) (lf 15369453626)) (node (lf 12416524425) (lf 43985767317574) (lf 843831) (lf 15033401440))) (node (node (lf 1728661) (lf 133603213615283) (lf 66526426882073) (lf 95667175669776)) (node (lf 12550643867) (lf 9150418326558640242840) (lf 1859683) (lf 10604216350)) (node (lf 88521357598865) (lf 98531217821732469624815622) (lf 132507057627309) (lf 133053792796736)) (node (lf 128655344107691) (lf 62127843434513) (lf 16712016057) (lf 15436054630)))) (node (node (node (lf 5033385995) (lf 97318524510375) (lf 1728595) (lf 3350935)) (node (lf 47830836387863) (lf 9002857885867424759956) (lf 9150593986187843240136) (lf 105563317338136)) (node (lf 121508719730837) (lf 35738222026797) (lf 128108608643271) (lf 126455514972206)) (node (lf 1417385) (lf 15638143177) (lf 134706483716275) (lf 133054732320846))) (node (node (lf 113810124972175) (lf 62126769446953) (lf 14564368595) (lf 3350935)) (node (lf 48932092846103) (lf 100617260679318) (lf 53332555816989) (lf 105563585773596)) (node (lf 87971601793166) (lf 864795044787617948) (lf 136904835915945) (lf 128655075131446)) (node (lf 126456052383911) (lf 14832738507) (lf 134706483601589) (lf 126458467762266))) (node (node (lf 114910844559501) (lf 8855301943827497320616) (lf 119311441748167) (lf 3342697)) (node (lf 7969822190145161576584) (lf 106115288719529) (lf 1008927826794610844) (lf 105563719991326)) (node (lf 53328528777241) (lf 581699) (lf 1062978719843958954) (lf 133053390143546)) (node (lf 32438747504683) (lf 114912858300615) (lf 8121131113) (lf 16107044965))) (node (node (lf 1466523) (lf 16308953267) (lf 66526963769369) (lf 9664225296)) (node (lf 14698143899) (lf 33539064422427) (lf 106994141370980030466244642) (lf 14362001443)) (node (lf 123705863954577) (lf 127008023109831) (lf 1080994217999302828) (lf 14362001475)) (node (lf 12684992683) (lf 123709085573325) (lf 68727262249052) (lf 15704490090))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c6a406c42f08c9 0x1c42407c6870476 0x19f2408c23b0482 0x204640886770472) (w 0xdca409c3f307ad 0xe441f348158732 0x8dc1a8481787d6 0x206e23f86aa9033)) (q (w 0x56440ec0ed0261 0x207e3e386f50ec2 0x200c3e8847f0d5d 0x208e03c83149043) (w 0x104412c40307cd 0x1fd440d87cc904f 0x20a607183149037 0x1d4a415c24106a1))) (q (q (w 0xe64250482d81da 0x20c62808526905f 0xd42419c49106e5 0x564274483585aa) (w 0x1fc41fe8688906f 0x20ee0e582b89073 0x12ba41ec27f0375 0xb0415c483f8762)) (q (w 0x210e0e785449083 0x2052422c42f095d 0x21261f48847877a 0x212e201840906e5) (w 0x2ac426c27f0571 0x16b429282be909f 0x7c4115485184fe 0x215613e82b890a7)))) (q (q (q (w 0x1b4242bc23906a1 0x4fa42cc7c3097e 0xc84368485b81e2 0x50403c813e90bb) (w 0x1b640f886dc90bf 0x218e04c82b890c3 0x21961fe816909d1 0x219e2e485cb0f59)) (q (w 0x219c3fa85d50f69 0x21a607f84b090cf 0x564435c0ed0265 0x1c9c2e5871690db) (w 0x172c2ec874490df 0x1ed42e6873290e3 0x21241f5487390e2 0x17242e6873c9093))) (q (q (w 0x1d142eb87f490eb 0x76415b487590ea 0x86243bc1b70a56 0x554343487983c6) (w 0x10341f4487b82b2 0x21fe0bf814090fb 0x1692440c0bb0285 0x220e2138467088e)) (q (w 0x1712442c3230695 0x8e410b48878532 0xe441cc84689113 0x223618d88289117) (w 0x54c447c09d0269 0x224e191834c9123 0x50244ac1b90a51 0x2c409e48978162))))) (q (q (q (q (w 0x4fa44cc6d90e2e 0x10c398489b8086 0x3e43a8489d8e1a 0x187c325489f81ee) (w 0xf92450c62f06ce 0x121c41948a386fe 0x22961ff83729067 0x202a453c2650605)) (q (w 0x1cc2454c7b70b96 0x1cb2455c7a10b9a 0x1b92456c7690bb2 0x1ed2457c6db0bb2) (w 0x22c63b487330592 0xafa459c5d90e8d 0x11cc3a248b58372 0x18a245bc7370e66))) (q (q (w 0x18a60ce863d0cde 0x18f63d385cb0fa9 0xd9a45cc7ab0355 0x1fb40d548bb8c82) (w 0x1d3c2e58760917b 0x1b942e586f4917f 0x123424d88729183 0x1b6c2e686f49187)) (q (w 0x67430f862e918b 0xc5c03f83128c3f 0x4f2463c1eb0c5f 0x232e07e88c98152) (w 0x119a466c5150b4d 0x7c411248cf8862 0x234e0f8856091a3 0x1dda46ac0430285)))) (q (q (q (w 0x1de246bc7790b8e 0x1f5246cc72d0b9a 0x1dda46dc7370b9a 0x4f246ec7690ba2) (w 0x14042ae48df816e 0x238e07f813c91c3 0xfa2472c5010b59 0x14ec29548e786f2)) (q (w 0x6e429548e9836a 0x23b60dc822a91d7 0x23be19183210dad 0x23c636983210ebd) (w 0x23ce35c832b0e51 0xb5e3f3862905ad 0x18a628785150b49 0xeb40f685750abd))) (q (q (w 0x23d621484668abf 0x173c3d948f7890e 0x9bc18948f98baa 0x9ec15c48fb865a) (w 0x107247fc0ab11fb 0xfa41f58399077a 0x1c5c23987269203 0x1f5c26087b89207)) (q (w 0x8342b049058d92 0xcac1a6490783fe 0xc940f183049213 0xbe40d082f49217) (w 0xbe6134830285eb 0x1612486c5670a99 0x5bc09e490f8a62 0x69417949118162)))))) (q (q (q (q (q (w 0x159c2ff4913833e 0x245e078813c922b 0x15f248cc3ed07d1 0xa5418a457d8a26) (w 0x78c10e491b851e 0x247e3368614923b 0x24860ce80030c4e 0x1bd20f0c1e103ca)) (q (w 0xe8400949238b62 0x248e49186f6924b 0xa493c3250c05 0xe1230ac6170c2a) (w 0x159c30246178722 0xfac30b83e69253 0x24ae0fe81f68c2f 0xd42496c31b0699))) (q (q (w 0xb24359492f845a 0x78c3934931858e 0x101c1b949338ec2 0x24de0d7821c926b) (w 0x141249cc4b70bfd 0x159430245058a1e 0x24f616483509277 0x162249fc3210699)) (q (w 0xb2436f49418472 0x251601582189287 0x4f24a3c5650b11 0x40c258494980fa) (w 0x7fc10282269297 0x253e0e48226929b 0xd3a275c3fd09d5 0xec425a49518636)))) (q (q (q (w 0xe5c1ca81da92a7 0x1c8c11b868c92ab 0x12ca4abc2130472 0x256e25789598102) (w 0x16224aec1e3042d 0xb2c3bc495f9022 0x119c1c983828597 0xde4234496188d6)) (q (w 0x11aa4b2c48912c7 0xa6417d49678102 0x25ae21784b492d3 0x4f24b6c5670b11) (w 0x20ec0de496f89e6 0x25c61bf83ea9077 0x12ba4b9c4cb06e5 0xc9435f49758996))) (q (q (w 0x25e6222837292ef 0x25ee1e2888b08ce 0x12c44bec07908cd 0x2dc07f814292ff) (w 0x260e0d282629303 0x261622383a106e5 0x261e241848906e5 0xbea4c4c08108cd)) (q (w 0xefc258498b833e 0x263e2b285fe931b 0xdca4c8c1e30e91 0x13244b949938882) (w 0x265e3048778932b 0x119c4ccc0810279 0x267627b854a9337 0x14a24cfc5670b09))))) (q (q (q (q (w 0x101445249a18376 0x229602183ea880b 0xafa4d1c40b07c9 0x4f403f89a59076) (w 0x247c32049a7816a 0x2482320c3670006 0xa742e2426784ce 0x248613e82be923f)) (q (w 0x6724d4c27d0631 0xfdc2c448a19142 0x26b62d786029357 0x140a4d7c4c10c09) (w 0xe4c1c045038a1e 0x13641b684da9363 0x136e1fe84e889b3 0x16924d9c42f08cd))) (q (q (w 0x10ac25889b58896 0x26e6190834e936f 0xf924ddc17b1195 0xb433c49bd8762) (w 0x27060718130937f 0x4c24c6c98d0969 0x9f42d649c3813e 0x271e2928504938b)) (q (w 0xc0a4e4c2710571 0xe4429549cb8646 0x122c23349cd8736 0x27461da84ae939f) (w 0x152a4e9c3f307b1 0xe5c00a454b8ace 0x12a24ebc1d713ab 0x12541b949d981da)))) (q (q (q (w 0x39c25444998932 0xe942a849db874a 0xa4c14e831293bb 0x2786017813293bf) (w 0x217a4f1c0e50261 0x5403749e582e2 0x27a61bf846a93cf 0x8aa4f5c4bd0951)) (q (w 0x18441a1494f929e 0x27be0bb814093db 0x4fa4f8c27d0b4d 0x10bc38c49f381ea) (w 0x6ac2b9854493eb 0x16124fbc5bf0b76 0x39c09849f987e6 0xbc1fa83d893f7))) (q (q (w 0x27fe017813493fb 0x14a2500c0a50261 0x13a2501c1b70a76 0x11fc2724a0587e2) (w 0x282625e84e4940f 0x1a62505c4b709c9 0x4ac35c4a0d82a6 0x17fc30084c10636)) (q (w 0x284625e85fe941f 0x270a509c4c709c9 0x28443944a1581c6 0x192c1b34a178b5e) (w 0x285e50b871a8c97 0x16a250cc0b908cd 0x1ec2334a1b84fe 0x16ec24285a9143b))))))) (q (q (q (q (q (q (w 0x28862e4871e943f 0x288e191816b0699 0x1c9a512c02b0269 0x287e50f8a279442) (w 0x182c38881590269 0x107401f86d9014a 0xdb4270802b0c0e 0x1c6c13f870d0e2e)) (q (w 0xfac2dd85a90c12 0x138a20ec38507ca 0x28ae3948a29897a 0x28aa487c90f0e45) (w 0xe141f2890307da 0x268c4874a2b883a 0x10743938a2b0e36 0x287c1c283e507da))) (q (q (w 0x107638c871f0aca 0x1214487c5c90e4d 0x1c5a4d1c71f08ca 0xe0c4d18a1f8baa) (w 0x16a220ec71f083a 0x12d4257844b00fe 0x16ec487441d883a 0x154e38f85530b4a)) (q (w 0x10724d1c07f0961 0x51409f441d8aa6 0xc9407483028aa7 0x28b60b584e49457) (w 0x2842517c60b0e21 0x5942724a318b5e 0x28d60ac834c9467 0x1c3a51bc3ed0b09)))) (q (q (q (w 0x20f42944a398626 0x20f6280819f13ee 0x20f42bf860d142d 0x1c741b685650e32) (w 0x107428085a50b5a 0x27de03f89b6907b 0x107428085ad107a 0x20f61c18464883b)) (q (w 0x1c3250bc5af0bfd 0x28f638f8a3b8bae 0x28fe33b803f0db1 0x28f2520c38507c9) (w 0x285c2d44a4384fe 0x1ca425e85651486 0x29161f985889487 0x7ca523c52f0b09))) (q (q (w 0x18244874a498502 0x290c38d8a4b8e3e 0x29360de82b69487 0xf0452184af0e31) (w 0x1c7420e83730796 0x16b452485629487 0xf042ba8a430a02 0x107638e841d06e6)) (q (w 0xc02521c4331481 0x182c0ee87110646 0x168c13e85630e1e 0x129a524c41d04ca) (w 0xc8c51c4a4f81da 0x169c2aa86050636 0x292430587111462 0x159439484bd147a))))) (q (q (q (q (w 0x290c4fc87149463 0x14c420e8565078e 0x1c8c38d8a310e4e 0x28dc5204a398e3e) (w 0xdcc21389f90e2a 0x28c439385311472 0x10742b2871d0e46 0x1ae2298c71b0e3e)) (q (w 0xc6c0718109024e 0x109c50f4109828a 0x1c74298857106e6 0xdca298c71f083a) (w 0x1c741e089f9885a 0x1c62298c531083a 0x10742988a31886a 0x14c638f890f0c12))) (q (q (w 0xaf2487c3a30949 0xb7c15b4a3983a2 0x290e1f984e2947b 0x14a2524c07d0571) (w 0x294e29f8a51836e 0x29562de82730b4d 0x149a322c64506cd 0x210c2964a578702)) (q (w 0x16bc50748438a4e 0x20c03b87290b4e 0xdcc1e583cf0102 0x140420e85650e3a) (w 0x28c420e842d0a62 0x12f4252441d883a 0x283e0b584e88a63 0x28c62d485ed08cd)))) (q (q (q (w 0x1c7c51d827f0172 0x2b450686d894b3 0x3b41834a0d816e 0x297604e813094b7) (w 0x296452fca1f0e3d 0x25d61d7897494b3 0x16a2530c1cf0a81 0xd9a531c5bd04e6)) (q (w 0x296451346498c92 0x16b414985c4944f 0x16f42d44a598b4a 0x5640b68a3e94cb) (w 0x1b6407886b8947f 0x5140ac81651132 0xbc1ec489988a6 0x29a625e84e694cf))) (q (q (w 0x12a2535c46d09c9 0x2542284a6d81d2 0x29be241883c88a3 0x156a538c07b0279) (w 0x3f409e4a738766 0x27ac084860294eb 0x20fa084c4bd09ca 0xcc418a4a778992)) (q (w 0x67c2a289a094f3 0x16ec14081f304fe 0x7ca53dc5ad0b4a 0x29ea53ec30903fe) (w 0x296253dc71d0c1a 0x140438e8a7b0c12 0x29ee20e8a2711c2 0xdb41d989f70b59)))))) (q (q (q (q (q (w 0x16bc481810893ef 0xdfc23241098b4a 0xec438c810914ff 0x112c2dd872913ee) (w 0xe8c2d28447089e 0x289c20e85010ab6 0x204a084ca7b0e36 0x1c7442189f786ea)) (q (w 0x295a540c7150e46 0x2a042f685eb143a 0x29622f5c5ad0b4a 0xdcc1d685eb0c0e) (w 0x1c7453d871b0212 0x289c280855b0746 0xb541a64109883a 0x289e1ba83da8bd7))) (q (q (w 0x170253dc2c706a1 0x14542e145c18a2a 0x221e28a88868b87 0x15022e2c5150b89) (w 0x14442a245418a22 0x15fe289857e8a8b 0x15ea2bcc5130af1 0x14442a1457b8a26)) (q (w 0x261628a89848a87 0x79a48fc44b123d 0xd7c1bb41e7832e 0xea61b083a886ef) (w 0x7a21d3c361074d 0x142c29a41e9832e 0x16e628685b88a6b 0x9aa136c19904d9)))) (q (q (q (w 0xd8c211426b8332 0x6560ca81b08847 0x13ea0d8c19b09f9 0x66c27f44fb8336) (w 0x13fe05688f689fb 0x78216bc70905ad 0x186c0014197832e 0x186e30e800283c3)) (q (w 0x672001c6190005 0x18ac0ce46198c4e 0x676316819c8c3b 0xd9a313c64306cd) (w 0x199c2ed43678c8e 0x18b633485da8c57 0x19622edc66b0bb5 0x19b431846438cda))) (q (q (w 0x189e33786268c63 0x191230ec6650c39 0x198400146458cca 0xd9e33083668007) (w 0x1892311c6570c45 0x195c0f046258cae 0x191e32b864883c3 0x18da319c63f0c65)) (q (w 0x18fc30d46378c7e 0x6c61b281b08c37 0x13f227dc36509f5 0x14240d844fd86ca) (w 0x13ee28484fa8363 0x141a27ec50909f9 0x145448f45078a1e 0x18fe0ab89e08a13))))) (q (q (q (q (w 0x297c324c4330211 0x7cc04083148caf 0x169c2e281a5053a 0x27e41b686090106) (w 0x140447081090e3a 0x129232bc657083a 0x1f44d24659874a 0xc540ff81f48cc3)) (q (w 0x199e04086658632 0x153a334c88d094d 0xc8c1a742ff85fe 0x19b60f0863a8cd7) (w 0x26d2337c0e71401 0x110c2d6488d8882 0xe942a548f78b4e 0x26d61db83e4923f))) (q (q (w 0x278a52fc54b0e45 0x23cc3024a81813e 0x159c25b84d31507 0x183452f4a858e52) (w 0x272a52fc7210e52 0x2ec38786d901da 0x9942e6870d138a 0x119c52f84f711ee)) (q (w 0x274438c83a510de 0x2a1439486090e4e 0x1c4430687230e2a 0x1c8438e83730c22) (w 0x13dc2a549cb8cae 0x1824213886e94bf 0x2a1e241886e950b 0x1c741b98a851396)))) (q (q (q (w 0xca430f49cb8c12 0x182453f886e950b 0x272c2168609150e 0x272e38e83731496) (w 0x276a543c325135d 0x10444af4a898982 0x20444d5495f87da 0x199c2d449ab8cee)) (q (w 0x12dc26a8a829517 0x26ae0c589aa9507 0x23ce35c88f3135d 0x257c54184f51356) (w 0x183438887230ace 0x195c39089cb0c22 0xefc451886e92bf 0x23cc38849ab87fe))) (q (q (w 0x1a64408883491e7 0x1c4447981870316 0x26ac27a81450e4e 0x183430487230ace) (w 0x257c38a83ff0c22 0x195c39089cb1496 0x257e1fb8a6691e7 0x18124d5c4f7123d)) (q (w 0x184438884c10656 0xe944518714935f 0x8041e84a678746 0xc4c0fa83b90406) (w 0x128c1a6831b04fa 0x2a0c449870e9507 0xb540a885cd0e1a 0x25ba387c3d30e4e)))))))) (q (q (q (q (q (q (q (w 0x297c4214a83816e 0x2a0e0788a82951b 0x1c3c38a837f1519 0x1a645338a830db2) (w 0x26bc35c886f091a 0x182427884ed0e22 0x272c525871d0c22 0x1c84391856711e6)) (q (w 0x107c2d4470f8cae 0x1c3e306870e91e7 0x1ca24d7c1511385 0x2d415c470f8e1e) (w 0x9944204a4b84fe 0x299e05281349083 0x12bc52c83a31339 0x1c8c2b3886f085e))) (q (q (w 0x1c8438e860d0e52 0x1c64265836d0cae 0x195e30489cb0e1e 0x2dc387c43308d5) (w 0x3a425349cb86fe 0x2a3619586029507 0x4f2547c5b10982 0x80c2bf4a91816a)) (q (w 0x1c9a54ac5631527 0x2a663928a978b8e 0x225a54dc3b10965 0xe941eb4a9d82f6) (w 0x2a862608926953f 0x15b62b7856d1141 0x1c5a2b7c09f0269 0x38c2594aa38ba2)))) (q (q (q (w 0x2640984aa58746 0x39c26084a6954f 0x198604186609553 0x2aae09680730251) (w 0x1962556c90f0ab5 0x2ac63908aaf883e 0xdda559ca430e45 0x2c423340098012)) (q (w 0x2ad620f84a486ef 0x424280841f1559 0x2ade2d885fe955b 0x119255cc8990d31) (w 0x204c2528375083e 0x2af603e84649577 0x14e42934abf88d2 0x5ac55c4ac186fa))) (q (q (w 0x183c38884e51573 0x2b1625e87289587 0xae2563c37d0a4d 0x2cc17084670106) (w 0x226438885cd0e1a 0x11b439183f309ce 0x1c9c23f86991206 0x2b262808ac09133)) (q (w 0x1922565c2db0571 0x241eb46499592 0x1924558400987b2 0x1c7c38680b308ce) (w 0x1a6444c85c90b9a 0x1c9c236890308fe 0x290c324ca970e4a 0x2ac62808a589133))))) (q (q (q (q (w 0x22643918ac310dd 0x14042ad46498c92 0x2b3605984689133 0x12c2324cac50c91) (w 0x25242584ac581f2 0x15c41d7855a9293 0xf5c00d83a8959f 0x354033401b87b6)) (q (w 0x128415d83c301a6 0x149433b884713a2 0x18fc22385010726 0x12c2d485ad08d6) (w 0x3fc03f80b90db2 0x12bc25880e312fa 0x1c7c3868725085e 0x1c742e485cd0b8e))) (q (q (w 0x12dc270872707a6 0xea6324871910de 0x197a1ebc42f12fd 0xdf4232465f8c3e) (w 0xea45618ab292fb 0xe7c23243a990de 0x25fe084837d1062 0x1c3439280b31365)) (q (w 0x11fc34c85cd0b8e 0x1c641d4846d1206 0x76a1d4c7270c92 0xda42bf4649801e) (w 0x22642b1841d0406 0xa042d64ab38a02 0x2b464d185ac9587 0x2b4e29683950a51)))) (q (q (q (w 0xd3256ac3f309d1 0xa742e24ad78582 0x22641df8a7295b3 0x10c44a54adb8a02) (w 0x2b7e1d1881295bb 0xae2570c2810631 0x2b9603c8ae380fe 0x12c42d480e3114d)) (q (w 0x8fc169888495cf 0x17a62f4860295d3 0xd2a333c0830ccd 0x16d42b682d3047e) (w 0x15b630286030b6e 0x11922dac37d157d 0x1c7c1be8aeb8866 0x195c24487270b92))) (q (q (w 0x1c6c54cc86f1532 0xe8c25943a98752 0x2bbe04c813495db 0x382578c27d056d) (w 0x139a579c0df00e2 0x181c1d44af5898e 0x2be62e8872495ef 0x2bee26884cf06e5)) (q (w 0x59435c80f51191 0x51436c860b0e22 0x158c1e58a9295fb 0x10c42584a938ab6) (w 0x139c26386b901ea 0x2bdc39183f30db2 0x283409e4aff8e52 0x1b6457f80ff028a)))))) (q (q (q (q (q (w 0x2c061f984e695ff 0x2bfc25b8af70e46 0x2bfe38d8af90e2e 0x1c440b58afd0d31) (w 0x1c6c1d48aff0c16 0x2bfe2e7871e95fb 0x1ae257ecafd0e31 0x5c44a44b0395ea)) (q (w 0x181c391494981ea 0x289a583c3f3160b 0x2c260a184690056 0x156a585c43f108d) (w 0x12141b94b0d8ae2 0x14f42934b0f891e 0x2b1e29e8ac69623 0x2c4e293839314ad))) (q (q (w 0x2c5624e849706e5 0x205622283c51029 0x12dc2738159145d 0xea457b872307e6) (w 0x2bde2188ac4945f 0x182c38881591606 0x1c8c1f985d10e2e 0xea439487250c0e)) (q (w 0x2c5e23684e89607 0x2bf438d8b030e31 0x2c6658384e29607 0x2bf438d8a2f1605) (w 0x28bc30483a8945f 0x2bf613d82be945f 0xfcc55ccab909cd 0x181c30587230e22)))) (q (q (q (w 0xea457c87171607 0x1c6c5178729097a 0x267a517c3a90c12 0x267e29b872307e6) (w 0x14862fd85210579 0xe4c589845f0211 0x2c6257cc8310a02 0x27d41d4846d097a)) (q (w 0x175438b848f0212 0xf4c2fa8af90e3e 0x2ab2084c3a9145e 0x1ca425e853d083a) (w 0x12f458183a8883b 0x1c7c50f89f58e52 0x107651783a9083a 0x20c4559837515bd))) (q (q (w 0x2ae438b85d50e3e 0x182c391871107e6 0xea425e841d0c0e 0x28ea20ec729145e) (w 0x25fc233871f0172 0x10d42d6497f885e 0x140451dc27f143f 0x17642ea870d0e3e)) (q (w 0x107438c897f0e2e 0x28bc38d87290212 0x107607689ea8213 0x1c8c52184571025) (w 0x12f44fa87170c0e 0x1c841d283a90e52 0x12ba4bfc1090e36 0x2c624fac3cb0782))))) (q (q (q (q (w 0x2ab638d83a908da 0x1b640a98b07162d 0x124c258869901ea 0xfcc5234ab3885e) (w 0x42439085670e36 0x12bc1d1854a948f 0x2c4c27b84350e42 0x175438f83d3148e)) (q (w 0x131c35c8ab30e2e 0x25fc38c8aad096e 0xea4517871b0212 0x291e1d48729160a) (w 0xfcc3058ab90e21 0xdca556c3d7096e 0x2ab45824ab3878a 0x1c4423a8a0e955b))) (q (q (w 0x283e17482e30d32 0x1c7c1d4852f133d 0x2ae613e8314933f 0xae2507ca0f0751) (w 0x295c2cf8adf80f2 0xf4c4e884b106d2 0x1c7c2ec870d1272 0x1c842b387170baa)) (q (w 0x283c2fe84350b5e 0x1764386899f07e6 0x28bc55687170baa 0x2c1439087290752) (w 0x25fc38c8a470752 0x16a2084c71b0212 0x169a2cfc5bd04ee 0x25fe2d289398106)))) (q (q (q (w 0x4224cfc27d1499 0x256a084c3a90c12 0xdfc29343a99526 0xfc5068140941f) (w 0x54c0b486d90cee 0x124c34c8a09028a 0x42438a8aa308da 0x3d401f813e945f)) (q (w 0x5a436c86b90cee 0x291e0a2815302be 0x1c9252bc43f107d 0x2bec4a44a2f945e) (w 0x1ae436c8677093a 0x5940ac816d0d32 0x1c64272871d148e 0x182c3948711145e))) (q (q (w 0x1c6c084871508da 0x252605b88f4893b 0x20fa517c20303e5 0x2afa523c44b0886) (w 0x1c5457f8aad86fe 0x1276392849d0212 0x1ae436c89e50ced 0x28fc0b2815902da)) (q (w 0x1c9424e8aa28cef 0xea61d883a8893b 0x12ca4f2c29d0629 0xde455f4a3f95f6) (w 0x295e2228a5695f3 0xdca57fc3ad1619 0x256441f4b0389fe 0x2e44f449598762))))))) (q (q (q (q (q (q (w 0xdcc0dd8425160b 0x2ab4451839f0756 0x21238ec1cf0e3a 0x16c4301408d811a) (w 0x283420f846a960f 0x28361f283a3094a 0x1276392849d152d 0x2a5e11e823f0c3d)) (q (w 0x139430586770e21 0x19de08487150e36 0x16e632386630b71 0x25e2331c6770e4d) (w 0xfb45064677877e 0x1c541bf84e509c6 0x1c32506c71b0212 0x10bc4f480b90b9a))) (q (q (w 0x198c24e8a0d0e32 0x177443781090e2a 0x198e3318a210cc6 0x1c34506c2e9109d) (w 0x1c5c23a86990bb2 0x42438a846d155a 0x10f42dc4a218e4e 0x10cc50c428d851a)) (q (w 0x2c362dd85a49433 0xa36302828d0bfd 0x17543868a190e2d 0x2c4e38f846d0bae) (w 0x2c6621a81030969 0x127438d8a211625 0xdfc566449d8cc6 0x17242e6871f0e1a)))) (q (q (q (w 0x1774481847f0d32 0x198c084871508da 0x209224ec49d0e36 0xeb41f24663875a) (w 0x209620089348d33 0x228a481c43308cd 0xdb424f4935876e 0xde44da4a2186d2)) (q (w 0x264e1df8992936b 0x14b42978a370e39 0x283a38ec37f141e 0x1c9c38f85378a6e) (w 0x2562393c5c70b9e 0x127425e8719096e 0x28de08487150e36 0x173c2b3871d0e3d))) (q (q (w 0x1c5451b87210a0e 0x127425e87190212 0x1ca439187250e36 0x1c5a38ec7251546) (w 0x174408487150e4e 0x1c743948a370a0e 0x10d425841098e4a 0x1ae425b871581f2)) (q (w 0x1ca425e8719098e 0x426084871b093a 0x27a224ec07d14fd 0x210a35cc08100f2) (w 0x2c4238cc527073e 0x7240dd471b86f6 0x1c7e1e383728e3b 0x2baa390c0f10275))))) (q (q (q (q (w 0xa0418a472386f2 0x4243048a988e4f 0x28de1bc84648213 0x50254cc0af0281) (w 0x7742a64aa3807e 0xe7c0ea854495d7 0x2c4e1fe84e69623 0x15fa421c5011085)) (q (w 0x1a6a58dc5c5034a 0x5640b586db0152 0x2c7e25e8746963b 0x2c86439837f10e9) (w 0x9ac3a382870c05 0xd9c39986390842 0xeec20f843706ee 0x1cbc18184a9094e))) (q (q (w 0x3a41c5846d0e72 0x1b6c58e8916850f 0x5140b281590d76 0xeee07888c88717) (w 0x77410c443782de 0x2c7624684688c73 0x2c8e1ed845709d1 0x18244384b258716)) (q (w 0x1a6c21b86ba964f 0x136c2738475098e 0x21cc303874107fa 0x2c9c39b838b08a6) (w 0xfcc5924b298e8e 0x181c30487410e6e 0x284c35d4b2590e2 0x13a2596c1711657)))) (q (q (q (w 0x2c943984b2f88ea 0x2ca433c802b007e 0x16bc2d48742964b 0x2cc60f88ae09653) (w 0x2c94396860b10e1 0x2cce5048734964b 0x21d259ac9e90862 0x2ce63a08b378c0e)) (q (w 0x1ccc05b8b3509b6 0x84c0268049164a 0x4f407886ba966b 0x2cd459dc14502c6) (w 0x2cd65928733016e 0x2caa59ec2d50e89 0x2cae596813d01e2 0x1aec3a084c71485))) (q (q (w 0x4f439680f10c1e 0x1cc459581450716 0x2dc59a8679007e 0x1cc2595cb250e66) (w 0x2cac3a34b2d95aa 0x2cd62e7873c9657 0x1d0c1098049155a 0x2dc23684670866)) (q (w 0x2cfe5958b250e66 0x1d143038b010e81 0x1a6c35d847f097e 0xfc0bb81710e62) (w 0x4f439a8145167e 0x11b423380810862 0x2c9439980b71656 0x1d0c54787349657)))))) (q (q (q (q (q (w 0x119c35d84330862 0x2dc09e896f02ea 0x1d143a386110e5a 0x2ca43014b3f8c12) (w 0xcac2608a8f951e 0x1fc04086bb0e6a 0x1d1459f80f101fe 0x1844304872d0e8e)) (q (w 0x2c943998b2b0e6e 0x2cae058869a9653 0xc625a0cb1708cd 0x2c7c2734b4383e2) (w 0x2cec5a084310e6a 0xf433c889d07ea 0x1ccc594870d016e 0x2cfc399489d964a))) (q (q (w 0x2c9644e8737164a 0x1aec39581610cd5 0x90459280f101fa 0x183439687470e82) (w 0x19e444e87370c22 0x2276594870d007a 0x2822513ca2708d1 0x3d439a4b2588fe)) (q (w 0x11fc5954b298d76 0x2cae2708745116e 0x1d1a59dc5010ac5 0x13043a34b3f8656) (w 0x2d1e305872c968b 0x11b423a84670e65 0x20439a8b451466 0x1cb443f873701fe)))) (q (q (q (w 0x1aec0bb869b02fa 0x227403c814102e2 0xa1c2734b498cf2 0x1cac5a2832109ca) (w 0x3f435d81930e6a 0x2d2402680f101fe 0x227442f834509c2 0x131c25e8b28809b)) (q (w 0x183c5898740850f 0x1cb43a382871692 0x19ac395404d809a 0x1d0412087470202) (w 0x18443968b490c1a 0x2a3a143c04d0e6e 0x2d14195807f0102 0x18243a280f10d76))) (q (q (w 0x1cdc308872d0e8e 0x1361438735009a 0x58c39686110e6d 0x13407886bb02c2) (w 0x13ac3a0404d9692 0x131c0be86790c1e 0x2cac3a381730d76 0x4fc0a2860b0286)) (q (w 0x184439b889d009a 0xb541208352850f 0x19e435d869b0656 0x5ec3a387450e82) (w 0x1824306817f02ea 0x2274026813f028a 0x1cd2143c2870e5a 0x1cdc25b84bd10d2))))) (q (q (q (q (w 0x1340a1807d050e 0xd4e3a384e5113a 0x2dc34d84750e65 0x5140a183530152) (w 0x1cdc44e804d027e 0x8e41a7404d850e 0xd4e075861a850f 0x13ae16783270699)) (q (w 0x227611782330c31 0x2a3e26a84d306e5 0x2c4e11782330339 0xc62413c3ad104d) (w 0x6aa594c3170522 0x2cfc35d4b2b8e76 0x18343a04b3f89aa 0x2d263038740968b))) (q (q (w 0x27a238ec2210e39 0x10fc2d24b4b8866 0x7c418b4b4d888e 0x2d4611b866a969f) (w 0x14045a64b5382da 0x2d5e40e872a96ab 0x8aa5acc247044d 0x271a0dfc94f037e)) (q (w 0x11144b94b5b8b2a 0x8a4495822a92e7 0x2d7612982289257 0x1b6a5afc1b50a51) (w 0x5d409f4b61809a 0x2d9602183e896c7 0x13a25b3c3bd076d 0x9dc1894b6987ea)))) (q (q (q (w 0x15741e083b296d7 0x27525b7c56316db 0x74e033806b03a6 0x2dc619c83371655) (w 0x2a5644c85011529 0x169a50fc281143d 0x8925b9c2770b7a 0x82c0134b75836a)) (q (w 0x242a5bbc125024e 0xe942544b7981d2 0xbac1778b2a8953 0x2df6073813296f7) (w 0x12d25bfc37b06e5 0x58c35b4b8180f2 0x2e160f1854c9707 0x2e1e1b984450961))) (q (q (w 0xf925c4c1ad0435 0x9044b64407880e 0x2d3450e88f69717 0x2e360f18550969b) (w 0xd0a5c7c2c70699 0xc525c8c2050522 0x11045594b9380f6 0xe44559c4b50966)) (q (w 0x2e5e0cf81f6972b 0x22945b3cb6707d1 0xfa45858468914b 0x15ae2b586009617) (w 0x2582471c0b711c5 0x10bc2d64b998862 0x169414985ac9737 0x34c2504b9d885e))))))))) (q (q (q (q (q (q (q (q (w 0x26341c98b86973f 0x2e1a5d0c46b08ce 0x9043354b87931a 0x2e960dc82bc9747) (w 0x10c5d3c0b50285 0x14b40e781ba9753 0x2dc0a04bab8a4e 0x2ebe0b586a4975b)) (q (w 0x36a5d8c1611371 0xe8c2a84bb38112 0x158c517855a976b 0x2ede1bf852c945f) (w 0x2e561f58b9507cd 0x2eaa5dcc37d06e5 0x14bc2c34bbb86fe 0x2efe305876c977b))) (q (q (w 0x1f6a53dc23914f5 0x2f062878511141e 0xdfc4b88b0b13d1 0x10fc22f88489617) (w 0x2f161bf852a9787 0x2f1e1cf839508d1 0xc025e4c321050d 0x159c2a74bcb83c6)) (q (w 0x2f3e106857e979b 0x11ac233837d170d 0x8625e8c431170f 0x11b42344bd38472) (w 0x2f5e041846697ab 0x222e1b4888b1369 0x153a4dac1ad042d 0x7744a24bd98746)))) (q (q (q (w 0x2f7603d82b697b7 0x1f42d44bdf857a 0x2f8e132830097c3 0x5025f2c0a90281) (w 0x6840094be780f2 0x2fae11b834e97d3 0x158a5f6c3930709 0x19d21e0c55d0782)) (q (w 0x1a025f7c0310076 0x2fbe5f786e3005a 0x2745f8c03b0269 0x2fd6504876a97e7) (w 0x1db436f81570cf9 0x1bc407286d097ef 0x15cc2ae4bf98eba 0x1cd42ec87a497f7))) (q (q (w 0x15745e7831697fb 0xec36f4bcf8782 0x3fc4644bff8ece 0x30062d88aa09193) (w 0x300e37588c70355 0x25b2602cb070de5 0x1bac0d54c0787ee 0x302e26089289813)) (q (w 0x7ac0d54c0d8656 0x6aa608c76f181f 0x13042ff4c138ede 0x169c47b88868bff) (w 0x305e2638b06982b 0x1daa60cc4bd1251 0xab41794c1b874a 0x139a60ec1cb051e))))) (q (q (q (q (w 0x2b4c1c04c1f87ea 0xafc03f8a909843 0x30961d289ea9847 0xc4a613c5010a59) (w 0x72c1124c29852a 0x7b44954c2b83a2 0x253418b4c2d8456 0xa3c6144c2f83d6)) (q (w 0xfd41fe879c9853 0x12f425f86d69863 0x30d60bd81409867 0x1a5261bc7570355) (w 0x1a9261cc6d508fe 0x6c261dc7c708fe 0x237a61ec61f0cb6 0x10cc4b04c3f81e2))) (q (q (w 0x237e07e88de9883 0x310e25a898d0769 0x311655685fb141d 0x1f22623c0490285) (w 0x30ce61986c7098e 0x19403683c90051 0x312e49486ee9893 0xc5209cc0a90271)) (q (w 0xff45344a7194e2 0x313e07b8314989b 0x23ca5b7c1f116dd 0xdac26e48f38b5e) (w 0x30cc4824c5186d2 0x30ce49487a2920b 0xc52629c9290f85 0x40c25a8c558106)))) (q (q (q (w 0x316604085a898af 0x159c3774c5b8e4e 0x104420a837298bb 0x9341238c0898bf) (w 0x318e0f68bfa98c3 0x1b6a20dc36d0835 0x1b9446085d905d2 0x67c0fb8c2a98cb)) (q (w 0x95c12d8c0898cf 0x31ae00880d898d3 0x151220bc41706e5 0x31b62fd81d9073e) (w 0x78c10c80170609 0x31be25e86e6802f 0x31c61cf83931061 0x3024639c1b5145d))) (q (q (w 0x16942d685bd0502 0x2f4c36c4c758a02 0xf9c36f81b50056 0x22643058529078e) (w 0x2bfc1d6853f0de2 0x16ec2de83731812 0x140449c85010dd6 0x27e236cc1dd06f6)) (q (w 0x1b641018899075a 0x27e236cc37b0dd6 0x140437586d90782 0x14fc29446d986f6) (w 0x27e663a8c091273 0xdcc1d688990aea 0x1b642d285bb0b7a 0x1b661bd85010dd6)))))) (q (q (q (q (q (w 0x1b9c09585ff0d6d 0x171414e84350102 0x296403b897f0b5e 0x15941e583cf0dee) (w 0x1bac1b683ad1132 0x31cc29445ff8a02 0x80c1408c090a76 0x140444c8563152a)) (q (w 0x4ac51586b698e7 0x9940f98a7d0402 0x14ec2c94a7d8dba 0x29f46318c611812) (w 0x263c2ae4a7d8aae 0x183437484bd14fa 0x83409586b6931f 0x15942bf8a87041e))) (q (q (w 0x15144d0420f8dee 0x31860cf81ed14fb 0x6d429481d50451 0x23846308c0903e6) (w 0x1fc36e898f041e 0xf8c1ef828104fe 0x113c37386f718e6 0x169441f85af0b7e)) (q (w 0xdcc44688f7085a 0x1bac1bd86d90bfe 0x9fc462420f8a02 0xda421a8a7287bf) (w 0xf7c2d684330702 0xf7e10785010aae 0x2964227c4350765 0xf0410786eb06d6)))) (q (q (q (w 0xe022ffc50107be 0x10ac03f807b170e 0x17fc1b988f7041e 0x140437583df0782) (w 0x14041ef83c10766 0x16fc63943df841e 0xdb447b84270b4a 0x305415c45ff8a02)) (q (w 0x10cc2ff8a588db3 0xe041ef85010dd6 0x183437443df841e 0xf7c1be88c08bff) (w 0x113c3038a9487bf 0xe041ef820f06d2 0x27e2227c20f0866 0xf7c28088990406))) (q (q (w 0x182440986e8931f 0x181c37886e306ea 0xdcc1e0898f0746 0x16f42dd820f0dd6) (w 0x1b6a107c50107be 0xdf4372827f0bb2 0x140422785ad041e 0xf7e1b683b2841f)) (q (w 0x83e280820f12fd 0xdca227c607179d 0x25fa2b8c5710a72 0xae45d5498f8b7a) (w 0x1f415c88c493f3 0x16fc149829914b2 0x1404375898f12fe 0x17142f889f8931f))))) (q (q (q (q (w 0x30240f684430b42 0x1f441881cf131e 0x169c280820f0a5a 0x2eaa2d0c5010106) (w 0x16842d645f184fe 0x263c60481ed0be2 0x20c4280852d039e 0x84c5d545a1841e)) (q (w 0x302413c88f68be3 0x73c3758bfb0ae2 0x157410788310a5a 0x210a4c7c5010b42) (w 0xdca4fcc36b0b76 0x16944fc8a590a7a 0x83c41886eb0106 0x263c28085a10782))) (q (q (w 0xdcc29e8b1a93f3 0x263c4fc85a711ee 0x20c42d0855d0782 0x83e3758501041e) (w 0xf9a2d0c3b107cd 0xcfa4c7c40d0082 0x151219ec33d034a 0x11dc353433f8736)) (q (w 0x11d43ea439b88e6 0x1a8a23bc39b0d66 0x1a5a4fcc7a708fe 0x2d46114bfb88fe) (w 0x11dc4fc87b49847 0x318e25f8a8288ef 0x1f4a639c3a50ffd 0x16b263ac6b108ea)))) (q (q (q (w 0xe740094c778a06 0xce419b8c0898f3 0x31f610786f298f7 0x17242e38c7f8dda) (w 0x7540e782289903 0xda41db88169907 0x321e1208588990b 0x6aa644c14714b9)) (q (w 0x322e2878503036a 0x323625b84b11209 0x21ec33a816d0dd1 0x323e0f889de90f7) (w 0x32463a083f30e61 0x324e12a82591655 0xc0a485c0e51215 0x38264ac32501ca))) (q (q (w 0xec3984c978126 0x9942d7829e9933 0x42c1818603010e 0x12244b94087864a) (w 0x25ce2888a608217 0x2fda530c2e116f5 0xe6c4fc487b90f6 0x27e60f68b588737)) (q (w 0x29622b8c5130ae1 0x14342dc4a598c52 0x2d660b28a128b73 0x316a57cc48f15f1) (w 0x5ac2f54b7b8502 0x229602188a497ef 0xeda62dc5090e4d 0x17142d34c9b895a))))))) (q (q (q (q (q (q (w 0xb044844c9d91ee 0x32861c08830993f 0x1a4a5cac3b11729 0x6aa651c7a307ea) (w 0x329e16f8ca585b2 0x2582654c325160d 0xae2655c2b90106 0xe0c2344cad8522)) (q (w 0x32c60788a90995f 0x2d4659c27f057d 0x32de6428384996b 0x57c35f48a5914a) (w 0x14a456985449973 0x32f61e180289977 0x2b8c5484cbf80d6 0xf442f4cc1816a))) (q (q (w 0x331630886e89987 0x4f2663c0b50281 0x7cc2ae4cc9815e 0x197e32f85349997) (w 0x1e52666c4b7160d 0x21fa667c68707ee 0x182c37a487f807a 0x15741e0857e99a3)) (q (w 0x33563f481aa99a7 0x2b8a610cc210a59 0x2d446a8ae3816a 0x33661d2854e99af) (w 0x1a266dc1ed0449 0x7d447d4cdd8082 0x2cc15c4cdf834a 0x338e13e8c1499c3)))) (q (q (q (w 0x339664e81b70a05 0x261a673c27d15e2 0x7245784ce989aa 0x143c6534ceb933e) (w 0x33b628781aa994f 0x170a677c26f0355 0x16c440045c38886 0x13043e34cf1900a)) (q (w 0x31544a54cf38daa 0x7c43174c558206 0x33de21785a499eb 0x186a67cc4c71601) (w 0x2f642594cfb8136 0x33f607d84b297b3 0x1bca67fc32b1251 0xcd46774d018b52))) (q (q (w 0xc4a681c319062e 0xe4c4bc4d0584fa 0x301a683c46708d6 0x40c3734d098482) (w 0x343630386f09a17 0x343e0dc8079057d 0x1572688c0790631 0x19d2689ccd30412)) (q (w 0x9ec18a4d158476 0x346605c82b89a2f 0x33ba68dc1b9056d 0x347615c82bd036e) (w 0x28242ac8b190dcd 0x1a5c379815f193a 0x34640558b070736 0x1bd437481f5098e))))) (q (q (q (q (w 0x1adc18d860b0c22 0xae40d986f70662 0xcbc1968c0905be 0x129c47986028737) (w 0x302416f8ade91e7 0xe6c18c832f065a 0xcb460482df056e 0x2c1c37a439b865e)) (q (w 0x184437484c70c16 0xc6c1cd827d0de6 0xe6e37b83310d6e 0x1bb268fc24916e9) (w 0x348e36d8d218bae 0x83c3774d258736 0x83c6254d278de6 0x174c3794c4b898e))) (q (q (w 0x183c3788d251896 0xcc435b831b0dd2 0xe6e1cd86db0dee 0x33b2625c0bb1749) (w 0x33b2692cc291856 0x3472694c2dd05ce 0x6dc29481d917ba 0x27964f289f09a57)) (q (w 0x6aa696c6a90355 0x33b464e4d2f8fba 0x6aa698c2e305be 0x3943634d338f2e) (w 0x34de099886b1a6b 0x1ee22a7c1e30a9d 0x34d269cc795074a 0xe944ec4d3581da)))) (q (q (q (w 0x34f62eb87f29a77 0x34fe052809d0d45 0x281e3a98a070d39 0x35060b1815f0ce1) (w 0x350e07480ed0d6d 0x34fc34d809f0e65 0x53c0a986869a8b 0x35263e581aa9a8f)) (q (w 0x6aa6a5c03107b1 0xb410c4d4d8fb6 0x1d140d787f49a9f 0x354e0f18d4e9aa3) (w 0x20325d0c42f1741 0x16a21cfc395073e 0xdcc2258d5580f6 0x12c44c68ba1073e))) (q (q (w 0xc8c494439f885e 0x77410b4d578f9e 0xc642ac89c49ab3 0x356e0818b19086a) (w 0x357667185ef13e1 0x34c46afc1ef1a09 0x221a6b0c35505b2 0x5441a64d63888e)) (q (w 0x344a6b3c2c71acb 0x79a2c6c55d0b1a 0x79e1808303003a 0x35a613f8be10571) (w 0x15fa5f0c07b17c1 0x71429a43cf879e 0xec10d41c58a36 0x170622385c09ad7)))))) (q (q (q (q (q (w 0x49c091802309ad 0x35be01681349adb 0x35c62e985d90f65 0xe761ce80590025) (w 0x35ce4ab88110ee9 0x2e126bac1d104bd 0x9f42d44d778ace 0x35ee0418a1c9af3)) (q (w 0xd2a4c5c1a51315 0x161a6bec31d059e 0x6b465d45e58bca 0x7740f98217033e) (w 0x3606015886a9aff 0x182c3d888890ed1 0x6be39981af0c0e 0x5140ac89a70dc9))) (q (q (w 0xc8c67a874e9b07 0x130c3234d858636 0x36261d887a49b0f 0x1a0a542c3271509) (w 0x5640b686e51986 0x3cc5384cc3828a 0x363647f86a29b17 0x363e16088b105aa)) (q (w 0x1574669820d0c5d 0x362c3624d9183e2 0x5140ac81650dca 0x362e1a583510636) (w 0x21546c9c07d1389 0x22146c5874e9b2b 0x365e46586e49b17 0x219a6ccc07d10a9)))) (q (q (q (w 0x640f44d9b8a2e 0x7a62eb87328033 0x145c3358cc31b06 0x27ac6c44d838f6e) (w 0x187c0fd8cd29b13 0x6bc16182c503ba 0x13f432d8d950e66 0x1bfc3d488f90b2a)) (q (w 0x1c5c3db8d8b0582 0x1da46c1874f1b22 0x181c30487a70c16 0x6be27b87af1b36) (w 0x18dc54b828503cd 0xd342e784fd0cb6 0x36146c88cc30e9e 0x6bc11c823d0e2e))) (q (q (w 0x13dc37f87a90f5e 0x182c3b486090f4e 0x366c30387b10f6e 0x159c28c8586835f) (w 0x366c30387b10f6e 0xa2c2dc4285835e 0x18041a684c50986 0x192a27ec5671252)) (q (w 0x13f22dcc4c50986 0x159c3bf858507f6 0x13f611c87171986 0x360e4e28d5d1b31) (w 0x1ccc27e83230e9e 0x1ecc14285d70a32 0x177427b81af09f2 0x182c3b486090f4e))))) (q (q (q (q (w 0x366c30387b10f6e 0xa165ee8ba4835f 0xb0445884f98372 0x6bc1a287ad110a) (w 0x157228cc74f0c12 0x22c6304860d1afe 0x7ec6bfc1f319a5 0x221457482cf0c3e)) (q (w 0x1bfc3d4874f0a32 0x13ec32d87af09ee 0x1ed430687b1035e 0xd146c741fb8c12) (w 0x86a167c6090f6a 0x32ec0d682170032 0xc9c194861f0382 0x364438b82cf0696))) (q (q (w 0x1bfc3d481fb05fa 0x18dc3d787ad09ee 0x18340d784fb0cb6 0x305415b40198c12) (w 0xb3e6718d9483f7 0x361a28cc47b1409 0x9cc45c4637898a 0x2ba66588732940b)) (q (w 0xa9430f81df042d 0x1b1457482c3058a 0x5640b287170dca 0x362c33581451986) (w 0x196c37f87a90e9e 0x643d381af09f6 0x5646cb86a283bf 0x1cca6c3c14502d6)))) (q (q (q (w 0x187c16282d11b1a 0xb041a783270652 0x361c37f87a91b16 0x171c16787b29b1b) (w 0x77a6c7c7b510e6 0x196c00c87a71b1a 0x1c5a00cc1af09f6 0x77e3d88d910472)) (q (w 0x77e0ef86071b1d 0xb0c6cac4f90e65 0x1c5c661834d0582 0x1e9c3d88239152e) (w 0x1bfc3d486090c0e 0x9fc0fd4d978f5a 0x6bc3d684f70372 0x1b9457486c483f7))) (q (q (w 0x1e9c574c15902ca 0x1ec4275860d028a 0x7ec38b8239113a 0x21cc2e685c70f66) (w 0x1d3c1918d970f6a 0x196c321801903be 0x1bfc3d487af09f6 0x30f200cc1af09ee)) (q (w 0x8920efc5b10b6e 0x2ba227dccbb172e 0x67c69545b1828a 0x197a2dbc1b91976) (w 0x25b42c383fb038e 0x159c37f87a91b16 0x864003819495d3 0x9d418a4b97842e)))))))) (q (q (q (q (q (q (q (w 0x330c1a74d2b81ee 0x32ec0ea84fa9b2f 0x13ee43988950372 0xa2e2cb828b1879) (w 0x161461ec38f09d1 0xa2c300458587f6 0x365c11e823f069a 0x13ec30487a71986)) (q (w 0x1eb427b86ff0f52 0x1ec42b38547035e 0x36663a783230032 0x166c154861b0bb5) (w 0x21e410b8301000e 0x1bfc3bf85dd002e 0x78c11c8323035e 0x178430040078032))) (q (q (w 0x1ed42cdc34b002f 0x366438b8239000e 0x1ec42b3874f0646 0x27c439940078032) (w 0x165c14587b3058a 0x13dc37f87a90b5e 0xca4574428b835e 0x1e9c6cb82c5864e)) (q (w 0x1ec40d785dd0c12 0x16dc43945978032 0xd3414586008b6f 0x361c11e80190ace) (w 0x16dc2cb86090f4e 0x13dc0d787ad000e 0xada145c7b10f56 0x22540dc8cef0bee)))) (q (q (q (w 0x6c42e9873314a6 0x18bc54b81eb0cb6 0x165c145831b064e 0x1bfc3d587a90b6e) (w 0x1ec40d787ad09ee 0xb141a7428b800e 0x177430487a71b0e 0x8e40038019035e)) (q (w 0xb163d8828b0e2e 0x1ecc2cbc6671389 0xb143da88730b8e 0x151c27b80070516) (w 0x181c0fd40078032 0xb4c2b5861e8517 0xc8c6be834b0bc2 0xa0c5f18c9c858b))) (q (q (w 0xc8c0f182c5113a 0x6427b86ff0f52 0x6bc0d886430cb6 0x171c3d9828b0e2e) (w 0x1c30388730f6a 0xb142cb874e858b 0x21cc2e387b30516 0x151c00386070f6a)) (q (w 0x1e3db84f70032 0x7ec0ee8b970e2d 0x32ec0cf81c119a6 0x21cc30787ad09ee) (w 0x196c31987b30b9a 0x182c3da85c70362 0x660d780070ed2 0x694145c27f1939))))) (q (q (q (q (w 0x85c0ee8cd3058b 0x640d681b90e2e 0x183c0d787ad09ee 0x1ed42e387b310e6) (w 0x6600387690c16 0x1d3c38b81e3172d 0x7040ec8ce703f6 0x13dc2948cbb0342)) (q (w 0x1734439860f0f5a 0x6c432d86330f66 0x1da430587b50b8e 0x7063d781af000e) (w 0x271447d84430b89 0x7740f1874f13e2 0x6b40dc8717042e 0x6bc3d684f70382))) (q (q (w 0x1ed42e387b310e6 0x1ebc00387690c16 0xa0c14540198032 0x1c5c11a82310c3e) (w 0x1ecc0d881fb0cb6 0x1bfc3d488730b8e 0x183c3d881af09ee 0x1c3b4860b0f6a)) (q (w 0x17dc5ef40078032 0x36141a740198372 0x18243d38cc30f6e 0x7065de8894835f) (w 0x19ac3a78d8311f1 0x1ebc2b381c10f5a 0x1e9c3db8cc3035e 0x76414241c18c12)))) (q (q (q (w 0x7ee44a81b91976 0x16040e0823190ce 0x19ac3db41c18ed2 0xc6c1408312846b) (w 0x1c2a681dd069e 0x35c43a785671986 0x330c0d787af046a 0x1ccc30487a70f6e)) (q (w 0xe8c4ec41af90e6 0x1da40e081ae850b 0x6b457888f8835f 0x18c41508217172e) (w 0x27ac3d241c18c32 0x113c1d180e301f6 0xa2e30487a70ac6 0x77410b81c30381))) (q (q (w 0xb0437f87a90516 0xcac194874f0d8a 0x362c1a7866b064e 0x1c5c30487a70b62) (w 0x17941a541c18542 0x1ed438b88b10aca 0x363c3a7832310ce 0x16040e086130382)) (q (w 0x362a0e0c1af0ed2 0x15740ee8217054a 0x334a145c7a70aca 0x14a40cf81ad1ab2) (w 0x16041458bbd1342 0x18242eb87ad0e2e 0x2a6a145c7af0e66 0xa2c439444381f6)))))) (q (q (q (q (q (w 0x6bc3b487af0382 0xa2e18d862e8383 0x15340ee844f869e 0x8d43a78567000e) (w 0xa8430487a70b62 0x9f44ef8c9c8ad7 0x15343a781dd13e2 0x1ecc2b380071aee)) (q (w 0x1da42b587b50b8e 0x15ae0e081af0e2e 0x774227cd87089d 0x1c6bb854d0e9e) (w 0x21cc30487a70ace 0x1c5c3b481c10ad6 0x2e5a0d7c7b7035e 0x2d0a0e0c6190c62))) (q (q (w 0x15ae13d8afd00f2 0xafa2cbc2c10695 0x9f46ad45b78156 0x1e9c661866a8bef) (w 0x110c36246318c12 0x12dc25e84c70f4a 0x190e16088568887 0x330c335856b0e9d)) (q (w 0x6e43da86090f4e 0x1ebc3d985050b8e 0x18c4433456b8e2e 0x3412318c7af0a02) (w 0x18c43a781f112a2 0x219c30487a71986 0x1c5c3d7856b0a02 0x35c428087ac8ad7)))) (q (q (q (w 0x16c433546318bae 0x1ed444ec6090f4e 0x1ebc31887b30b8e 0x1e441c4801a9163) (w 0x12f426284430b72 0x1ea43bf84e909ce 0x16c46c686510f5e 0x1d3c3da86090f4e)) (q (w 0x15845ed83e68037 0xc5c0718d888713 0x18ba221c3a30ab2 0xc6c22183890aaa) (w 0xfb41f98791069e 0x16c4458874f0036 0x171c3da86090f4e 0x18c4399856b0f66))) (q (q (w 0x2274433401b8f5e 0x1ebc318801b0a02 0x110e41188548713 0xd3c1a8831b0582) (w 0x16c41c4874f04fa 0x140443386090f4e 0x1ebc31887330036 0x171c28087b28037)) (q (w 0x1eda1c4c7b510ce 0x6e0d787690036 0x252a2b5c1b917b9 0x17944424651886a) (w 0x330c3d345e58ace 0x17943da8609046a 0x8d60038d770e2e 0x17960dc80411255))))) (q (q (q (q (w 0x8d63a782350f6d 0xc6c2c385df0c01 0x177e3da88731a0a 0x177c304844f0f4d) (w 0x1c2b3854d03ba 0x8d43db85470a0e 0x6e0d787690036 0x79a0d7c03d027d)) (q (w 0x1041c041e78c6a 0x8d61148ad30a5a 0x131c3d287150d89 0x79a227c4b7097a) (w 0x1ccc15182c30c3a 0x1bfc3d482350372 0x1a0c11f823d045a 0xc8c11c87170482))) (q (q (w 0x18c46ca41e78f6e 0x1ebc1a682c103ce 0x1c5c30487a71986 0x1da4191801b0472) (w 0x16bc6b441e78f6e 0x113c1a682c10c06 0x1eb42eb88f90e66 0x330c3db832303ce)) (q (w 0x8e438b86090f4e 0x139a0f3c7690036 0x1e4428283f3089e 0x89c39980410372) (w 0x36440f88631044a 0x1edc66181e70e9e 0x8b42c086090f4e 0x90434182390e2e)))) (q (q (q (w 0x79e3d787690036 0x21cc433838903f5 0x1c5c2c087af03ce 0x79e3b4801b0472) (w 0x1e9c3db8cc31125 0x160427d82a38c12 0x1da400d82390e2e 0x177e17e81e70a8e)) (q (w 0x1c5c2ef82a310cd 0x177e3b4801b0472 0x13f432f85831879 0x1edc39985d30586) (w 0x177430481b90f4e 0x1ea428b84fb046a 0x8f411685810dfe 0x1a0c11c8717047e))) (q (q (w 0xd1c0f385470482 0x13ee3b4801b0692 0x1e9c3db844f1251 0x1eb443388f90c12) (w 0x6c2ef834709f6 0x13ee17e81e70ed2 0x6c11c82a30e2d 0x16dc4c542a38ed2)) (q (w 0x8945ef81f704fe 0x197a2dbc8730372 0x13e439982c3187a 0xd1c1a484fd0b06) (w 0xa8c3d387b70582 0x145c2db85dd0c12 0x13ec28385030b2a 0x8b437f87a905fa))))))) (q (q (q (q (q (q (w 0x8e438b823f047a 0x79c2a387690036 0x7ac0408ae08547 0x2dcc14088b90b5a) (w 0x6d40dc87331ae2 0x360c3994235846a 0x8d43d685d711f2 0x8d41188872846b)) (q (w 0xc5407b86c48463 0x24a411ac31b0656 0x18243d387b7089e 0x1a0c11885070502) (w 0x1da411c87170482 0x151c2c0801b045a 0xb0e151874f03ce 0x21dc1c0836b110d))) (q (q (w 0x2ac020829905f6 0x13e457e822917c2 0xa0416188730372 0x1d3c11885070a06) (w 0x1a0c0f385470546 0x8b411c82410e2e 0x6e2c087690036 0x8920f3c56715d5)) (q (w 0x8c62b3800715d6 0x9241218a05056d 0xe243d7823106b2 0x171c0dc81fb0f66) (w 0x1edc2c0887310ce 0x8c600d860b0f6a 0x35fa121c3a313a5 0x16041c48d8f058a)))) (q (q (q (w 0x171c3d988730462 0x92600d860b0f6a 0x2bc449083551045 0x2bac68242a384fa) (w 0xa8c0db88b9065e 0x159c6bb874f19be 0x171c3d982490f5e 0x8c438b887310ce)) (q (w 0x6c30587b70f6a 0xa0411a4007800e 0x6e30787690f6e 0x8c630185e10699) (w 0x1da42e685b1089e 0x1ed42e387b30c1e 0x18343d387b70c0e 0x154211ac0070f62))) (q (q (w 0x1d3a124c305154a 0x1ecc11a83230036 0x1edc3b487b50b8e 0x1c3d8860f0c0e) (w 0x6e0da8938800f 0x12dc30142358a02 0xb0e0aa8ba28547 0x302a162c0a90e41)) (q (w 0x81c0914347864a 0xe2611c866a8693 0xaa610b82a90601 0x564180c32315ad) (w 0x13ee01d8218889f 0x153a27ec4f71709 0xaa22c0c567074a 0xec10e42a98646))))) (q (q (q (q (w 0xdc01981e08b07 0x16de6a286e48b63 0x177e25e80ed11e5 0x2c4a2f0c5011841) (w 0xc8c583461d8c6e 0x3b445385de8c6b 0x1c5e0f685608bbf 0x120631386550901)) (q (w 0x207220bc413082d 0x8403546558132 0x1cce2e387b28e43 0x2c023d4c1d914a1) (w 0xa5415b489d896e 0xec43548a78522 0x2f7a47dc7911163 0xc410c49398366))) (q (q (w 0x281616d8c9692a3 0x201a528cbf50ef5 0x9b254dc5cb0ba2 0x12f43e3426d8cda) (w 0x28243e3466d9016 0x24142724aa59016 0x2e5e160892e95d3 0xc5418c81ff0685)) (q (w 0x2f6e5128228977b 0x8545eec2290211 0x856116802b035a 0x2e2a136c19904d9) (w 0x11640984b8b87fa 0x12f43014be389ca 0x15d62ba85609817 0x1fe261ec32b0d85)))) (q (q (q (w 0x7bc2ba4c979602 0x4245ff81348aeb 0xac5334cc38dbe 0x1a041f9868c99a7) (w 0x27ec3e34c319862 0x14fc2954d598daa 0x17642ea873c8a57 0x12f41fa87929ab7)) (q (w 0x8a26c2c4e509d2 0x9141134d8783a2 0x1b6a6c5c1eb1b13 0x2cf434d4c999932) (w 0xb2c34f4b3d9262 0x28434b42cb9262 0x1d1a050c4531a8a 0x282435249319666))) (q (q (w 0x363604f8bf09667 0x363e12581b30451 0x215a6cac4bf09c9 0xac10e4d978592) (w 0x366e3f281aa9b33 0x1bc26ceca670e81 0x8e45224d9f95aa 0x254611b8950948b)) (q (w 0x36863b380310cf9 0x368e34984bd0d09 0x2012637cc6f0ded 0x1f0a6d2c6d10656) (w 0xd426d3c6d101ce 0x171c34745e78bce 0x36ae0768be29b53 0x1b4a4dcc9b90d85)))))) (q (q (q (q (q (w 0x6dc5ef4dad8ba2 0x36c6016886a9b5f 0xaf26d9c66b0f45 0x173436a4db59712) (w 0x5645004db78d76 0x36ee0db8af09b73 0x282212bc2570e41 0x215c6d2472188e6)) (q (w 0x3b43954dbd869a 0x370601181249b7f 0x370e26780950249 0xaf26e2c09301ad) (w 0x12f46d54dc7839a 0x372e3e3880b1b93 0xe9a499c9330ff9 0xa946b5401f803e))) (q (q (w 0xe9e2e3879e854b 0x373616d827319c1 0x373e0b2816d0ce5 0x1cce54d87330f69) (w 0x31fe2eb85d318fd 0xc526e8c4bd0fed 0xccc6044dd384ee 0x159c3ce4dd5866a)) (q (w 0x20540924dd78f36 0x1cc416487a09bb3 0x377604a80e09bb7 0x1eb2459c8b30f6d) (w 0x2c020f4cd5b03d2 0x17443f94d5b897e 0x1b123d6c8f90f5a 0x172437648f99b5a)))) (q (q (q (w 0x36a6efc6f51b5b 0x1b0a6f0c497012a 0x1e044504de382ca 0x1f02380c7bb0e02) (w 0x492450c7ff097a 0x37a6f2c33b0416 0x5343374dc79b8e 0x379e0a686be8cdf)) (q (w 0x276a52dc1e314b5 0x7f40d54de9897e 0x37b62e986da9bd7 0x174c59a4def8de6) (w 0x2cd469e8742966b 0x1f1c2e687349a7b 0x5340ab86729be3 0x345668a86f09be7))) (q (q (w 0x202c36a8b790f8d 0x1fe26fac7610ffa 0x202a6fbc75d03c6 0x25b26fcc7470b9a) (w 0x2e0c33a4dfb999e 0xfcc4b64b839be6 0x1d3401d86dc9be7 0x1bdc4b686f09bfb)) (q (w 0x36d65778db49bff 0x6aa700c5cf0fdd 0x5344f14e038a26 0x31fe63f86da9c0b) (w 0x2df635e8b7d0ea1 0x1d82703c5131995 0x1e82704c72b0b9a 0x172437a4e0b8b96))))) (q (q (q (q (w 0x383e6a986909c1b 0x3846357816b0ee9 0x384e0ac81530d3d 0x38560ac816b0d2d) (w 0x385e3a085cd1005 0x386634d85d70d55 0x172c36289fb0f49 0x53434a49fb9ab2)) (q (w 0x57c35b4d5982a6 0x6aa6accd590d2e 0x11fc3d04e1b8fc2 0x3b43b04e1d8d42) (w 0x1ef40d54e1f8f8e 0x388e23f87609c43 0xfd4348847f0ce1 0x389627284e71c3a))) (q (q (w 0x389e3b5886b0e91 0x350434a81690ce5 0x2cec10188989a83 0x172c6e588be9c53) (w 0x11fc4054dcb88a6 0x388c34e4e2b8d6a 0x38b626386d49c47 0x38be22985cb1152)) (q (w 0x38c636184c70f45 0x13a427284bd1945 0x389425e8e2a9947 0x1ad423a87b69c67) (w 0x38b6716880a9c6b 0x22e2651ce331945 0xfcc41048b98b96 0x138427284e71c3a)))) (q (q (q (w 0x55c0b486969043 0x19d40a986709c67 0x382c3c84e379c66 0x1e942ea87be9c17) (w 0x1edc2ea87f69c73 0x1f1c2e587a49c77 0x1b542e586c49c7b 0x1b145bc87ae9c7f)) (q (w 0x39066eb87a296f3 0x22fc6fa85cb16f1 0x32ea5bcce3d1152 0x172c40142ad855a) (w 0x2de2722c7b11c87 0x1b425bcc86711c2 0x1812723c6af02be 0x21a724c7a31bae))) (q (q (w 0x9541ae408781ca 0x182c3994e4b8312 0x38ba726c4530e2a 0x393625b8e4d0c16) (w 0x38ba727c3b1145d 0x12dc22987330e2a 0x182c4604e2f85c6 0x393672684e49ca3)) (q (w 0x83c0d6895d0ddd 0x84c1398a4d056e 0x39340a98e5092bb 0x182c6e54e4d88a6) (w 0x1e4a6e5c1531c9a 0x372a726c74d103a 0x316c5f04dcb88ea 0x9f415c81030ca2)))))))))) (q (q (q (q (q (w 0x316c71784e498b7 0x114c399847502a6 0xcc44148be298b7 0x316c3e389fb097a) (w 0x182c39988a904fa 0x172c04f845302a6 0x2fc4726409f9b96 0xb3e28082ce9053)) (q (w 0x2e6a4fdc32f1abd 0x32ec55888830566 0x2f8e21786290a02 0x20f262dc27f1a31) (w 0x1a6e5c36b088e 0x221a717c09f18b6 0xabc4b04dcb9b96 0x10bc6e5cdcb0b52))) (q (q (w 0xdb422589d09ca3 0x39445f18a1b110e 0x38bc1718007085e 0x38ba728c09f0c1e) (w 0x39467288e2f85be 0xaf2729c3fd12d9 0x395607181bd154e 0x286c72bca47110d)) (q (w 0x25ac3058be31caa 0x286e217860f0762 0x2964441807b1735 0x182c58288838a06) (w 0x171250dc42f1436 0x2c144418d69148e 0x286c0d082df0c16 0x84c7288007085e)))) (q (q (q (w 0x1d3a441c09f02a6 0x2c023d2c7a511f6 0x107461b48fb897a 0x208220ece21117a) (w 0x1072410c4e1120a 0x38846998d2f074a 0x1f2461d8d84883b 0x286e7128ca31b46)) (q (w 0x30dc523c4bd149d 0x1072582ce21117a 0x8b41ae8339066e 0x286c0c48e4d1ad6) (w 0xae415b8099035a 0x27c21987a4883b 0x20825f1c1531106 0x10762d68501083a))) (q (q (w 0x11aa651c3391c95 0x361615e8d2f8a4a 0x183c4108ca31435 0x286e0d588218c16) (w 0x182c307841d04e6 0x111c50c441d8c52 0x107413f85a9110e 0x220c3d280bd17c6)) (q (w 0x10763058153013e 0x54c05e88211609 0x107c3148a1a9043 0x84c52682731042) (w 0x10740a98883017a 0x20845f18dca9043 0x220c3d2860b083a 0x20a220ec153013e))))) (w 0x111c2d547a58132 0xb7c3d2884c9043 0x10764418153083a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(3,1753174),(4,98531217821736868208263240),(11,563016481123041337),(12,1121524415823536303),(13,1121523315976298665),(15,12175328513094859710491),(38,12215115830),(67,3813548622129476497587247121686557),(70,7859258829188887683222),(79,58337423016358908652675097),(80,6715326495140123959319),(132,1425454),(133,8412728729038447386839),(156,720663361889706126),(202,10847144912192706764806),(203,264949393987766175309473579014),(206,14905419600110310195234),(215,788217906391629969),(216,194621209362531),(223,1035927981598785678),(224,16949685320931284596141119062757670946),(226,1621361843598065703),(233,62871485144761566481203340),(239,2535600817310809674953263623241762),(240,1823994135250550790),(243,770184263341269090),(244,15436791990),(253,9150666051479267631279),(263,1094503917570736158),(266,3288653839),(280,4612231004564197179424),(282,9187573052624927580329),(289,914292853273387022),(292,66499000234647929617866794),(299,72845455256526777952116878),(307,16616688732438838669006218255830958086),(309,1378164161762459699),(310,34456821090472030252384262),(322,914281307998478367),(323,508942496047685664),(325,12550750269),(326,20771621605574722358532351492748804162),(337,121504424427580),(338,2914842299064660647967),(340,37781330205429361757511722),(342,614090803558139171387154522280),(353,4612194960923368349713),(354,720663362091032718),(357,1116998270905163831),(359,9150679564477508575415),(363,614054529363309102598229131288),(378,1116998273120780440),(380,517946946456313882),(383,3984978645767416143899),(384,833234654902837280),(414,105565801365660),(415,1117024664621293736),(419,4612194984015260246045),(420,56826044448500371395133588),(425,123615100291544634567647238),(435,14794739153262386675778),(443,972895731106177177),(452,4612194960923368480800),(453,819708462857895969),(461,8265010643666361106462),(462,114910240563337),(463,8966167083895043580058),(467,133054732378190),(468,1080993118353580239),(477,87971601817753),(480,129207784546474),(487,131957301543053),(491,1094495670428696791),(495,119861063303371),(514,1026944424327389391),(515,1085481323207401670),(523,1085492868750647441),(525,8265100726655300206736),(526,40379479026246248850549292005754920985),(529,1522279351986061395),(539,10671595673),(545,8965964399369474465970),(551,6825858310556631916575),(552,73752592536779443454320793),(571,1117015867252736089),(576,2434136767347830231678982132613144),(588,1026944424662892697),(590,1040450275608486039),(596,481935743771074586),(620,123160135155868),(621,508960090112655377),(629,563016478237302816),(636,127005942538415),(637,355810761995796511),(638,1022376496222134319),(639,14430150809),(641,15705358563),(642,16242229475),(643,16242262243),(644,136355885326525),(652,544988886527975456),(656,75264229494205337832972438),(661,1121523314097201318),(664,563003285842837578),(666,13282196222757367775272),(667,9187564043226314367183),(672,1080992019110232232),(673,1117020816129196200),(674,1117024664621220008),(677,563012083009732682),(679,486447588594638895),(681,87421510336545),(687,8670987641972487217325),(693,1040432681274695831),(694,20771641885506027784754795814830178338),(695,391830761847857166),(696,8892398125847945208020),(698,1058458625931436205),(700,131957302051020),(701,131957302050988),(702,130307833036972),(703,131957301805228),(704,37783101309053013278023727),(705,355810211904405535),(706,508966138030923808),(710,129207784317098),(715,101709188137008),(717,4612231013360290201648),(719,1121529911972421813),(720,1058466322915647630),(728,14942159963120948469775),(730,127008090284233),(731,7896026205551489368087),(732,123315045737123898500644930),(736,136355885498585),(737,134706416476340),(738,136355885252788),(749,15053083658781287170102),(751,73446855664506345412321311),(752,8966176092743230144678),(754,70730683775565250262589585),(755,544984487541735456),(756,4612231004565807792185),(757,544971293066526745),(760,1040455772025569327),(763,1094503916765667511),(767,132501755133982),(778,1751936541212622854),(779,1035945575932575886),(780,14315123789751604543522),(781,1842008533760032774),(782,170157800778040553344717729201773397532706),(783,15089887040847405711394),(785,3318039),(786,3318043),(787,14499591248083033849922),(788,16309330130),(789,14757935753601934344246),(790,14905509706191610757174),(791,12617998506),(792,1058470721363820599),(793,3350823),(794,4612231017210392879163),(795,122408351372412926619615298),(796,94011465785358),(798,136354475982944),(799,436892596644823057),(800,247613398103517356855681695750),(801,833228057832972320),(802,14647165200672710262850),(803,14942313105852063088706),(804,70124486732194071539032209),(805,15052993570294320398402),(808,133605428519099),(810,680093575471693855),(811,1094498417932353582),(812,481935743771099215),(815,2434149150677748454006948261855266),(816,126457998663854),(817,1058459725644046478),(818,1053945129088696474),(819,128657021952174),(820,6899883974884686708797),(821,562985691509030944),(822,1117012562409168989),(823,3579078225698190778397),(827,1026942225639629000),(844,1058460275534569670),(860,127008023109787),(876,9150679559526484951190),(896,539769061058762446553242501160),(903,133605092802710),(906,133605428519069),(907,1062978718233125037),(908,74962256293719262833090758),(909,1121523315976560841),(910,100067437764751),(911,1067478470241165512),(912,4612231007314721300512),(913,1094493471136932041),(915,133603280773274),(921,16644980950),(978,65894058065308205329940511),(980,1040455771153162409),(982,16242229462),(1030,1094495120471548102),(1031,8264925050529462878257),(1032,864786795631353905),(1033,508960089509019718),(1034,125359158403281),(1035,113813011112078),(1036,292764765259038737),(1037,9150621011629736509529),(1038,409860003831472150),(1039,614084152805618043778272600086),(1040,8966135552649935339698),(1041,103366643826839),(1042,1085492868750647503),(1043,1058459725644292241),(1045,508942495779127313),(1046,8264979067335235330075),(1047,9150593986187708997784),(1048,1094503917638443206),(1049,1026940026482163865),(1050,544971292261220377),(1051,436897547735801887),(1052,8855473062466563088465),(1053,8486326530506415726742),(1054,8486475169637500305608),(1055,1058466873409683663),(1056,100615380738099),(1057,614091710584585833374241325254),(1058,1094495670428688586),(1059,1026940026280878283),(1060,8412692695292820635790),(1061,1026937277300465809),(1063,133603012305049),(1064,8966158066798841749654),(1065,1058448728514674830),(1066,1094477526137757846),(1067,508942495779250208),(1068,8855419025868775497821),(1069,87971601817742),(1070,8855139778499468304443),(1071,10738720910),(1072,8670739917045080899614),(1073,101167352135703),(1074,508960090112598033),(1075,16644882646),(1076,120960977617055),(1077,409860003831472142),(1078,3579078213603831308302),(1079,136353804566574),(1080,16644489303),(1081,16644751542),(1082,16644882614),(1083,1040440377856114857),(1084,481917598943272974),(1085,1008911880251637793),(1086,1013423728900579470),(1087,1013406134097330321),(1088,968374535870169230),(1090,562985691509096496),(1091,136355885252793),(1092,508942495175229478),(1093,8634058129426230091926),(1094,133605831188693),(1095,247715573772001294),(1096,436879402505281550),(1097,562985691509096480),(1098,1044962122311065775),(1099,968361891486441614),(1100,1094504467595583690),(1101,932341340871843994),(1102,995357646566055968),(1103,86322065391674),(1104,1053962166686457949),(1105,1040449725382910154),(1106,579425459663930110099156361358),(1107,103916131229862),(1108,16644751484),(1109,136353267761230),(1110,117660630564928),(1111,117659959279646),(1112,3357663238224448061471),(1113,14362787964),(1114,1040432131183337622),(1115,9150593984536427307062),(1116,963869287847886969),(1117,14315123807345938333762),(1118,98967590600828),(1119,136353804664890),(1120,136353804435486),(1121,123709622239385),(1122,136351656951838),(1123,103366643802285),(1124,120407261962393),(1125,102815075917977),(1126,133606032556210),(1127,120411020517526),(1128,1058448728581857446),(1129,1062978718233223343),(1130,932341340804694166),(1131,136355683762240),(1132,136352328237120),(1133,136354475720800),(1134,133055269830720),(1135,118210050654367),(1136,1094504467595583658),(1137,120410952958111),(1138,1094503917571162290),(1139,968388282987126926),(1140,1085494517078286505),(1141,1044962120432017583),(1142,1040432130981970062),(1143,85766269542459),(1144,8929061886975671803965),(1145,73448811145479500027363354),(1146,118761685950614),(1147,133605831123122),(1148,133055269535772),(1149,4612194978517702271008),(1150,102816686727318),(1151,102816686727321),(1152,72543814295617704243101838),(1153,133605160050838),(1154,123159933321309),(1155,129206173802669),(1156,562985691307573277),(1157,4612167936026263937053),(1158,563012083009732650),(1159,111606604980306),(1160,968361341596418201),(1161,1116998273120780461),(1162,563013732679901276),(1163,87971601817750),(1164,113812742193233),(1165,102816753819802),(1166,481917598876090382),(1167,4612194984015730270287),(1168,1094477526070509718),(1169,1116979576859156510),(1170,119308287082633),(1171,563013731270221853),(1172,563012083009683516),(1173,1053944579131490446),(1174,103908211359776),(1175,97311141593120),(1176,8043600124601765904416),(1177,9150639005139001606187),(1178,70730683825120790760251596),(1179,463901001343385614),(1180,101167352111273),(1181,130300517253180),(1182,544971292731113504),(1183,292766415130460189),(1184,508966136890007599),(1185,7084261359569871495198),(1186,78618302996522),(1187,130299711848496),(1188,118761685950623),(1189,120960977617083),(1190,103915594293390),(1191,96218677321870),(1192,355820107844632593),(1193,1058466323049865370),(1194,7416487435123968778406),(1195,1080943079768596527),(1196,129207382008015),(1197,14765744330),(1198,40379032788474656017415498279835525150),(1199,508950193568473105),(1200,1035946125889749142),(1201,972895730905194646),(1202,1013428127551529110),(1203,118210788810902),(1204,9150688548034176155800),(1205,1094495120404332698),(1206,563012083009585200),(1207,1013429223841546390),(1208,1040449725315760270),(1209,1080992019110232231),(1210,1058469622188753101),(1211,7084252354570109820987),(1212,1026942225639637192),(1213,8412710711340798976150),(1214,1040450275608510665),(1215,16376553698),(1216,120410952949902),(1217,8855301946026721869968),(1218,134704738697353),(1219,1026944424662982860),(1220,118761685475478),(1221,1116998273120706712),(1222,120410617782426),(1223,1013423729169260689),(1224,7084387452663326171179),(1225,1026942225236975816),(1226,1026944424931451080),(1227,123707944009792),(1228,116009215451286),(1229,972895727750733974),(1230,124801818386506),(1231,73450729886136926427529384),(1232,8560329705972183711912),(1233,120960977617075),(1234,1035928531555958934),(1235,1035928531287408799),(1236,1094477526070542490),(1237,8375384821547146109007),(1238,134698563764284),(1239,391848903789723673),(1240,119311374598343),(1241,1094495120471548054),(1242,91812442529834),(1243,1094498968963555482),(1244,62265435445620908900089888),(1245,123707608785049),(1246,1058466322915647686),(1247,6715263390866586460175),(1248,85214298890262),(1249,391830761847865369),(1250,1094498968359362743),(1251,133056142303399),(1252,101167352160406),(1253,1094501717474140319),(1254,127007620407462),(1255,1121520016703504534),(1256,8634067138824709456076),(1257,508960089509019662),(1258,109412682498185),(1259,109413823348873),(1260,414381198463688735),(1261,3948017612972643049501),(1262,481939042305957930),(1263,134702725243050),(1264,355801964828901393),(1265,265729972281516054),(1266,73450582312183786861117594),(1267,515043509127709532471063355532),(1268,1040449725517127830),(1269,563003285842771994),(1270,1013413832088191132),(1271,716156463458951310),(1272,1099011914909311159),(1273,986376289995956366),(1274,130306826453197),(1275,896278454763905098),(1276,1085496714558021774),(1277,8966176071850697089197),(1278,436892599530545169),(1279,355801964828868625),(1280,391843406298734618),(1281,1085494518957400233),(1282,65288746582760457151651976),(1283,67706708771828323725033504),(1284,563003285842886688),(1285,121502545149984),(1286,136905506611353),(1287,1044962122311327951),(1288,563013732344275035),(1289,563003285641101341),(1290,698105773145972761),(1291,134698563895388),(1292,133605160050871),(1294,118761685926067),(1295,133605831172283),(1296,1117015867454570701),(1297,4612122903329330626585),(1298,78617229123606),(1299,7969961796231152394254),(1300,563003285842886736),(1301,562999985160208413),(1302,436899747295928345),(1303,1058470170803519662),(1304,9187573041628402040982),(1305,436899747295928349),(1306,436884902009831455),(1307,972895731106570441),(1308,824256049930616982),(1309,133605831172279),(1310,869295345343209638),(1311,8412701696994047139994),(1312,8486466158589753508040),(1313,508960090381549647),(1314,4169450602749730758703),(1315,4612122917624525316127),(1316,116010826260658),(1317,133603012305055),(1319,414381199000559647),(1320,8043645160598039691296),(1321,1121523315976364201),(1322,1121529913046130869),(1323,1058466323519676623),(1324,1117026313418997970),(1325,3948013091778883608607),(1326,247715573772009497),(1327,1022385842474016842),(1328,869296444452053046),(1329,1121529911972389045),(1330,1121529911972372658),(1331,391843406298734606),(1332,563003285842821152),(1333,119303521927200),(1334,414381198463688733),(1335,69521536631065378811396296),(1336,846779545021571226),(1337,8707921672962785788108),(1338,102815075917974),(1339,8670983144970466771151),(1340,869297544366366874),(1341,4169256924873861890073),(1342,614090803558139179633424580776),(1343,1040450275608510671),(1344,3209999198797743497241),(1345,414381199000559645),(1346,123617277192009961460531234),(1347,563009333156601885),(1348,4612167953620597465117),(1349,9003105611335123484846),(1350,563013731270271005),(1351,1026944424931295389),(1352,100616052662426),(1353,1080993118353596618),(1354,8966198612941531087050),(1355,123616834470152191827386402),(1356,824246703410585742),(1357,16644980823),(1358,1013428124329910414),(1359,481935193277063238),(1360,563013731203112989),(1361,932333094467453073),(1362,9150566911255912316960),(1363,83015275634714),(1364,562999986703556637),(1365,990895282853224588),(1366,127008090284239),(1367,950318351422021711),(1368,74962366992199753001500882),(1369,8412701700842472407194),(1370,116004651491402),(1371,563016481593196636),(1372,1094478076094898330),(1373,534855080903489625480418156618),(1374,118761685827735),(1375,14497276102),(1376,1085494518957662409),(1377,133605831098555),(1378,120960977617053),(1379,1121523315976626377),(1380,8966203116541158547657),(1381,824258249557745814),(1382,972895730301067417),(1383,1085496717980950733),(1384,1094498969030713554),(1385,127008761258150),(1386,508960090113040416),(1387,101709188136992),(1388,136355885252797),(1389,73450951463264434129682638),(1390,120960977658043),(1391,101167352135835),(1392,133603213525146),(1393,101167351980187),(1394,12349530267),(1395,73753441105024531137265723),(1396,8265123215509063139360),(1397,94015492808802),(1398,120960977158219),(1399,83015275634702),(1400,1094477526137757862),(1401,972878685320454280),(1402,563003285104230429),(1403,120960977658013),(1404,136903627759817),(1405,1026942225773822109),(1406,102816619479190),(1407,1085496717980852429),(1408,508960090381475872),(1409,1026938926232305817),(1411,563016481593065532),(1412,65289927075298683755561039),(1413,8523422700980246069390),(1414,1121529913046376658),(1415,1121521666105204940),(1416,1117024664621359281),(1417,122105197422654854925770786),(1418,1121521666105114777),(1419,119303521828896),(1420,133605361270971),(1421,9150688574425945243852),(1422,1013428126947156118),(1423,819708464737247286),(1424,136353335009462),(1425,3579060207453001220110),(1426,4612231007314720849945),(1427,15100985431),(1428,102816485294234),(1429,819754099772031030),(1430,62266394833956322886991904),(1431,436896997979717657),(1432,1094503914618085530),(1433,65892065542198983366279192),(1434,15436529779),(1435,16175120566),(1436,126456051925046),(1437,1094503917571096746),(1438,1116992773347090489),(1439,68010231737541454230691894),(1440,7933045790086737297440),(1441,1058448728716075162),(1442,123707272855606),(1443,136901411995702),(1444,136901412388918),(1445,1094501717474140310),(1446,1094498968695120082),(1447,1058449279075868826),(1448,4611978784841914384401),(1449,4612122903329330552849),(1450,1094503917571219669),(1451,56221765636780341953028118),(1452,563003285641371677),(1453,124807925784691),(1454,1085463728604979342),(1455,1044962122311000233),(1456,12214255646),(1457,1013397337870123150),(1458,936862535235526815),(1459,8634058125027915120782),(1460,436897547668422673),(1461,1094478076094881962),(1462,8670987648019868508330),(1463,8670987648019868377263),(1464,7121294492848293650486),(1465,1121529913046163637),(1466,1040428282691272873),(1467,66498447071048940483936400),(1468,5030639291899374061504364213927983),(1469,134156727582907),(1470,65893320060386139829428238),(1471,8523422699330979070151),(1472,120410617757847),(1473,711654512695975969),(1474,486447590205251631),(1475,69823878784448976383066262),(1476,91812442529806),(1477,4612194984015662948369),(1478,481939041164943407),(1479,292766964819165209),(1480,864795044317896860),(1481,103366643630231),(1482,8670996655768945770638),(1483,101716704370720),(1484,1035948325248549014),(1485,1094498968963571890),(1486,1094498968963571893),(1487,74961665934849711506137249),(1488,8966144560948835467414),(1489,4612194960923368357905),(1490,1040432681274695830),(1491,100615985512590),(1492,932345739924988058),(1493,1040455772025569454),(1494,118208238706830),(1495,8043465016613079097377),(1496,292766414593564689),(1497,7969822190145430036630),(1498,111607611670570),(1499,1040455773166624934),(1500,8523422700980582056135),(1501,8523413693780991590574),(1502,7084391996402779259034),(1503,136904230830144),(1504,125908511481958),(1505,8412692696942356586638),(1506,1044962121573064870),(1507,128107534688406),(1508,4169256927072885145629),(1509,481918149437308975),(1510,563012083009536042),(1511,8855495625550381531290),(1512,8523422703179806228630),(1513,508942495175229454),(1514,118210788769881),(1515,118761685672086),(1516,8117553765420240822314),(1517,6494042135142164848662),(1518,96768164479022),(1519,12349530278),(1520,16376553623),(1522,87971601784974),(1523,87971601801358),(1524,109963310661769),(1525,292766964282294289),(1526,126458401571015),(1527,927828394320977935),(1528,355810211233259542),(1529,2914833287466285522969),(1530,65893541281724880130670624),(1531,544988885588344857),(1532,8855274911783164182555),(1533,5829855740962542395422),(1534,119861130215514),(1535,7600923336362504347663),(1536,4612231017210325721117),(1537,56826413414915290053197854),(1538,73145841820828837337333790),(1539,4612194984014454849553),(1540,810742502202261534),(1541,563013731606028348),(1542,4612194984015260295197),(1543,8412557569709665771688),(1544,58035339234529919429312576),(1545,864790096045736000),(1546,1117026313418776754),(1547,4612231017210728382493),(1548,4612194984015663161404),(1549,8043645166094993940544),(1550,1116998273120755879),(1551,436899746691678225),(1552,1040455773099507878),(1553,100616455323807),(1554,4612167956919938048026),(1555,1094503917571063974),(1556,102816753819818),(1557,101716571013289),(1558,837765749569536142),(1559,842269349196808334),(1560,1080977169931051089),(1561,7600567523956274872380),(1562,1013397337601654926),(1563,837768498281513018),(1564,9150287705671201398812),(1565,9150566928848098377817),(1566,7600761188634916823101),(1567,118208238706845),(1568,1094501167718318230),(1569,1053962723422486682),(1570,9187519004480523329721),(1571,7600842272125008134288),(1572,53199082463666751791022216),(1573,8523364137141049614495),(1574,4612194978517701885969),(1575,103366643826845),(1576,121510666248348),(1577,72543592520302671315025980),(1578,120960977436859),(1579,120410080772283),(1580,134156727500955),(1581,133605092688055),(1582,8633787863964255625246),(1583,1026944424327389329),(1584,5030631863957386563715866889134251),(1585,436899197137412125),(1586,963872035687309342),(1587,1053944579802652841),(1588,8892141388778314014750),(1589,65289410570967669760229521),(1590,131957033476281),(1591,981871586695684126),(1592,1094503917571219657),(1593,1053910488633172043),(1594,8929233021562488823895),(1595,1094503367748239538),(1596,114910240571529),(1597,7121294485151041167390),(1598,1058472916629209118),(1599,129204831371294),(1600,129203220455454),(1601,128104850071694),(1602,1053962173465305230),(1603,508966136890007569),(1604,247715023881977881),(1605,8634098642579275219111),(1606,1008921775722152029),(1607,1103511113872875695),(1608,8855364996965891448886),(1609,7121262966551994310710),(1610,562982392370028573),(1611,72544182730539139542409248),(1612,7600878300365559554063),(1613,1053963822531436699),(1614,1117026313418735794),(1615,833234654902616093),(1616,73450914556265487358607560),(1617,869295894763380881),(1618,8412584594056745943208),(1619,1022423230701822124),(1620,4612231017210392829981),(1621,8486470661088325591190),(1622,851281496925184150),(1623,8486475169637231820950),(1624,100616052662429),(1625,133602945056918),(1626,133602945056927),(1627,70730646931632093518160014),(1628,7084252339176946802713),(1629,9150666051479267508390),(1630,111611974221965),(1631,515044415822092257841722302606),(1632,101167351988383),(1633,62266764043590907841478678),(1634,106113476067358),(1635,100616052662414),(1636,824246703410593945),(1637,8707921672960638042284),(1638,995364245246730300),(1639,8265069165717538734161),(1640,106113476263966),(1641,644062579161038879),(1642,1116991675178483832),(1643,932346290217803935),(1644,486447589735653418),(1645,1058442681200779430),(1646,62871780364736984255660168),(1647,8633945524040772264110),(1648,968375087236792473),(1649,9150679559526753444023),(1650,614091710362990689268201234599),(1651,614091710363008705866069606569),(1652,8412728729038313152669),(1653,73450729886136926427553966),(1654,124806650757288),(1655,8412557571359201657000),(1656,1090003059340124272),(1657,9150566931049000927325),(1658,129205234262191),(1659,1099011914909573335),(1660,4612194978516896579613),(1661,123615100178952994213257226),(1662,990912328102273181),(1663,4612194984015327404061),(1664,9002956961759147999262),(1665,68915671624569631903293594),(1666,1094478076094898346),(1667,8412710711340798935190),(1668,4612194984014454988817),(1669,842260002139488286),(1670,136899801776158),(1671,1040432131183337627),(1672,102816283967639),(1673,1080993118353236138),(1674,8855148803289835233310),(1675,103366643867802),(1676,118209849516210),(1677,1040432681274720431),(1678,69823878640316744065187990),(1679,1040437628540108969),(1680,126454440845342),(1681,126456052301854),(1682,8375664084311025746090),(1683,1040418382992457758),(1684,1121521114201645228),(1685,103366643851421),(1686,810742502202212376),(1687,8523418197380820164758),(1688,73449364818067722708861100),(1689,927840490828922958),(1690,981870484633411611),(1691,8043483010116975058958),(1692,8265123242997524987979),(1693,3948017612972643278879),(1694,16242229430),(1695,963853886832238615),(1696,702645114417979425),(1697,711654509138894875),(1698,963870386016215063),(1699,1008885483583037465),(1700,1008905284121591904),(1701,360331405865377809),(1702,1035926881885814886),(1703,216198623455862801),(1704,9150620988537844391975),(1705,3947868970543292342289),(1706,134156727763095),(1707,579423642843651365854587134011),(1708,711654513232846881),(1709,4169401059855294529565),(1710,1094498966815842487),(1711,8966176069101918019757),(1712,73450914380600910689001650),(1713,136355885293753),(1714,292766964886265881),(1715,292766964819157017),(1716,134156727550135),(1717,355810761995763743),(1718,4543799557155107736773363735101585),(1719,211686776753012753),(1720,16242098231),(1721,8855301942176215605295),(1722,8855301948225745174700),(1723,4612194984015730008111),(1724,1099011913835569335),(1725,14497276083),(1726,544971292999589936),(1727,8855495625550314455212),(1728,644064778452729887),(1729,133605830910135),(1730,69823841872943679930818710),(1731,833262149673730190),(1732,788225053955334286),(1733,842269349196734606),(1734,3210089279036695240729),(1735,824254950418817166),(1736,1080993118353318063),(1737,1094498966815826071),(1738,436899197539844125),(1739,4464621008333423632416),(1740,78618235846694),(1741,1089970077414260850),(1742,72542264296171569928200206),(1743,72541378784902590369103902),(1744,7600923328665922953231),(1745,981863890114289680),(1746,1080949679992610877),(1747,8855419025868774957083),(1748,133050571628560),(1749,29319845736439718850330655),(1750,126454441386014),(1751,127005942538409),(1752,3357573159633824243729),(1753,7600409874877357883424),(1754,55617339426802542517149710),(1755,136351656935452),(1756,3579060199205053390874),(1757,8966158054153451397289),(1758,8855139752660340957216),(1759,6863008500583537827867),(1760,66498483964537087903039633),(1761,66196547657538609962229900),(1762,55617266144289887205113992),(1763,65288783485260751829147798),(1764,37782510941182860168790047),(1766,1094492919233421465),(1767,702640713217089569),(1768,1035883995898552411),(1769,1094478076094881946),(1770,6973711525362110013470),(1771,8855491110951476633678),(1772,564566249851307184059699069068),(1773,9150512902143969075257),(1774,65289853400915678606860424),(1775,136354878177310),(1776,75263491412736369298186390),(1777,7600761173241754034209),(1778,4462605538907061055616509398958228),(1779,7084252339176946802719),(1780,3948040130970779901981),(1781,1026919682966642856),(1782,100066162270238),(1783,133053122068510),(1784,136354073067610),(1785,4612194984015663063088),(1786,74962034874220488720056367),(1787,8855491099955487432747),(1788,16644489340),(1789,554659402592785821868665602096),(1790,7600896314764337471503),(1791,8855148782950950502430),(1792,128658296430698),(1793,130304208896168),(1794,436881601528569878),(1795,8671001163215454716076),(1796,136351925583930),(1797,136353804828750),(1798,136350045888542),(1799,614061785242755238289490698271),(1800,8855301930079440609313),(1801,864774697848676383),(1802,711652310518341665),(1803,136355549462640),(1804,126456052252696),(1805,1080962878159519856),(1806,9150512885652569923662),(1807,9150566947541339070491),(1809,9150422813660022513722),(1811,65893541556426311700045838),(1812,1094503917571096749),(1813,1116976278793887833),(1814,1116978477548707933),(1815,601697196515760745641303859225),(1816,927827291655610446),(1817,711652310518079505),(1818,963853891463290969),(1819,711652313672720417),(1820,126458468679770),(1821,15436791932),(1822,136354073329754),(1823,136353804419100),(1824,1080992567254687822),(1825,136355548889175),(1826,136355549724784),(1827,8855139800492855271457),(1828,8855491110949261787196),(1831,8670987648569691291822),(1833,4612194984015662809105),(1835,9150688571675958173881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a63b180ed0f91 0x27c426c0b9000d 0x286e38c84689107 0x27a41bf8bc10b46) (w 0x182c0de8a4d8a2e 0x220c15c82bd0c1e 0x107404f8213000e 0x1d642e48760960b)) (q (w 0x275c1d0846897c7 0x14044d24015802a 0x2d2c28149d78db2 0x2e413f86d913ae) (w 0x84c58282e3000e 0x128220ec41d013e 0x38bc20e49d786da 0x6846728a3c883b))) (q (q (w 0x2c1616c8d30947b 0x27ec5828d19000d 0x149438749fb84fa 0x140c582c0b91242) (w 0x337c003860b193a 0x10744fdc27d13f6 0x1fca20ec09f0426 0x1a423f9c5c70b92)) (q (w 0x33963478b4b8b8e 0x1d844058c950da9 0x1d7443587c29a63 0x13a46d183fd005a) (w 0x171c4004dcb89ca 0xdfc5e08a1a9c43 0x1d8c0f187fe9437 0x2f0438c849c9c4b)))) (q (q (q (w 0x1fd224ec51706fe 0x2b52717c8070b9e 0x291c3e34e4b82a6 0x11a421f882f137a) (w 0x1e844f4837f083e 0x291e05e84e11c96 0x387401d83f307b5 0x11b4234837506fe)) (q (w 0x1d844058803148e 0x540364a47817a 0x332a725c35b06b2 0x6246518067079e) (w 0x36142358c8d13aa 0x392c15c808300fe 0x139427483ed1862 0x84c025860f09c2))) (q (q (w 0x291c23f8153017a 0x183c003860b1106 0x49c57443cf813e 0x1dc15c835b06aa) (w 0x1a6426b86b90106 0x11a421f882f137a 0x11fc1e789e906fe 0x54c05e84e1148e)) (q (w 0x182c04f80070c1e 0xd5c03643cf9106 0x32344ea8189024e 0x20c03f807508d6) (w 0xfb46188e4b0572 0x138427284e9096e 0x54c05e804b0c1e 0x84c04f80071106))))) (q (q (q (q (w 0x286e28b8a1a948f 0x11fc70e89330b05 0x32ec0d68a1b148e 0x2f410983cf0a0e) (w 0x27c003860f083a 0x49a1e7c8830c16 0x1fc03a82bd06aa 0x24140c489a5037a)) (q (w 0x139425b84e11b96 0x26922c1c2130c1e 0x12dc2c186611346 0xf3c441815309ca) (w 0x198423345838426 0x220c1e7858308da 0xf3e04f8213000e 0x182c2c1c7f31c5d))) (q (q (w 0xf3c16f8daf0cc3 0xe9c3d043cf883a 0x1fce2888526874f 0x2b54441ce211005) (w 0x1074307860b074e 0x156431749a382a6 0x23f4417835507ca 0x27a42348507087e)) (q (w 0x2134003837f1436 0x2f4270860b1346 0x183c1e7841d013e 0x268e2e487da905f) (w 0x291e05c827b1349 0x27c109882f000e 0xfcc44143cf879e 0x171c401482f874e)))) (q (q (q (w 0x372e2e787f09b0b 0x173c3cf4e219002 0x6241ae4e2f8f32 0x2e447e4e4b8662) (w 0x289e04c8a269c9b 0x387401d83f317e2 0x138430584771006 0x11fc2368153017a)) (q (w 0x11a2728c60f079e 0x11dc4268e5586fe 0x2f42708e510c16 0x198404f83cf08da) (w 0x353c348409f883a 0x11ac1c984a0879f 0xdfc424441d88ce 0x21360c481268cc3))) (q (q (w 0x1bca728c31b1795 0x183c6cf4e598b8e 0x25726cfc09f0dc6 0x31ec604835d045a) (w 0xd741328e5092bb 0x1bbc4ae8259147a 0x1bb4651860b041e 0x1b7430586f50b92)) (q (w 0xab460a495d813e 0x257416f84fd055b 0x1bb410786ef0ace 0x1bc430586f50b92) (w 0x27c37b86dd0c1e 0x19d430586f51cb2 0x367c0a28d591c66 0x334227ec09f017a)))))) (q (q (q (q (q (w 0x13f604f84fd08fe 0x35dc27b80b91435 0x1bbc37886f71182 0x183c37a8e59041e) (w 0x27c36e84fd0c16 0x27c30586f51b5a 0x257656f831489fb 0x1bd251ec27d0736)) (q (w 0x1bcc3058adf8b8e 0x138427e8a3d18f7 0x79c3774a3d813e 0x35741678d0509ee) (w 0x183c37885c70de6 0xb7c16c8c09065e 0x28f417186f509fa 0x338a0f3c09f0dee))) (q (q (w 0x171c3798d5f0a06 0x302437a832f03ce 0x28f416c82e305be 0x26c204fc4fd013e) (w 0xcdc6ac41e788c2 0x14046bf44fd9a5a 0x28f61328c949363 0x6946518c9d0d2a)) (q (w 0x140426d86711362 0x1abc35a869d0426 0x1c543524cd18c1e 0x139434a84b7097a) (w 0x1a7466886ad1216 0x334604f860b0d6a 0x8b415b81e31369 0x26c41ae82730d5a)))) (q (q (q (w 0x1a7410984fd1a5a 0x328c0a2809f0c1e 0x2f2c35644fd9ab2 0xd74132831b1362) (w 0x13f40db8259056e 0x55c6ac86711946 0x84c34e8cd1028a 0x1b4215bc60f013e)) (q (w 0x136c402875d192a 0xb457782b904ca 0xade42782b689fb 0x1b524d8c5c70d65) (w 0x1d8466a8e2d010e 0x28f436940879016 0x1ccc2e38ce10ebe 0x2f2e71684e4936b))) (q (q (w 0x33461488ce10e65 0x1a42696c9b10d61 0x1a3a6bfc80309b6 0x35fc2e3888309b6) (w 0x1ccc1388ce09107 0x49a6bfcdaf19aa 0x1f1c25b8d9f81f2 0x33540498a0909ca)) (q (w 0x366a6d6cdaf1016 0x1ccc2e38ce104e2 0x220c6518dad1c67 0x614305860f1b5e) (w 0x33b47018cca9107 0x220c6d6c3370672 0x182c69682131b5e 0x35fa441c09f056e))))) (q (q (q (q (w 0x27226bfcca30c16 0x38cc6bf49c98156 0x220c0ab8ce51946 0x36bc305809f1a5a) (w 0x171c66a4883856e 0x13f46d44d7f9b36 0x202227ecb831796 0x21c4dac5c7136a)) (q (w 0x6341ae82551b5e 0x27c696888309fa 0x21e15b860f0c16 0x1b545e5c5c70da5) (w 0x220c0438da9829a 0x3342043c2b70c16 0x9946984cd18c16 0x26d639989b519c2))) (q (q (w 0xec4698c04b00d5 0x1394274890507da 0x33441a089070416 0x13f40c684e10426) (w 0x36a41ab860f0c16 0xadc3058d2d010e 0xe9a043c883013e 0x1ccc0598a1b1ad6)) (q (w 0x32ec0d6835d045a 0xd060c28daf0a0e 0xd0419b83391afd 0xadc3058d2d1b5e) (w 0x26d43078087013e 0x27c15b860b1a5a 0x182c50c8476810f 0xade043846d09c2)))) (q (q (q (w 0xadc358860b1361 0x35ec67042b7813e 0xade42782b68683 0x2cc670807501b5) (w 0x220e2e386b089fb 0x34b423683410e65 0x27c043860b056e 0xade2e486aa810f)) (q (w 0x26d604f83418d66 0xd7413081fd0b19 0x21c4da42619b5a 0x21c2c1884f0c16) (w 0x394c33a40878c16 0x19d41fe8dfe936b 0x6aa668c6f11a2a 0x2cc6e682bd036e))) (q (q (w 0x334465188c11a2b 0x1a5c375860b0c1e 0x21c10786ef013e 0x183c49486f099a3) (w 0x334435b84c7064a 0x1b7437b820f0dde 0x31ee0438c7b010e 0x31ec376860b1c19)) (q (w 0x35dc3564087810e 0xb8c15684f70a02 0x1abc34e86b505be 0x27c04382e10c1e) (w 0xb8417186b3056e 0x1acc441809f010e 0x27c04382e105c6 0x278c40e86c6810f))))))) (q (q (q (q (q (q (w 0x27c30586b29107 0x31ec17088fe98f7 0x9f46274c7b810e 0x172c4fd86b0989f) (w 0x31ec04382130b8e 0x23fc043409f813e 0x6aa043c09f05c2 0x11d43d8409f8d96)) (q (w 0xff436849fb8d5e 0x17543d84c7b8ce6 0x17543624cd18fe2 0x11d43a74d7f8d9a) (w 0x284c63d4da98d3a 0x136c4024c7b89d2 0x1b1263dcc7b0d26 0x31ea6d6c69508ea))) (q (q (w 0x292c0434daf88ee 0x380e6a08c7a9bff 0x383604381731961 0x2bd263dc60f18f5) (w 0x2ec234837f1862 0x11b47158c3908ee 0x182c30784e118f6 0x160c7068d41010e)) (q (w 0x32c261ccdff0c16 0x5f46604c7b82fa 0x4a61ccc39010e 0x33026a0c0df1b8e) (w 0x30e60438c3902f2 0x380a156c5010559 0xb8427084771c1a 0x20826e3cc3905c6)))) (q (q (q (w 0x2086235841d0a4a 0x30e2503ca070ec1 0x183c6e34dff86b6 0x50435c80489b8f) (w 0x371c701c0bb027a 0x371e6ff80870426 0x371c0dec1bd1845 0xb7c04382131bfe)) (q (w 0x3fc5484dc79872 0x2de2715c17d1c1b 0x16a4443836d0af2 0x7e413f8a910102) (w 0x31ec715817d0426 0x183c15680871b8e 0x2de661c82e305be 0x10cc50c88211845))) (q (q (w 0x13845bc80bb04fe 0x5f461c82e305c2 0x5f40de80871b8e 0xb7c04382131b8e) (w 0x107c54148219872 0x30e417187329507 0x20bc2714b799042 0x20435c846708da)) (q (w 0x4f44718905037a 0x183c63d8b790176 0xb7c4108dc702fa 0x13841098c3905c6) (w 0xefc64d41bd810e 0x20861098d7285c7 0x34aa1cfc511073d 0x1764318482f8666))))) (q (q (q (q (w 0x28615080a08c63 0x2792411c07b1045 0xa5465649e584de 0x142e285865e96f3) (w 0x35820cdc19b03bd 0xa0454541df84fa 0x2a2e0aa8d6e8cbf 0x339a0ccc19904cd)) (q (w 0x14042d242678342 0x66e286819a9873 0x36ba20dc36b0835 0x5e40be81450c16) (w 0x138404381730c1e 0x21c07e8a9082e7 0x237a0b9c173037a 0x21c0b981bd1bfe))) (q (q (w 0x5ce10181aa810f 0x5f634185cb0d21 0x1f3a0dec8b919a9 0x203c6fd450d8ace) (w 0x8ee11d8c068d07 0x1bca45cc27f0b59 0x1b5a603c6e50ba2 0x51c3684c7b81d2)) (q (w 0x184431e4c9b8de2 0x6cc4684cad810e 0x2a9655287d491a3 0x1d4a673c1b91975) (w 0x1b223a7c74f08e6 0x2a043684c019802 0x1ec43ae86af0de2 0x326e64d86ae9503)))) (q (q (q (w 0x9f42818cdf1939 0x35861fe8da29a57 0x1f326b7cc4d0cf5 0x28243e14d738b92) (w 0x127624e8a1a9b5f 0x1d4c374890b0f9d 0x16aa485c7d70d92 0x9fc23585251ac6)) (q (w 0x2ec2198c231432 0x286e6a987ce8b57 0x33024bec97d06e5 0x21c3eb45ab8b56) (w 0x2645f847298e52 0x371e4468a589aa7 0x1f4245cc42f1171 0x37ee40187b108e6))) (q (q (w 0x1b9a3a7c74f0ec1 0x12a26ffcd431a6a 0x9f42214e2b81d2 0x38ce2e387d48887) (w 0x42430880870fa6 0x2bae27b8aea9ca3 0x2152437ccad10dd 0x34ac0ef8e538172)) (q (w 0x32720efc86f1ca2 0x77c1678cdf160a 0x77e728827d10de 0x21c167cd730fa9) (w 0x292a437c6110212 0x2644414b0586b6 0x220c51e82b89107 0x1b2428088b91107)))))) (q (q (q (q (q (w 0x51439487531216 0x21bc58286e906b6 0x21c3088cad1ca2 0x1d4a51ec1df0212) (w 0x36d250dc6871436 0x624343880f005a 0xd6c58286e9147a 0x21c30787d1028a)) (q (w 0x62672886110212 0x22e435381471105 0x242c3648501109e 0x16ac37487290ea6) (w 0x32b44378e510312 0x77c08480870c22 0x1f444078a1a86b7 0x6ac6518682901f))) (q (q (w 0xae40db8a4d04e6 0x1f443e780b9057a 0x328c13046838f96 0xae40db82730356) (w 0x1a0c28080b9057a 0x6243e5872906b6 0x32b4307886f1ca2 0x77c08480870c22)) (q (w 0x8441e3857884c3 0x2e400a806f03f2 0xd54485880f0042 0xb8416f8ca5055a) (w 0x16ac374826106b2 0x1f2c728886f0312 0x77c0848087195a 0x160a00ac6110c1e)))) (q (q (q (w 0x3464433418984fe 0xcdc0d541898312 0x13e400a41df8672 0x111c20e41898312) (w 0x286413f80b90b52 0x219c2c181f98866 0x8460c482e10c22 0x1a130c0b9119d)) (q (w 0x18440fc82ad8b96 0x329c0f6850705c2 0x339c1ac81b9044a 0x62416f80150422) (w 0x24343fe41f98c1e 0x7b40fc880b1006 0x89427b8ca703ba 0x183c10881b919ce))) (q (q (w 0x62416f8359002a 0x384c70a86de802b 0x5a60b4867c8313 0x1a6036811900d1) (w 0x4663a4816b0d39 0x7e613e883b1241 0x2692108c1711521 0xc8c5fb42e18172)) (q (w 0xd660bb88ca86ab 0x1d7a1adc03d13dd 0x20c15f45798646 0x138400a86128b57) (w 0x1ca601e81928d07 0x162a407c6390631 0x1a7a41dc2390bc6 0x60c06b416982d2))))) (q (q (q (q (w 0x119c003486f8112 0x1b7a441c46d08e6 0x99418348b99bce 0x242e4dc874c860f) (w 0x48a4dcc0b915f9 0x9ec18c49ef8306 0x1ada51ec1f11437 0x22e645c816502b2)) (q (w 0x29363b381590dc5 0x2c163b881590dd9 0x249406b4ca58b92 0x3dc45c492581b6) (w 0x32b60088066994f 0xc1266fc3891015 0x34417d4d2b9266 0xafc04281b3052e))) (q (q (w 0x9fc2198c5b1432 0x5bc66442978172 0x379e18d8d169b6b 0x1efa15ac0ab0569) (w 0xc8c1184e518b92 0x219a72dc4bd1cb3 0xb862c1827f05c2 0x202272eca090ec5)) (q (w 0xa5c4334e5f9126 0x398600a82e10b06 0x398e12681b30449 0x292230ec4eb0c39) (w 0xe5c06e4a498106 0x39643fb4e658726 0x399e5f185c90ee2 0x292c2d4844b110d)))) (q (q (q (w 0x20941f24e6984fe 0x1dec26386be9cd7 0x39be73283849cdb 0x17247338dd10f7d) (w 0x1fc04085ac9ba3 0x160c73085031ccf 0x15841f083b29ce3 0x15cc0f682270b26)) (q (w 0xdb46768543048e 0xa6444381b306d6 0x399c15c82bf0b52 0xb8403f80790102) (w 0x160c73886831cc2 0x395c4b0886685c3 0x1e404085a90572 0x160c73882e100fe))) (q (q (w 0x5ac33842e19cc2 0x223426b43e182da 0x1afc0b1867c8a87 0x5643b741639b9e) (w 0xc8c2ef4dcf8dd6 0x398605c8ba09caf 0x21061a688410605 0x2ace1d88ab31379)) (q (w 0x21da739c2d51031 0x544350487784fa 0x8ac0e88c0e9ceb 0x20643424e778452) (w 0x143c0d38e069cf3 0x202c5a887609c0f 0x36cc3a64e7b8d22 0x39f624188869b67)))))))) (q (q (q (q (q (q (q (w 0x39fe13f84330b59 0x1c625ccc0b91731 0x2e438747198fe6 0x29fa3f9c5070e1f) (w 0x6e46114e81884e 0xeac4c34e039c06 0x28605085b69d07 0x16b22dbc3a314bd)) (q (w 0x1fa41b94e859af6 0x24d2743c48b0912 0x296249ac8a3077e 0x140c744c88d0866) (w 0x29644c98a929d17 0x2e8c3954a93911a 0x21e2746c7470cf2 0x5843384e8f8062))) (q (q (w 0x3a4e2198ab09d23 0xdda74ac4331079 0x27424ccc0b11332 0x19ca74bc36d0856) (w 0x240a74cc15d02ce 0x3a4434a4e9b816e 0x21a621a88689d23 0x203274ec2070051)) (q (w 0x33fc3b14e9f9772 0x3a8635e875b0eba 0xfaa751c48d1331 0x2e8c3af4ea5876e) (w 0x3a647484ea78d1e 0x1a740ae86bc9d23 0x3aa62e6873e9d33 0x1f22165c2cb0e59)))) (q (q (q (w 0x3aae3ff87a30952 0x1f0263dcc7b0f91 0x31ec7554c5398a6 0x1dcc1a3877a98f7) (w 0x3aae3ba86bf0ed6 0x1f22756cb3d0699 0x1bdc3ff87a31a76 0x5540a586729d5f)) (q (w 0x1e842e487989d63 0x3ad620f8a4e9d67 0x1cb475bc5d70ee1 0x3aee05d8cae9d73) (w 0x1f3c69c89d90dd1 0x1bd41aa86969d7b 0x1b7a1aac6e90dbe 0x351c3744ebf8cd6))) (q (q (w 0x1e526a3ce370d4e 0x5643b94a4d949a 0x5643b54e378f9e 0x1d9c1918e489d83) (w 0x1db46ab87d09d87 0x3af675e87b89aaf 0x1b9a762cd3b0de1 0x38dc3774ec19d82)) (q (w 0x3b2611c88789d8f 0x3b2e352815d0d8d 0x1afc34f81470dbd 0x3b360a88694828f) (w 0x3b3e70c816b1d71 0x1ab25d7cbaf0ed5 0x314a768c77302d6 0x1e8a769c76b0646))))) (q (q (q (q (w 0x3aa43fe4ed59d86 0x3b1676287c29d53 0xbfe1d282ff0951 0x46476bc0b1122d) (w 0x5645804ed9828a 0x3b76541883c9db7 0x14041e5888d09b9 0x78c4a84edf95b6)) (q (w 0x3b8e04e881c9dc3 0x3b961b4836b09ad 0xf8435381670d0d 0x3b9e2eb87f687c3) (w 0x28d2774c2310f41 0x13ea2f4c4e50bd2 0x34ec3b944fb83c6 0x3bae3b38a358dbe))) (q (q (w 0x1ee271bcd3b1c6d 0xf2c2a14eed9d82 0x1bd22a1cadb0a02 0x1f3a777c6e91cb6) (w 0x3ba472b8ef19a76 0x119a777c3231dde 0x23140598ab5956a 0x29343778355074a)) (q (w 0x293471b84b71dde 0x12dc77584b71dde 0x293c6ef43558c0e 0xd542a1883d083e) (w 0x183474d8ee5096e 0x3ad441e43558c0e 0x1f1c19185e89c6f 0x1ee4373876b1d82)))) (q (q (q (w 0x183425b860706aa 0x13dc6e343559d36 0xd5630783549b8f 0x3aba75ac5d70e69) (w 0x181c4054eaf896e 0x3abc2a187f70b92 0xd561aa8e9b0c1a 0x2ee24bec62912f9)) (q (w 0x18a423284d309aa 0x1964543841f1b6e 0x12dc70b8ea90ace 0x3abe25b8ec29773) (w 0xd547578a191771 0x1de42e487709773 0x3b4c5dc8e8a9d5f 0x3aa25dcc355096e))) (q (q (w 0x3aa2775ce171252 0x184a777c8c51a76 0x22aa5dcc3551772 0x159c17f4ef3802a) (w 0x3bac70b8ea905ff 0xd5425b8ef3002a 0x546f84ef59772 0x243a5dccbb91dea)) (q (w 0x2a0c366490f883e 0x12dc6288edf107a 0x2a52541cbb90b92 0x1fc4558890f921e) (w 0x25f277ac4b70fc2 0x15b2487c4b7121e 0x1dc438187850fb2 0x243c3ed8a8f070e)))))) (q (q (q (q (q (w 0x134c26a8ef5096e 0xd545dc85c91506 0x6941598c9c870f 0xdf42bf8ad308d2) (w 0x1dc45478adb0a02 0xe1c191876f11b2 0x2ee42e48a8309aa 0x3b7436a42b386aa)) (q (w 0x2ee425b8c511dbe 0x286443a42b38566 0xacc26984d5121e 0x2c12159cbb906aa) (w 0x1f346e883879d36 0x1bd22b6c2fd0b92 0x21d475d890f9cae 0x150c2b687d50ef2))) (q (q (w 0xace5dc82b31dca 0x15b60d4850f1939 0x21d2541c6110565 0x2a0c2a18dd1802a) (w 0x2b6a159cbb90566 0xc8c2e487bf1276 0x150a49dc7c7096e 0x24ec3b58e510c22)) (q (w 0xace5dc82b30f8e 0xbfc3b9493b8c12 0xbfe19187670eea 0x1bba541c9291d89) (w 0x2a0c3fc87731db6 0x3a6c75e8ed51507 0x12dc49d854305fe 0x175c3984adb86aa)))) (q (q (q (w 0x175c39f4bb98f32 0x12dc4d647ef8fde 0x19ac12086889d8b 0x1d9c72b86e29dab) (w 0x2a0c75e4e578f2a 0x3af61748ce09507 0x1ba475e81891601 0x168c5278c7f0de2)) (q (w 0x135c1e583bf0ab6 0x2a0c41e841f0882 0x3b9456d82b3096e 0xd5449d8e9b1cae) (w 0xc8c71b86de9507 0x24ec7728e9b1506 0x1bc2541c4b715b6 0x175c3a04adb98ba))) (q (q (w 0x175c33c4c5d8fe2 0xacc3058a829c6f 0x24ec2a18ed29507 0x395e5418355096e) (w 0x3b045d780b1195d 0x3b9472b84b709ce 0x1e4c49d87b907e6 0x182c1aa8a830f86)) (q (w 0x3b7c63d42b38566 0x207249dc2b3096e 0x2ec35a86f702a2 0x37e2541c0990166) (w 0xdf42348a830c12 0x1f243f6893b151e 0xe9455d493b8566 0x24ec3eb85430ffe))))) (q (q (q (q (w 0x1dec3e487a3096e 0xd561aa82b3100a 0x24ee3fb85c91015 0x24ea541c5d70e8d) (w 0x2aee15983550c12 0x2a0e3fb8ebb1505 0x107c5418a4f0ded 0x12dc55d8ee5107a)) (q (w 0xd561aa82b30f92 0x182c527c0151bf1 0x1f72159c3550566 0x52c76643558cb2) (w 0x2aee27682b29507 0x10dc3718a4d0bd1 0x1e843b383230f2a 0x31ee77886e8975f))) (q (q (w 0x4221c5c38b11b5 0xaf45d281ad123a 0x1ac037802b01aa 0x31ec0ac86ef18d2) (w 0x21ec1c580b31b9a 0x17343098e59028a 0x243c3ea438b946a 0x10dc1c5890f8ef2)) (q (w 0xf1426c84b7175e 0x12842a184d7079a 0xacc55d8ee5088a 0x1b9c76085e88717) (w 0x1dac3dc8323086e 0x12dc250838b0f8e 0xacc2228ee509b2 0x14343e8438b9576)))) (q (q (q (w 0x13944948e10879b 0x143452187f88a1b 0x3b0c76982ff1aae 0x150c1c584930c0e) (w 0x2aec159846d096e 0x111421b84a085ff 0x35cc6528a088717 0xe2e236838b121e)) (q (w 0x1ee421b8ec109c9 0x11b425b84a10716 0xacc2228ee509b2 0x1a821c5c2ff1576) (w 0x1392286c767145a 0x35a4026490f8312 0x1f342fc85ed0bae 0x5146588ece946b))) (q (q (w 0x124c23684b709ca 0xbfc1c584d9146a 0x316a17fc2b31576 0x359c39b88930582) (w 0x1ba4353832302a2 0xbfc48784930eda 0x11b425b838b0926 0x236a17fc2b31576)) (q (w 0x61476b438b802a 0x3bbc77982fe921f 0x1114250890f002a 0x2aec26c82ff1dca) (w 0x546f884b70566 0x243e17f860b05fe 0x28d63c983f30f85 0x3742521c1dd1a9d))))))) (q (q (q (q (q (q (w 0x243c2a18baf8c16 0x1efa17fc2ff1576 0x10dc37b490f9d6a 0x12dc25084e502b2) (w 0x3b943eb84d908da 0xbfc3bd82b3088a 0x28b435a44379576 0x12dc3bd84370926)) (q (w 0x2aec17f87d708da 0xbfc52742b38566 0xace159860b0566 0x3aa217fc8b10211) (w 0x30ec27244378cb2 0x14444d04a2d8f72 0x1f3a4d0c50f0346 0x38ac3644a4f9da2))) (q (q (w 0x1b240a586e89577 0x2e9245cc8b90eda 0x2b406c4c6995ae 0xfcc3784c7b8112) (w 0x268c3f44ca58dc6 0x1dac0b286c69347 0x1ee455d8794995f 0x5a43b64abb8f9e)) (q (w 0x175c39b416987c2 0x353e1be8baa87c3 0x378c3b34d578a02 0x217642e87749ba3) (w 0x1fbc5dc8aaf0b49 0x276c36f4aaf8a06 0x378e3b387730d7e 0x1d22715c60d09b1)))) (q (q (q (w 0x3ab446c4e579d42 0x1a5c0ae86b69cb3 0x1e8a0a3c1471506 0x276c37b4a83987a) (w 0x2f324edc32b0ffe 0x276c36b86cf074a 0xc6c31781dd1506 0x12dc6f18e591b4a)) (q (w 0x38ac72b88df1432 0x13b427784b70566 0x237c0a34c3d89b2 0x395c26c84ef187a) (w 0x30f625b82b31c56 0x37e2277c4ef09b1 0x66c2a54e599dd6 0x24f41d28915047e))) (q (q (w 0x1b5c36a86cf0652 0x2cfc6d28a8313b6 0x136425b8de31cb2 0x11a429286d88337) (w 0x66c13e80b3057e 0x13644dd848d0a2e 0x21d467184fc8337 0x1374277819b0a06)) (q (w 0xacc72b8c3d091a 0x66e25b84d91c56 0x1bdc3778cff0de1 0x13be6f18db70296) (w 0x11a436c85250705 0x13bc13e80b3057e 0x30f424689bb0336 0x314415984b71cae))))) (q (q (q (q (w 0x341a0cdce2b09b2 0xdb4220844b1aaa 0x29ba0cdc19b06e2 0x3b7c74a43718882) (w 0x1364276819b18a2 0x1a940588a748337 0x13be0a5815d0dce 0xcac25b8e2b18a5)) (q (w 0x66c3b587c90d8e 0x24f60a2828689fb 0x195c49e84ef050d 0x13741e583bf11a6) (w 0x3b7c30683710f86 0x1b1c3b5832b09fa 0xacc0cd87c90ea2 0x136430884d918a2))) (q (q (w 0xdc677387468337 0x24da277c1dd15c1 0x24dc39644fd8076 0x66a32bcbff0ee2) (w 0x1d4a0cdc4d90c12 0x13663a6867b183e 0x3b9422286070941 0x18340b78e9b127b)) (q (w 0x9dc60749db8336 0x1c9c14b8e0894df 0x66c086811b0566 0x387428642978c0e) (w 0x1c9c26c450d8f2a 0x46c0a282b3096e 0x29d60cd860d021a 0x2874286841f086d)))) (q (q (q (w 0x60c503831504fa 0x51415984b714ea 0x1834303810d0236 0x60c73c450d8336) (w 0x2ae439a8a2d0592 0x14343a8876b0f8e 0x12dc30382970212 0x43408d81450566)) (q (w 0x382214bc19b0c1a 0x43408d82b30e4e 0x3140698ba50c0e 0xa5c0cd860d127a) (w 0x143627287b8818b 0x86411b8a090d0d 0x2ae446c831703ba 0x181c23684b709b2))) (q (q (w 0x4245f7850d0212 0x11b449e8183018a 0x51415984b7052e 0x66c306810d0236) (w 0x1c9c3b140c593b6 0xacc08d810d018a 0x2e465940c58336 0x181c3b0410d8372)) (q (w 0xacc086872b0b9a 0xa5e60f8674821b 0x14364fe83a51d51 0x143434885cd0cf1) (w 0x143646d88ab052e 0x24f618b8a6f0629 0x43446f84b70a19 0xafa4edc60d018a)))))) (q (q (q (q (q (w 0x29be0dc8a2d8172 0x4344ed8a7584fa 0x10cc2d449db8c0e 0x352259fcb750612) (w 0x33546ea8c130bd2 0x12dc2848b3f117a 0x1c9c19a83330636 0x276c129860701ee)) (q (w 0x31408688df0c1a 0x373c6a449db8336 0x181c2848b3f0356 0x3dc3938333066a) (w 0x237c4ed887b04a6 0x66c30680c5021a 0x181c53a8df0821b 0x43608682b30ea2))) (q (q (w 0x136625b860d09b1 0x9f440780e313c1 0x1a1c374850d046e 0x276e5f787950eda) (w 0x8dc18d86391a09 0x18e65f786811dd2 0xc6c11b82310d21 0x4cc0718ab9101e)) (q (w 0x9f45f78639052e 0x1d9c60f867c852f 0x1e8c60f86928c73 0x276c2868639052e) (w 0x183430388df0212 0x31415984b709b2 0x32c47044297821a 0x30dc1728d1489b3)))) (q (q (q (w 0x48a286cdcd0eae 0x143401086398112 0xc6c395813301c6 0x37f450385e90b9a) (w 0x12dc3b084d90dba 0x4340848297018a 0x18343a987490ec6 0x31630382b30336)) (q (w 0x3cc14bc2810cc9 0x2645358ab489b3 0x231475483a517e2 0x136408488db1156) (w 0x66c08680c50c1a 0x7d418c450d896e 0x9f46278115066a 0x4340cd850d0d03))) (q (q (w 0x1992062c607018a 0x1d446f8827d113e 0x66c15980c50c0e 0x3b6436e40c5821a) (w 0x14363a4875302b2 0x13624edc60d11b5 0x231226cc19b021a 0x276c26c88d902b2)) (q (w 0x314159860d0a1a 0x31428686810336 0xacc0cd810d0c1a 0x3163038e8b0c0e) (w 0x1f32086c0f31221 0x183c06243e187c2 0x1354674897c818b 0x371c48f44d989a6))))) (q (q (q (q (w 0x1d8c3ae8659083e 0x1a0625b874d0eb6 0x168c21b86691c91 0x2a3a21bc41f096e) (w 0xd54334c4ed0b6a 0x13b44be841f1156 0x135426984b714ea 0xdf43f9843692fb)) (q (w 0x10de2878a8f09b2 0x10dc4be8d4f151d 0x107c25b88ab06aa 0xd56269843714b2) (w 0xd544f88509189d 0x3dc3934355886e 0x1a041aa8612886f 0xd56159819b018a))) (q (q (w 0x6c432d8a9712d9 0x24a41f983270a96 0x1d243ae8753074a 0x1d343ad87550ec6) (w 0x39220d8c5170df6 0x18240d884370636 0x1f4226cc4b70b2a 0x196e3eb87cf123e)) (q (w 0x27f4346824b17b5 0x325a340cb010de2 0x382340c681074a 0x21ec0c482f1001e) (w 0x46c676865b0d02 0x10dc292811f066a 0x167c23384650132 0x3a6c27b8609096e)))) (q (q (q (w 0x18240d8843309b2 0x16a208fc4b70b2a 0x10cc08f85ed0502 0x12dc2ca86090362) (w 0x13660da852a823f 0x10dc19a801b0355 0x22345b984d706de 0x165425b81b1023e)) (q (w 0xd5430480c50566 0x5ac53d411f8336 0x1d9c3ce87310d42 0xf343eb41b18f2a) (w 0xf3611c8df286df 0x1d243ae87530212 0x14ae3a6875b0ec6 0xa5a32dc609086e))) (q (q (w 0x1824295865b022a 0x1ba45f986a68a57 0x2fcc357465b8e6e 0x196a340c7410de2) (w 0x1db437486a702a2 0xd5408f852a8cb7 0x47e062819b0566 0x1d4421b831b18a5)) (q (w 0xacc25b811f0f92 0x3a2208fc0c50336 0x1d741d2854b09ee 0xd563a6875b0ec6) (w 0xd54295c331086d 0x66c08f82b3018a 0xd54295875086ab 0xd5608f819b0566))))))))) (q (q (q (q (q (q (q (q (w 0xd52295c0e30265 0x1caa08fc11f0c16 0x285c55743558bae 0x1fbc1b88c5d0ace) (w 0x31625b80c5023e 0x47c06285031cfd 0x1efc73f8eb4818b 0x31608f8503018a)) (q (w 0xacc062854317c5 0x33a450c8e08823f 0x47c15987570336 0x1bee0798ae0823f) (w 0x2b82145c28b0699 0x7c40cd8437022a 0xefc4694115818a 0x111441e47558796))) (q (q (w 0x45408f47f38882 0x26846ab8a92822b 0x31430688750a02 0x33a450c483d822a) (w 0x66c41e827d0ada 0x150c43a483d823e 0x291a446c0c5107a 0x20f444680c50a86)) (q (w 0x182408ac11f022a 0xd561aa8758823f 0x47c06285430566 0x50c08d8822907b) (w 0x7744a280f3027e 0x3ae408482390df6 0x13f4378411b98ba 0x2c0209fc7f10e82)))) (q (q (q (w 0x4fc32b865b1c2a 0x3a5424981b10236 0x15840ee8109096e 0x66c41e87550c0e) (w 0x135c1df83cb022a 0x3b9406285430fe6 0x46e08a860b023e 0x1d4c2868b010eb9)) (q (w 0x66c15984b70e9a 0x4fe08f81150c0e 0x4fc2ba8d291ca5 0x135c1e583bf0ab6) (w 0x150c77281150fe6 0x182c08d80c5023e 0x58433a40c5822a 0x215c3ce41158d6e))) (q (q (w 0x47e6e887948237 0x4fe36881650fa1 0x66e3ea81590de9 0x6c639b81590db5) (w 0x50a159c3a51569 0x4521e5c13d0e52 0x174c40341159d62 0x171c3a244fd8b9a)) (q (w 0x150e27e87430a1b 0x366a2bac0e30955 0x394099465783a2 0x351405086da8cb7) (w 0x1bee2608a6c8143 0x1bea2b7c14f0add 0x16f40d546fb874a 0x53c33e472992fe))))) (q (q (q (q (w 0x1fc669b8b7c8eab 0x2ab23f9c3a307b1 0x228c201883d961e 0x234e30584fc911b) (w 0x2eac5b2888f1bdd 0xeb4015816b0a0e 0x1f4c33088470d62 0x122c2428493161e)) (q (w 0x35c41bf84fd0fca 0x34f455682a11a7a 0x1dda330cd710542 0x13f4330891f8c16) (w 0x2004432868e8cc3 0x1f4c73586b10806 0x122c2428493161e 0xdfc27e87e508da))) (q (q (w 0xa8469e86611146 0x34f46b88aad1ae2 0xa9442b46618542 0x60c34748658472) (w 0xd4448482410da6 0x20040a288d30eee 0x251627e88090c0e 0x60c4becaf50da5)) (q (w 0x251415389ff0d1e 0x1f4c1f98809028a 0x13f430388010c12 0x25f24a2c6610f3e) (w 0xfcc4a286f302de 0x181c3e988011012 0x1e7c27e81450c12 0x181c40049458cc2)))) (q (q (q (w 0x12f421887c492fb 0x181c40083f309ce 0x19843cf84fd1ae2 0x13f46b8849308ce) (w 0x1f4a4edcd71015a 0x13f44ed8a078c12 0x285e1ba8a9e93b7 0x26624edc9db1011)) (q (w 0x251427e8d710926 0x37bc0ac8a06928b 0x234c3bb89db128a 0x19a2469c4fd0542) (w 0x11f432549458fca 0x224c3af499988f2 0x362c14181aa93b7 0xaac0cc875f04da))) (q (q (w 0x8fc10a8229036a 0x34f43f2822d047a 0x27fc34788650212 0xd4015809d058e) (w 0x1ddc0c4888f0072 0x1f4c30388010c16 0x234c35884fd0c12 0x19843cf87e30f16)) (q (w 0xb1c1a882a11bde 0x1f4c30587770312 0x234c35884fd0c12 0x3d457680088333) (w 0x189c36987c50c9a 0x12dc26384c5097a 0x13a4580847908fa 0x17642eb878b0fc6)))))) (q (q (q (q (q (w 0xfcc0cc88d30d62 0x281c40486610f3e 0x12f460f400989fa 0x247c0b58a06842b) (w 0x234c35884fd0012 0xf62004c4fd12fa 0xb04415423d874a 0x9b627c8108847f)) (q (w 0xa1c1a682ab8582 0x28b405c8bd688f3 0x202223ec0090e86 0x59c40c44fd8cd6) (w 0x1ddc2cb8cc08c4f 0x18240048743002a 0x165c0a2834e8b2f 0x243a180150eee))) (q (q (w 0x183440045978c12 0x543bb82410c9b 0x198630480090e86 0x1c94326c2390c99) (w 0x1ddc330868f10fe 0x243a180bb002a 0x23c2330c6090e66 0x20ae0bf8cb111be)) (q (w 0x165c4158e030b05 0x1ccc00a87770cc2 0x165e00487430c12 0x5140bd88350d61) (w 0x1ddc40386610b2e 0x243a18609002a 0x1b4c19588088b2f 0x1d0c30480150eee)))) (q (q (q (w 0x55440c46618012 0x1ea446885069057 0xafc4c58cef03a2 0x2e4468c1b9174a) (w 0x1ac416a882b0212 0x1ddc2c188070fca 0x1d0c3048733002a 0x20ae2cb86f30012)) (q (w 0x2cc469c1b915f9 0x1ccc2c180090e86 0x2fac39248f18c12 0x20ac0c3866111e2) (w 0x543bb8ce502aa 0x1bcc00487430c12 0x27843cf46618b2e 0x2c74369837f01ca))) (q (q (w 0x5542c181870166 0x182439980150eee 0x165c37980090e86 0x11c6c3482b8ebe) (w 0x16ac14789e905f6 0x23c60dc8ba5057e 0x160c47888190e49 0xb542cb86f302aa)) (q (w 0x1ccc00a87770d62 0x339440380090e86 0x20ac478c0b90c12 0x18243998ce50cc2) (w 0x1cca330c0090e86 0x243a1860911e2 0x350411f88009057 0x123458e837d0c1a))))) (q (q (q (q (w 0x554330882b0166 0x543bb858319ca 0x243a186090e66 0x11f211fc5970de6) (w 0x1ddc11c81090372 0x1834400848d002a 0x1d0c30485830e66 0x6e42d5447d8012)) (q (w 0x2cc24684670b06 0x182439980090e86 0xec5c485aa8cc3 0x1e7c23e86610e4a) (w 0x123458e846706fe 0x182439985830166 0x165c37980090e86 0x54326877688fb))) (q (q (w 0x1d0c2c181b90e4a 0x5441a886090012 0x1ac416a85970de6 0x201c00a877708fa) (w 0x193600487430c12 0xac01d887d0f3d 0x49403a82be8cc3 0x4cc09a80e30132)) (q (w 0x251427a89870046 0x8fc2c187e50316 0x1ac42cb86f302a2 0x1ccc00a877708fa) (w 0x193430480090e86 0x54448488089057 0x1ddc16a85970de6 0x201c0048743002a)))) (q (q (q (w 0x1ac441586d30c12 0x289c09a482b88fa 0x1034241879f11e3 0x20ae41583ed18be) (w 0x54411f87e50056 0x11f435885970de6 0x1d0c39980150eee 0x20aa4a2c6090012)) (q (w 0x1bcc0a8823f0fca 0x1ddc23e86b10b2e 0x243a18733002a 0xdfc3cf447d8c12) (w 0x28b2330c03b0cc2 0x8a41228d9b04e2 0x11f433081091b1e 0x243a1864d128a))) (q (q (w 0x1bcc30487330b06 0x346211fc23f0b2e 0x2e447a447d84e2 0x193630387328b2f) (w 0x2eca330c1570269 0x1d7c4f186d30306 0x21c3bb815911fe 0xba40558ba50e4a)) (q (w 0x8fc3e980090e86 0x1a3c01686609057 0x2ac5d287251056 0x31d422c87ad05d2) (w 0x243a184531536 0x1bcc236823f0fa6 0x5642f388068cc3 0x243a180870eee))))))) (q (q (q (q (q (q (w 0x21e11f87d30de6 0x21a2f3c03b07b5 0xa4c2e140878c0e 0x1dda149c2b908ce) (w 0x247c0048743002a 0x13e405c87ac8b87 0x3a9a415c0090e86 0x20044048cab0082)) (q (w 0x1f4c2e181590c0e 0x13e43d68e4d047e 0x23d600487431056 0x243a18cab0f59) (w 0xfb466e868e923f 0x8fc3e984e909b6 0x11ac236849313aa 0x89c100891f08ce))) (q (q (w 0x29241388d9b11ea 0x170c11f87d302b2 0xaf40d986071002 0x13e43d6882b0572) (w 0x32aa47ac0090e86 0x20ac47a86f319ae 0x243a184f90f5a 0x1eb4571888091eb)) (q (w 0x1d0c15e8ba50442 0x243a180b50012 0x13f43af422191ea 0x20ac5d287ad1c9a) (w 0x8b411086f302b2 0x170c11f87d311ea 0x1502110c0090e86 0x288c3af44fd978e)))) (q (q (q (w 0x170c11f87d303d6 0xb9c16e8d9b0582 0x243a182e90d62 0x276a2a0c8090442) (w 0xba4358816b0582 0x8fc3e980090e86 0xa2c40482210b86 0xba4358816b0a82)) (q (w 0x8fc3e982210582 0x88600487430b86 0x4d2145c1d11271 0x150605986f30312) (w 0x1f4c5d28c4b0132 0x1ccc2e18345047e 0x8842c188ed0056 0x1502415c0090e86))) (q (q (w 0x243a180990176 0x170c1a2823f0fa6 0x1a3c0b683508a83 0x7441478d9b048a) (w 0x20ac1608541057e 0x23b4112802b045a 0x1ccc2e1823f0fa6 0x1d0c11085830372)) (q (w 0x7f432b45418012 0x20ae72f875e8caf 0xd143f282e511a2 0x160c0dc82bd0582) (w 0x170c00487430442 0x366c0f5882a91a3 0xb042a085c311a2 0x6e415e82bf051e))))) (q (q (q (q (w 0x243a182210b06 0x1bcc01e868e9057 0x8a4415815902da 0xaf415f828f0cae) (w 0x6e42e1823f0fa6 0x243a182210b06 0x88439980b90a82 0x13a2110c0090e86)) (q (w 0x2bc358454187da 0x1d0c0ac816b0de6 0x170c11f87d30012 0x1d0c05a86f28caf) (w 0x10e4320482b8012 0x1e7c1ba83e88873 0x70e0e182168c83 0xcc21c864108b9))) (q (q (w 0x1f8c09a802b006e 0x2645f887070f16 0xfec27282210e4a 0x4bc33084e907f2) (w 0x8fc3e986571056 0x198432688010a82 0x195c11f87d30f66 0x1d0c05c882b025e)) (q (w 0x181c2c142178012 0x117621889e88873 0x190611f84e90fa5 0x202232bc5b90461) (w 0x139430388070c3a 0x170c383878b0fc6 0x1e7c1f882210e4a 0x187611f87d30c82)))) (q (q (q (w 0x864005801d0c35 0xec5f881330436 0x7630388068017 0x1c1c3f18a8505a6) (w 0x16e42e18351069e 0x1f4c3c587e31012 0x19043cf83f1047e 0x139430e823f0fa6)) (q (w 0x1f4a169c23f0fa6 0x202230ec23f09ca 0x1ccc22e87c5097a 0x85c11f87d30c0e) (w 0xb4e169861d0872 0x85c234837f0871 0xb4c33087b308da 0x88404387248c3b))) (q (q (w 0x1f1425e82b2810f 0x15cc1b987fb084a 0x8fc3e987e50aee 0x195a159c21708ce) (w 0xb6c30f8d1d0af2 0x1f8c3f28d9b0506 0x243a187070f16 0x85c2e1823f0fa6)) (q (w 0x148c6bd82be884b 0x243a182b30b26 0x11a41be861d0f3e 0x11b410b8087045a) (w 0xb4c33087b30872 0x14ec17286488567 0x10944044577836e 0x15dc23d822f0466)))))) (q (q (q (q (q (w 0x181c403847f0d62 0x8dc347823f0fa6 0x8b42e182210e4a 0x1d0c21c82d3010e) (w 0xacc40440878012 0x11b44784087810e 0x1c9401d86610f66 0x1e7c1f686f30442)) (q (w 0x21e04382d30c3a 0x1a3c16a82370695 0x4f448881710d62 0x1f1426380ff0da6) (w 0x1f4c1918e5b0462 0x88439285c3047e 0x181c4038087042e 0x4f2159c8090ebe))) (q (q (w 0x72169c0f302e2 0x1f4c19584c70462 0x201a00ec5c3047e 0x8dc08686b1106a) (w 0x7436982d30d1e 0x85c04382b31012 0x181c2e182210e4a 0x20ec274401d8c9a)) (q (w 0x8de0e3850a810f 0x1d0c10b82c111f9 0x1c942e188570012 0x85e00e88010442) (w 0x85c3af83231011 0x70c0e042178b86 0x170c10b82868383 0x884392801d1002)))) (q (q (q (w 0x70e14985fc803b 0x70c1ca89730579 0x85e24982e908d2 0x1b4c110c0f11b69) (w 0x5ac0b286f30d62 0x1f4c2e1801d02b2 0x260048743047e 0x49400ec81501c1)) (q (w 0x4de0768136847f 0xa4e06c881500dd 0x36202fc05f0259 0xfc42f42b3873a) (w 0xe7604480d8872b 0x1ba212c0790249 0x8c21cc125019e 0x142e01d83dc88f7))) (q (q (w 0x4f22bcc32b050d 0x271c1f4417982f2 0x7c4020822b0aba 0xe641c989bc8b87) (w 0x187601583dc8733 0x3442320c91b05f5 0x53c34f464984f6 0x195e5b383ea8c9b)) (q (w 0x1986081807d1885 0x23ca347c3f707b5 0x28f428146b18982 0x6e403e8079138a) (w 0x7c40df470795e2 0x1d0e2f785a88e4b 0x2b523afc4f713b9 0xb9c15c478b88ea))))) (q (q (q (q (w 0x1ece0dc852c8f3f 0x246a3e2ca090ef5 0x82c03747d381fa 0xe94255420b840a) (w 0x1f9610d81088fc7 0x2a7a3fdc9f90355 0x2cf4165480787da 0x202603f81428597)) (q (w 0x20ae2ad83bd14e5 0x362241acddb0ecd 0x116c098483b83da 0x18c42d28d7088b7) (w 0x234626a8dc08c63 0x27f2478c02b0265 0x14c6ec48f3874a 0x8c209806e80a7))) (q (q (w 0x23d604481248827 0x24463d785d90e7d 0xd4248fc2a706a1 0x69412f4945854a) (w 0x11b45ac49738342 0x7ac197862e92fb 0xfa41d58b7e937b 0xfa24e3c84b07ce)) (q (w 0x7d4189471d8e3a 0xcd419981aa93ab 0x11bc238864a93b7 0x2776509874688e3) (w 0x19da25fc4bf14d9 0x27e61f383e90726 0xae24fec14b127d 0x1f846778e1b052a)))) (q (q (q (w 0x327c15c4a078366 0xc2c07e86f10296 0x1b441978775100a 0x3882185ca07066a) (w 0x281c0ff830b1352 0x281e68b830b8372 0xc2c0f5831300fe 0x200c6788a8c9447)) (q (w 0xa6416e877516f6 0x23f4368880505b2 0x386c08187c30982 0xc2c40281b31446) (w 0xc2e50380f70da2 0x89461582051c35 0xc2c57e48fd852a 0x5630580148617))) (q (q (w 0x281e16d82e51c35 0x39da511c0b50615 0x54404c87e1144a 0x1dd43578a230de2) (w 0x386c18582b105be 0x285448d42df940e 0x2d43d886f102a2 0xb7c16c8775145a)) (q (w 0x1abc18582af0562 0xc6c6b242d9940e 0x7ac47e831285bf 0xc2c15882af05b2) (w 0x1f428189c4855f 0xb660f88af10372 0xabe15787070615 0x2e4383c5d10f61)))))))) (q (q (q (q (q (q (q (w 0xabe15788010616 0x441bd8a0510e9 0x234424c84f5151e 0xfa430481ab0126) (w 0x19a185c40d0082 0x20061df80110052 0x23f606d828f0109 0x23f4063807b053d)) (q (w 0xe1461c85c3067a 0x1041f483b709fe 0x11340d5802900ce 0x26544c983730896) (w 0xefc4fc88010afe 0xc2c2068041131e 0x3544e488c28053 0xf0c0d5830b80ce))) (q (q (w 0x263c01484f50932 0x36a014c40d0082 0x209c0f884991852 0xe1445a88c2867b) (w 0xb8c64284f5091a 0x6ac03f8073067a 0xfa44c7810500f2 0x13d2082c40d0082)) (q (w 0x12b41d582e38932 0x1264011830a867b 0x2a3a185c40d0082 0xc2c27a8113195a) (w 0x2f9419e81050356 0x1044c7840d0052 0x93c125824504a6 0x230c6b487328053)))) (q (q (q (w 0x1234206806701aa 0x126c24a89730b8a 0x44e05588c2820b 0x9fc185cb89057d) (w 0x35c0e882f30e66 0x126c246822d0226 0xae4461433d8056 0x44c19e807501a2)) (q (w 0x25cc084810500ae 0x126430686110786 0x30e439941058052 0xdcc22584ff070a) (w 0xefc1db86091326 0x81c6ba411389ea 0x44044806701c2 0xa41f1811318a2))) (q (q (w 0x41427a860d0c22 0x2ac4894113881a 0x81e07080d91aea 0x81c226808909b9) (w 0xefc08983e900ae 0x183427a86090c22 0x416014840d020a 0x2ac10380750615)) (q (w 0xac6ba89130212 0x3a74008806715e6 0x182430884cd132a 0xeac24c860d09ea) (w 0xa4116840d020a 0x35d41858912820b 0x81c038807501be 0x1834304822d09da))))) (q (q (q (q (w 0x140439940df8212 0x97c2bd81c90a52 0x2c445f683d10412 0x37c27a848d0932) (w 0xf94015805700a2 0x1034306860907ce 0x1b52014c1050052 0xa206fc7790296)) (q (w 0x3b43ae40298c22 0x384c3b641058f86 0x81e1268b748227 0x1392104c5cf0011) (w 0x251c2ad430b88e6 0xe160c18c6a867b 0x7c411381c910a5 0x2dd42828b6e876f))) (q (q (w 0xedc0f8824b0082 0x36c1d089788787 0x3dc09143a181ae 0x12b60a281408937) (w 0xae202fc06300bd 0x2b52031c2db04de 0x8e45ee44dd88da 0x274c3d145c3845a)) (q (w 0x91c0d548018fae 0x9bc7318225104f 0x1f340a986aa90a7 0x54408948fd8dda) (w 0x624089c6a70dd2 0x25ce11c896c928f 0x1da24bcc5d10011 0x27ec3e84a058ba2)))) (q (q (q (w 0x28564bc8006940f 0x288e40282390ef5 0x1f2a513cc6f0dd1 0x333c3e84a6d9b9e) (w 0x8243e64a759862 0x2a4e0f8855c8413 0x1d743b18d6f0ea1 0x241455d8752952f)) (q (w 0x39c22d8aa89537 0xc6c22186bc88b7 0x8e414382c10cd6 0x110e30386d11b7a) (w 0x114c45784791a19 0x1bd254fc32b08b6 0x2a7e2e58a9f08b6 0x175454f845b0dd9))) (q (q (w 0x2a7c22d86de953f 0x1d9c479876c88b7 0x2aa6280897e953f 0x2ffc095871b1325) (w 0x1dbc435808100ee 0xc1c2d649938dbe 0x4243a480ed1326 0x7b40f7820103fe)) (q (w 0x6ac71486df03ba 0x140452a8a530ede 0x176439685cb0ef2 0x8064bc85d50ee2) (w 0x1d9c1ba850b0211 0x14f438d8831112a 0xf0455485bb06e6 0x6ac71483a30402)))))) (q (q (q (q (q (w 0x25e42808a5314aa 0x176439685cb0ef2 0x17543b886df0ede 0x1db42e589968403) (w 0xcd468243079b92 0xb9c16e81ab1822 0x264e3b781b915e2 0x36ea4cbcc4f12f1)) (q (w 0xccc6094aa985ce 0xcd44cb4aaf93aa 0x264c5548aaf132f 0x804183874904fa) (w 0x1afc39686df0ee2 0x17544bc85d90ef2 0x313a100c45b0b96 0x110c0844307866a))) (q (q (w 0x116c4cb8bbd1a1e 0x25e413e81a50402 0x114c1838d7e8887 0xc1c36a499392f2) (w 0x116c2e589930886 0x193c00f444392f2 0x191425284a70ace 0xfec2378455051a)) (q (w 0x139c2728b0107f2 0x1ce439785cb0ba2 0x1d0400fc4bd0bb2 0x1cdc2e587450c0e) (w 0x8da146c5d90886 0x18241464237871a 0x172c2ec84430e8a 0x2c9c00f8736851b)))) (q (q (q (w 0x172c3a28b490bb2 0x182439b401f8bb2 0x2bc45cb8228871b 0x1ca21fcc5030372) (w 0x1f452488870f3e 0x27c44e288f70a2a 0x3dc6bf444384fa 0x114c1fc85011686)) (q (w 0x35e21fcc97904fa 0x1a4425807d0b76 0x1a243cc81cd189e 0x2bc44cf82b919d6) (w 0x1bb4694802d0076 0x114c28088671afe 0x143c4bc827d0baa 0x181c36a40698056))) (q (q (w 0x6ac11c83330da2 0x73618d81b7069e 0x11564bc827d0cc9 0x298a237cad715e1) (w 0x6ac36a8b7900fa 0x115423781b701ee 0x1a44ea85030636 0x172c01583f90212)) (q (w 0x1a6287897904fa 0x3dc04c81350d6d 0xfe64bc827d0572 0xfe469480f70da9) (w 0x25e422180690b96 0x72c48d81aa87f3 0x4d40e686ec88ab 0xae416c80990212))))) (q (q (q (q (w 0x26a418d846f08aa 0x143c03483f91572 0xa3400f827d0886 0x116c2e585d512f2) (w 0x28346d4401f8402 0x1cac30487531412 0x1d8422989790bb2 0x6e461040698b96)) (q (w 0x7e00f8068839b 0x1f32034c0ed1385 0x8062ea8dc90c22 0x1aac17488631039) (w 0x114c0f4886700d2 0x3b418182650baa 0x175410087710646 0x226a034c5d50dda))) (q (q (w 0x1fda100c04317ce 0x1a62ea8e3900d2 0xa361f583bd07d1 0x27921dec09913c5) (w 0xfae13e8c9d0206 0x40c55c82951391 0x33b4172826687f3 0x26a455c81ff07f2)) (q (w 0x1e5417081030a02 0xfae30383eb0c1a 0x2d6467683070d85 0xc1e00a876705ca) (w 0xfe60578a4d09c9 0x5464e83070572 0x1e4423987a304fa 0x18a22dc7950f42)))) (q (q (q (w 0x1e4c25e845b07f2 0x11cc3d1801507d6 0x1e8430687950f22 0xc6c5fb43eb8c0e) (w 0x2d643618c4f07f3 0x11cc1f586a108b7 0x1e8430687950f22 0x543b387a30c0e)) (q (w 0x1d9c23f845a87d7 0x14945ea445b802a 0x2cc64e82bf060e 0x116c3508dcd19c2) (w 0x1e8c3d083eb05c2 0x181c306827d0f2a 0x38b454686d4860f 0x199432f80f70b5e))) (q (q (w 0x2ac6ae88b50a02 0x202c3bc827d109e 0x6dc14c82fb0b96 0xafc15c80071af2) (w 0x9f403c86b90102 0x1a7c70a834c87d7 0x2ea457880ab0582 0xc6c13e81b9116a)) (q (w 0x1404221445b9572 0x9f422d86650887 0x116e4d48ab903fe 0x116a237c37f0e1d) (w 0x181c170860707d6 0x24144d68d7888b7 0xcd418d81030102 0x72c0d588c71686))))))) (w 0xae40fc80630a06 0x9f42b686d9057e 0x1a9c3eb80ab0c0e 0x6388b6))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741068806),(3,1753174),(4,1982578),(5,1012658830855564870146263875615),(10,1581239),(11,563016481123041337),(12,1121524415823536303),(13,1121523315976298665),(14,564567458777234886729130999944),(15,58034269075629479643529248),(20,68917073685209472639901841),(38,12215115830),(41,4624926718781908451817054773846159),(47,66498631664601462463430801),(49,4929222290307791167848571397922840),(52,69521278372114502424944672),(67,36574175444396339576037408),(70,7859258829188887683222),(79,810742502202245148),(80,963870386419859479),(98,1094496220117393614),(111,9150449837458353037343),(130,8855419042361449373723),(132,1425454),(133,8412728729038447386839),(134,968376734893449369),(137,8265006123021954187297),(138,711654512695713825),(140,7084387477404552478753),(141,72543149586752627638919200),(143,8265069192108703334433),(155,409860003764289550),(156,720663361889706126),(159,8855446047466539458593),(163,864778000343957537),(177,864776900026572833),(180,1008911879848984609),(185,1067478468093370536),(188,869282149592932502),(190,136353804320784),(196,864778000075071521),(202,10847144912192706764806),(203,264949393987766175309473579014),(204,133051511095351),(205,9150593953745940783137),(206,14905419600110310195234),(215,788217906391629969),(216,8264961087019841667105),(222,1117010367413059752),(223,1035927981598785678),(224,16949685328359529442341665865445228578),(225,616567288136468207895427080342),(226,1621361843598065703),(230,8523413693231168676015),(233,62871485144761566481203340),(239,1026926830597505181),(240,1823994135250550790),(243,119310837670039),(244,15436791990),(252,8966153550553756844182),(253,9150666051479267631279),(256,113811198836895),(259,1085494515534741673),(260,133056343834720),(261,7674696810111240904840),(263,1094503917570736158),(264,824246153520562321),(266,4612122917624323768337),(267,616567288431679163469495738518),(272,100615985537177),(280,4612231004564197179424),(282,9187573052624927580329),(283,297137347494756763937762803746),(285,4612194984014454841361),(286,481935193277063182),(287,37887237359087562859652910133361606792),(289,914292853273387022),(292,66499000234647929617866794),(299,72845455256526777952116878),(304,120411020517559),(307,74962366987671961165291689),(309,1378164161762459699),(310,127005942538286),(322,914281307998478367),(323,508942496047685664),(325,100617193644201),(326,113813212414094),(329,37887480728195765903539943364824760456),(331,1094503364862263450),(337,121504424427580),(338,2914842299064660647967),(340,37781330205429361757511722),(341,127005874397230),(342,1753209),(343,1080966727188471920),(345,534853269544185811960295751823),(346,828762948696850585),(347,126454038732824),(353,4612194960923368349713),(354,720663362091032718),(357,1116998272919207993),(359,136354878718048),(361,842260552030011537),(363,614054529363309102598229131288),(364,73449143452635238231269527),(367,851216067459276825),(368,136354878382177),(369,68917073743773313178796185),(378,1116998273120780440),(380,517946946456313882),(383,6419876808651683659807),(384,833234654902837280),(387,8966203100595286892622),(389,544988887400505376),(414,8670987639217533354032),(415,1117024664621293736),(416,136354878128152),(419,4612194984015260246045),(420,56826044448500371395133588),(425,123615100291544634567647238),(426,126456320933946),(428,102815008759953),(429,788217356233130129),(435,14794739153262386675778),(439,1080992568462647392),(440,15436529788),(443,972895731106177177),(450,65289410557456870878118033),(451,601708380297284474100893098017),(452,4612194960923368480800),(453,136354475810912),(454,136901412257846),(458,113810192195729),(460,1058466323519627465),(461,8265010643666361106462),(462,7969714102104837243016),(463,1094502817254269082),(464,564567458592767445992035500180),(467,136355683876942),(468,1080993118353580239),(475,1058448728514699406),(477,87971601817753),(478,680075981473701917),(480,129207784546474),(481,73148683038287243408384145),(485,554655172496268449266531500182),(486,37783101309056311812956207),(487,74958714018858583900635167),(491,1094495670428696791),(495,119861063303371),(496,126458871070816),(501,5030639290387810859537814961479777),(508,851246856536596505),(514,1026944424327389391),(515,1085481323207401670),(521,72845344589573134576918664),(523,1085492868750647441),(525,1008923428546789520),(526,74961665925842512922214550),(529,1522279351986061395),(530,8117288054694379421836),(539,133603280773277),(540,36558171682005433899783182154179158156),(545,8966176092741418016940),(551,6825858310556631916575),(552,73752592536779443454320793),(554,8412557572458243481754),(557,601711704511143435469578838040),(558,1040451924875927702),(567,1094501717474140343),(568,123314123386405015691821122),(571,1117015867252736089),(572,8523219982912391184416),(573,36558171682014199202284711022618157201),(574,118209849516213),(576,2434136767347830231678982132613144),(588,1026944424662892697),(589,6936818032816577216652),(590,9150666051479267893455),(596,481935743771074586),(598,87421241901089),(607,436899196600541213),(620,1121523314097250473),(621,508960090112655377),(622,977343248056573984),(629,563016478237302816),(631,133603213393963),(636,127005942538415),(637,3947959048583220944927),(638,8855486620552029077654),(639,14430150809),(641,15705358563),(642,16242229475),(643,16242262243),(644,136355885326525),(645,355825057190502431),(646,136351656599606),(652,544988886527975456),(656,75264229494205337832972438),(661,85214298890254),(664,563003285842837578),(666,13282196222757367775272),(667,9187564043226314367183),(672,114905475383328),(673,16644980918),(674,1117024664621220008),(677,563012083009732682),(679,486447588594638895),(681,87421510336545),(687,8670987641972487217325),(693,1040432681274695831),(694,136355751174322),(695,391830211689324558),(696,8892398125847945208020),(698,85218258731082),(699,72846303851798961763590289),(700,4612194960922563051549),(701,131957302050988),(702,130307833036972),(703,131957301805228),(704,37783101309053013278023727),(705,16644980966),(706,508966138030923808),(710,129207784317098),(715,118761685950647),(717,4612231013360290201648),(719,1121529911972421813),(720,1058466322915647630),(725,116010759012502),(728,14942159963120948469775),(730,127008090284233),(731,1022428724232855659),(732,123315045737123898500644930),(736,136355885498585),(737,747675611052908593),(738,136355885252788),(749,15053083658781287170102),(751,73446855664506345412321311),(752,8966176092743230144678),(754,70730683775565250262589585),(755,360331405596942367),(756,309521583406471128460841713695),(757,544971293066526745),(760,1040455772025569327),(763,1094503916765667511),(767,132501755133982),(778,1751936541212622854),(779,1035945575932575886),(780,14315123789751604543522),(781,1842008533760032774),(782,78620383592518),(783,15089887040847405711394),(785,3318039),(786,3318043),(787,292764765258981393),(788,16309330130),(789,14757935753601934344246),(790,14905509706191610757174),(791,12617998506),(792,1099007516057681975),(793,3350823),(794,4612231017210392879163),(795,122408351372412926619615298),(796,6936696433977169485964),(798,136354475982944),(799,436892596644823057),(800,74960485208106159719006360),(801,833228057832972320),(803,14942313105852063088706),(804,102816619511959),(805,15052993570294320398402),(806,7084234306634415071249),(808,133605428519099),(810,680093575471693855),(811,1053962173465280654),(812,481935743771099215),(813,265729972281516046),(815,1099011915446182062),(816,1053962723153895575),(817,1058459725644046478),(818,1053945129088696474),(819,128657021952174),(820,8523422706478744264861),(821,562985691509030944),(822,1117012562409168989),(823,3579078225698190778397),(827,1026942225639629000),(832,594266230811630733592560525344),(833,136355549470817),(839,508950193299922958),(844,1058460275534569670),(856,73448811145478948190920730),(860,127008023109787),(876,9150679559526484951190),(893,4612167953620597694493),(896,539769061058762446553242501160),(899,131955757572208),(906,133605428519069),(907,1062978718233125037),(908,9150666051479267909830),(909,1121523315976560841),(910,7674777888649905578151),(911,1067478470241165512),(912,4612231007314721300512),(913,1094493471136932041),(914,8671005645374336917646),(915,133603280773274),(916,9187573048776301314216),(921,16644980950),(929,1121529911972405426),(935,9150593984536695742522),(938,7084198277837396107289),(943,1022375945392742442),(965,4169401057656271274009),(975,1121496924475957398),(978,65894058065308205329940511),(980,1040455771153162409),(982,16242229462),(985,1040455772025577647),(994,7083986623502007926816),(1001,102816753819807),(1009,481935193411280922),(1010,95660733153294),(1015,128658296979562),(1016,8043618171432110120974),(1017,111605799575566),(1021,72846451628415734097707150),(1024,8265069154722422276110),(1027,941311152100073542),(1028,98416962224270),(1030,1094495120471548102),(1031,6899884008966661201934),(1032,864786795631353905),(1033,508960089509019718),(1034,125359158403281),(1035,113813011112078),(1036,292764765259038737),(1037,9150621011629736509529),(1038,409860003831472150),(1039,614084152805618043778272600086),(1040,1080969473349263407),(1041,12617998487),(1042,1085492868750647503),(1043,8892357563210970554536),(1044,981886981669904411),(1045,8707921672962785812686),(1046,8264979067335235330075),(1047,12550840477),(1048,1094503917638443206),(1049,1026940026482163865),(1050,9150512907648506642489),(1051,436897547735801887),(1052,8855473062466563088465),(1053,1058442131310518414),(1054,9187519005580034957516),(1055,1058466873409683663),(1056,55313890563358362695893018),(1057,614091710584585833374241325254),(1058,1094495670428688586),(1059,1026940026280878283),(1060,8412692695292820635790),(1061,1026937277300465809),(1062,66498041368780108440174737),(1063,133603012305049),(1064,8966158066798841749654),(1065,596756014607177867081553363110),(1066,1094477526137757846),(1067,508942495779250208),(1068,8855419025868775497821),(1069,87971601817742),(1070,8855301932278463569979),(1071,10738720910),(1072,8670739917045080899614),(1074,34155069282441135797829663),(1075,16644882646),(1076,133605428519071),(1077,409860003831472142),(1078,3579078213603831308302),(1079,6789108968389319205000),(1080,16644489303),(1081,16644751542),(1082,16644882614),(1083,8966158060200966676649),(1084,481917598943272974),(1085,1008911880251637793),(1086,1013423728900579470),(1087,1013406134097330321),(1088,968374535870169230),(1089,945838393240854617),(1090,562985691509096496),(1091,136355885252793),(1092,508942495175229478),(1093,8634058129426230091926),(1094,75264155693711646371954833),(1095,247715573772001294),(1096,436879402505281550),(1097,562985691509096480),(1098,1044962122311065775),(1099,968361891486441614),(1100,1094504467595583690),(1102,995357646566055968),(1103,86322065391674),(1104,1053962166686457949),(1105,1040449725382910154),(1106,579425459663930110099156361358),(1107,103916131229862),(1108,16644751484),(1109,136353267761230),(1110,117660630564928),(1111,117659959279646),(1112,3357663238224448061471),(1113,14362787964),(1114,1040432131183337622),(1115,9150593984536427307062),(1116,1008911880251736097),(1117,14315123807345938333762),(1118,98967590600828),(1119,136353804664890),(1120,136353804435486),(1121,123709622239385),(1122,136351656951838),(1123,103366643802285),(1124,120407261962393),(1125,102815075917977),(1126,133606032556210),(1127,120411020517526),(1128,68009641239055374371422353),(1129,1040434330542137494),(1130,932341340804694166),(1131,136355683762240),(1132,136352328237120),(1133,136354475720800),(1134,133055269830720),(1135,118210050654367),(1136,1094504467595583658),(1137,120410952958111),(1138,1094503917571162290),(1139,968388282987126926),(1140,1085494517078286505),(1141,1044962120432017583),(1142,1040432130981970062),(1143,85766269542459),(1144,78617229123610),(1145,3948040130970779901969),(1146,8117288054694580789388),(1147,133605831123122),(1148,133055269535772),(1149,4612194978517702271008),(1150,8486511167094544711713),(1151,102816686727321),(1152,72543814295617704243101838),(1153,133605160050838),(1154,123159933321309),(1155,129206173802669),(1156,562985691307573277),(1157,62266542601553249636319264),(1158,563012083009732650),(1159,126458468417626),(1160,128657223237738),(1161,1116998273120780461),(1162,563013732679901276),(1163,87971601817750),(1164,113812742193233),(1165,102816753819802),(1166,481917598876090382),(1167,292764215570333719),(1168,1094477526070509718),(1169,1116979576859156510),(1170,55616786528941771532173456),(1171,563013731270221853),(1172,563012083009683516),(1173,1053944579131490446),(1174,103908211359776),(1175,97311141593120),(1176,8043600124601765904416),(1177,9150639005139001606187),(1178,70730683838633239379574991),(1179,463901001343385614),(1180,101167352111273),(1181,16644882556),(1182,73450656103665879947215002),(1183,292766415130460189),(1184,508966136890007599),(1185,7084261359569871495198),(1186,23878683261842879380979743),(1187,1008911880251703329),(1188,118761685950623),(1189,120960977617083),(1190,103915594293390),(1191,96218677321870),(1192,355820107844632593),(1193,1058466323049865370),(1194,7416487435123968778406),(1195,1080943079768596527),(1196,129207382008015),(1197,14765744330),(1198,846779546632380594),(1199,508950193568473105),(1200,1035946125889749142),(1201,972895730905194646),(1202,1013428127551529110),(1203,118210788810902),(1204,9150688548034176155800),(1205,1094495120404332698),(1206,563012083009585200),(1207,1013429223841546390),(1208,1040449725315760270),(1209,4612194984014522097711),(1210,1058469622188753101),(1211,7084252354570109820987),(1212,1982551),(1213,8412710711340798976150),(1214,977349845126225949),(1215,16376553698),(1216,120410952949902),(1217,8855301946026721869968),(1218,134704738697353),(1219,1026944424662982860),(1220,118761685475478),(1221,1116998273120706712),(1222,120410617782426),(1223,1013423729169260689),(1224,7084387452663326171179),(1226,1026944424931451080),(1228,123314123386405014953541657),(1229,972895727750733974),(1230,124801818386506),(1232,127008962429102),(1233,16644882661),(1234,1035928531555958934),(1235,1035928531287408799),(1236,1094477526070542490),(1237,8375384821547146109007),(1239,391848903789723673),(1240,136349643333656),(1241,1094495120471548054),(1242,391232578355881277534075486238),(1243,1094498968963555482),(1244,118210050842790),(1245,123707608785049),(1246,106115422871725),(1247,6715263390866586460175),(1248,85214298890262),(1251,69823878784447326914224270),(1252,101167352160409),(1253,1094501717474140319),(1254,127007620407462),(1255,1121520016703504534),(1256,8634067138824709456076),(1257,508960089509019662),(1259,9150593986187239162008),(1260,414381198463688735),(1261,1026924631440031901),(1262,6715051740376267489309),(1263,134702725243050),(1264,355801964828901393),(1265,265729972281516054),(1266,8966135536155247419546),(1267,515043509127709532471063355532),(1268,1040449725517127830),(1269,563003285842771994),(1270,1013413832088191132),(1271,56825306493165181198278796),(1272,1099011914909311159),(1273,986376289995956366),(1274,130306826453197),(1275,896278454763905098),(1276,8412710712440176369806),(1277,8855401009271242760281),(1278,292766415130451997),(1279,355801964828868625),(1280,391843406298734618),(1281,1085494518957400233),(1282,117660630016064),(1283,8855446079355061403737),(1284,563003285842886688),(1285,121502545149984),(1287,1044962122311327951),(1288,563013732344275035),(1289,563003285641101341),(1290,1982678),(1291,896275155826376783),(1292,133605160050871),(1293,102816619511962),(1294,118761685926067),(1295,133605831172283),(1296,1117015867454570701),(1297,1080969472007086127),(1298,78617229123606),(1299,1008926173902381086),(1300,563003285842886736),(1301,562999985160208413),(1302,118209782366374),(1303,1058470170803519662),(1304,9187573041628402040982),(1305,436899747295928349),(1306,8855419053355559501905),(1307,972895731106570441),(1308,824256049930616982),(1309,133605831172279),(1310,1058448729051619482),(1311,8412701696994047139994),(1312,8486466158589753508040),(1313,770141927713792017),(1314,4169450602749730758703),(1315,1035946124346056878),(1316,14161477815),(1317,133603012305055),(1318,8265069192108837552161),(1319,8634085138375918829601),(1320,8043645160598039691296),(1321,1121523315976364201),(1322,1121529913046130869),(1323,1058466323519676623),(1324,1117026313418997970),(1325,3948013091778883608607),(1326,247715573772009497),(1327,1022385842474016842),(1328,869296444452053046),(1330,1121529911972372658),(1331,391843406298734606),(1332,563003285842821152),(1333,119303521927200),(1334,1031447472856350753),(1335,1040449723704950959),(1336,846779545021571226),(1337,8707921672962785788108),(1338,1080987069696835665),(1339,8670983144970466771151),(1340,869297544366366874),(1341,4169256924873861890073),(1342,614090803558139179633424580776),(1343,1040450275608510671),(1344,594275903251232364545612578848),(1345,927827290380312637),(1346,123617277192009961460531234),(1347,563009333156601885),(1348,4612167953620597465117),(1349,292759816382890001),(1350,563013731270271005),(1351,1026944424931295389),(1352,100616052662426),(1353,1062978719843836079),(1354,8966198612941531087050),(1355,72543592795042589885022240),(1356,824246703410585742),(1357,70730425570698809547391072),(1358,1013428124329910414),(1359,554659404363592176053975769105),(1360,563013731203112989),(1361,932333094467453073),(1362,9150593986731289804832),(1363,83015275634714),(1364,9187573050422951600297),(1365,990895282853224588),(1366,127008090284239),(1368,74962366992199753001500882),(1369,71032804604059206840533146),(1370,7969961796231957798986),(1371,563016481593196636),(1372,1094478076094898330),(1374,118761685827735),(1375,14497276102),(1376,1085494518957662409),(1377,133605831098555),(1378,120960977617053),(1379,1121523315976626377),(1380,8966203116541158547657),(1381,824258249557745814),(1382,972895730301067417),(1383,1085496717980950733),(1384,1094498969030713554),(1385,127008761258150),(1386,508960090113040416),(1387,101709188136992),(1388,136355885252797),(1389,8855491084563197567006),(1390,120960977658043),(1391,136350045986846),(1392,133603213525146),(1393,101167351980187),(1394,12349530267),(1395,73753441105024531137265723),(1396,8265123215509063139360),(1397,124806046253163),(1399,83015275634702),(1400,1094477526137757862),(1402,563003285104230429),(1403,120960977658013),(1404,136903627759817),(1405,1026942225773822109),(1406,102816619479190),(1407,1085496717980852429),(1408,508960090381475872),(1409,1026938926232305817),(1410,8486367051903113371681),(1411,563016481593065532),(1412,65289927075298683755561039),(1413,8523422700980246069390),(1414,1121529913046376658),(1415,1121521666105204940),(1417,122105197422654854925770786),(1418,1121521666105114777),(1419,119303521828896),(1420,133605361270971),(1421,9150688574425945243852),(1422,1013428126947156118),(1423,819708464737247286),(1424,136353335009462),(1425,3579060207453001220110),(1426,4612231007314720849945),(1428,102816485294234),(1429,819754099772031030),(1430,62266394833956322886991904),(1431,436896997979717657),(1432,1094503914618085530),(1433,65892065542198983366279192),(1434,15436529779),(1435,16175120566),(1436,126456051925046),(1437,1094503917571096746),(1438,1116992773347090489),(1440,7933045790086737297440),(1441,1058448728716075162),(1442,123707272855606),(1443,136901411995702),(1445,136349106462736),(1446,1094498968695120082),(1447,1058449279075868826),(1448,4611978784841914384401),(1449,4612122903329330552849),(1450,1094503917571219669),(1451,56221765636780341953028118),(1452,563003285641371677),(1453,124807925784691),(1454,1085463728604979342),(1455,1044962122311000233),(1456,12214255646),(1457,1013397337870123150),(1459,8634058125027915120782),(1460,436897547668422673),(1461,1094478076094881962),(1462,8670987648019868508330),(1463,8670987648019868377263),(1464,7121294492848293650486),(1465,1121529913046163637),(1466,1040428282691272873),(1467,66498447071048940483936400),(1468,103916131229846),(1469,134156727582907),(1472,120410617757847),(1473,711654512695975969),(1474,486447590205251631),(1475,69823878784448976383066262),(1476,91812442529806),(1477,4612194984015662948369),(1478,481939041164943407),(1479,292766964819165209),(1480,864795044317896860),(1481,103366643630231),(1482,8670996655768945770638),(1484,1035948325248549047),(1485,1094498968963571890),(1486,1094498968963571893),(1487,74961665934849711506137249),(1488,8966144560948835467414),(1489,4612194960923368357905),(1490,1040432681274695830),(1491,100615985512590),(1493,1040455772025569454),(1494,118208238706830),(1495,1884353),(1496,292766414593564689),(1498,111607611670570),(1499,1040455773166624934),(1500,126457663111246),(1501,8523413693780991590574),(1502,7084391996402779259034),(1503,136904230830144),(1504,125908511481958),(1505,8412692696942356586638),(1506,1044962121573064870),(1508,4169256927072885145629),(1509,133051376934940),(1510,563012083009536042),(1511,8855495625550381531290),(1512,8523422703179806228630),(1513,508942495175229454),(1516,8117553765420240822314),(1518,96768164479022),(1519,12349530278),(1520,16376553623),(1521,136354878406714),(1524,109963310661769),(1528,355810211233259542),(1529,2914833287466285522969),(1530,65893541281724880130670624),(1532,8855274911783164182555),(1533,5829855740962542395422),(1534,119861130215514),(1535,7600923336362504347663),(1536,554644290319046350903282720827),(1537,56826413414915290053197854),(1538,73145841820828837337333790),(1539,133055269552158),(1540,810742502202261534),(1541,563013731606028348),(1542,4612194984015260295197),(1544,58035339234529919429312576),(1545,864790096045736000),(1546,1117026313418776754),(1547,4612231017210728382493),(1548,4612194984015663161404),(1549,8043645166094993940544),(1550,1116998273120755879),(1552,1040455773099507878),(1553,100616455323807),(1554,4612167956919938048026),(1555,1094503917571063974),(1556,102816753819818),(1557,101716571013289),(1558,837765749569536142),(1559,842269349196808334),(1561,7600567523956274872380),(1562,1013397337601654926),(1564,1099011915513651410),(1565,9150566928848098377817),(1567,118208238706845),(1568,1094501167718318230),(1569,1053962723422486682),(1570,9187519004480523329721),(1571,7600842272125008134288),(1572,53199082463666751791022216),(1573,8523364137141049614495),(1574,4612194978517701885969),(1575,1094478076094898333),(1578,120960977436859),(1579,120410080772283),(1580,134156727500955),(1581,133605092688055),(1582,131956831862896),(1583,1026944424327389329),(1584,5030631863957386563715866889134251),(1585,436899197137412125),(1586,963872035687309342),(1587,1053944579802652841),(1588,69822218379288215059660832),(1590,131957033476281),(1591,981871586695684126),(1592,1094503917571219657),(1593,1053910488633172043),(1595,1094503367748239538),(1596,114910240571529),(1597,7969961801733878521992),(1598,1058472916629209118),(1599,129204831371294),(1600,129203220455454),(1601,128104850071694),(1603,508966136890007569),(1604,247715023881977881),(1605,8634098642579275219111),(1606,1008921775722152029),(1607,1103511113872875695),(1608,8855364996965891448886),(1609,7121262966551994310710),(1610,562982392370028573),(1612,7600878300365559554063),(1613,8855148809893817745441),(1614,1117026313418735794),(1616,73450914556265487358607560),(1617,869295894763380881),(1618,8855364983771751915550),(1619,7084391984306607366177),(1620,4612231017210392829981),(1623,8043645193034236903457),(1624,100616052662429),(1626,133602945056927),(1627,70730646931632093518160014),(1628,7084252339176946802713),(1629,9150666051479267508390),(1630,111611974221965),(1631,515044415822092257841722302606),(1632,101167351988383),(1633,62266764043590907841478678),(1634,106113476067358),(1635,100616052662414),(1636,824246703410593945),(1637,8707921672960638042284),(1638,995364245246730300),(1640,131956832125040),(1641,644062579161038879),(1642,1116991675178483832),(1643,932346290217803935),(1644,486447589735653418),(1645,1058442681200779430),(1647,74957828543627195104747552),(1648,968375087236792473),(1649,9150679559526753444023),(1651,74962256293718160435437736),(1652,8412728729038313152669),(1654,124806650757288),(1655,8412557571359201657000),(1657,9150566931049000927325),(1658,129205234262191),(1659,1099011914909573335),(1660,4612194978516896579613),(1661,123615100178952994213257226),(1662,990912328102273181),(1663,4612194984015327404061),(1664,9002956961759147999262),(1665,68915671624569631903293594),(1666,1094478076094898346),(1667,8412710711340798935190),(1668,4612194984014454988817),(1669,842260002139488286),(1670,136899801776158),(1671,1040432131183337627),(1673,1080993118353236138),(1675,103366643867802),(1676,118209849516210),(1677,1040432681274720431),(1679,1040437628540108969),(1680,126454440845342),(1681,126456052301854),(1682,8375664084311025746090),(1683,1040418382992457758),(1685,614088988508968559886526275610),(1686,136355683434520),(1687,8523418197380820164758),(1688,515045322516465976012992290956),(1689,927840490828922958),(1690,981870484633411611),(1692,8265123242997524987979),(1693,3948017612972643278879),(1695,963853886832238615),(1697,711654509138894875),(1699,1008893188151312417),(1700,1008905284121591904),(1701,360331405865377809),(1702,1035926881885814886),(1704,9150620988537844391975),(1705,680086977596620831),(1706,134156727763095),(1708,711654513232846881),(1709,4169401059855294529565),(1710,1094498966815842487),(1711,8966176069101918019757),(1712,8043428996612623147089),(1713,136355885293753),(1714,292766964886265881),(1715,292766964819157017),(1716,134156727550135),(1717,355810761995763743),(1718,4543799557155107736773363735101585),(1721,126458870571104),(1723,4612194984015730008111),(1724,1099011913835569335),(1725,14497276083),(1726,544971292999589936),(1727,126458199769116),(1728,644064778452729887),(1729,133605830910135),(1730,136355548913776),(1733,842269349196734606),(1734,3210089279036695240729),(1735,824254950418817166),(1736,1080993118353318063),(1737,1094498966815826071),(1738,436899197539844125),(1739,4464621008333423632416),(1740,78618235846694),(1742,72542264296171569928200206),(1743,8117553784115428565140),(1744,7600923328665922953231),(1745,981863890114289680),(1747,8855419025868774957083),(1749,29319845736439718850330655),(1750,7895909108658951888924),(1751,72543592520305420429623328),(1752,3357573159633824243729),(1753,7600896270784342130720),(1754,824246153520562329),(1755,136351656935452),(1756,3579060199205053390874),(1758,8855139752660340957216),(1759,6863008500583537827867),(1760,66498483964537087903039633),(1761,66196547657538609962229900),(1762,55617266144289887205113992),(1764,37782510941182860168790047),(1765,131956831314032),(1769,1094478076094881946),(1770,6973711525362110013470),(1771,8855491110951476633678),(1774,65289853400915678606860424),(1775,136354878177310),(1776,75263491412736369298186390),(1778,4462605538907061055616509398958228),(1779,102816619380797),(1780,3948040130970779901981),(1781,1026919682966642856),(1782,100066162270238),(1783,133053122068510),(1784,136354073067610),(1785,4612194984015663063088),(1786,74962034874220488720056367),(1787,8855491099955487432747),(1788,16644489340),(1789,9150666047630171045977),(1790,7600896314764337471503),(1791,981871590654828571),(1792,128658296430698),(1793,8523364136589750165648),(1794,436881601528569878),(1795,129207985717422),(1796,136351925583930),(1797,136353804828750),(1798,120408805474463),(1799,614061785242755238289490698271),(1800,8855301930079440609313),(1802,711652310518341665),(1803,136355549462640),(1804,126456052252696),(1805,1080962878159519856),(1807,9150566947541339070491),(1809,9150422813660022513722),(1810,1053944575707963435),(1811,65893541556426311700045838),(1815,133056343687246),(1816,927827291655610446),(1817,136354475171936),(1818,963853891463290969),(1819,100065222647824),(1820,126458468679770),(1821,15436791932),(1822,136354073329754),(1823,136353804419100),(1824,1080992567254687822),(1825,136355548889175),(1826,136355549724784),(1827,8855139800492855271457),(1828,8855491110949261787196),(1829,7121285486749087408273),(1830,118210050850999),(1831,8670987648569691291822),(1832,126458467917914),(1834,1040450275608486038),(1838,6862625694617493258272),(1840,8966144560948835704986),(1841,1085468127255675049),(1842,7416487435122425118868),(1843,16309305499),(1844,9150679556779517862047),(1846,864776896872423488),(1847,69521130730622216419066004),(1848,136355147202743),(1849,4464404825654161514513),(1850,7600743148397011410975),(1851,68915671633582329186009230),(1853,74960263653486750186463264),(1854,9150688566178265882809),(1855,133605831139511),(1856,8966158070098450620623),(1857,68917073739274662092333259),(1858,1094498968762245330),(1859,8302012232500166361208),(1862,56221765875503560011464736),(1863,3947959048583220944913),(1864,702645114417717281),(1865,74962366992199753001525460),(1867,8966171583096624423118),(1868,6862891440529069260833),(1869,133605160050847),(1871,601708682971479263127449272524),(1873,1013428124397068441),(1874,8634058125027982229646),(1876,136355146809450),(1877,72544183234994528905068603),(1879,136354878455872),(1881,136354878570574),(1883,126456722620471),(1884,126456723587136),(1887,58034269075611884840026142),(1890,134705006485564),(1891,8634085138376321482785),(1892,4169446081556575019022),(1893,8043483061248158343201),(1895,8486367065100608348193),(1898,569495944012976034368622911520),(1904,3947959051882494025745),(1905,3357573164031870754841),(1910,8265123235304366096417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16bc36489051519 0x199432f80f70206 0x2ac45a86d90a02 0x1db43eb86a700c6) (w 0x18e303827d08b6 0x6dc4c582991a91 0xafc15c81f91af2 0x116e13e80790102)) (q (w 0xa5c0ff84431ae5 0x1f5422d89a91572 0x208c16f86e88887 0xb5413e88b5016a) (w 0x2f42218d730faa 0x18c30387d50eda 0x35a422a82be85bf 0x24b455c444397c2))) (q (q (w 0x116e0b582d507d6 0x26a40ff827d0885 0x19443e344439572 0x110c2d785091816) (w 0x15b41f58ab90636 0x181c22d880b04fa 0x1944605876a88b7 0x110c18d85af0a12)) (q (w 0x116c3bd83eb1572 0x18c303827d0ada 0x204221406385be 0x18c17043eb9af2) (w 0x13a2031c60705be 0x110e00382df88e6 0x543068063060d 0xc1e42b810880c7)))) (q (q (q (w 0x1e5c75985ef07d5 0x35e4280866688b7 0x22d42f784a593e2 0x15b6158827d08b6) (w 0xac413e88b50949 0x21442358e0a894b 0x191613e88b50cce 0x7bc6af820d11c1)) (q (w 0x129414c81ab0c8a 0xac40e5845b0ada 0x7fc411445b8f2e 0x39d437144a58c92) (w 0x8e41a780b5109e 0xc6c32482d90212 0xae400a87670f3a 0x208c031827d08b6))) (q (q (w 0x116e13e845b0572 0x1d9c05a8d650dc5 0x1a84411831b002a 0x19240ff8d3305ca) (w 0x2bc41608823052a 0x233222dc45b1242 0x26a40ff845519da 0x15b614a81cb04fa)) (q (w 0x7e447285251d49 0xa64676859d129a 0xafc2b681030396 0xfac2f7888706da) (w 0x167613e82b90a1e 0x19161a681330dbd 0x19140a282b309e9 0x221c223859d0056))))) (q (q (q (q (w 0x38c07e80730c26 0xb0418d856d0a12 0xfac14c85ef05f6 0xafc15c81cb0a1e) (w 0x366432b42b384fa 0x77408481f90a4a 0x34144638d5f0206 0xa6467682b31572)) (q (w 0x72c0d6850f07d6 0x357413e82bf0572 0x185a0fcc27d0572 0x4240fa85591b32) (w 0x2bc416c81ad036e 0x33b432481dd0172 0x143c1f5829d094a 0xace0fc88231b26))) (q (q (w 0x185c520840d0089 0x16760fa85010ab2 0x2ddc0a281351181 0x167473b80410056) (w 0x1714309836b06da 0xacc15885ef0a12 0x1c4252829d177a 0xfac3248079016a)) (q (w 0x208c6c9850f0172 0x5422d81f90132 0x2ae2031c06304fa 0x9f415c82bf0ada) (w 0xac613d82b483f3 0x140a0b9c51302e5 0xace5cd842f1a5e 0xd7215ac2391bed)))) (q (q (q (w 0x19f21f5c25905de 0x45435f86df0292 0x5262e98198822b 0xfaa0ccc4831d0d) (w 0xb6c4e443eb831a 0x846078821088b7 0x234212dc25b0aed 0x63c01444a58316)) (q (w 0x15b60a8888e8053 0x22922bbcc9b1501 0x60c23d459d8086 0xb862ee82e088f7) (w 0x15f210bc0b3042d 0x28043a2457d841a 0x19264a186da8c2f 0x1cda327c31b0629))) (q (q (w 0x2e8232fc74115aa 0x1c7c1f3466781fe 0x196c3b046ab902e 0x12cc44f86bc8d87) (w 0x12ce25184b7098e 0x1b6637685d50dc9 0x1b962ea80690eb1 0x29ca08cc1190ea5)) (q (w 0x49c0a3470f8afe 0x27439a471f828a 0x379409347918d4a 0x36c0c68012902f) (w 0x7545ba418d81ba 0x19ac34941d596be 0x1bda427c67b0cfa 0x1f8a431c6dd1d7e)))))) (q (q (q (q (q (w 0x388c56a47e381da 0x229630581889137 0x44e452860b0225 0x2b0a452ce370d11) (w 0x72451c48cd8866 0x12f458087668393 0x250e63987c891a3 0x20063d188051002)) (q (w 0x1de227dc23909f5 0x192437a419b8336 0x15062a083d08c93 0x359a4c9c4470b89) (w 0x23ec3a849978646 0x1dac771869e933f 0x270e2e686b2935b 0x28224e2c66b0fad))) (q (q (w 0x27262ee87511c46 0x1b7c37882410ce9 0x21ba431c86313ab 0x60c63d4a0d815a) (w 0x29064198c7a9473 0x6260a28189001e 0x192636f864906a1 0x4d4396809d0d3d)) (q (w 0x12f43d14a638dbe 0x1cc453d86a09503 0x1bc401d879c955f 0x2b0e4cb876c9577) (w 0x212576c46d1411 0xd3446c4af3815a 0x1af419587629623 0x2a043c948ef91de)))) (q (q (q (w 0x209e12688269503 0x2c9e0c180230251 0x162c2c383f31c81 0x11b44a387c4967f) (w 0x1dac3b68a191496 0x156c0b985628f8b 0x156e0a28cb082e7 0x2d260da824d03b5)) (q (w 0x2fc25b2c1531b19 0xac4474b778142 0x2df62368a32911f 0x1a1a5bfc2390211) (w 0x58c364876d02c2 0x1dd41f9876682c7 0x2ea61f9875c972f 0x16e25d9ca7509d1))) (q (q (w 0x16e627284e907e2 0x2f1e34b82d50de9 0xb0415c8ce10176 0x7d60fa8d0497ab) (w 0x2f5e122824b1811 0x1d41848c2b01ad 0xac44574bdb80f6 0xfaa158c22318ca)) (q (w 0x30121cdc6110736 0x252c64e86f5144e 0xf2440a8c8b162a 0x1bac03680650452) (w 0x2f5c00786f7033e 0x2834070807d0562 0xc64044800f10de 0xac21f5c0f71686))))) (q (q (q (q (w 0x39dc30984130312 0xc641f582f10396 0x3c37580f717b6 0x2f5c1cd88b90dd2) (w 0x301a158c31b028a 0x22409180230312 0x1ba43758ca7086e 0x6260a2839b1172)) (q (w 0x2240e5801d024d 0x1b4375822901ee 0x62200ecbd7001e 0x7462441898562) (w 0x765eb800f033e 0x129424c8c7b1181 0x1bac1a180f70112 0xac61cd800f033e))) (q (q (w 0x208c1118afd1189 0x1824158801d0c5e 0x1c7a00ec1450312 0x1bcc03a8ab7096e) (w 0x1bd407b8437062a 0x18443048adb028e 0x740c4c6f70c1a 0x10dc37942b199ea)) (q (w 0x44c6ac86f50b8e 0x44e00e82b10dd2 0x1ba44a383311ab1 0x6cc0da8d228563) (w 0x233461043319baa 0x28b430488c487d7 0x1c7e30488c08827 0xcc411283090826)))) (q (q (q (w 0x18440a3833317ae 0x68408942b18562 0x182c41782f68227 0x6244a3801506ba) (w 0x44e1588113028a 0x93c4a382b10311 0x3dc5a741138226 0x3312089c2b10226)) (q (w 0x44e08981471ab2 0x6261ae82eb1805 0x624196832f1811 0x377a0c4c24f0736) (w 0x2312158c9130372 0x182411282b111fe 0x62445c8c0903d6 0x3402158c1450226))) (q (q (w 0x130432c8b07083e 0x24a425b8bd885ef 0x1b9c081831903ba 0xc6c3778adb05ee) (w 0x182437a86f10dee 0x3012197c60d0dc6 0x1b9c04084c10b52 0xc6c1978b430206)) (q (w 0xcbe30486f50dee 0x10344c78041197d 0x694148829d065e 0x62445c86b70562) (w 0x32fa158c1450226 0x10344c780411b16 0x32f401283b4865f 0xee44ca8c54804b))))))) (q (q (q (q (q (q (w 0x33d4375806f0022 0xcc420883b48663 0x9667a832f004a 0x24a4197c60d0de1) (w 0x1b9c377832b0982 0x62436f86f719ea 0x1adc158802518ae 0x51408981891172)) (q (w 0x44c0d0801c804b 0x169c5758312803b 0x16bc49186f304ee 0x2b6c37b86090c02) (w 0x1b7c37b832b0dde 0x9dc6f742b18312 0xac4430831304de 0x2f5c12982fd0426))) (q (q (w 0x182445388c484df 0xbdc685421f843e 0x1bbc37b86090dea 0xa4371821f0632) (w 0xa74148831b0dd6 0x3164379421f97ae 0x9de5a186f7160e 0x1bd413b84c11a15)) (q (w 0x1bdc10f8b430c12 0x9bc18d8291053a 0x1adc45c802517ae 0x740a281130312) (w 0x44e044849a804b 0x946ea882f1805 0x11bc63b401d803a 0x377a012c27f0866)))) (q (q (q (w 0x83e10781898c12 0x175c2458aad0dd9 0x83c01286db118a 0x87e54686de841f) (w 0x13242448e9f0311 0x83c06289950996 0xaf20c4c71f0dd6 0x2cc17484690a46)) (q (w 0x1844491821e841f 0x1adc37b84b70c12 0x62437986eb151e 0x9be07384a6843f) (w 0x1d440738d430d79 0x55433c40e79a6a 0x1d409242778e5a 0x36fc39a42b180fe))) (q (q (w 0x1bc40a586d085ef 0xe6e1fb8c868663 0x312209c0991081 0x5b4348449b92d6) (w 0x310443346598faa 0x178c0e246e78b06 0x178e13f8d0e838b 0x119a379c5011ccd)) (q (w 0x2d3238fc427090e 0x78c1544861884e 0x1a9c0b2869e9247 0x574364494b8d2a) (w 0x295c1cc8372951b 0x295e054835a8733 0x42255bc5d30e59 0x26e40d68223043a))))) (q (q (q (q (w 0x50c55b802b03ba 0x2ec0fc87771436 0x1dbc05b8ba08eef 0x2ade2ea87709437) (w 0x28ec4564aeb8ed2 0x286c5758b4d8a02 0x26dc52c4a1b81fe 0x2f5e28b8ab695d7)) (q (w 0x114c5eb8b4d0ee1 0x1ec3798ba0969b 0x1da43b785011736 0x13340a34bd7969a) (w 0x2640568135128e 0x1dbc0158ba10962 0x1da42178a1b0dbe 0x249c3bd4a1b969a))) (q (q (w 0x25842d7883f096e 0x1fc03c87490b52 0x286c07c86bf0206 0x2f5c5a68769085e) (w 0x4242778936924f 0x2e4396802b1662 0x13bc09b874889df 0xac04c80b70dbe)) (q (w 0x4de3b889270ed6 0x16a425085f30f89 0x175c396843304fe 0x1dc47578493090a) (w 0x13bc4e78eae89df 0x11ac1bc8467124e 0x4de219813712c2 0x1dec3b689471411)))) (q (q (q (w 0x17243bc848b0926 0x20403c846708da 0x1dc4493876b026e 0x13be1968dd2826f) (w 0x1b6a196c32d16d5 0x17d438c427784ee 0x31c41b945278a4e 0xb7c3bc45f396aa)) (q (w 0x1a7c23f84e885bf 0x1f1607684aa8beb 0x1bc2326c64d0269 0x33ba49bc68d005a) (w 0x144415e82bf03b2 0x1acc0a886f4857b 0x2cbe59787b09437 0x28ba105c20b0675))) (q (q (w 0xe243fb4a2f875a 0x1f441c487d6969b 0xe243494b558ea6 0x2f5e11c858a96d7) (w 0x3712372c6e5000d 0x1e44a94bd985b6 0x52c3654bdb80fa 0x2c0a375c76f0dd6)) (q (w 0x22e408a84150822 0x105600a86eb028e 0x37c375c5c70011 0x286400a88b90c12) (w 0x5445c8147091a 0x2f962e580de9607 0x5445c8be78c12 0x28625f5cb03000e)))))) (q (q (q (q (q (w 0x4225f6cc5b0bf2 0xc6c47788c7918e 0x13925f7c34d1b7a 0xae468c80ab1b5a) (w 0x35ea5fbc6090d92 0x2fdc13f88f914d6 0x22e247cc6090d92 0x323447c81451522)) (q (w 0x2b94524860b0c12 0x1afc33586d691f3 0x177c3694ae58c16 0x1b2436380e705f2) (w 0xbf447c86bb0c12 0x182c35f86d70646 0x124c4d94bf7825e 0x28043624c03815a))) (q (q (w 0x1aec6b386951806 0x1afc36b832311f2 0x1b12601cbf70c16 0x17f41cf86c58bb2) (w 0x263426f84450896 0x10d460180e30962 0x2fdc47c86bb0c12 0x1aec0978148873f)) (q (w 0x1a521cfc39f11f2 0xf442f8177171e 0x8e412081090ce6 0x23e435d86070da2) (w 0x182c35f86d70646 0x2992120c39f0d6e 0x1c369843304f2 0xe7e35d85d90ba6)))) (q (q (q (w 0x18c2120c24115c9 0x36c36784930bda 0x4f404080731252 0x252c46480a9120a) (w 0x9040a288b902d6 0x1b4430486c90646 0x182c35f86d70c0e 0x252a120c8f90d76)) (q (w 0x11160a2816b1196 0x111407e892d14e1 0x182430586c90d7e 0x1b4e49688228c63) (w 0x1b4436983cb060d 0x1b2422280fd0c0e 0x23e435d8695058e 0xc1e30586090d7e))) (q (q (w 0x2ef406e8e6517d1 0x11a41bb8d7b00ee 0x2a41ac860b0926 0x1aec07e83070d8a) (w 0x37612086bd11f2 0x5241cf82811779 0x1af447c86bb0c16 0x1a120c0dd0482)) (q (w 0x2042ec81491462 0x374120807f00f2 0x2fba06ec8f90d76 0x182c0a4c6bf0c0e) (w 0x1b2422280dd0582 0x90630586bf0c12 0x39dc01e81930c61 0x1b2c04f82f10396))))) (q (q (q (q (w 0x374160860b0c12 0x90606e82410fa6 0xc1e06e82dd073d 0x22e406e82c10291) (w 0x52630586090482 0x1aec34a888f1ced 0x27c17382f10396 0x1adc45c83070292)) (q (w 0x182c30486cb0482 0x190c06e409f81ba 0x27c084860b0d7e 0x22e204fc6070da2) (w 0x1824364809f088a 0x37204fc60b0d7e 0x182c35f88ef15ae 0x8e41a54149813e))) (q (q (w 0x217c01e81090483 0x5240a288b902c6 0x1b44304809f11de 0xb0430586bf0c0e) (w 0x2f84481409f81ba 0x5262b3859a81bb 0x14a2178c1a11305 0x10d457543078b1e)) (q (w 0x76465d434b9cce 0x214423541d98a52 0x1b3405c83598866 0x1b542e48db71c7e) (w 0x246c06d439f813e 0xf2e0408077177a 0xf2c042808b1779 0x1b541cf8bca8117)))) (q (q (q (w 0x2dc333409f813e 0x174c00487e9073f 0xf2e2e685d9000e 0x1ff2222c03f1615) (w 0x218474944a98952 0x176400385cd0fd2 0x21d42e980090a02 0xe9425f458f8542)) (q (w 0x37c42e6858f0ffa 0x24fa2cdc2a10796 0x60454e87790596 0x3c46db859b11b6) (w 0x5040a280fd0ec2 0x1c58587a10286 0x17343f488750bb2 0x176400380b70542))) (q (q (w 0x166e05881788303 0x10cc235837507b9 0x1e841d2802b016e 0x2443a81811396) (w 0x1ff42ec80070ba6 0xf2c6f885cd0b1e 0x173437a81818542 0x163e2f68c388797)) (q (w 0x19aa318c6070301 0x1a443bc8df902aa 0x1bd4150825304a2 0x8b431885cd0c0e) (w 0x236412e8e0e8ccf 0x1bd41508df91246 0x4243fe822d0c62 0x174c00485010c0e)))))))) (q (q (q (q (q (q (q (w 0x9741e746c58b9a 0x199c362425d91b2 0x7742c68932879f 0x1634154825c8b1b) (w 0x1bd417e82a11bf2 0x8b431885cd0c0e 0x1c7212ec109079e 0xdfc5078bb70b22)) (q (w 0xaa44f087a08553 0x2e740aa8df101da 0x9443488cd50ef2 0x974129824d048e) (w 0xa842ec8007079e 0x181c37a85d30012 0x224a128c6310b9a 0x1de412ec81d054e))) (q (q (w 0x173437a8df10c1e 0x181c1508df90c62 0x1834307819a8553 0xaa42c6c5cd079f) (w 0x236a154c6310c0e 0x1de437a82a110da 0xa341b945918b9a 0xaa42178ad08ccf)) (q (w 0x174c00485d9000e 0x211c4fa85928553 0x11ac74b89d10a3e 0x140403c86b91366) (w 0x12be21784af0962 0x1a362cd470261 0x17343f485d9095e 0x1b12257c5d30012)))) (q (q (q (w 0x1004205840f1066 0x1fa437a85d9000e 0xac2c844018b9a 0x10041f4860f0c1a) (w 0xaa42578df101da 0x173430386f504a2 0x1764003837f0c62 0x27a453f80990542)) (q (w 0x2972200c5d9000e 0x19b4254440b82a6 0x24280860d11b6 0x12bc6f880ed0ba6) (w 0x1bd415082510552 0x164631885cd0c0e 0x181c2e684010f42 0x181c318858c8803))) (q (q (w 0x1b166c083e88b1b 0x16443d0837f104a 0x37c420084270b1a 0x176400382a9095e) (w 0x1bd42e980090542 0x173430387e90c62 0x31c433b425184a2 0xdfc1f28aad126a)) (q (w 0x205474042a9818a 0xaa606282a9104a 0x11b430684e511b5 0xa843038251096e) (w 0x36dc70288da8803 0x2641be8afb132a 0x1bd420089b3101a 0x1fa412882a90c62))))) (q (q (q (q (w 0x176400385cd0c0e 0xf3c2e980090542 0x9462e686310c0e 0x1bb470c849306ed) (w 0x1c2eb814d02be 0xf3e15088750bb2 0x9461508251166d 0x10062d6807b1881)) (q (w 0x138a257c60b1d9d 0x2c3c1d78845096e 0x1e641f987db08da 0x140c1288c5d0bae) (w 0x2443a842f0802 0xa842ec80070ba6 0x2b447e8b008803 0x26cc1eb84b71d36))) (q (q (w 0x94462e87990802 0x2415085d9000e 0x10062eb87cd0ba6 0x3a142c6cbdb0a05) (w 0x284a2c8c42f1366 0x211457d86cd079e 0x123c58783ab0fee 0x21d4200859108da)) (q (w 0x1764003842f0fb6 0x1f342e980090542 0xa8443a86090bae 0x10063048874879f) (w 0x182c1c3448f8542 0x1764003848f0f9a 0xa8443a85d30012 0x1f3425e8b010bae)))) (q (q (q (w 0x94462e87f7091e 0xf3c2eb8799121e 0x28a448743878542 0x31741f9846d079e) (w 0x122c3e6879904a2 0x17640038875070e 0x1f321c3c5d70542 0x124c2eb848b095e)) (q (w 0xa842ec800710ea 0xa841c38370895f 0x174c06e8008870f 0x139206ec5d9000e) (w 0x12f406e846d095e 0x243c43a86090f9a 0x175c3fb82a1079e 0x12bc50487cc81bb))) (q (q (w 0x1f32257c46d0916 0xf3c487848f1422 0x1fdc06e85af0542 0x182c3b8448f8bae) (w 0x15840ee83050646 0xdcc37683ad01da 0x159c3f787231d36 0x1764003848f0aca)) (q (w 0x243c3ed825118ba 0x175c3fb8387079e 0xa8443a80dd0b76 0x1fdc25785d30012) (w 0x175c43a83cf121e 0x37615085d9000e 0x4bc1c3c60b0795 0x122c2368ae8879f)))))) (q (q (q (q (q (w 0x1764003812f0796 0xe7e287839e891f 0x1502257c2511765 0x4a4047833b041a) (w 0x12bc0b88023024a 0xf3c245846d05fa 0x3c428083b9018a 0x143c587839f091e)) (q (w 0x37409783cb1396 0x174c00485d9000e 0xf3e01e8bb28253 0x50c4c080f115d1) (w 0x4bc1e5848b08da 0xf3c2ec8007016e 0x2421980b713d2 0x11b406e82510ba6))) (q (q (w 0x1c09783cb0916 0x117c29343cf8bb2 0x79c48b448f8b1e 0x37457481711756) (w 0x4bc1e5848b08da 0x4a415085d9000e 0x2dc5c341e7879e 0x12be21780ff0c52)) (q (w 0x12bc1e78bbb03cd 0x174c004812901ba 0x2ecc15085d9000e 0x94409483cf1776) (w 0xf2c245846d01ba 0xa842ec8007025e 0x1e542c087d68253 0x9443e881091776)))) (q (q (q (w 0x37425787b90f9e 0x122c09485d30012 0x1764003812f0796 0x5c45d641e78542) (w 0x2e8c5df43cf807a 0x2a1c36483cf0d0e 0x1ee40f387d706de 0x3742e98009095e)) (q (w 0xf2c24582510fa2 0x4a42ec8007025e 0x94452f87d083cf 0xe7c3e789cb1a72) (w 0x2406e87d703ce 0x4bc1e5848b0ba6 0x4a609485d9000e 0x1c0948501091d))) (q (q (w 0x9442e980090bb2 0x4a609783cb01ba 0x79e1bf8bc10ccd 0x3a6a1e7c8fb0ed5) (w 0x1c2e980090252 0x1ec235448f8bb2 0x12be2d285a90a3e 0x33222a0c1751961)) (q (w 0x5ac739458182f6 0x169608e80e08b23 0x12d221cc1830871 0xa7a314c52b0fe6) (w 0xae2176c09305da 0xa3c45a463185d2 0x101e1bd84068ccf 0x34921ffc3ff0d31))))) (q (q (q (q (w 0x3f43bb4677840a 0x19dc18946c9802a 0x19de0dc82251a36 0x6e451688e511b9) (w 0x1b3600a88b500fa 0x1b3238ec01511b9 0x9c40d5472384fe 0x1dde00a86cd0ede)) (q (w 0x11b42458ad50ed9 0x380c233814511ae 0x20c4f480470ece 0x91c122877500f6) (w 0x5436688ed0eee 0x37aa3bbc7230516 0x1dbc145877704e2 0x235a138c6cd002a))) (q (q (w 0xa3c0f681ab05ce 0x1c7413884f9044a 0x6e43b786cd0e46 0x306a138c0150e22) (w 0x1d9c61083dd04c2 0xdd413887730372 0x2edc00a87110f66 0x13e446b88dd0bf6)) (q (w 0x141c44a81b90056 0x24ac00a871104e2 0x5438882710372 0xc3c5c982bc8517) (w 0x6e414581eb0612 0x1c441388507112a 0x229c411428b802a 0x262a366c0151822)))) (q (q (q (w 0x1c7600a81f70156 0x22d468d87a90d9a 0x6e413885070516 0x1d52366c0150e22) (w 0x3084391c1350082 0x2d40158a2d0dbe 0xb7434f8deb0452 0x2640dc876f05d2)) (q (w 0xa2c68d87a9116a 0x5438882710a0e 0x1c8c36f428b8d9a 0x2ac05a8c210d3e) (w 0xac0dc80150172 0x23b413885070132 0x1b3600a87110516 0x2edc36f856f0ed1))) (q (q (w 0x1a7c34787670086 0x1dd40ec867d05d2 0xa3c6098827048a 0xac3668ba5116a) (w 0xa2c476822503aa 0x1dbc28387b306ea 0x5413887110372 0x264055864c8517)) (q (w 0x10c36f827f116a 0x15be14580150e22 0x6e41458cb5008d 0x5433e856f0e22) (w 0x19362e587788adf 0x98c0e481d10ad5 0x15bc11488ed03fa 0x72600a87110372))))))) (q (q (q (q (q (q (w 0x28b4131c5cb0ed1 0x304c13986070ef2 0x8a40fe81c9049a 0x1c440dc856f11da) (w 0x246a0e4c0150516 0x2bc44908e7700f2 0xac00a876f1256 0x6e40e4828b04e2)) (q (w 0x29ba0e4c0150e22 0x92c609828b04e6 0x72400a8711048a 0x346c16e877904c6) (w 0x9141258c1304e6 0x72414580150e22 0x54320871c83fb 0x1dd4486877a848b))) (q (q (w 0x13e43b982450c0e 0x2ac13885e303ba 0x28b461084f7116a 0x104112828b04fe) (w 0x7240fe81b90452 0x19320e4c0150e22 0x28b43b481c905ce 0x6e414584f904fe)) (q (w 0x25a20e4c0150e22 0x21e20fec5a90bde 0x228c15b428b9042 0x1acc3548987075a) (w 0xd0215bc6a10916 0x183424e43418916 0xd0424585950a0e 0x11bc350456b8d42)))) (q (q (q (w 0x15bc2e6869a8adf 0x1acc1a0856b0012 0x1a8420282b70916 0x34b215bc4830d52) (w 0x117c558456b8916 0x122c354856b1086 0x18341a084830912 0xfde1fb8d4a8ad7)) (q (w 0x279c0848c6709f1 0x5c442822d0472 0x1ab42b385cd0d36 0x19c4011869d0646) (w 0x1a7454386951a12 0x5e35685670d66 0x16a4676845f10ed 0x2b6419a833313e2))) (q (q (w 0x2434d827d189e 0x1a5435985c70b9a 0x261c2448017181a 0xadc24584830d52) (w 0x184434f84f309e2 0x1ab435a860d0d5e 0x267452c40178ad6 0x24422842f0746)) (q (w 0x159c00b86a50b8e 0x183427686b50d5e 0x1ab424586b30906 0x291a00bc3410ad6) (w 0x2c2215bc049155a 0x18244d843418176 0x286434d44898012 0x5c30486b30b9a))))) (q (q (q (q (w 0x286400440178912 0x13b661380088913 0x13ce25c84bb1175 0x1a6c61f85d90d45) (w 0x252c70a81451962 0x74a1a2c6a7068a 0x74e201828d0046 0x13442678b0f1d3d)) (q (w 0x15be5cd80088ad7 0x222f7c5f307ad 0xbc3d045df8bbe 0x55c3ea46418d22) (w 0x5a347c6f50d22 0x1a8e0508695813a 0x22366cc951009 0x1a5469f45ad8b5a))) (q (q (w 0x1c465ab87348d2b 0x1de2391c8f10de9 0x89c00a822d069e 0x18bc18d8723037e) (w 0x6fe07e80e30a2e 0x37c0a686110fa9 0x1bd40df80df8daa 0x1ed20dfc0f701fa)) (q (w 0x1fd435c88b50c2e 0x3dc37a80df037e 0x38c03c807f01fa 0x6fe570854281bf) (w 0x1ccc2c181b91371 0x37e06f81bf1352 0x21d443380b90dcd 0x1b9e4dc87328c2f)))) (q (q (q (w 0x37c30b81b90bc6 0x1d562238ad88e47 0x1fc31784670b52 0x150c439843300f2) (w 0x6fe0df87238e46 0x6fc4d481b90dcd 0x6fe39180df0c2e 0x25e43da46e783e2)) (q (w 0x40c6218431086a 0x2b8400447238dce 0x28e405588728edf 0x150a3bbc08901b2) (w 0xfaa3d4c7331372 0x77411187a90ebe 0x1f1c3d081bf0c2e 0x6fe37387fd0e46))) (q (q (w 0x208a1f5cc410011 0x119423585a90eaa 0x91230bc2810866 0x178c43b84f90156) (w 0x185c439886711a6 0x37c11187a90dce 0x18c5904245837e 0x88c1e987a9048a)) (q (w 0x1c9a06fc1bf01be 0x399c2d388f715b2 0x220c27241bf8502 0x2c0c5f38006848b) (w 0x236230bc8b90dbe 0x185e45c86170c12 0x624246841509e9 0x18240a288c1118a)))))) (q (q (q (q (q (w 0x1b9e0a5809e8313 0x1c8e45c81470312 0x1d7e4608be5000d 0x18243af8b0311b1) (w 0x22e40a381890e46 0xd161a2869e8313 0x19c2391ceab0e91 0x1a5a338c67502a2)) (q (w 0x19c6338816702aa 0x336a3afc33319d9 0x53457a47a9848e 0x1f4e47080088f6b) (w 0x223f9cbfb0de9 0x9cc004442f885e 0x9e613c800884e7 0x222dec5bd0011))) (q (q (w 0x169c00445bf8b7e 0x16a62d480088b4f 0x22280c5010011 0x165428342818502) (w 0x168e2d180088a0f 0x22213c4270011 0x10b4004442b8856 0x10d621a8008885b)) (q (w 0x22219c4330011 0x16ec004427d84fa 0x9fe13f80088b77 0x223fac59511ad) (w 0x1654282484392d6 0x211e4db80088a0b 0x22428c9210011 0x2b24004485f9562)))) (q (q (q (w 0x20c64188008910b 0x2245dca4b0011 0x226400448c991ee 0x203640680089133) (w 0x22465cae70011 0x2c6400448d792fe 0x1c5638a800891bb 0x22470ca950011)) (q (w 0x287c00448f796e6 0x1c9e393800891f3 0x2247ecb7b0011 0x338c0044903982a) (w 0x245e64e8008921b 0x22490cca10011 0x27c4004493599ee 0x25a668280089297))) (q (q (w 0x224b5caf10011 0x35e4004426784ce 0x167e2cf800892f3 0x2242ac8550011) (w 0x26cc004497f93ca 0x260e5d080089303 0x224cacd5d0011 0x2f8400445f78bee)) (q (w 0x26ce52a80089363 0x224dbcb3b0011 0x8d400446518ca2 0x1cce2ca8732846b) (w 0x160a3d6c5950f59 0x165471745838b2a 0xe9e2ca83a693c3 0x224f2ce690011))))) (q (q (q (q (w 0x28ec00449f19cfe 0x284662d800893eb 0x2250cce610011 0x16542a14a1f9cce) (w 0x31606280088a87 0x2221bc4370011 0x21140044a299d2e 0x28c66278008908b)) (q (w 0x2249ec93d0011 0x3a6c0044a399d3e 0xa5e14b80089477 0x22434c8690011) (w 0x16540e149a99352 0x85e2ca82168387 0x223a1c7430011 0x16541e147298e52))) (q (q (w 0x239647280088787 0x2216cc2d90011 0x18c0044a4b9572 0x2956554800880c7) (w 0x222e0c5950b81 0x7e400446b18d62 0x8262ca820883f3 0x22159c2b30011)) (q (w 0x2c34004446f88de 0x28562ca8a1494b3 0x2243bc8770011 0x126c00443d787ae) (w 0x7d60fa80088937 0x22012c0250011 0xaa400448cd919a 0x13be27780088553)))) (q (q (q (w 0x22196c32d0011 0x12bc00446f38de6 0xd661ac8008895f 0x222f9c5f30011) (w 0x249c00449cb9396 0x29966aa8008924f 0x22537cb310011 0x1c7c004486190c2)) (q (w 0x178e2f180088e3f 0x22538cbed0011 0x360c004439f873e 0xd2e1a58008950f) (w 0x222c7c58f0011 0x4dc0044a95996a 0x17862f08008826f 0x1baa0fec1fd0011))) (q (q (w 0x15ac00445958b2a 0x17be2f780088ad7 0x220dfc1bf0011 0x20443f240098312) (w 0x1bae42e875c8313 0x20123f2cb550ed9 0x82445d48119b5e 0xafa42ec0b5174a)) (q (w 0xfaa404c0b51012 0x173c41d87a7004a 0x50c07881930baa 0x1f3400a80b50282) (w 0x2b8c17482dd0356 0x20240dc81b30286 0x1e9a404c0b50f96 0x1f342ea85cf07d6))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c2fc8466953b 0x22d454a80830ba2 0x10c05a8a9d0372 0x2c2a404c80910ba) (w 0x10bc621485d8086 0x45c14d8096953b 0x119c04280cb0892 0x237c14087270866)) (q (w 0x3f42e98085816e 0x88c4968310812f 0x1b2413d8afd0582 0x50c0a2804d1c9a) (w 0x3f404b80b711be 0x45e07f8bd08197 0x4aa14dc145187d 0x1bec35f408f811e))) (q (q (w 0x1b52095c7730ece 0x161a188c7d518c6 0x246211bc589046e 0x174c3a044498056) (w 0x16262368a0a8b0f 0x277248cc4e50e6d 0x122c34d873702be 0x57e35d846d0926)) (q (w 0x14324eec6110e59 0xda44eb415f82be 0x2aa62638ca893af 0x28520afc15f1429) (w 0x2ac62e387450916 0x12dc5588a6b0e6d 0x2b260ac8b469573 0x1b6c55887371572)))) (q (q (q (w 0x54c5b04ab98a86 0x1cdc0ab8b6095a3 0x1cdc0a686da95c3 0x2b8e35d8611009a) (w 0x11361b6844d0741 0x2b8c396814b16c1 0x169427a4ae38d76 0x2c5443945a58932)) (q (w 0x474070883315cb 0x51457180670046 0x1e4426411d8e76 0x6c4396825916e2) (w 0x2b8c0a280d70152 0x4e40d8872c84b3 0x964049810f1926 0x1b401185a5023a))) (q (q (w 0x2b8c0a2873b00ce 0x43e0448ae280cf 0x2c5400385cb0e89 0x1cec08780e11066) (w 0x377208ec3c9028a 0x324a09ccc5f09e2 0x2a40d84259866e 0x17c12c872d0b4b)) (q (w 0x1cec07080d7102a 0x154a02fcae3028a 0x324c39681b101e2 0x19409c805f0126) (w 0x51439d8067023a 0x1e406b405f95c6 0x1cec08e810f047e 0x1262032cae3028a))))) (q (q (q (q (w 0x9644f74067894a 0x43e571814500de 0x1b6c3a385430bbd 0x1cac25887350c16) (w 0xd74725831b0242 0x6c4396810f00a2 0x1f403c80670e6e 0x194571873b0152)) (q (w 0x17c0a280d701c2 0x4b2028cae30112 0xbbc6498b710526 0x2b8c0a2873b05d6) (w 0x6c202fc0d10192 0x8c02f872d187e 0x51439d848d1066 0x82a032c05115c6))) (q (q (w 0x4ec4f78053052a 0x34406482d301e2 0x19e03f85a880a7 0x2ac444380c98102) (w 0x14c0d88609094a 0x34457181450e76 0x14e1b6872d00a2 0x3460e882951655)) (q (w 0x19439d805315c9 0x14c0118ae480a7 0x14e0328ae30e76 0x14c530802100bd) (w 0xe72029c05115c6 0x2b8c02981450152 0x19662f84f480bf 0x18240a2877715c5)))) (q (q (q (w 0x2984396805f0362 0x14c0288ae30042 0x514269842480bf 0x81419d410f95c6) (w 0x17c08785a4823b 0x48a087c0510186 0xbbc5b8812180f2 0x4e60618ae3028a)) (q (w 0x27bc48980d100dd 0x6c403c860918be 0x2b8c0a2873b0152 0x4e4396810f0186) (w 0x5141ce805100be 0x23d2028cae300a6 0x14e5718145096e 0x260c04480c50249))) (q (q (w 0x2c1c39681b10162 0x51439d831b16e2 0x18e202fcae30e8e 0x2882037cae3028a) (w 0x49402fc3a100be 0x2a4044803f01b6 0x2dc439682f30362 0x1cec0d2805300de)) (q (w 0x14e3a28ae3028a 0xfc054805f01b5 0xcdc25b872d0362 0x24c4f78125052a) (w 0x51439d80531656 0x21ca029c74515c6 0x2dc41ae80d508ce 0x6c439680790102)))))) (q (q (q (q (q (w 0x2b8c0a2805301e2 0x1440278057001e 0x1cb41dd81b080a7 0x2b8c0a280530c16) (w 0x4b456c80c880a7 0x33c2a18439092a 0x14c3048a8f09ea 0x1cec02c8057009e)) (q (w 0x1440088ae3028a 0x14e14a82f2809f 0x1ac278807901b5 0x2042d4405f828a) (w 0x150c14e829100df 0x14c02f82051656 0x1824027800f0222 0x14e571861100a2))) (q (q (w 0x2a3c04a80cf00c9 0x174171405f8022 0x1760088a8f0046 0x17409680530249) (w 0x51439d8a8f00be 0x14e028801115c6 0x2dc4396885b0361 0x1440078ae3028a)) (q (w 0xb1202fc053009e 0x1960278ae3028a 0x3041ae805b0241 0x1940d8872d018e) (w 0x2b8c02f814500a6 0x22dc271409580a2 0x954035846707da 0x2ae404080db14c2)))) (q (q (q (w 0x2b240d8872d009e 0x14c39b80650db6 0x2b8c0918095096e 0x19a060c14500be) (w 0x1ac1e283730896 0x51439d8a6104aa 0x634226849e8187 0x48c39d80810186)) (q (w 0xf9a061c14515c6 0x1c7c1b9884b077e 0x3c06080c3018a 0x1cdc36d8ac9009e) (w 0x1940d8872d00be 0x1cec5718afb00a6 0x13e04a80510022 0x8c0108a610741))) (q (q (w 0x2b8c0a2873b009e 0x14c03281b10e5a 0x324c1ae404f812a 0x2b8c0a28093019a) (w 0x16c530835c812b 0x254027812d0042 0x17c03281b10e5a 0x2b8c0a2805100a6)) (q (w 0x19e43088ae0809f 0x13413b4051809e 0x2772027c04f00a2 0x1a6c02686db02a2) (w 0x2b4439b4051809e 0x146027869b00a2 0x14439682cb1125 0x21cc2a180c480a7))))) (q (q (q (q (w 0x196304850c80bf 0x1c34020802300d5 0x19ac1c48679045a 0x1cec27884990586) (w 0x1d1c02686db00a2 0x2560c386110e5a 0x25443a8aad10e5 0x182430687410e56)) (q (w 0x1d1c395861100a6 0x2f402940958c12 0x1be40018621014e 0xd401c88710e5e) (w 0x1b6c028886b103a 0x1cc4304872b009a 0x133438a4003812a 0xc39a806500a7))) (q (q (w 0x33f2001c7470c22 0x14046c84095875e 0x2b6427f82ca8183 0x10cc2d4831b1622) (w 0x1444398281086e 0x19400186090c22 0x1961288e088007 0x1de2061ca67000d)) (q (w 0x5943a940c78cb2 0x1f1a064c7490d7a 0x37fc17c40cd81d2 0x33606686d4819f) (w 0x1db2068c16b1519 0x3461a280d11972 0x43e34881610da9 0x260a088c23d0ed5)))) (q (q (q (w 0x4862b78a1f00f6 0x24ac38641398e76 0xacc1ee802b1932 0xdcc1d583af0e62) (w 0x16a41ba8393088e 0x1e403f846b1302 0x12c41d1865101fe 0x4ee217873b108a)) (q (w 0x14439d810b1231 0x58609d84b708da 0x4e42178a7f0b19 0x26020c6c1611302) (w 0x2ce20d8c16100f2 0x140439883751026 0x4e41d1818d101a 0x82e0b081b11086))) (q (q (w 0x1c3453789e30e55 0x1cdc00186bb17e2 0x6c405b86db0416 0x5844c0809900a2) (w 0xa8a0d8c18d0e62 0x1d1c57d86bb064a 0x203409c850306fa 0x4e609d873b02c2)) (q (w 0x1cac09c85af14c9 0x6c40b08981085e 0x5844c081b10cc2 0x18244394139831a) (w 0x57c268895a8277 0x181c2a1415f8756 0x1a0c6c74102c3 0x1cec2e88543161e))))))) (q (q (q (q (q (q (w 0x6c40af8b2c8363 0x6343a38a090e6a 0x2ac439b805108da 0x63664181aa82bf) (w 0x1cc20d8c5d90e6d 0x1f1a105c0510cbe 0x22dc105423d8b8e 0x8fe50488048417)) (q (w 0x9463ae8c630da1 0x1f1a12cc66d0fa9 0x25dc3bd4277874a 0x171c3f442c391de) (w 0x14544a58609058b 0xc8c3f642d38a1e 0x145428788d685c7 0x1fa40a487dc85e7))) (q (q (w 0x22543048ccb117a 0xb8c28985110a1e 0x6a40d18c130eae 0x18343f082d3034e) (w 0x18244d18ce716fe 0x304c287860d0fc2 0x5260d381a90346 0x1cec30485cd0fd1)) (q (w 0x12341bb41498292 0xb1630382c485a7 0x1cec44a85cf1a99 0x68c288850f0ba6) (w 0x235a171c1a9034e 0xb1628a850f058a 0x381c179c2e305e5 0x1cec65886ca85f3)))) (q (q (q (w 0x248c0a2816514da 0xbcc08482390712 0x1d5c45e82f90fba 0x69c0d481a31826) (w 0xb143f081490f96 0x1aa408686ca85e7 0x304c0b5816514da 0x1f2c0d381a90346)) (q (w 0x70a17cc2f30292 0xc9605982e90926 0x144428a86430bf9 0x69c0d481a31826) (w 0xbe426e82c50fc2 0x1eac3ed8a0f0f2e 0x171c2e885cf0fd2 0x144428a850f1296))) (q (q (w 0x1f8417981490f96 0x26843ed42f9858a 0x42417c873b0bae 0xcac21b86ca85f3) (w 0x1ef445e8c190636 0x1cec2ec87ab126a 0x2a4c17187dd1296 0x144c28a850f05f2)) (q (w 0x69c0d481a31826 0xb143f081490f96 0x182c3f4414985e6 0x52400a873b0b9a) (w 0x68e3048bc68293 0x22fa0d3c5cf0eb1 0xb7c3b641a99a56 0xb0c4778748858b))))) (q (q (q (q (w 0xb7e40f87788587 0x22a2171c0dd06a9 0x2bd43bd42f38cd6 0x212217cc6bf0eda) (w 0xcde0a48461090e 0x1c421c9c07d146d 0x16a21cec6db00a2 0x24c439b43a195b2)) (q (w 0xdce0a48372884b 0x25ea21cc1491065 0x52420244478292 0x11360a48986880b) (w 0x217a230c1491091 0x5240d544878292 0x12560a48b0e8357 0x2bea24cc1491029))) (q (q (w 0x524585449f8292 0x138e0a48b8689a7 0x317a278c1491785 0x524412450d8292) (w 0x14460a48d028a1f 0x260a289c1491a0d 0x52451f45158292 0x16360a48a188aa7)) (q (w 0x3a0a2d2c1491565 0x52449e46218292 0x19660a48a388c73 0x2a3a32fc14919d1) (w 0x5243fd46618292 0x105e0a484168d53 0xa4a365c1491119 0x52439442938292)))) (q (q (q (w 0x1ca60a489da8e1b 0xa239dc14913f1 0x5246f540298292 0x1dde0a4884a8eaf) (w 0x11523cbc14910a5 0x52435544558292 0x1eae0a488268d57 0x2e523dec149138d)) (q (w 0x52415447cb8292 0x17ce0a485f28553 0x11120efc14903bd 0x5241cc44458292) (w 0x17be0a485ee8733 0x19a22b5c1490ad5 0x52441e46698292 0x1f760a4885c8fb7))) (q (q (w 0x17208bc149022d 0x524520405d8292 0x4860a481208fc3 0x632085c1490215) (w 0x182c46d41498292 0x152c3c7418d802a 0x1e323f4c36506c2 0x1fee2e687ed8c0e)) (q (w 0xd841af850b0dc1 0x142628485a8901b 0x367a40ac02b0ad9 0xd843e2481f893e) (w 0x112c2f747c586c6 0x2214567893506e6 0xd7c28545ef8a02 0x1e3a412c77d06c2)))))) (q (q (q (q (q (w 0xd8430687830a62 0x14c2413c78106c6 0x2602298c36306c2 0x2a9c2234833815a) (w 0x21263e28780907b 0x1e323e2c7c50dc1 0x18243c1484b8b92 0xd941b0854a909b)) (q (w 0x152c3c348538f12 0xd841af881290b7 0x217e409878290bb 0x2ab2442c5011c9d) (w 0x14045dd488d8916 0x23be304884a916f 0x1b02489c3ff0899 0x246607180e916c6))) (q (q (w 0x2632498c5310f1d 0x1404090493580f2 0x1e043c7885b127b 0x1e241b283611262) (w 0x17643bf85d30ff6 0x1e3442685d70f0a 0x14044fa47fb8b9a 0x216e3fd872f109b)) (q (w 0x252e42d87e90f0d 0x252e4a5860d0f11 0x23be4a588ef0f09 0x216c3c388530f1d) (w 0x214e3bf85d50f0a 0xd7c1b088ef10bd 0x217642e878290b7 0x168242dc85b0f11)))) (q (q (q (w 0x1b840ac883d11e2 0x20fc4a980e301fe 0x1fec39780150eca 0x214c21788ef0f06) (w 0x1df4012885b0efa 0x1fec397885310b6 0x1e1424a884a907b 0x20f42f783d7075e)) (q (w 0xd645cc484b908a 0x212c429c0250172 0x1b02425c7fb0e5e 0x163407c846d1466) (w 0x1cbc00a87650912 0x12dc47787830ff6 0x172c3f6484b9096 0x1fb6425877f107a))) (q (q (w 0x33b22b9c5730e2d 0x158e2b985631cc6 0x8a2298c5310f05 0x1fb44134573849a) (w 0x209e692890c8e2f 0xd7c031860910bd 0x1cbc38b878906c2 0x15d40fc483d8ff6)) (q (w 0x20f42e5878c9097 0xd8c1b0884a907b 0x1fb43c087fb0e5e 0x1cbc41e877f0172) (w 0xf8c616483d8ff6 0x1ecc4d981730356 0x212e28082350372 0x1b8443581550cfd))))) (q (q (q (q (w 0x24ac54a802b0082 0x543b281b91096 0x20f43a587ed0f02 0x17543c287fb0e5e) (w 0xd845c6484b8efe 0xd9641e874b06ca 0xdcc42dc27f1191 0x1c6c5298173075a)) (q (w 0xd943c385011366 0x17543c2884b0e26 0x1cbc3bf85cb0f1a 0x21220b9c77d0ff6) (w 0xd9641e874b0fda 0x10c13f846f1349 0x1cbc1b286e10176 0x21260b9877d0ff6))) (q (q (w 0xd8c1b085751101 0x1fb43c087fb0e5e 0x1e043e2884902e6 0x5ce41e874b0fda) (w 0x15d638b878910ba 0x1d2c3f689190f01 0x15d41b286e1107a 0x1e041b183610956)) (q (w 0xd7c0b9861d0fda 0x11b41a0417386c2 0x5c433f83f509d2 0x1cbc05d813d028a) (w 0x1e221a0c0f10ff6 0x2ab4236860709b6 0x173c2e387850f1a 0x5140b983410efa)))) (q (q (q (w 0x3c409e81710cfe 0xd063fd872f0176 0x1e0c1a085d10efd 0x204c3c4434182e6) (w 0x1df41b0835f0c0e 0xd962e8817286c7 0xd8e2e383630f19 0x27a2255c1730f06)) (q (w 0x173c3c284ab0106 0xd943bf80bb02e6 0x19fa255c7fb0e5e 0x22d422287131032) (w 0xae416080150eca 0x15d63fd872f0176 0x15d430ec5cf0f09 0x1dfc255836302e6))) (q (q (w 0x1b040b2817306ca 0x1cbc00a87650682 0x22d21a0c7830ff6 0x18740b94363816a) (w 0x15d61a087c48957 0x5cc2e8845d0efd 0x18762ba87810956 0x26403e89c112a5)) (q (w 0xd0437081590c3a 0x1fec39780150eca 0x1d2c2ba87810f06 0x15d61a086e1104a) (w 0x228a30ec3411019 0x115224ccaad0932 0x345c57e8a49120e 0xec43fd872f12a6)))))))) (q (q (q (q (q (q (q (w 0x15d430e877d0206 0x15d449887808aeb 0x5645f845758f06 0x543b283410dc2) (w 0x18763c187fb0e5e 0x1e02298c5310f1d 0x18743be853117b6 0x1e32298c5750132)) (q (w 0x1e2429b85758b8e 0x141c25587870fd2 0xd943bf453782e6 0x1b8441285310a6e) (w 0x2e429043658682 0x6e45db8aad178a 0x1e245ae867e8a43 0xf74409802f0056))) (q (q (w 0x1e343bf85210efa 0xd841af85c70ba2 0xd04370878302e6 0x1c4c3fd872f0372) (w 0x11821a0c4ab06ca 0xd7e1bf8aad0906 0xd040b986090ae9 0xd060818a3c82e7)) (q (w 0x2c6c2ae822307d1 0xdac47088d70766 0x18242a2833f06d2 0x13b441881cf0c1a) (w 0x245a0e7c5011756 0x2a1c0f9827f034a 0x13b40e781b90a02 0x2c6c46b41a58c12)))) (q (q (q (w 0x6943e983c10ae2 0x20c40e7885b0c12 0xdec1d941a58a02 0x14041e089b706e6) (w 0x67c53e41cf834a 0x18342bf8d13044e 0x1f4c13f83b307c6 0xdac0d283c1136e)) (q (w 0x182428081cf1192 0xdec1d68372839f 0x121c2198380867f 0x29cc1b483618c12) (w 0x22640d28501067e 0x6ac0a48b5e867f 0x9fc13c8c6103e6 0x18341f182810c12))) (q (q (w 0xdac1b688c914e6 0x6942808899067e 0x18344704149839e 0x5242ab836d03e7) (w 0xd840d2433f839e 0xda40f941a5867e 0x7ce0e781490aae 0x6ec0d086090b89)) (q (w 0xdcc1118a2f150e 0x694355850111ae 0x73c0a4855703e6 0x14fc2e241bb867e) (w 0x1c3465d43618342 0x6ec46b852906c2 0x7cc1b981a515fe 0x73c0a48203067e))))) (q (q (q (q (w 0x5cc67d41498a02 0x6ee0da8572834b 0x1dea0e7c75f0c71 0x4ae1e985470256) (w 0x7ce4f3820504bd 0x6840cf80f70675 0x8c1b4821303e6 0x62c555860d0316)) (q (w 0x2e4271418b8046 0x143427a42038862 0xcfe0a88bf284bf 0x2b521b0c6110ef5) (w 0x2ca40d543659106 0xece0f883b7185e 0x210a1e0c43308cd 0x10a404643dd8762))) (q (q (w 0x135c2208512811b 0x19f40a786de87c7 0x2c020a7c6710d3e 0x17640034441920a) (w 0x117605c845c8957 0x2d40788211188d 0x5441b087d689af 0x11321b0c6f702a6)) (q (w 0x13b621783d712ea 0x121a289c15d127d 0x121e280843310c2 0x163a290c42708cd) (w 0x121e24383c10866 0xd2a298c4930d5d 0x10d4621434b8a02 0x15161618b068a6f)))) (q (q (q (w 0xeca2abc2e71271 0x299c500802b01c6 0x15c65b389708abb 0x15ce3e886110ee9) (w 0x15d637881590d01 0x15d62ba84931c2d 0x4242ba80fd0109 0x36a2bac7750fa2)) (q (w 0x12340c38c7b03ae 0x7bc31741878112 0xf0c02341d7866a 0x22d408443c3876e) (w 0x1ae455d87410aff 0x1b442bb865b1912 0x3fc37880bd0eba 0x3e4071810300fe))) (q (q (w 0x1dd43758d66817b 0x163e50087b08aef 0x9a436886cd0de1 0x3fc08180f90eba) (w 0x37dc18242698e82 0x1bac3ae80e30de6 0x187608480f90206 0x1ec405e853108cd)) (q (w 0x20403c85d11b0a 0x3e407f87750662 0x84c4d2461d8c3a 0xae416089fc8cb7) (w 0x1fc03c80150eea 0x1b44081875d0de2 0x19c662e80f901fe 0x1bc4198814d0ae5)))))) (q (q (q (q (q (w 0x14c44c043318da2 0x176470b87b1017a 0x3e4198867100f2 0x174c00a874101fe) (w 0x260205ec0150e82 0x176470b87b10926 0x9a43a085770d5e 0x1e405e861d116a)) (q (w 0x19c4378810300fe 0x42205ec0ff01f2 0xc8c18288eb1bee 0xdcc402837b0a7a) (w 0x391428083b50896 0x263425a84b10b52 0x10d413f858d13ea 0x543ba875d017a))) (q (q (w 0x80e10187b084d3 0x2f43a082690ba2 0x14043ed83b484d3 0xed60908843131a) (w 0x174c70b87b1086a 0x2f413482a10bb2 0x31746e5858c84d3 0x1c52298c0bd19a2)) (q (w 0x201419185af0546 0x1dd421a827f0b52 0x1c5229ec75d002a 0x385c2ec87b10ad6) (w 0x15ce298853d0e82 0x174c2e882030e81 0x9a45fc85730407 0x9a60978531017a)))) (q (q (q (w 0x80e29880bd0405 0x1f6a2b9c2af0cc9 0x17643d88a9d131a 0x14042b987411c2e) (w 0x80c14084350b5a 0x1ec22b9c531017a 0x4a62ec81291476 0x3914318879f03f9)) (q (w 0x22ec13f858d016a 0x10d40948741002a 0x9a4378875d017a 0xcc2134c2030ae6) (w 0x5142b98e0d0a7a 0x1ec2134c20304d2 0x1d0470b85d9076a 0x14c4101843504d2))) (q (q (w 0x182c3ba40bd817a 0x9a64c985a88407 0x299a198cdfb09c9 0x36721dac6f11576) (w 0x334c3e545319576 0xbbc1758e1a8a7b 0x15de31886828ae7 0x1d0430ec5d90f61)) (q (w 0x19fe2498a3a8ce3 0x1a0609783cb0ba6 0x1dd2360c7410ce2 0x2f442c86d116fa) (w 0x395410b86828d9b 0x85e3e886cd0912 0x2f43e888590661 0x9ec21082508663))))) (q (q (q (q (w 0x1ec4198863104fe 0x2a40bc87c3042e 0x1f446da8a91028a 0x5e605e86c10b02) (w 0x21640bc8a7509cd 0x36d40a281770fa2 0x2f43608a910b02 0x21640b2824482f3)) (q (w 0x200c00a87750da2 0x1f441698e44842f 0x3c403f8631042e 0x2a405e81790102) (w 0x5e62ec87408153 0x2a52054c0a90d81 0x2dc24342178372 0x216472384e4848b))) (q (q (w 0xb4e0b881ae84a3 0x372a198c2c10c4d 0xcc434645818fba 0x372c4f484451492) (w 0x543ba85810212 0xcc605486af0b0e 0x9fc2d48a711ac5 0x16062198a3b1176)) (q (w 0xcc421989e918ba 0x1f445038a088663 0x1f0c6588175028a 0x1b422c3c0a9017a) (w 0x201416085870a26 0x543ba85d11176 0xcc43d880a90d5e 0xcc619887b102f2)))) (q (q (q (w 0x9463e88a0704a1 0xcc405a80b70ce1 0x144e2e981288663 0x174c3d8829b0251) (w 0x85c1f541298bb2 0x16ac5a04587816a 0x135c2c38dcb0372 0x5140948741016a)) (q (w 0x5c40ba8a750fa2 0x1f4453a8b2f0662 0x1abc0a2817102ea 0x1d0465883310152) (w 0x57442041298252 0x5405a87750dd6 0x3a417e80a90d5e 0x2f43e181290da2))) (q (q (w 0x385c21989ce81d3 0x2dc198c7410ba6 0x3a43a0861d01d2 0x1f4472385128b0f) (w 0x4a407487410b0e 0x25c3ae40e98152 0x3f46f3409781d2 0xb041a680e90eba)) (q (w 0x25c3a08e4d0d92 0x3a43ae88df028a 0x29e4708823e812f 0x281c2e8828104a2) (w 0x1f0c3e880970f62 0x1d7407e80a9017a 0x1824722409781d2 0x122c15b40a9812e))))))) (q (q (q (q (w 0xcc40a1817f1b0a 0x2dc06588df010a 0x3a43ae80fd0152 0x182470b4085812e) (w 0x123423340978542 0x1b402e806a8153 0x16a2014c40d0052 0x10cc2448a111cfa)) (q (w 0x1824722860904fe 0x1d7202ec0970e82 0x361402e406d932e 0xe5c58e405d8c12) (w 0x4e63d81870026 0x5646e44097815a 0x2ac13f863081d3 0x1f4413f85768253))) (q (q (w 0x20420a1c0ab00ba 0x1dd40ac8251817a 0x1f4404286f1002a 0xade244846d00ba) (w 0x1abc15b89af0f61 0x1bc400a87750286 0x5641014143810a 0x1d0402e87d10b1e)) (q (w 0x80e04286f10286 0x38403e807b04d1 0x614044800f10de 0x55c500407d8342) (w 0x28844c240e18d1a 0x35b403c886f01b6 0x386c13c829f0b7e 0x224070807d03be)))) (w 0x80c33786d1030a 0x2f43e1805d0fa2 0x1bc43d881430e82 0x7d810a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123707273224246),(3,1753174),(4,864778000343646241),(5,1012658830855564870146263875615),(9,557138307605500927637458174096),(10,1581239),(11,123709487775768),(12,1121524415823536303),(13,1121523315976298665),(14,6899870500373311791134),(15,58034269075629479643529248),(18,1053960524197716082),(20,68009715026031669142495374),(38,12215115830),(39,100065826226209),(40,12214255649),(41,123709756252274),(46,16107970672),(47,1117014218254172342),(49,102816619053134),(50,1117025211222769719),(51,134154512719986),(52,69521278372114502424944672),(54,594267438519785069531676008473),(55,134152365236338),(62,4868308201550675017433236126957594),(66,16107430000),(67,36574175444396339576037408),(69,4381475899887696226134034681634966),(70,7933059316282608001174),(71,8117414168678488031372),(74,8670960626971792859293),(75,68010047315124624955744400),(79,1277980),(80,963870386419859479),(84,1013428127752462486),(94,16107921520),(96,8855495628299160641650),(97,963800558974787598),(98,995415378846400626),(99,9150593972439249518625),(100,8265006138415385100321),(101,118210050777247),(102,9150566931048664883227),(103,65892287042749350055206967),(104,1008911880117485601),(110,15435522103),(111,1116995523670302840),(115,8043618172539943247899),(116,37782510941182860571664415),(130,8855419042361449373723),(132,1425454),(133,1013431426891849943),(134,968376734893449369),(135,9150287701274698194977),(136,65893541200650740385185806),(137,6936818032816577257612),(138,864778000343892001),(139,1040451924875534486),(140,8265006138415116664865),(141,72543149586752627638919200),(142,864795044787683505),(143,8265069192108703334433),(144,124259512541298),(148,136901479833714),(149,58034195207588390975832123),(155,581901339631721300074712416320),(156,986406528108871734),(157,15101247670),(159,8855446047466539458593),(161,1080964523534188570),(163,864778000343957537),(164,1058472921126355058),(167,864778000075456545),(175,119309226369078),(176,16174727283),(177,1008911880117420065),(180,1008911879848984609),(185,67),(188,131953610063959),(190,136353804320784),(192,16644300855),(195,8302003200008452776086),(196,7084333429812051099662),(197,37389000026608583168143160737224859695),(198,15033966688),(202,10847144912192706764806),(203,264949393987766175309473579014),(204,1013429227600052344),(205,9150593972440189042721),(206,14905419600110310195234),(209,8301746485477669019678),(210,15089589791725851959306),(211,126456320385082),(212,614088989542040300900630102042),(213,12081004712),(215,788217906391629969),(216,123157516910679),(221,1085494515534733454),(222,1117010367413059752),(223,136354609979506),(224,16949685328359529442341665865445228578),(225,616564265231618840321659682931),(226,1621353596187115559),(228,127005874454574),(230,8523413693231168676015),(231,562081301574764766021884788850),(233,62569475050789542951002254),(234,1040455770481967273),(235,129205167038621),(236,9150666051479267647654),(239,106115557032093),(240,1823994135250550790),(243,69823399137573463825432678),(244,15436791990),(249,326705636228948679571119993354664251891852),(250,70729097265501268822294642),(252,842273745968218226),(253,9150666051479267631279),(254,63475689912756135013843058),(256,113811198836895),(257,9187559530273321123866),(259,1085494515534741673),(260,126458870521952),(261,74962256262186367517638710),(263,75264229494199290384801945),(264,100615985537169),(266,4612122917624323768337),(267,1040432130981879922),(271,1013431425616298014),(272,100615985537177),(280,4612231004564197179424),(282,9187537021625127215218),(283,2434168959531839468935591106019362),(285,4612194984014454841361),(286,136354072518746),(287,8854941611871271845920),(288,508942496047759407),(289,914292853273387022),(290,1058472920454783090),(292,66499000234647929617866794),(296,1080925489730355232),(299,72845455256526777952116878),(300,1117015867520909405),(301,8892371075658583056529),(302,37782289463144991911313439),(303,8302025743848803926161),(304,120411020517559),(305,117660630065216),(307,74962034734607802572284018),(309,1378164161762459699),(310,127005942538286),(311,414381199000330269),(312,1058472918306521134),(313,100617462112370),(315,9150566911256583331915),(316,12148170866),(318,102816619585650),(319,12282388594),(320,12550824050),(322,914281307998478367),(323,508942496047685664),(325,72542633375179229123436558),(326,113813212414094),(329,4482848325663525781442146834940040),(331,1053945128820097138),(333,118208171581473),(337,121504424427580),(338,2914842299064660647967),(340,8892371096552592826482),(341,127005874397230),(342,1753209),(343,1080966727188471920),(344,990890335050899596),(345,70730241089731879131857010),(346,72544183090809514660061227),(350,8597025012095827361942),(353,105565599793213),(354,74961665822190993291083808),(357,1116998272919207993),(359,136354878718048),(361,788217356501598353),(363,614054529363309102598229131288),(364,56524071293057989585592434),(367,614084153027105094344618287126),(368,126456119107681),(369,126456320933943),(374,75264635128894884081279129),(376,1080969475833340048),(377,9150548866618282606624),(378,1116998273120780440),(379,8043618185727237677083),(380,8265006121917610459168),(383,6419876808651683659807),(384,833234654902837280),(387,1085494518957351078),(389,544988887400505376),(392,74961665660079549385949243),(402,9187523502030688821363),(406,869297544567799922),(407,123705662242846),(411,8006855315719552426126),(414,8670987639217533354032),(415,2914878327861612371993),(416,1058466321506164911),(418,1008911879848075288),(419,4612194984015260246045),(420,56826044448500371395133588),(421,1117021915708088434),(425,123615100291544634567647238),(426,126456320933946),(428,1040449723704721522),(429,788217356233130129),(431,1040455223410811022),(432,86869740363801),(433,1040432131183337631),(434,63474140097987828366565408),(435,14794739153262386675778),(439,1080992568462647392),(440,15436529788),(441,14228750536),(443,972895731106177177),(450,65289410557456870878118033),(451,12952461342),(452,4612194960923368480800),(453,136354475810912),(454,136901412257846),(457,972895730905194647),(458,113810192195729),(460,1058466323519627468),(461,508966136822898705),(462,8043618185734217187350),(463,1022437526366052466),(464,9150539939142346096754),(467,136353267212366),(468,1080993118353580239),(473,1058448728514576526),(474,594273484366368263637007982624),(475,1058448728514699406),(477,87971601817753),(478,680075981473701917),(480,118761685434482),(481,581897712522198554209873543283),(485,16643448862),(486,37783101309056311812956207),(487,539799890179962280573300899872),(491,990912329042026610),(494,8670956121173276180594),(495,119861063303371),(496,126458871070816),(497,8265136760400725508246),(501,1035946125620854898),(507,508950193568604177),(508,851246856536596505),(511,1058469621383405766),(512,15436882102),(514,123709286916303),(515,1085494517682487497),(517,436879402505289753),(521,55310754594347282367463447),(522,7933041304633146048545),(523,132505379938449),(525,1008923428546789520),(526,74961665925842512922214550),(529,1522279351986061395),(530,8265123229802110042144),(531,118211795902578),(533,120410819158130),(534,14295916658),(535,120410953375858),(537,14430134386),(538,14698569842),(539,103366643654770),(540,119311441690777),(544,67707889381459041935024160),(545,963836847220981792),(546,8523364149783822516369),(547,995413729243439254),(548,113812741693455),(550,123709622509772),(551,6825858310556631916575),(552,73752592536779443454320793),(554,842274846687944858),(557,12282405017),(558,1040451924875927735),(560,977397681265098894),(567,1040449725315604594),(568,123314123386405015691821122),(571,1117015867252736089),(572,8523219982912391184416),(573,4462667441652123926058495919726737),(574,118209849516213),(576,2434136767347830231678982132613144),(579,1058472920454709362),(580,118761685704818),(583,87415134281760),(586,136903762043084),(588,1040453024387555530),(589,8154429267762761384050),(590,9150666051479267893455),(591,121510733349021),(594,8301958157414907936913),(596,74962034432816043828830234),(597,1753143),(598,87421241901089),(599,9003060573691461648498),(601,66196141946244982651985978),(607,436899196600541213),(617,1040449725315334286),(619,927842140230508701),(620,1121523314097250473),(621,508960090112655377),(622,977343248056573984),(625,8523382168583801094294),(629,563016478237302816),(630,8670983145520625279090),(631,869297544567668850),(632,977399330801049742),(633,117269494288334069109948482),(636,127005942538415),(637,34156102363165156679475231),(638,8855486620552029077654),(639,14430150809),(640,129208120270962),(641,15705358563),(642,15436898419),(643,15705333875),(644,9150580471538992431218),(645,355825057190502431),(646,123709286916241),(647,132505379938511),(648,6899906535768945041562),(650,986406526230118514),(652,544988886527975456),(656,972895731307430002),(659,1080990919330308294),(661,85214298890254),(664,4868288391184540946464508590948383),(666,13282196222757367775272),(667,1053962723153625202),(670,581898014790398278840720031775),(672,123707340349597),(673,16644489331),(674,58035302232927889806745692),(677,563012083009732682),(679,486447588594638895),(681,986399382491603098),(683,136901480013993),(685,100615985537057),(686,71031291772820798623186975),(687,8670987641972487217325),(689,72846451511323793389117610),(693,75264155662188648540119154),(694,292764214429425678),(695,1017933926738837618),(696,70730683825120790693068942),(697,8855306451825036828784),(698,326708295029798158813925368783510587703375),(700,4612194960922563051549),(701,131957302050988),(702,130307833036989),(703,1040432131183132718),(704,118209782210674),(705,16644882547),(706,508966138030923808),(708,121510598287392),(710,986406528176308338),(712,4464548950738848653329),(714,991347),(715,118761685950647),(717,968380033428308121),(718,70730646931632093517963423),(719,1121511768487010418),(720,1058466322915647630),(721,124808731189362),(722,8670956116774760267930),(723,134155586650226),(724,134154512908402),(725,116010759012502),(726,124258908258418),(728,14942159963120948469775),(730,127008090284233),(731,1022428724232855659),(732,1010196854678518973768973959200),(733,136905641074802),(734,136905640812658),(735,134704470073458),(736,136355885293683),(737,747675611052908593),(738,136355885252788),(749,15053083658781287170102),(751,37783138157505163148353567),(752,8671010163818981802098),(753,1040432130981847154),(754,70730683775565250262589585),(755,360331405596942367),(756,309521583406471128460841713695),(757,544971293066526745),(759,8892389116448727556210),(760,1040455772025569327),(761,1058472920589369458),(762,58034047696689494684598304),(763,1058466321506164850),(767,132501755133982),(778,1751936541212622854),(779,864778000343236641),(780,14315123789751604543522),(781,1842008533760032774),(783,15089887040847405711394),(784,8302021240799134081227),(785,3318039),(786,3318043),(788,66196436616743308373516302),(789,14757935753601934344246),(790,14905509706191610757174),(791,12617998506),(792,1121496924475826326),(793,3350823),(794,4612231017210392879163),(795,122408351372412926619615298),(796,6936818041063652671602),(798,136354475982944),(799,436892596644823057),(800,9150512881256066441231),(801,833228057832972320),(802,58034268782876258719711246),(803,14942313105852063088706),(804,74960485185573310121115678),(805,15052993570294320398402),(806,136352327458880),(807,102816283836477),(808,120960977428594),(810,680093575471693855),(811,1053962173465280654),(812,69823546729544850863652978),(813,1035928531555762223),(815,1013431426757615773),(816,123709890822301),(817,1058459725644046478),(818,1053945129088696474),(819,8523229028602338467990),(820,1040455223813529757),(821,562985691509030944),(822,1117012562409168989),(823,3579078225698190778397),(827,69823841746828046554751146),(831,1121514515386802290),(832,118208171548727),(833,136355549470817),(839,9150593953747551846433),(842,1013393482733314071),(844,1058460275534569670),(849,68008792679818029053501463),(852,8892389088408227872910),(853,1067469673812541582),(856,53801811172329814988398618),(860,127008023109787),(865,74960263545351978336100366),(866,62871780463769990797197343),(868,968376736504078400),(869,9187518998432672465041),(873,842256147808714784),(876,126458199785502),(882,8486484176285388226592),(883,85766269313055),(889,129208119681138),(893,4612167953620597694493),(896,539769061058762446553242501160),(899,131955757572208),(902,1121520563573293170),(903,72544220164525770350887084),(904,65893320177477531117805590),(906,120960977182834),(908,9150666051479267909830),(909,1121523315976560841),(910,74962034730104752700743831),(911,968391028141899890),(912,4612231007314721300512),(913,72544183234994530919088192),(914,8671005645374336917646),(915,103366643630194),(916,103916399558813),(921,16644751475),(925,995414828620832910),(929,1121511768352768114),(935,9150593984536695742522),(938,136355885293757),(939,98967926169768),(951,102815746965618),(955,116562259992721),(965,4169401057656271274009),(968,8043600154838469697559),(971,72844680538322124993282214),(975,1121496924475957398),(978,65894058065308205329940511),(980,1085496714558021798),(981,132503232192687),(982,15436791923),(985,1040455772025577647),(986,563003285104222237),(990,8523382166934332252302),(1005,1121523315238363340),(1008,7933018773990558343304),(1009,3948013104425213583391),(1010,72543814183016161840848928),(1015,128658296979562),(1016,8043618171432110120974),(1017,9150296712870456139806),(1018,136352327688256),(1024,72544183262030423676387342),(1027,941311152100073542),(1028,9187487455640946991200),(1031,6899884008966661201934),(1034,644050484533125145),(1035,544751652587908354480348020884),(1037,9150621011629736509529),(1038,409860003831472150),(1039,8080574727575089422484),(1040,1080969473349263407),(1041,12617998487),(1043,614074783593735162487037575282),(1044,981886981669904411),(1045,8707921672962785812686),(1046,8264979067335235330075),(1047,12550840477),(1048,1058473471284658290),(1049,986407080079597682),(1050,9150512907648506642489),(1051,436897547735801887),(1052,8855473062466563088465),(1053,1058442131310518414),(1055,1058466873409683663),(1058,990912328974811250),(1059,1017933926604423282),(1062,1058472920723415154),(1063,7084387473003217420304),(1064,842273746773524594),(1065,1053962723757842546),(1066,842274297670189170),(1067,508942495779250208),(1073,72542633564358456723636254),(1074,34155069282441135797829663),(1075,16644882646),(1076,120960977199218),(1077,409860003831472142),(1078,3579078213603831308302),(1079,6789108968389319205000),(1080,16644489303),(1081,16644751542),(1082,16644882614),(1083,8523287577596651708530),(1084,481917598943272974),(1085,1008911880251637793),(1086,1013423728900579470),(1087,1013406134097330321),(1088,968374535870169230),(1090,71032915284523648158122098),(1091,136355885252793),(1092,508942495175229478),(1093,8634058129426230091926),(1094,1121523315909517519),(1095,644044985431482393),(1096,436879402505281550),(1097,562985691509096480),(1098,1044962122311065775),(1099,968361891486441614),(1101,614074480144479855103802032160),(1102,995357646566055968),(1103,86322065391674),(1104,1053962166686457949),(1105,1040449725382910154),(1106,126456052187152),(1107,103916131229862),(1108,16644751484),(1109,136353267761230),(1110,117660630564928),(1111,117659959279646),(1112,3357663238224448061471),(1113,14362787964),(1114,1040432131183337622),(1115,71032915266509249380204658),(1116,1008911880251736097),(1117,101167351980146),(1118,98967590600828),(1119,136353804664890),(1120,136353804435486),(1121,123709622239385),(1122,136351656951838),(1123,103366643785774),(1124,124259109585010),(1125,73752592550288586625744955),(1126,124259243876466),(1127,120411020517526),(1128,510089329237113153976527224864),(1129,1040434330542137494),(1130,932341340804694166),(1132,136352328237120),(1133,136354475720800),(1134,120410080764018),(1135,118210050654367),(1137,120410952958111),(1138,1058472920119394418),(1139,968388282987126926),(1140,1085494517078286505),(1141,1044962120432017583),(1142,1040432130981970062),(1144,78617229123610),(1145,3948040130970779901969),(1146,8117288054694580789388),(1147,1121520564580032626),(1148,124259512311922),(1149,4612194978517702271008),(1150,134153036587122),(1151,102816686727321),(1152,72543814295617704243101838),(1153,1117016964818419826),(1154,123159933321309),(1156,562985691307573277),(1157,62266542601553249636319264),(1158,9150602976892477169778),(1159,126458468417626),(1160,128657223237738),(1161,8670983143871089336518),(1162,563013732679901276),(1163,1117016964482875506),(1165,102816753819802),(1166,481917598876090382),(1167,292764215570333719),(1168,71032952232058840738758770),(1169,37782879758955350617096239),(1170,55616786528941771532173456),(1171,8670956108524597166144),(1172,563012083009683516),(1173,1053944579131490446),(1174,103908211359776),(1175,97311141593120),(1177,9150639005139001606187),(1178,120410617782423),(1179,8855148803294063091727),(1181,16644882556),(1182,1058472920723677298),(1183,292766415130460189),(1184,508966136890007599),(1185,1053962167894270027),(1186,23878683261842879380979743),(1187,1008911880251703329),(1188,118761685950623),(1190,103915594293390),(1191,96218677321870),(1192,355820107844632593),(1193,1058466323049865370),(1194,7416487435123968778406),(1195,1080943079768596527),(1196,129207382008015),(1197,14765744330),(1198,846779546632380594),(1199,508950193568473105),(1200,1035946125889749142),(1201,972895730905194646),(1202,1013428127551529110),(1203,118210788810902),(1204,846779546565165170),(1205,842274297670320242),(1206,563012083009585200),(1207,1013429223841546390),(1209,4612194984014522097711),(1212,1098993770350174322),(1214,977349845126225949),(1215,8338770595064497520754),(1216,986407080079573106),(1220,118761685475478),(1221,1116998273120706712),(1222,120410617782426),(1223,1013423729169260689),(1224,7084387452663326171179),(1225,136355885293748),(1226,1017916332539568242),(1228,123314123386405014953541657),(1229,972895727750733974),(1230,124801818386506),(1231,539798076791232858629538791456),(1235,1035928531287408799),(1236,842273747041992818),(1237,8375384821547146109007),(1238,539799891175865763279543730207),(1240,16375799922),(1242,391232578355881277534075486238),(1243,1058472919582457970),(1244,118210050842790),(1245,123707608785049),(1246,106115422871725),(1247,6715263390866586460175),(1248,85214298890262),(1249,136349642842136),(1250,8264573726324194410528),(1252,539798077787411095000730517536),(1253,1040449725315407986),(1254,127007620407462),(1256,8634067138824709456076),(1257,508960089509019662),(1258,8855301933380122583070),(1259,1117015867454496920),(1260,414381198463688735),(1263,134702725243050),(1264,126457662562382),(1266,9150580471538589622386),(1268,1040449725517127830),(1269,563003285842771994),(1270,1013413832088191132),(1271,56825306493165181198278796),(1272,124259243843698),(1273,986376289995956366),(1274,124259512279154),(1275,896278454763905098),(1277,8855401009271242760281),(1279,355801964828868625),(1280,391843406298734618),(1281,1085494518957400233),(1282,117660630016064),(1284,563003285842886688),(1285,121502545149984),(1286,7932928700348474990728),(1287,1044962122311327951),(1289,563003285641101341),(1290,1753203),(1291,896275155826376783),(1293,9150296712871999447073),(1294,118761685926067),(1295,15167873138),(1297,1080969472007086127),(1298,78617229123606),(1299,1008926173902381086),(1300,8634067138824910782578),(1301,562999985160208413),(1302,118209782366374),(1303,8670987641972487307438),(1304,846779546565058674),(1306,8855419053355559501905),(1310,1058448729051619482),(1313,770141927713792017),(1314,4169450602749730758703),(1315,1035946124346056878),(1316,14161477815),(1317,846779546565034098),(1318,8265069192108837552161),(1319,8634085138375918829601),(1320,8043645160598039691296),(1322,9187518983037898793074),(1323,96217938993297),(1324,1121520566325100658),(1325,3948013091778883608607),(1326,247715573772009497),(1327,1022385842474016842),(1329,58035154667997338966163470),(1330,134154512687218),(1331,391843406298734606),(1332,563003285842821152),(1333,119303521927200),(1335,1058448728514576498),(1336,136903627563122),(1338,1080987069696835665),(1339,8670983144970466771151),(1340,869297544366366874),(1341,4169256924873861890073),(1344,981897974974750798),(1345,927827290380312637),(1346,123617277192009961460531234),(1347,124257364795506),(1348,4612167953620597465117),(1349,292759816382890001),(1352,100616052662426),(1354,100616455315570),(1355,72543592795042589885022240),(1356,824246703410585742),(1357,70730425570698809547391072),(1358,8634062633025789968498),(1359,554659404363592176053975769105),(1360,563013731203112989),(1361,932333094467453073),(1362,9150593986731289804832),(1363,83015275634714),(1364,4612231017210728374301),(1365,990895282853224588),(1366,127008090284239),(1367,510086307918688286936800813088),(1370,7969961796231957798986),(1371,126456722808896),(1373,8855364983772758269967),(1374,118761685827735),(1375,14497276102),(1376,1085494518957662409),(1377,554655170651310261786093281305),(1378,120960977617053),(1379,1121523315976626377),(1381,824258249557745814),(1382,972895730301067417),(1385,127008761258150),(1386,508960090113040416),(1387,101709188136992),(1388,136355885252797),(1389,8855491084563197567006),(1390,120960977658043),(1391,136350045986846),(1398,977349845126438944),(1399,83015275634702),(1401,7933045805483725889684),(1402,563003285104230429),(1403,120960977658013),(1404,136903627759817),(1406,102816619479190),(1407,1085496717980852429),(1408,508960090381475872),(1410,8486367051903113371681),(1411,563016481593065532),(1417,122105197422654854925770786),(1419,119303521828896),(1423,819708464737247286),(1424,136353335009462),(1425,3579060207453001220110),(1426,4612231007314720849945),(1427,66498484090637877469454481),(1428,102816485294234),(1433,65892065542198983366279192),(1434,15436529779),(1435,16175120566),(1438,1116992773347090489),(1439,72544183180907899177934896),(1440,7933045790086737297440),(1441,1058448728716075162),(1442,123707272855606),(1444,72846340961464289745772680),(1445,136349106462736),(1446,69517404051404735983771680),(1447,1058449279075868826),(1448,4611978784841914384401),(1449,4612122903329330552849),(1452,563003285641371677),(1453,124807925784691),(1454,1085463728604979342),(1456,12214255646),(1458,3579060206901097914393),(1460,436897547668422673),(1461,43525498763053723174567952),(1462,8670987648019868508330),(1463,8670987648019868377263),(1466,1040428282691272873),(1467,529893348768790941153716600863),(1468,103916131229846),(1471,95665095450673),(1472,120410617757847),(1473,711654512695975969),(1474,486447590205251631),(1476,91812442529806),(1477,4612194984015662948369),(1480,864795044317896860),(1483,8855365002463449587776),(1484,1035948325248549047),(1487,74961665934849711506137249),(1489,4612194960923368357905),(1490,1040432681274695830),(1491,100615985512590),(1492,8855274878243026100282),(1495,1884353),(1496,292766414593564689),(1498,111607611670570),(1499,1040455773166624934),(1500,126457663111246),(1502,7084391996402779259034),(1506,1044962121573064870),(1507,9150296712868308394014),(1508,4169256927072885145629),(1510,563012083009536042),(1511,8855495625550381531290),(1513,508942495175229454),(1514,74961333740315296645193758),(1515,508963937866752047),(1516,55315034689386229911437448),(1517,129207314800791),(1518,96768164479022),(1519,12349530278),(1521,136354878406714),(1525,824245603696648223),(1528,355810211233259542),(1529,2914833287466285522969),(1530,65893541281724880130670624),(1532,8855274911783164182555),(1534,119861130215514),(1535,7600923336362504347663),(1536,554644290319046350903282720827),(1547,4612231017210728382493),(1548,4612194984015663161404),(1550,1116998273120755879),(1553,100616455323807),(1554,4612167956919938048026),(1556,102816753819818),(1561,7600567523956274872380),(1562,1013397337601654926),(1565,9150566928848098377817),(1567,118208238706845),(1569,1053962723422486682),(1570,9187519004480523329721),(1573,8523364137141049614495),(1574,4612194978517701885969),(1582,131956831862896),(1587,1053944579802652841),(1588,69822218379288215059660832),(1590,131957033476281),(1591,981871586695684126),(1596,114910240571529),(1597,7969961801733878521992),(1598,1058472916629209118),(1599,129204831371294),(1600,129203220455454),(1605,8634098642579275219111),(1607,1103511113872875695),(1608,8855364996965891448886),(1610,562982392370028573),(1612,7600878300365559554063),(1617,869295894763380881),(1618,8855364983771751915550),(1620,4612231017210392829981),(1623,8043645193034236903457),(1624,100616052662429),(1627,70730646931632093518160014),(1632,101167351988383),(1633,62266764043590907841478678),(1635,100616052662414),(1636,824246703410593945),(1638,995364245246730300),(1640,131956832125040),(1642,1116991675178483832),(1643,932346290217803935),(1644,486447589735653418),(1647,74957828543627195104747552),(1648,968375087236792473),(1654,124806650757288),(1657,9150566931049000927325),(1660,4612194978516896579613),(1662,990912328102273181),(1663,4612194984015327404061),(1670,136899801776158),(1677,1040432681274720431),(1679,1040437628540108969),(1680,126454440845342),(1681,126456052301854),(1682,8375664084311025746090),(1683,1040418382992457758),(1685,614088988508968559886526275610),(1688,515045322516465976012992290956),(1693,3948017612972643278879),(1702,1035926881885814886),(1704,9150620988537844391975),(1705,680086977596620831),(1709,4169401059855294529565),(1712,8043428996612623147089),(1715,292766964819157017),(1717,355810761995763743),(1723,4612194984015730008111),(1725,14497276083),(1726,544971292999589936),(1727,126458199769116),(1728,644064778452729887),(1730,136355548913776),(1733,842269349196734606),(1734,3210089279036695240729),(1735,824254950418817166),(1736,1080993118353318063),(1738,436899197539844125),(1739,4464621008333423632416),(1744,7600923328665922953231),(1745,981863890114289680),(1747,8855419025868774957083),(1749,29319845736439718850330655),(1752,3357573159633824243729),(1753,7600896270784342130720),(1754,824246153520562329),(1755,136351656935452),(1756,3579060199205053390874),(1758,8855139752660340957216),(1760,66498483964537087903039633),(1761,66196547657538609962229900),(1764,37782510941182860168790047),(1765,131956831314032),(1771,8855491110951476633678),(1775,136354878177310),(1776,75263491412736369298186390),(1780,3948040130970779901981),(1782,100066162270238),(1784,136354073067610),(1785,4612194984015663063088),(1786,74962034874220488720056367),(1787,8855491099955487432747),(1788,16644489340),(1790,7600896314764337471503),(1791,981871590654828571),(1792,128658296430698),(1794,436881601528569878),(1796,136351925583930),(1797,136353804828750),(1798,120408805474463),(1800,8855301930079440609313),(1803,136355549462640),(1804,126456052252696),(1807,9150566947541339070491),(1810,1053944575707963435),(1811,65893541556426311700045838),(1816,927827291655610446),(1817,136354475171936),(1818,963853891463290969),(1820,126458468679770),(1821,15436791932),(1822,136354073329754),(1825,136355548889175),(1826,136355549724784),(1828,8855491110949261787196),(1830,118210050850999),(1831,8670987648569691291822),(1832,126458467917914),(1838,6862625694617493258272),(1841,1085468127255675049),(1846,864776896872423488),(1847,69521130730622216419066004),(1848,136355147202743),(1853,74960263653486750186463264),(1862,56221765875503560011464736),(1863,3947959048583220944913),(1864,702645114417717281),(1868,6862891440529069260833),(1873,1013428124397068441),(1876,136355146809450),(1877,72544183234994528905068603),(1879,136354878455872),(1883,126456722620471),(1884,126456723587136),(1890,134705006485564),(1891,8634085138376321482785),(1892,4169446081556575019022),(1893,8043483061248158343201),(1898,569495944012976034368622911520),(1904,3947959051882494025745),(1905,3357573164031870754841),(1910,8265123235304366096417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24941ae80790691 0x1f40cf8ca30672 0x19bc36881850112 0x2f43e1805d0fa2) (w 0x1bc43d881430e82 0x112c2e2407d810a 0x48c03f80810b52 0x55c3468021025a)) (q (w 0xbac2b981df1402 0x2240c2807d05de 0x1f44101866f0da2 0x1d0405e87c300ba) (w 0x21437887b10286 0x1d046dc877480fb 0x1abc0a98a0081c3 0x1bc43d880e100fa))) (q (q (w 0x1d0402e87d1010a 0x50c70b407d8286 0x4b6056846681c3 0x38420586af0926) (w 0x50c3a0807d0866 0x1743e880850de2 0x3860b9819680fb 0x186a0a1c17303c1)) (q (w 0x5cc1b3415782e6 0x7860b98646832f 0x1852101c1730c95 0x5cc1a9426982e6) (w 0xcc60b98636856f 0x266219cc1730b61 0x5cc005434982e6 0xd4e0b984808017)))) (q (q (q (w 0x16e21b3c17308e1 0x5cc279439782e6 0x1a3407981ae82e7 0x5640b6813f0de2) (w 0x514270860b0eea 0x193c301416d847e 0x16a440285af097a 0x1bc2205c0f7143a)) (q (w 0x10cc4fd444b97e2 0x120607b89a888e3 0x1f4279ca791b4d 0x1bc41408079017a) (w 0x40c28a4513810a 0x1f407184f28ae7 0x13ce28985730502 0x13cc289c0850de1))) (q (q (w 0x56408686f089e7 0x1f443ba813f1c22 0x43412887d0821b 0xf0423684f300ba) (w 0x94621989e8827f 0x15ce1e9806318b9 0x184a2bbc5ed1361 0x15cc556857700ba)) (q (w 0x4322b9c13f09e6 0x2ef22bbc4f30c12 0x1e450e840b0b3e 0x8fc09f84f308e2) (w 0x2f43e186090fa2 0x4fc0568e170aee 0x122c0b687d08aef 0x1f0c70b857708da))))) (q (q (q (q (w 0x122c70b416d817a 0x15cc3ce84f30aea 0x2c4225457582da 0x369c03e444b8132) (w 0x112c23886f10816 0x1f44086823f0f3a 0x4242ba8e170c12 0x13cc09f857302da)) (q (w 0x43604280bd0f86 0x1bc455d81510269 0x2cc05d81090d5e 0x2642b9810d055e) (w 0x4362798775027e 0x39a09fc2a105c5 0xa8403240e7825e 0x5b605c835880cb))) (q (q (w 0x1a8a11fc12f17d5 0x1a400342e3825e 0x1d04746872c80d3 0x102e050813086b3) (w 0x1aec3a387b50e6d 0x11c62e980508897 0x2cd4279c12103d1 0x12c621784b08ae7)) (q (w 0x202a2bac5cf0fed 0x3544c445778b8e 0x162c28d821a81ab 0x161e295880e8a37) (w 0x1f222c7c51705c1 0x1b5c4548de90566 0x354c42881f901ee 0x163c3fb85010ffe)))) (q (q (q (w 0x161c51186071016 0xec00a827d132a 0x21522c7c76300c6 0x1d8c031858f1aa6) (w 0x183451185868b1f 0x5413e858f0fae 0x161e3b180630076 0xb9445e81ff1461)) (q (w 0x1ad424088ff05b6 0x1dec09781510012 0x161c0844151802a 0x167e07e81f88b1f) (w 0x22f445481cb1371 0x167a2d8c1f5052a 0xd8c2d8898b015e 0x2434281827d002a))) (q (q (w 0x163c0f5867686c7 0x1bdc486850304fa 0x22d22d8c76306c6 0x9f400a877b0da6) (w 0x354c03145b98a06 0xa5445e81cb10a2 0x16c42dc810903ea 0x243416083630dee)) (q (w 0xac32241f58ec6 0x209c18d80e3129a 0x4240f883131686 0x9f400a812f0b0e) (w 0x7d60fa82c10ec6 0xd8e37b80b50b3d 0x163a0fac76303ea 0x9f44ae458785fa)))))) (q (q (q (q (q (w 0xb644e089a88b1f 0x161c13e82b90132 0x7ac496831285b3 0x7d416e82e7117a) (w 0x9f417e82d90582 0x7d62c380150ef6 0x2d40fa859f0ded 0xd8a0fac1f50dee)) (q (w 0x19720a8c1f502a2 0x7d629a81e183c2 0x42213ec9910ee5 0x56436e42d994ae) (w 0xfcc31442e78e92 0xe6229ac03b06c7 0x45a1cccaad13ae 0x2d240844117816e))) (q (q (w 0x167e3338ba48b0f 0x16c63b580ed0e91 0x540a983cb00a1 0x9e42de85a882a7) (w 0x54e30581528b73 0x11c2300c5af0c01 0xa3c2d44615802a 0x270c028428f8532)) (q (w 0x54e0a9860b002a 0x27a14cc5c70ec1 0x632260cb070982 0x54e0a9861b8c22) (w 0x54c00782ef1419 0x27bc06a829285df 0x2240d580211556 0x3561ae82eb015a)))) (q (q (q (w 0x77c177814502a6 0x1cec062461d85de 0x48c03f829f0b82 0x184249881f1556) (w 0x36c008805700b6 0xbac04980ad141a 0xbbc0a281530356 0xbbc0ef861d04aa)) (q (w 0x541c3805080b7 0x186c0a6809e80c3 0x2ab202dc06100b6 0x2492030c4d3066e) (w 0x1a3a0efc1a1015a 0x54028860b0b9a 0x14202dc61100b6 0x10cc03342558b9a))) (q (q (w 0x166c30585c500cf 0x54c02d80b10e3e 0xa7402b835c853f 0x1cc03380d703be) (w 0x51444b829f05d6 0x54c02d80b10b36 0x368c34340578c2a 0x19f40ad86be80b7)) (q (w 0x24ac08440d79d22 0x56e58287cc82a7 0x1d5a0efc2e70ea5 0xa7e114822b03a2) (w 0x134424f80110fc1 0x49c148881685cf 0x2242188af305ce 0x21ec45c8947028a))))) (q (q (q (q (w 0x15c45c80f900ae 0x51c246812c8523 0x2b12173c43100ae 0xa4421882e7099a) (w 0x1b52148c14511c6 0x124c2e387f502ca 0x15c068808106ee 0x308c29285ac85cf)) (q (w 0xbac340805085d7 0xfc17383eb08d6 0x3440588163028a 0xb9e02b808100fe) (w 0x502177c12b0ee5 0x344058814505ce 0x2c425642e780ae 0x11ac17588da866f))) (q (q (w 0x171c040807f07d6 0xfc1bb84930faa 0x51404082e7066e 0x15c06880b102c6) (w 0x15c34080d08163 0x5140588cc900a2 0xf9a058c05701a2 0x30fc05842e78eee)) (q (w 0x35c00b40b1828a 0xa6c0a28ea300ae 0x514751429b8162 0x51405b899a866f) (w 0x1d244728eaa86bb 0x574040807f07d6 0x11344b7818b013e 0x5c02b80c50c1a)))) (q (q (q (w 0xd7405b887f0212 0x13043bd418b866e 0x27c0ae876b0ef2 0x51402b8c3f0586) (w 0x1de4654877a86ef 0xdda1c3c7490d7e 0x5c1ae818b0916 0x62e0a28395066e)) (q (w 0x104422689490a19 0xa6c05882910316 0x1af40a586dc8163 0x14416180ce8317) (w 0x2430b84150316 0x33e058829100ae 0x1044286844d0b2d 0x1e42df88168317))) (q (q (w 0x119c03d85a90122 0x314286844d084e 0x10441488057028a 0x62c2384091819e) (w 0x61c63c40918122 0x12340a280ad18f6 0x244067c14f022a 0x23d2048c0b100ae)) (q (w 0xdca0c3c3c50792 0x22e40a281870b2e 0xe440408057128e 0x62e22f80b10122) (w 0x293414888071dd9 0x2c402b809106ea 0x149415882be8537 0xf1c14d8ec71056))))))) (q (q (q (q (q (q (w 0x119c22384390792 0x251c0a280b30316 0x15c04882911172 0x62e1c883830162) (w 0x251c24985cd0335 0x2b44a3429b80ae 0xac6058809100ae 0x10640c3c081030d)) (q (w 0x66c15884670c0e 0x22e44a3814504aa 0x62c028829b0722 0x62e058809100ae) (w 0x22e40a2818708d5 0x61e02b89470872 0x62c0c380b304a9 0x2444a384930336))) (q (q (w 0x11a20c3c0570162 0x251c0c58187015a 0x24602b80b10122 0x173c02780b30e3d) (w 0x16ec2d4404f8bae 0x56a0c5c427030f 0x1ddc21c8aad009e 0x15c4a3887b0806)) (q (w 0x33a027c0910162 0x2440588057081a 0xe4c4b2404f809e 0x33e27a86610123) (w 0x53c43d8115091a 0x185a14dc057028a 0x87c33082b18dce 0x15c0a284f50122)))) (q (q (q (w 0x422048c0b1009e 0x17240cd43378082 0x2c4048835d82b6 0x15c1ae409180ae) (w 0x2c4048848d06bb 0x6840cf833a8123 0x74c555804103e6 0x67e1b484d50046)) (q (w 0x18340cf844d019d 0xa6c0488947028e 0x13c0588057028a 0x33e50d87788123) (w 0x2aac0d0cad91361 0x120c226802307d6 0x24414880c509ea 0x53c0a38145009e))) (q (q (w 0x160c02b80b1128e 0x7ce058835c83a7 0x3140f9848d09e9 0x51404881d30b06) (w 0x3702048c04f0522 0x13fc23383730102 0x10ca0e9c0ad0112 0x124c05684670b9e)) (q (w 0x244304894702b6 0x11c2048c0b100ae 0x474035804b116a 0x2040418123052a) (w 0x13c0a2846701b6 0x15c04480ad0122 0x171c0cd406b8162 0x1264062806b0926))))) (q (q (q (q (w 0x19841b98023077e 0x13fc058829100ae 0x12441c2406b8122 0x4242f18254823b) (w 0xe941e885650a9e 0x3bb43798ec70772 0x77c0cd85c7149a 0x49424684930d72)) (q (w 0xdcc035802303a6 0xa4402b8145023a 0x13fc056804f0162 0x4a035c0890122) (w 0x514035887b091a 0x4e05680b100ae 0x27c27a814b043d 0x22e430b848d0b6a))) (q (q (w 0x2c402b81450026 0x87a009c091009e 0x13d42da86690562 0x13c0588057028a) (w 0x83c0e1406b8122 0x8342bd411d85d2 0x171c0a483b907a2 0x8c306819f1556)) (q (w 0x1ac22680cf0cbe 0x251c0a3814f0c12 0x2c402780910026 0x4e02b81450522) (w 0x13e04983330245 0x51401083350225 0x21ec45c89470026 0x744149406b80ae)))) (q (q (q (w 0x4940d5800f141a 0x3dc0568089009e 0x22e44a38013028a 0x13e035805710f6) (w 0xdcc0d582750119 0x2b40448385001e 0x8c21c87e101ee 0x22e443d806b009e)) (q (w 0x4c02b8145128e 0x22c0088660801f 0x20c03b84f501b2 0x13fc233850d0102) (w 0x4c02b8145015a 0x452027c00f091a 0x514246804f012e 0x13d2027c00f00ae))) (q (q (w 0x10cc214850d199a 0x2e412a406b88ce 0x35ec18a831b00d6 0x1824067801301ee) (w 0x51c0a78361028a 0x3c027801700ae 0x1dc2e385a880d7 0x129403a882f1326)) (q (w 0x4c07b806b089a 0x3c0a38609019e 0x237c02b804f029e 0x30fa007c1450026) (w 0x13c4235401382e2 0xeec367404f88d2 0x1dcc7638a4f02ca 0x244202bc14509c2)))))) (q (q (q (q (q (w 0x15e0078057002a 0x119a035c2010211 0xe7a03ac431016e 0x91c08440778ba6) (w 0x2364de81088117 0x422048c1eb0211 0x13640844097876e 0x3662ae81088163)) (q (w 0x1bda089c8930f91 0xecc08441159126 0x73c19a86388247 0x3060608108828f) (w 0x5960978dc9003d 0x11e20b8c1cd0211 0x7363e8819f8646 0x1cc40e7ca890d75))) (q (q (w 0x74e41687b883a3 0x1cc20f5c02b0a55 0x1d3c72e41f38bb2 0x2c7c25342018ea2) (w 0x1f044508daa841b 0x87e4ff8690841f 0x2e92123c4130261 0x8043a94255853e)) (q (w 0x9d613f88b48403 0x33e43a042918e3a 0x1e82149c7310d76 0x2754335421f843e) (w 0xac622c8b688537 0xcee2ec89ff0cf1 0xcec1aec45909d1 0x42219dc5d90e62)))) (q (q (q (w 0xad410d4361844e 0x31a4084421b843a 0x6e42cf8254856b 0xdde04c8c6884ab) (w 0x84c07381c90262 0x1d1c2f4874481cf 0xb0c07388db11b2 0x19409788b9120a)) (q (w 0x42401d87f081cf 0x39e09788b901ce 0xe0e0158b5d0c81 0xbfc1e981b910d6) (w 0x150c3e3819b0ec2 0x240a1c2c12f0b8e 0xe46280848700f6 0x22fc0dc827f1459))) (q (q (w 0xe4e03280ed05ee 0x19ec099802b16b9 0x1d4c70481b90c7e 0x2b4c1c88380872b) (w 0x14040dc84f90f66 0x236c25e82308723 0x23643a28df90646 0x1a2c02d8d3a873f)) (q (w 0x4cc015802f16ba 0xe541cf81b90722 0x1941c283d30726 0x19ec5938438805f) (w 0x1d6c1d288f3156a 0x31418d80b3090e 0x22fc25e82311392 0x3b417b88290ec2))))) (q (q (q (q (w 0xf4c07181d30b62 0xbc084803b0266 0xbe1c280e700ca 0x3c00385cb0335) (w 0x13e2017c12f005e 0x1f243a8832315ae 0x1464275870080b7 0x78c10c8233045e)) (q (w 0xec3d284870f82 0x130c262805b0212 0x37c43e483230462 0x1f1c3a883d31c7a) (w 0xbc3dc8eed0ed6 0x2bba017c12f070a 0x16e0dc8c690706 0x2072017c60d005d))) (q (q (w 0x1a062c32306ee 0x39e04c80a5090e 0x13e411283910521 0x1a92129c2530372) (w 0x224a148c7c70bd6 0xbc1d342d585aa 0xe0e5768aac86ef 0x171c39987d51016)) (q (w 0x1aca1bbc60d06ee 0xe160988439013a 0x18343a9874f1411 0x1e8c54082308723) (w 0xe4c30687948727 0x1d9c3d183230f42 0x20c21cac02f0e9a 0x23241b9837b0a72)))) (q (q (q (w 0xe7e2808aff04fe 0x11b4504860d0ea5 0xe543b18aad0767 0xedc1c88762876f) (w 0xede1bf86c48723 0xefe1bb846f0729 0x22a4074860d0c79 0xe441df80070c9a)) (q (w 0xe461d9876281d3 0x143c2138aa713d1 0xd7a1d9c0ed076e 0xecc1c843bf91e2) (w 0xdde1ca8377155a 0x3a61bb80e910e5 0x8f41bbc46f1c79 0xbe074802f0f26))) (q (q (w 0x1cd416481130ea1 0x3a43b587c7005e 0x3a60078732805f 0x1834089c00f0c79) (w 0x1c326802f02b2 0x12aa017c02f001e 0xe4602882c9801e 0x952089c1590225)) (q (w 0x3142bb43958172 0x21aa1d9c8b10212 0xecc1d343c78c82 0x8f611e85430532) (w 0x104283855911d9 0x24021d9c98f03f6 0x2e426943c991e2 0x1ccc3e38d81081b)))))))) (q (q (q (q (q (q (q (w 0x8f614c823d0b8e 0x11cc208caad000d 0xffc283441588da 0x2ab41bf849d0332) (w 0x150a0ccc5c70e66 0xdfc489423d847a 0x174c39a43ff955a 0x111e2ec80508833)) (q (w 0x8f2226c0ab1169 0xac030423d81d2 0x8f611e87f480c3 0xbc03ec10500f9) (w 0x314402445f847a 0xd92238c8b10212 0x2e9445a81d90b46 0x226a1b2c1b90ec2))) (q (q (w 0x21c08483650166 0x1d843a988bf07e6 0xac12a43658e9a 0xe9445883d90212) (w 0x129612a81088917 0x121c253c35d000d 0x207404c848b0ffa 0x12b63d087d507e6)) (q (w 0x422260c81d06c9 0x130404c88b104ea 0x50c31d427586ca 0xcc52d8d7d04d6) (w 0x1e6c12a81090472 0xac0028099090e 0x9d437e886b103a 0xd9425685cb000e)))) (q (q (q (w 0x2074704426b8542 0x194c21187e284eb 0xf6425c803502ae 0x28c3fe83a513b2) (w 0x1c243a2827501ce 0x22ac46d83f310e2 0x27dc23440359c12 0x2b5440e809908da)) (q (w 0x264243873f074a 0x382401a85cd103a 0x9ac46d88ab10e6 0x28e28081fa806b) (w 0x952135cc3b15a9 0x9ae13580b3144a 0x22d40ec85a31681 0x6e41358099174a))) (q (q (w 0x37c451a80870212 0x1e4c3e387b91c7a 0x28c0844035806a 0x8f401780348147) (w 0x8f40b6403588be 0x168c05482fa84d7 0x167c45a81d918ce 0x22fa054c1b9174a)) (q (w 0x26412a41d984d6 0x21ac40e81090056 0x7660ec826b9162 0x42213ac3230f45) (w 0x9d423c43658152 0x764211c74d04eb 0x2e405441d988be 0x13ec08440a98292))))) (q (q (q (q (w 0x1d443e08e3d0152 0xbc22f81d90f26 0x2a611e80350292 0x230c0c7871f04bd) (w 0x3b8c40e86b30132 0x63e4398745078e 0xc35d83470e8d 0x17c704818f0b9a)) (q (w 0x5240548ea91be2 0xd611e845f006a 0x4c40158099009d 0x3914027c37f10d6) (w 0x22fa02fc75d020a 0x59440540a988de 0xb7c04c8487000e 0x416097823d0faa))) (q (q (w 0x4142e5849d000d 0xd411e802f0a02 0xfec2998bd6820b 0xc740b98619031f) (w 0xcc1a78269063e 0x1c0848dab0472 0xac00284d304aa 0x1f5416f886d0132)) (q (w 0x17c05487e70e12 0x4bc017823d006a 0x21ac0158570800b 0x142e5800706fe) (w 0xd411e80a9020a 0x17e6c0835e800b 0x202a082c75d1c8a 0x1a0b9c4790646)))) (q (q (q (w 0x3b40b985cb077e 0xbc00281050152 0x8f41bb8035047a 0x1042b84005806a) (w 0x41659083c88153 0x100c04383850e89 0x2a408483b707da 0x2c8470b88db020a)) (q (w 0x37c40768873155a 0x2ab438c850100be 0x37c44398e091642 0x1401a823d005e) (w 0x1dac45881c8800b 0x143b388d90e92 0x17e6bb877a806b 0x16c43b5804f0559))) (q (q (w 0xd400287790e92 0x1400788be800b 0x3c0a4863c806b 0x7ea082c159009f) (w 0x159c2a781091356 0x39143fe83a51016 0x3c0038e0b0b96 0x9560dc892a83b3)) (q (w 0xbc01a810503b1 0x3c71e8005047a 0x3c4394035800a 0x3c01a8872820b) (w 0x8f40274035800a 0x12027c00502b2 0x3b2408441d98226 0x1ff401485e50056)))))) (q (q (q (q (q (w 0x172c0be88bf019e 0x5540078007028a 0x240ec805d009e 0xbc0028035047a) (w 0x140078873025e 0x1400780070c9a 0xfd42188628800b 0xe9c5a587d50c82)) (q (w 0xa600285c70e66 0xbe27c844f1015 0xd61f784c509cd 0x187c027c349072d) (w 0x105a0aac035059a 0x60c01082571b86 0xb34589834e8043 0xc8c04d81431126))) (q (q (w 0x154c1d784388287 0xb6c049801101b6 0x12c0108cd517b2 0x50c359825b0306) (w 0x1b5409a80991016 0x4bc07180e501d6 0xbc08487090fce 0xec09985c70e66)) (q (w 0x1d843ea802f0212 0xa400285c7074e 0x1af41618c168043 0x11b413040298ec6) (w 0x184c0108542805f 0x24e0fd81088043 0x37f411c82430679 0x12075c3f3025e)))) (q (q (q (w 0x17bc4398021109a 0x863098021000a 0x256425b849f0a89 0x12440f585a48287) (w 0xe64556837f081a 0x84002873303b3 0x1b5407c853c83d7 0x126400380a51c0a)) (q (w 0x1d843a287d512b6 0xc2c003423d8762 0xec425b84990487 0x1264255425b92b2) (w 0x8f412d873712b6 0x1401083b103d6 0x10d4379895283d7 0x86002802103d6))) (q (q (w 0x1fd20f5c0ad119d 0x17bc156423d8042 0x843bc8005047a 0x24f4162800684b7) (w 0x96c3b68b97000a 0x1dea11ec23d0042 0x50e1d884070286 0x1c2398a0b12b1)) (q (w 0x8f43b6877903b2 0x8446c8021000a 0x18340b988028043 0x150c2e380210ec2) (w 0x1fd4010c0050696 0x1449e82ac82e7 0x860b980210ef2 0x10241f241138226))))) (q (q (q (q (w 0x127c4ad417386f6 0x3a4010417382e6 0x44c029809e83b3 0x76400280210296) (w 0x1de400782ac8227 0x1d4a010c0210226 0x34aa014c7610052 0x171c36a80e500b6)) (q (w 0x84014805b8586 0xfcc57a880a8053 0xe9c6c287d50daa 0xa62a180290b8e) (w 0x842838ac10e65 0xe243d981088227 0x1ccc6c2880b06fa 0x150c14c85070b8e))) (q (q (w 0x14014849f0226 0x18d43eb40298042 0xa40ef819b02b2 0xa62014c12f096e) (w 0x16aa02dc02100b6 0x2bdc399411388c6 0x150c002802900b6 0x24cc01d8bd28053)) (q (w 0x4243d0880300b7 0x8428381fb0b2a 0x31a2014c5430052 0xa20a5c323077a) (w 0x2852014c7f501d2 0x5662a1800508ba 0x3c50a40298052 0x19041fa862883b3)))) (q (q (q (w 0x139211ec7a10d22 0xcc43018197087a 0xfc41f7862b0c5a 0x94c084803b0c52) (w 0x10bc4058323047a 0x1d843f38517000e 0x65e3d082a10faa 0x94c34882b1043d)) (q (w 0x8c1e8421f8f42 0x14e424f8a2906e6 0xfb42b283a30b26 0x8b45918b850aa2) (w 0x1b0c10c817d0daa 0x424499803b12a2 0x1ff43ea8761043e 0x13dc0cb84530f42))) (q (q (w 0x84014812f0336 0x116409a423d800a 0x6f4025825684b7 0x1acc30f81830506) (w 0xfb412d8d8d072e 0x1b5411782331646 0xec0be86c30432 0x87c084893312a2)) (q (w 0x1c243f3812f1016 0x8f450184530f42 0x66c0028029032e 0x12e01087d5025e) (w 0x184a0cbc42f1589 0xc840d4404b8096 0x52c3b086d501ca 0x7f2072c7610daa))))))) (q (q (q (q (q (q (w 0x319c21a827f089a 0x2ed4203414b89f2 0x6a424f82488353 0x1d84405832301ca) (w 0x24cc27b845d0ffa 0x184c01080050296 0xa4002804b13ea 0x1d12025c12f0336)) (q (w 0x37e2072c04b00ca 0x52e1f986d515ea 0x21cc0a5889d032d 0x39440187a10faa) (w 0x4bc0cd8029000a 0x270425840e58096 0x10bc4f480990b12 0x127c38a414b955a))) (q (q (w 0x3940a58872832f 0x4bc0cd87d50096 0x422025c0050052 0xac6fe80e584aa) (w 0x1d34097842f0c52 0x5b6014816c8353 0xab20dec2530211 0x7f6025816d82da)) (q (w 0x21ca10fc5cd0271 0xa4002821f03fa 0x1a014c1fd0096 0x87c439404b8a2a) (w 0xa40b6877883fb 0x422014c02911b2 0x183440181fb00b6 0x16e28385c7074e)))) (q (q (q (w 0xa20b6c3890f45 0x16e3fa802100b6 0x19620fdc60d0051 0x42e26484cb0216) (w 0x19c15988870575 0x28a425880b904fe 0x67c454421f8216 0x87c11ec8bf1c8a)) (q (w 0x16c014802103f6 0x87c1564249800a 0x1402d82490ef2 0x2210fc0290042) (w 0x1402d812f00a6 0x56402dc21f0052 0x7ec22e823c82b3 0x1c326800500b6))) (q (q (w 0x16e002805b08ba 0x56402d8053047d 0x150c029c029000a 0x1a54461898080b7) (w 0x12c407181310132 0xa443981390216 0x16002805b00a6 0x2112014c0410f79)) (q (w 0x4e443940418c42 0x2ab4085804080b7 0x1402981048083 0x2f8a029c583000b) (w 0x1449d4105800a 0x264052804a8217 0x1ddc47383728097 0x7ee1398aca82b3))))) (q (q (q (q (w 0x87e41d8d8f0355 0x2c0423684b707ad 0x2644b0423d95aa 0x8fe1e9842f0262) (w 0x92619184131039 0x1d843e380ed0216 0x3942129c00510ea 0x1efa12acbe301da)) (q (w 0x9545f185c90492 0x21d4002810b04a6 0x38c2c64253800a 0x94c029800510ce) (w 0x20fc762806684ab 0x1e844f8850307ba 0x19e2178323047e 0x140c2d782a309d9))) (q (q (w 0xc0c132856f0b52 0x172417087cd085e 0x95443380670646 0x42c0298005020a) (w 0x14e002887504a6 0x6aa033c3230bbd 0x177c39a4105851e 0x10e44b183728217)) (q (w 0x140298eae847f 0x94e007886680a7 0x181c002c053000a 0x9562e9873680a7) (w 0xbfa12bc5d31921 0x20143ae825b818a 0x108c3ce426987e6 0x9a651a826904e7)))) (q (q (q (w 0x1d4c0e6c1cd0fad 0xa6653487628507 0x11c43e142a38ea2 0x9ac0cf87c8855b) (w 0x9a413982a3055a 0x174c3a3426b8506 0x9cc534841884e7 0x14c135825504ae)) (q (w 0x95e5d4874c84ab 0x21b2135cd670d41 0x201406281091576 0x96c3ff4273825e) (w 0x96e32a84870916 0x3160628b7f0cd5 0x1e8c12d84a71039 0x31614c8273018a))) (q (q (w 0x1d443e4819f0f85 0x9541418269018a 0xf544f540c580a6 0x3b41f9880510da) (w 0x20740738e4881db 0x3b454087a30646 0x3b66488a3504ae 0x24a400384870e7d)) (q (w 0x2641918dc9097a 0x4bc1ce87470e82 0x124c50b8468833f 0x39c04e87ff0d6a) (w 0x22cc12e881d0132 0x67c12e87a304ba 0x16b20cfc0ed0532 0x1404243807b0866)))))) (q (q (q (q (q (w 0x359c2c2835284b7 0x131426188370646 0x96c3e0856709ce 0x1f0c3dd80050bba) (w 0x2ff439a84530ea2 0x954076819f0f92 0x3b6062800500a6 0x1ee43eb825d0e6d)) (q (w 0x31606280ed0ea6 0x1efa076c2dd08f9 0x2e41f5419f8b9e 0x12f45808dca84ab) (w 0x14c06289e10aea 0x1d8a0cfc0c5033e 0x9763a6875d11f6 0x9540038dc91c75))) (q (q (w 0x67c02980c504ba 0x9a611c851a84bb 0x67c12e82551c71 0x9243eb419f818a) (w 0x67c3a981d30f72 0x67c0628b34833f 0xd54033837083a7 0x67c06281d3121e)) (q (w 0x19e062819f07c2 0x139c0cfc3a30965 0xe5408441d387b2 0x1d8c0e9802b1bfa) (w 0x14c12b874d025e 0x25cc08441d380ce 0x74e0e98a148493 0x5c20d4c93d0351)))) (q (q (q (w 0x3ae3a6850101d6 0x24aa12ec43506c5 0x1d340dc825d0056 0x1d7412b81a901d6) (w 0x1d6c3b1824900a6 0x95c0e981a901d6 0x3ae03380530eba 0x4220d4cbf90265)) (q (w 0xfcc5eb81d38032 0x926002852f017a 0x18a212bc3f30179 0x23ac1ca81130056) (w 0x10c41b1425d8372 0x2f412e81090076 0x19c029824904ae 0x4bc24f81a88493))) (q (q (w 0x6a609781a884af 0x285212ec1130a59 0x9d43ce42498492 0x3ac029824904e7) (w 0xac01d80e48493 0x10bc30380bd06c6 0x23aa13ac005127a 0x95a00cc0190702)) (q (w 0x60c6984257913a 0x2c8c1f68d8d0d5e 0x864346822d0046 0x4bc6fb81a912a2) (w 0x2c8a0d4c1090076 0x28a41b981a907e6 0x64084803b04ae 0x14303884d000e))))) (q (q (q (q (w 0x66033824904ea 0x6a625b8b010179 0xda40d4843513a1 0x1442686070032) (w 0x9ca00cc0670492 0x1407580190c0e 0x645cc80668033 0x6a600c87ad01d7)) (q (w 0x1d642ea8b99000d 0x95e1ae81348493 0xe415b836709d1 0x2c0426282470073) (w 0x1c0c12b8e3b0646 0x33442ea83f30fb2 0x6412480eb000e 0x3ae00280670c0e))) (q (q (w 0x954123c5d5000d 0x6a407587990493 0x14c0e640198032 0x6410480190ea6) (w 0x1d4c30381cc81d7 0x1f3412382550353 0x1400c80eb0352 0x3ae28285728033)) (q (w 0x2d6c11585591701 0xd8c23384650056 0x57c3a084310a0e 0x127c57b41a98e62) (w 0x4240d48ac70896 0x1d1c3a08c910712 0x6402980670e56 0x3ac50a85d3000a)))) (q (q (q (w 0x2632075c01900ce 0x29942dd86591382 0x6a621789810132 0x1a744c6809d1381) (w 0x10bc0d48493092a 0x13740d441cd8272 0x18045324273817a 0x9d6191842f1302)) (q (w 0x375c13a849304d5 0x73413987a30646 0x4e409085010c0e 0x14075801900ce) (w 0x4c422c8ad4839b 0x1ce458084c50072 0x1cac3a087470df2 0x1cc4648800704ae))) (q (q (w 0x73400380530bb2 0x4e40f440398032 0x9ae00a8542839b 0x9ce55085991455) (w 0x6d40fb81ff01a9 0x4241278229044e 0x1a44015803b030a 0x356c4af83d91b6e)) (q (w 0x2743fe86b3074a 0x387c1f9813101ce 0x22ac4398df11c2e 0x541c580650b9a) (w 0x1cd2032c60b0c22 0x5438840d5903a 0xe944f587468263 0x182c43984870e7e))))))))) (q (q (q (q (q (q (q (q (w 0x184439b81310132 0x19417b87310e6a 0x4c62e98065802a 0x119c0c2c41f0419) (w 0x195400a815f0e6a 0xbdc39585d1000e 0x19409887370e6a 0x2a72032c611002a)) (q (w 0xfcc3da8db701f2 0x21cc70b8df9127a 0x1940c6860f002a 0x5445585d30c22) (w 0x182c13541318c16 0x1844307820a83ef 0x19409881f70272 0x13a2032c60b002a))) (q (q (w 0x1a72098c1350892 0x124c015879110d6 0x2740038aad09a6 0x79a0ffc099014a) (w 0x79e28b8aad090a 0x57c105caad1429 0x19400a85d3041b 0x8a600a8872844f)) (q (w 0x4e42698d810e69 0x89c03280990452 0xeda127c0150e56 0x2ab423684e907da) (w 0x21cc09c80d484d7 0x543958227049e 0x52c1c540d58c16 0x89c03282290082)))) (q (q (q (w 0x541358df0849f 0x9ac308838a84d7 0x3824032824f0452 0x176406a424f802a) (w 0x10bc49a89e884d7 0x9ac00387db0507 0x89e127822700ca 0x352135c4ab01a9)) (q (w 0x93c00a822703fe 0xa34015813500ca 0x9ac1bf824f0fb6 0x30043eb406580ca) (w 0x541c8806481ab 0x1c00a844680cb 0x15c3e741ff801e 0x194305887480af))) (q (q (w 0x2af411f4065802a 0x89e1b983790872 0xf2a11fcc4d0fed 0x1cd2127c60b00ca) (w 0x93c5b0426b91f6 0x206a032c065002a 0x79a127c46d155a 0x93c23b429995f2)) (q (w 0x6ce0d98108849f 0x4220f6c1ed0211 0x84c02441f183e2 0x11610980448093) (w 0x422112c2250211 0x8ac084424d849a 0x6e60dc81088457 0x42201ec03d0211))))) (q (q (q (q (w 0x10c08442238446 0x6d60da81088087 0x422125c24b0211 0x253408442a38abe) (w 0xac64a78108855b 0x422159c8e90211 0x2dbc08442b796ea 0xb1646a81088577)) (q (w 0x42216fccd70211 0x167408442f790fe 0xc0e645810885ff 0x422185c8950211) (w 0x349408443319896 0x8d611a8108867b 0x4221a3c2131985 0x84c523434b9b16))) (q (q (w 0xd7610989a686a7 0x4221b3c2131c9d 0x28f408443779cc6 0x6e00d810886f3) (w 0xa5a1c2c2130cc9 0x1aa408442978426 0x6be0d78108872b 0x4221cccb4f0211)) (q (w 0xabc084439d9686 0x81e1038108855f 0x4221d7cd1b0211 0xd6c08443b78f2e) (w 0x7600e810886b7 0x4221dec7ab0211 0x323c08441d583aa 0xf1e5ae8108877f)))) (q (q (q (w 0x4221e4ca6f0211 0x364408443d18bc6 0xf5e1098a2e87ab 0x4221ecc8d30211) (w 0x37c08443e58cee 0xfbe3d4810881bf 0x4220c4c2130311 0x32c08443f19012)) (q (w 0xfee10988b68197 0x422201c5630211 0x6ec08443418682 0x51e0a381088377) (w 0x135a204c7250211 0xf0c084440d8426 0x85e10b81088787 0x422169c2d30211))) (q (q (w 0x347c084429f853e 0x10662cf81088827 0x422109c2131109 0x155c084421f843e) (w 0x2a60548108883f 0x4221d9c3b30211 0x179408440298052 0x108e00780068213)) (q (w 0x1ee221ec14500d5 0x13206ac7d501aa 0x11d42084447802a 0x194309441188da) (w 0x112e05b85148893 0x58a226c42f12c1 0x3c40d743bb8776 0xe2437b41af81a2)))))) (q (q (q (q (q (w 0x3c4169444f8de2 0x4fc01083ca88bf 0xb64068402180ca 0x2db44db446382c6) (w 0x11ce0e581aa88e3 0x1b7223ac02b0531 0x1943a4875301d6 0x119628f846488fb)) (q (w 0x11f2245c0ff0589 0x7aa0efc06503be 0x19443141eb8926 0x126616183048923) (w 0x12aa253c42d14b1 0xa8c1b944ad87f6 0x1c6c11a84a70e1a 0x8425682358a02))) (q (q (w 0xa8e09f85d30542 0x1943a480390ea5 0x1dac49e88ac895b 0x24f425544b3903a) (w 0x12cc062813f0ba6 0x12b407382a100ca 0x174c2a38d270546 0x91425540c5827e)) (q (w 0x182406285d3027e 0xf5c1b940218042 0x1c6c11a80c5894e 0xb2401040e78a02) (w 0xa6e14d86f68043 0xa8e236837508d1 0xf40a283bb02d1 0xeee304800482d3)))) (q (q (q (w 0x8de2b38329046d 0x121423088150d39 0x12b4556837f0926 0x1c70480650e92) (w 0xf5e15083550bb2 0x12c2230c0430531 0x131c3a886bd01ea 0x129e5808c19096e)) (q (w 0xb0c009839b0cf5 0x1b74230874d094e 0x1d242e9875307ae 0x1d743b1856700ca) (w 0x1c70480210eb6 0x182415083550bb2 0x1d321cdc2a11c12 0xd5400389cb148a))) (q (q (w 0x159c1eb86dd0bb2 0x174c15087530ec6 0x1943a480210eb6 0x1d821aac39b0eba) (w 0xe6c1aa8d970c12 0xb243ae80650e92 0x19400283ca86ab 0x3d607a82d28737)) (q (w 0xe2169ca5d0d3d 0x124c55643d780ca 0x118414189ac88c3 0x38c16944a78fb6) (w 0x15ac0d484b10926 0x16c461241a980ca 0x2e5c17c81a90ed6 0x22b436f84a70ece))))) (q (q (q (q (w 0x174c150813f091e 0x843b9839b06aa 0x6a6032876d0ef6 0x133c24b842b08a1) (w 0x3c45642d38b76 0x6a603282a10352 0xa32228c06d0d5d 0x1f6c1bf86b5111e)) (q (w 0x19437b803908c2 0x228c1428684892f 0x13a41f683fd1ac2 0x2ab414180a908da) (w 0x19401c87db06fe 0x4fc0d485d30042 0xd541cd85d9000e 0xa0c0548490850b))) (q (q (w 0x174c01087db06fe 0xe6c2ec8007027e 0x2112054c355091e 0x12dc51381210b6e) (w 0x349c05486e31602 0xe6c2e98497050a 0xd54247813f0352 0x1142054c5d9000e)) (q (w 0x2014378803908c2 0x123c2ec80070152 0xe6c1aa8065027e 0x2b0c35340a98352) (w 0xd540328461050b 0xa121f6c7d70736 0xfb403382750926 0x1c24780dd0dd2)))) (q (q (q (w 0x2a41b787d70362 0xd542e982a100ca 0x2a60d4839b0042 0x1ad437b88150519) (w 0x11844e587db06fe 0x22240f081c481bb 0x2c042b4838f0876 0x1e8c59f8a4515aa)) (q (w 0x1ffc3f58e2501ba 0x4fc010839b0ba6 0x1c05481a90472 0xd5411c866b0bb2) (w 0x1bc20e2c0a90352 0x11844e586af00da 0x20140d4839b0ba6 0x1f0c03b812080db))) (q (q (w 0x1bc400986d10df6 0x1c036879d07ae 0x1fe449189570bb2 0x174c09f81c5100a) (w 0x8405481a906aa 0x8603280a90fca 0x82036c2d30f79 0x18241cd40218592)) (q (w 0x10c0a940218042 0x2a61bd837280ef 0x8601086070735 0x1ba2090c0f10589) (w 0x8436d86f505c2 0x377a09fc065000a 0x71603281a9800a 0x7140268683059d))))))) (q (q (q (q (q (q (w 0x320437a41e18042 0x13213ac065000a 0x2d425242858042 0x9d40218285051b) (w 0x24c2a142cf83c2 0xb3e0f082cf0a0e 0xb4e051804d18f9 0xb3c36d846f1181)) (q (w 0x84032800503c2 0x10c072828506ab 0x78416782d306aa 0x3960108065000a) (w 0x19ac0f6822d06c1 0x3b443581ab0056 0x1dc43fb86ed0f7e 0x19437285cf0eb2))) (q (q (w 0x39428283a9083e 0x87c0c941e1966a 0xb7c17482cf85ba 0x2cd405a81410242) (w 0x39403281e10086 0xeac1738ed483c3 0xb4e1308485092a 0xb4c3df84bd0c09)) (q (w 0x1d643fb83230ace 0x3b52169c0650ee2 0x1fdc3e682d3066e 0x1eb42e787590ee2) (w 0x3940328e011b96 0x122a0f0cb3503c2 0x4e408542d3816a 0x1b6c39b81e103d2)))) (q (q (q (w 0x1cb439587470646 0xae2085c02100ca 0x9fc5ed84350e86 0xb9c28189f485cf) (w 0xb9c53886e485cf 0x42e07281e10216 0x42a173c0250dc9 0x4841674355850a)) (q (w 0x2d409482df00d6 0xbfa090c04300ca 0xd5416981210b02 0x42e07281e10216) (w 0x42c090c0210419 0x7b4497822483c3 0xb740e481b90356 0x78420f826d0582))) (q (q (w 0x14a2106c0e50216 0x8340e9c50703a6 0x39408581e10372 0x1aec24f88ca83c3) (w 0x10ac2d48265192a 0xd62106c36b0b76 0xa2132c02100ca 0x1c0b28735041a)) (q (w 0xc8c13283370532 0x1cac032872d0e8e 0x39408581e10e6e 0xa60108b610042) (w 0x1943b1801f0ea1 0x6e411a8152841b 0x3940f0810b0052 0x9fc577857e859f))))) (q (q (q (q (w 0xb3c01583370922 0x1dc085802903c2 0x78401481b9046a 0x87a014c0e50216) (w 0x21ec4a3833708b6 0x42e0b48cc681cb 0x1440a2806501ca 0x195a072c0210052)) (q (w 0x7644fa81e1996e 0x10f4281887b066e 0x144007806501ca 0x9b2072c0210052) (w 0x251c19b821f05b6 0x42e0a2810b10f6 0x144085810910f5 0x54a084c0650042))) (q (q (w 0x6e4085810902d2 0x194014805101ca 0x1941dd40298042 0x3960108b610052) (w 0x42e03286090351 0x18242c141538052 0x72c08241698052 0xb7c54a80811316)) (q (w 0xb1461a81690c12 0x3940a98043016a 0x331a082c02900ca 0xecc14d41538086) (w 0x19400280a30dba 0x41407280290392 0xa32051c0290c12 0x41405181698086)))) (q (q (q (w 0xcdc5ee40a381ca 0xc8c1a7822d13aa 0x19400286dd0dee 0x41407281c90372) (w 0x28c03b80290c12 0x1de08280e50372 0x54c30480051181 0x3c0a2802900ca)) (q (w 0xa6010807700a2 0xa403280530db5 0x14e010804d0042 0x19400286f505c2) (w 0xa403280050bfe 0x160a03bc0290c0e 0x39601480a38c0e 0x61a082c02503c1))) (q (q (w 0x6cc1ca4153885a 0xb7c0408a95051e 0x61e02180b5058a 0xa40c382d30209) (w 0x14c07280770086 0x1b7415581148087 0x10c03280050392 0x10c029816900a6)) (q (w 0x4fa021c0290c0e 0x10c014843d0c1a 0x1ac306810880a7 0x10c0a2802900a6) (w 0x2d82014c0290c0e 0x10e03280050042 0x2ec440807f0cb5 0x2d413f865a80a7)))))) (q (q (q (q (q (w 0x10c01481c500d7 0x19413e40438b06 0xac01f828a80ef 0x3962c0886680ff) (w 0x1bd42e380251181 0x19400282750db6 0x3c46041058042 0x8402681048213)) (q (w 0x1dec0a18bf4822b 0x4fe021841500ca 0x16944a985250b55 0xec405a840701fe) (w 0x414021802906ce 0x9c5bc808e8287 0xf8c0c9898b05f6 0x6dc09e869901a6))) (q (q (w 0x16ac52480810a1e 0x2ec4f4843f088a 0x10c032837f155a 0x1ad2013c143020a) (w 0x8446da8da30b22 0xa4272890501e2 0x10c20a8143020a 0x23e2248115027e)) (q (w 0xb04363816f1981 0x2aa444987210522 0x804003808f0646 0x4fc0a18105004e) (w 0x1a9a047c449022a 0x1f5c19182210bd6 0x194047876d01aa 0x50c08280270402)))) (q (q (q (w 0xc42047c1150892 0x1084272824f0442 0x23c3e387d50cda 0x50c01380070402) (w 0x45422481050a2e 0xe7c02140278086 0x9e2248115004e 0x10a40408b9f1521)) (q (w 0x1274560846b1492 0x1ccc1bf8aad0176 0x45402180270a0e 0x2794434408f820a) (w 0x8846fa40d5886a 0x10c28b8029049e 0x38f450485cb020a 0x1c31e80d51152))) (q (q (w 0x9c08a808f004a 0x84c0a44027820a 0x172c4e58006811f 0x45608280430b8e) (w 0xa41ff8733011d 0xbca047c0270086 0x200c0cc8239004a 0x1d143bc808f0c1a)) (q (w 0x19401381150ec2 0x9e02180290042 0x19408c82210191 0x2a8a021c02100a2) (w 0x5140b180d1015e 0x1aca047c1451962 0x43c0ae803f1532 0x32c408a87790daa))))) (q (q (q (q (w 0x1440a2810500ca 0x1d1a013c021004e 0x41639580c98712 0x194396874100a2) (w 0x9a087c0290042 0x1dc2087c10f0c0e 0x46603281158b9e 0xa46e585cf1699)) (q (w 0x1af209ec1a70232 0xf7444f826112fa 0x4fe03287490946 0x4fc3a88aed0911) (w 0x1d4c3b185d5000e 0x4fe09e810f0eb2 0xf141f38287124d 0x254c07c82c309be))) (q (q (w 0x2f413f843502a6 0xa403283b112b6 0x14840ac40f9804e 0x36c433e8663092a) (w 0x1a409b881d0132 0xa403286df0ed6 0x12542444137804e 0x4f407c8069004e)) (q (w 0x15820a1c13f021e 0x198c35586931486 0x1f246c083ad06da 0x8e433582390dee) (w 0x43c07c8029026e 0x54e0a1813d027e 0x21b40158663126d 0x54c37887d10f86)))) (q (q (q (w 0x4fc07c81370286 0x3e60878029027a 0xa641d686cb0089 0xa42e880070fb6) (w 0x1a022c0f9004e 0x1c6c062413788ea 0x3e402280c58a02 0x9c30480270052)) (q (w 0x3e63048026808b 0x39bc3bb869906e5 0x21bc0448de10022 0x22e400781450156) (w 0x464a382e910f6 0x4406281d90089 0x9c087802900ca 0x460138609008a))) (q (q (w 0xc7418f81c110ad 0x78c38187d9069e 0x372c70085cf0472 0x69c01480110042) (w 0x27d408740458232 0x4f602280110a06 0x4fe444851d0a99 0xb9a0a1c66b0ffd)) (q (w 0x43c0088045027a 0x1b7422786de808b 0x11740158e26827b 0x1940138a050532) (w 0x27d427b805e82a7 0x1c0b2877a80bf 0x1dac435802b0532 0x1dcc3b6815300be)))))))) (q (q (q (q (q (q (w 0x9c03287490eea 0x1140148011021e 0x54e144823680bf 0x79c0d6802b0435) (w 0x174438d8007176e 0x17c01480270a0e 0x24520aec011008a 0x1d8c2d7854b033e)) (q (w 0x27d421a84f70b52 0x11bc003416584fe 0x1d6c3a98165041a 0x5740228011021e) (w 0xb43de8b6a82cb 0x50c0f182190056 0x9fc21a85a90b76 0x50e0148239004e))) (q (q (w 0x80a0b4c20f0f9d 0x67425d84b9031e 0xc7418f8dab02ae 0x1f2401b80330672) (w 0x8641a7870b0fd6 0x5a40f189c50cd6 0x5940a1846f000e 0xa4008810f0472)) (q (w 0x460ae805f008a 0x57400880bd00f9 0x3e40148065027a 0xce16182868023) (w 0x251a01bc1d90021 0x43c01380110252 0x9c304803700ca 0x2c5a008c0270c0e)))) (q (q (q (w 0x196c01f8d7b1072 0x1eb43e680bb00a6 0x2cd400880290b9e 0x1cac0648740806f) (w 0x11621985b8807f 0x84032803f0e59 0x1ac029c029007f 0xde0088029006e)) (q (w 0xdc013812101cd 0x2140d6818880bf 0x11144f4802b0b56 0x174400380bb0532) (w 0x4401b802900ca 0xa4062802700be 0x27a202fc037004e 0x3c424c406b8176))) (q (q (w 0x1dc03f8ba701c6 0xa403287490ee6 0x311452440778022 0x96012806b0a0e) (w 0x1dc2e886431175 0x9400380850052 0x4401b805f00a6 0x960138607004e)) (q (w 0xa60018bc90d75 0x9601386090049 0x840288609011d 0x1940138011004a) (w 0x1b6c07587368023 0x4401080650e5a 0x941388118804b 0x173c23c86ec804f))))) (q (q (q (q (w 0x6437886f70646 0x44032847d006f 0x732013c027004a 0x1b6c39b80670072) (w 0x4401080650e5a 0x1dc400882488073 0x194013803904e2 0x1b8c11e86d880a7)) (q (w 0x17e63e86f10022 0x31f402f825500d1 0x4400c86dd0dd2 0x14c03280270072) (w 0x18a42188a04804f 0x2e5c5ff886b0ed6 0x19436f87670eda 0x14e008802703be))) (q (q (w 0x940298019089d 0x44013806503be 0x17e217836280a7 0x95c003886b0ed6) (w 0x1d9c3b68b9717fe 0x1943a487750dbe 0x19e0298011004e 0x19c00c844f0db9)) (q (w 0x19401380530072 0x72408a40278022 0x1d9a033c06500a7 0x1a603280110222) (w 0x2814034802f15a9 0x1dcc5cb806717fe 0x1943ba87670eda 0xdc0088027004a)))) (q (q (q (w 0x44032802508fa 0xbe0e48254804b 0x1c00880650032 0x640e487710baa) (w 0x9401c801100ca 0x12dc38a8a26806f 0x2bd458086b700cf 0x1bc437483f30dee)) (q (w 0x9400880370dc6 0x1a402f8006806f 0x1dcc5cb8bff04ae 0x643ba87670eda) (w 0xe4008802700ca 0xdc09e8037004a 0x14c396401980ca 0x150a012c02100ca))) (q (q (w 0x4c14940278d06 0x44010874704ca 0x13400c40138032 0xc040e140378042) (w 0x1d6426e87f70176 0x4427e89e10b9e 0x2ec013841f004a 0x36ca01cc0370032)) (q (w 0x11b41128ad5045a 0x16ac0d5846703da 0x4401c81b90832 0x2ec013841f004a) (w 0x9650a80370032 0xc2c12e85fb08cd 0x2ec01c81b90662 0x141c01380370032)))))) (q (q (q (q (q (w 0x2bc1ad4025804a 0x2140128a14804f 0xfc471940258032 0x6401280210e6e) (w 0x19400888d0804b 0x8ec108867c8073 0x45c3b5405385f2 0x1943b8877b0072)) (q (w 0x242a01cc5cf0032 0x19401940698022 0x9401c840d0067 0x285400c80370022) (w 0xe404280188073 0x1db44e287528073 0x1db4035c23900ca 0x9401c87d100ca))) (q (q (w 0x1cb4008802e804b 0x91c012802100ca 0x19439681c90ee2 0x160401b402f8042) (w 0x1a2201cc019004a 0x2bd45d18d7f01ea 0x38ec3ac879907e6 0x1c01780110baa)) (q (w 0x1e62017c0190072 0x175471d8e3911f6 0xe40038011005e 0x9400c8037042e) (w 0x194082872c805f 0x13744c040378042 0x19400887670176 0x1de47d877a8073)))) (q (q (q (w 0x1943b380390ed6 0xbc01b80110032 0x2ec2264039804a 0x446d9407d8022) (w 0x146c11f87be80ff 0x29d4427807f0062 0x8e403e80330422 0x6403280370072)) (q (w 0xde008802f004a 0x2ada01cc03f005d 0xfe01b800700ca 0x175471d866b0eb1) (w 0xdc003803f0472 0x3fc28a4037805e 0x368443c403f8176 0x1f609582111042))) (q (q (w 0x121c3b9803f0ed6 0x1d243b3872d0176 0x1fe008802100ca 0x23e008816d0e99) (w 0xc4400866b152d 0x23c0198211109e 0x4c05d803f090e 0x64032807f0472)) (q (w 0x9401b8011005e 0x1dcc029877a8027 0xbc0128019109a 0x843968767006e) (w 0xce0328011172e 0x443b3807d0e91 0x14e01080650e5a 0x19400880770ecd))))) (q (q (q (q (w 0x1dc019876a80ef 0xbc047803380ca 0x1d8c426899e80ef 0x1f44b9875a80fb) (w 0x38d203ec3f30ec6 0x2bc56a807f8712 0xe403b801900fa 0xbc01b80130066)) (q (w 0x5dc427408f804a 0xf6c01580310282 0x8e4032845700fe 0x1dc00c807d07e6) (w 0x4c00380330072 0x23c012802f006e 0x64042807715aa 0x4c12387cc8027))) (q (q (w 0x4c39b80190b02 0x62017c0250042 0x840098737042e 0x1f44035802f004a) (w 0x4e03280130eda 0x4a00cc5830c12 0x39443a40258216 0x4c30480250032)) (q (w 0x194002813c8033 0xbe0bf8e0c804b 0xc60ba804913e5 0xbba019c0b505ed) (w 0x844017876b0292 0xe60bd8cc0806f 0x64009884d0291 0x1d341fb867a80d7)))) (q (q (w 0x2e41b240778022 0x230436d85c71902 0x1400980210dea 0xad203ec01900ca) (w 0x1d8436a80bb0642 0x640e485c70e66 0x85c009807d0a82 0x1f603e8019050a)) (q (w 0xa43954025804a 0xa601080650e5a 0x1dac0a480530ee5 0x1de42e58007007e) (w 0x9401480650fea 0x14e009801900fa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,123707273224246),(2,136352328269855),(3,1753174),(4,864778000343646241),(5,123615579857358102141861919),(7,1761313),(8,1695930),(9,131956429242400),(10,1581239),(11,123709487775768),(12,131956831895584),(13,1121523315976249390),(14,6899793932026177134622),(15,58034269075629479643529248),(16,1523767),(18,1117024661466759200),(19,824246153252053038),(20,8301872602763130953760),(23,1013430324963827857),(24,68010157955056120810831919),(25,1013410532143800366),(26,563003285037490208),(27,38386022395874556764493911906211856443),(28,1013411083510341785),(30,87420906364974),(31,986406528176349298),(32,8523409192380924551282),(33,1008908581783158817),(34,136903627546738),(36,113259362508847),(37,8080367521303252688919),(38,12215115830),(39,1010196854678518968820970029081),(40,12214255649),(41,9150666026732671729696),(43,128657893703713),(45,1117013116325871670),(46,16107970672),(47,4442380051875163796432841204817934),(48,1040449725315358735),(49,102816619053134),(50,1581242),(51,8264853000082317615134),(52,6862891399847138951200),(53,8855495603559880081440),(54,5050891985803742064346595903783026),(55,134152365236338),(58,120411020517535),(59,6862837375893668053039),(62,1117024661465841696),(66,16107430000),(67,36574175444396339576037408),(69,132503030833198),(70,106115422855214),(72,102815948431406),(73,9150666051479267631150),(74,8670960626971792859293),(75,1058448728111824942),(79,1277980),(80,963870386419859479),(81,16175120499),(84,1040448076048335047),(88,1121523314097201198),(96,8855495628299160141870),(97,963800558974787598),(99,9150593972439249518625),(101,118210050646062),(102,9150566931048664883227),(103,9150449838560012861473),(104,1008911880117485601),(106,1117013116393349234),(107,7084252369418885275673),(108,71031291376486438624559135),(110,616563962963234386729947897911),(111,1116995521522630702),(112,32342455257719094366240774),(114,1117019163707302002),(116,16643940385),(118,136903627563189),(132,136350045315102),(134,1080982120619196528),(137,968389931717550246),(139,127008291610783),(141,72543149586752627638919200),(142,616563963000163936112596926579),(143,8265069192108703334433),(145,1058448727105191982),(148,136901479833714),(149,58034195207588390975832123),(150,118761685926041),(152,62569216512607793287782422),(155,1121523314700501007),(156,986406528108871734),(157,15101247670),(159,34156139382774984788533290),(163,68613440102104832433602606),(164,1058472921126355058),(165,571994494771501847447356047391),(167,864778000075456545),(168,102816619135090),(169,20771621603098540122172050996118028322),(170,170157800778005888907665418252958143086617),(172,7933054828629254611086),(173,8486511185786645037089),(175,119309226369078),(176,16174727283),(177,1008911880117420065),(184,8523413693231168675886),(185,8523382164185217736849),(188,131953610063959),(190,136353804320784),(192,16644300855),(194,7785345707570033508378),(197,1121514519010885746),(198,15033966688),(202,10847144912192706764806),(203,120409946300530),(205,9150593972440189042721),(206,14905419600110310195234),(208,1117009268505239666),(209,8301746485477669019678),(210,15089589791725851959306),(213,12081004712),(215,554655171942866124855616847905),(216,123157516910679),(218,127004935774254),(220,127005875298350),(221,1085494515131858990),(222,5030634338627616797504768607928366),(223,136354609979506),(226,136354878406814),(230,1035948323033202742),(231,450657327019011344221692411935),(232,510086308066316298666669162527),(233,75264266387669292573155374),(234,1040455770146414638),(235,129205167038621),(236,942113),(244,15436791990),(245,136903896260761),(248,129205167022126),(249,113261912186958),(250,297137347494842347175700660264),(251,1581171),(252,842273745968218226),(253,824258247879999602),(254,1117013116325929074),(255,1581089),(259,1085494515199189038),(260,126458870521952),(261,127008090218611),(264,100615985537169),(266,4612122917624323768337),(267,1040432129907769390),(273,94019452526638),(274,96768433111086),(275,968390482010407065),(276,16644751553),(277,93469629595694),(280,4612231004564197179424),(285,4612194984014454841361),(288,508942496047759407),(289,963836847221080096),(290,1058472920454783090),(293,97318121644078),(294,132503030800430),(295,9150593980686123450457),(296,1040449725315334258),(297,16644882465),(300,1117015867520909405),(301,129208120172658),(303,8302025743848803926161),(305,117660630065216),(307,74962034734607802572284018),(308,4169428075404805398542),(309,539796867865413244000364052512),(310,127005942538286),(311,414381199000330269),(313,563013181447299101),(315,9150566911256583331915),(316,12148170866),(319,12282388594),(320,12550824050),(321,8523382168583600185458),(322,12483739807),(323,508942496047685664),(331,1053945127477592111),(332,1121523315238363278),(335,833264898251276334),(337,118207567044679),(338,2914842299064660647967),(340,8892371096552592826482),(342,103915459821614),(343,1080966727187955758),(344,93469830922286),(345,1085494517078237230),(347,1040428282355720238),(349,8670987648019868377134),(350,8597025012095827361942),(353,105565599793213),(356,450593),(357,1116998272919207993),(362,4612230989720387321881),(363,614054529363309102598229131288),(364,87421443252270),(368,126456119107681),(369,8301854571868054609943),(373,571991774098003852970551402610),(374,75264635128894884081279129),(376,1080969475833340048),(378,1116998273120780440),(385,8634098642579073851438),(387,1085494518957351078),(402,9187523502030688821363),(406,869297544567799922),(407,123705662242846),(408,8523364137141049483310),(411,113809185431598),(412,1823983689890258959),(413,510086307623468329112218894367),(414,8375664084310824402990),(415,2914878327861612371993),(416,1058466321506164782),(418,1008911879848075288),(419,62266763971481635616194582),(420,15052993577442018426905),(421,842268247806033966),(425,1035946124346056751),(430,1035928530347876399),(431,1040455223410811022),(432,96768432914478),(440,15436529788),(441,14228750536),(443,1085468126920122414),(444,1058448729051447342),(449,69823399115010378799210528),(450,1053945129088532527),(451,74960485203586613615755328),(452,4612194960923368480800),(453,136354475810912),(454,136901412257846),(456,1490977),(457,539804121272684911145398009888),(459,123315045737123898165157920),(460,1058449279075696686),(462,1058448728715903022),(464,9150539939142346096754),(467,136353267212366),(468,1080993118353580239),(471,1040432681274720302),(474,594273484366368263637007982624),(475,72844680538322124657705006),(478,132503232192558),(479,1103511113872875566),(480,118761685434482),(481,581897712522198550910600110126),(483,1085458779393343534),(484,1058448727104962606),(485,16643448862),(486,37783101309056311812956207),(487,539799890179962280573300899872),(488,1040432129639333934),(490,1080993118353317934),(492,1040434330541932590),(495,119861063303371),(496,126458871070816),(498,69823841746828046554710062),(501,1035946125620854898),(503,1085496714423746606),(508,851246856536596505),(509,71032915266509249379713071),(512,15436882102),(513,72846451511323793389076526),(514,123709286916303),(516,8671005645374336647214),(517,64684246675877797279555610),(518,927842139223859247),(520,1040445319886348313),(521,1040437628204556334),(523,132505379938449),(524,1040432131384459310),(525,1008923428546789520),(526,74961665925842512922214550),(527,136901479964718),(529,704545),(530,8265123229802110042144),(531,118211795902578),(533,120410819158130),(535,120410953375858),(537,14430134386),(538,14698569842),(539,103366643654770),(540,119311441690777),(544,67707889381459041935024160),(545,963836847220981792),(547,12953313334),(549,986406526565695602),(554,842274846687944858),(558,1040451924875927735),(559,87421711687726),(560,1121523315238363289),(561,8265006123571978027041),(562,8597223194671640666322),(568,71032915316054894205812850),(569,101716906573991),(571,1117015867252736089),(573,4462667441652123926058495919726737),(576,842273747042017394),(579,1058472920454709362),(586,136903762043084),(589,8154429267762761384050),(594,1040432129304018990),(596,74962034432816043828830234),(597,1753143),(599,9003060573691461648498),(600,990912328974418034),(607,436899196600541213),(621,508960090112655377),(625,8523382168583801094294),(631,869297544567668850),(633,1035952173807485042),(639,14430150809),(640,129208120270962),(641,15705358563),(642,15436898419),(643,15705333875),(644,9150580471538992431218),(645,355825057190502431),(648,6899906535768945041562),(649,16107044894),(650,986406526230118514),(653,4169428075403664547854),(659,1080990919330308294),(661,85214298890254),(664,4868288391184540946464508590948383),(666,542281209981927381693565763615),(667,1053962723153625202),(673,16644489331),(681,986399382491603098),(685,100615985537057),(693,75264155662188648540119154),(694,292764214429425678),(695,1017933926738837618),(697,126459005591734),(700,4612194960922563051549),(702,130307833036989),(705,16644882547),(707,72846340961464289342849070),(711,846779546632380530),(720,1058466322915647630),(723,134155586650226),(724,134154512908402),(725,116010759012502),(732,136903292002418),(733,136905641074802),(734,136905640812658),(737,747675611052908593),(749,15053083658781287170102),(752,8671010163818981802098),(755,360331405596942367),(756,309521583406471128460841713695),(760,1040455772025569327),(761,1058472920589369458),(762,58034047696689494684598304),(763,1058466321506164850),(767,132501755133982),(785,3318039),(786,3318043),(791,12617998506),(792,1121496924475826326),(793,3350823),(798,136354475982944),(804,74960485185573310121115678),(808,120960977428594),(817,1058459725644046478),(831,1121514515386802290),(856,53801811172329814988398618),(860,127008023109787),(868,968376736504078400),(889,129208119681138),(899,131955757572208),(903,72544220164525770350887084),(911,968391028141899890),(913,72544183234994530919088192),(915,103366643630194),(916,103916399558813),(921,16644751475),(929,1121511768352768114),(938,136355885293757),(951,102815746965618),(965,4169401057656271274009),(968,8043600154838469697559),(975,1121496924475957398),(982,15436791923),(1005,1121523315238363340),(1015,128658296979562),(1017,9150296712870456139806),(1018,136352327688256),(1034,644050484533125145),(1041,12617998487),(1047,12550840477),(1049,986407080079597682),(1050,9150512907648506642489),(1059,1017933926604423282),(1064,842273746773524594),(1065,1053962723757842546),(1067,508942495779250208),(1074,34155069282441135797829663),(1075,16644882646),(1081,16644751542),(1082,16644882614),(1083,8523287577596651708530),(1086,1013423728900579470),(1091,136355885252793),(1093,8634058129426230091926),(1094,1121523315909517519),(1096,436879402505281550),(1102,995357646566055968),(1104,1053962166686457949),(1106,126456052187152),(1107,103916131229862),(1108,16644751484),(1109,136353267761230),(1110,117660630564928),(1111,117659959279646),(1113,14362787964),(1116,1008911880251736097),(1117,101167351980146),(1119,136353804664890),(1120,136353804435486),(1122,136351656951838),(1123,103366643785774),(1124,124259109585010),(1126,124259243876466),(1132,136352328237120),(1133,136354475720800),(1134,120410080764018),(1138,1058472920119394418),(1144,78617229123610),(1145,3948040130970779901969),(1147,1121520564580032626),(1148,124259512311922),(1149,4612194978517702271008),(1150,134153036587122),(1153,1117016964818419826),(1154,123159933321309),(1156,562985691307573277),(1158,9150602976892477169778),(1163,1117016964482875506),(1165,102816753819802),(1166,481917598876090382),(1167,292764215570333719),(1168,71032952232058840738758770),(1171,8670956108524597166144),(1182,1058472920723677298),(1183,292766415130460189),(1184,508966136890007599),(1185,1053962167894270027),(1186,23878683261842879380979743),(1187,1008911880251703329),(1194,7416487435123968778406),(1203,118210788810902),(1204,846779546565165170),(1205,842274297670320242),(1206,563012083009585200),(1209,4612194984014522097711),(1212,1098993770350174322),(1215,8338770595064497520754),(1225,136355885293748),(1226,1017916332539568242),(1230,124801818386506),(1236,842273747041992818),(1237,8375384821547146109007),(1242,391232578355881277534075486238),(1244,118210050842790),(1245,123707608785049),(1247,6715263390866586460175),(1253,1040449725315407986),(1254,127007620407462),(1257,508960089509019662),(1258,8855301933380122583070),(1263,134702725243050),(1264,126457662562382),(1268,1040449725517127830),(1270,1013413832088191132),(1274,124259512279154),(1281,1085494518957400233),(1282,117660630016064),(1284,563003285842886688),(1287,1044962122311327951),(1289,563003285641101341),(1290,1753203),(1294,118761685926067),(1295,15167873138),(1298,78617229123606),(1302,118209782366374),(1304,846779546565058674),(1314,4169450602749730758703),(1316,14161477815),(1317,846779546565034098),(1320,8043645160598039691296),(1322,9187518983037898793074),(1327,1022385842474016842),(1329,58035154667997338966163470),(1331,391843406298734606),(1333,119303521927200),(1338,1080987069696835665),(1339,8670983144970466771151),(1340,869297544366366874),(1341,4169256924873861890073),(1345,927827290380312637),(1346,123617277192009961460531234),(1347,124257364795506),(1348,4612167953620597465117),(1349,292759816382890001),(1356,824246703410585742),(1357,70730425570698809547391072),(1358,8634062633025789968498),(1359,554659404363592176053975769105),(1362,9150593986731289804832),(1366,127008090284239),(1367,510086307918688286936800813088),(1370,7969961796231957798986),(1371,126456722808896),(1375,14497276102),(1376,1085494518957662409),(1382,972895730301067417),(1386,508960090113040416),(1388,136355885252797),(1389,8855491084563197567006),(1390,120960977658043),(1391,136350045986846),(1406,102816619479190),(1407,1085496717980852429),(1408,508960090381475872),(1417,122105197422654854925770786),(1423,819708464737247286),(1424,136353335009462),(1426,4612231007314720849945),(1428,102816485294234),(1433,65892065542198983366279192),(1434,15436529779),(1435,16175120566),(1438,1116992773347090489),(1442,123707272855606),(1448,4611978784841914384401),(1449,4612122903329330552849),(1452,563003285641371677),(1453,124807925784691),(1458,3579060206901097914393),(1467,529893348768790941153716600863),(1473,711654512695975969),(1476,91812442529806),(1477,4612194984015662948369),(1480,864795044317896860),(1495,1884353),(1496,292766414593564689),(1499,1040455773166624934),(1500,126457663111246),(1506,1044962121573064870),(1507,9150296712868308394014),(1510,563012083009536042),(1511,8855495625550381531290),(1514,74961333740315296645193758),(1518,96768164479022),(1519,12349530278),(1528,355810211233259542),(1529,2914833287466285522969),(1534,119861130215514),(1535,7600923336362504347663),(1550,1116998273120755879),(1553,100616455323807),(1556,102816753819818),(1561,7600567523956274872380),(1569,1053962723422486682),(1582,131956831862896),(1590,131957033476281),(1591,981871586695684126),(1598,1058472916629209118),(1599,129204831371294),(1608,8855364996965891448886),(1612,7600878300365559554063),(1618,8855364983771751915550),(1623,8043645193034236903457),(1624,100616052662429),(1632,101167351988383),(1636,824246703410593945),(1644,486447589735653418),(1647,74957828543627195104747552),(1648,968375087236792473),(1654,124806650757288),(1657,9150566931049000927325),(1662,990912328102273181),(1663,4612194984015327404061),(1670,136899801776158),(1680,126454440845342),(1681,126456052301854),(1683,1040418382992457758),(1702,1035926881885814886),(1704,9150620988537844391975),(1705,680086977596620831),(1717,355810761995763743),(1730,136355548913776),(1738,436899197539844125),(1739,4464621008333423632416),(1745,981863890114289680),(1754,824246153520562329),(1758,8855139752660340957216),(1765,131956831314032),(1775,136354878177310),(1780,3948040130970779901981),(1782,100066162270238),(1784,136354073067610),(1785,4612194984015663063088),(1788,16644489340),(1791,981871590654828571),(1792,128658296430698),(1797,136353804828750),(1798,120408805474463),(1803,136355549462640),(1804,126456052252696),(1816,927827291655610446),(1825,136355548889175),(1826,136355549724784),(1830,118210050850999),(1846,864776896872423488),(1848,136355147202743),(1853,74960263653486750186463264),(1863,3947959048583220944913),(1868,6862891440529069260833),(1876,136355146809450),(1883,126456722620471),(1884,126456723587136),(1893,8043483061248158343201),(1904,3947959051882494025745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe2e38cdf0ec1 0x9fc21982eb08d5 0xe9403b817f011f 0x2ec3a881490eb6) (w 0x443a688bf007e 0x1ac014403f8052 0x4c03e805300fe 0x5fc05d808e80d7)) (q (w 0x1dc1c488a880ef 0x14c03f803f0052 0x4c00c807d004a 0x1b3c5d8868a80ef) (w 0xc847478672811f 0x8e4034808f050e 0x1ac03b8011081a 0xa4029807f007e))) (q (q (w 0x9403e80190026 0x4c304801300ba 0x1dcc11d877a8027 0x4403287670cfa) (w 0x19400281088033 0x94c00940258026 0x51401381ae8053 0xfe0ec8012804f)) (q (w 0xfc379891d00ad 0x2a640158c23035a 0x10c01380d11992 0xa40a2821100ca) (w 0x840098051004a 0x108c2e88148804f 0x940148027005e 0x10e010801300a2)))) (q (q (q (w 0xb0439182c30481 0xbc10880650072 0x14401280270066 0xce02180210026) (w 0x1943a480370ecd 0x33cc25440378022 0x172c70588a9019a 0xcc01b8e991d96)) (q (w 0x9c0178043007e 0x108c00780110422 0x4c0288029004a 0x172c06340278042) (w 0x4c2118065005f 0x6e46114033804e 0x12454c4037828a 0xa401b8011028a))) (q (q (w 0x4c0108051004a 0xc40a44039804e 0x19434f80d70032 0x1aca00cc0130022) (w 0x642e5817d02ce 0xcc01b8039007e 0x3c0128029004e 0x8400980510846)) (q (w 0x6603280050a26 0x9621185d502b5 0x1944a3803f0251 0x64010801300a2) (w 0x3302013c0190c12 0x844068402985d2 0x58a014c1450052 0x51403280291962))))) (q (q (q (q (w 0x9c304802100a2 0x2b7a009c0130032 0x8c200cc065000a 0x1bd437b832300ce) (w 0x19400286df0dba 0x66009860d0032 0x4405980470949 0xfd422180210db6)) (q (w 0x442e381bc804f 0x9c33a40298026 0x8436d86f50052 0x140e280110dc6) (w 0x1400985ff00ca 0x2f1c49f402780ca 0x1b7c36e80270053 0x19400280190d6e))) (q (q (w 0x38c28a8dfe804f 0x349c05981e3060a 0x1b6c37a85c71182 0x1b7c35b83210042) (w 0xa403280050dba 0x6435b8027038a 0x19400286df0dba 0x181c03280050212)) (q (w 0xd402740058026 0x1f5c16a86a68033 0x1943a9876d0faa 0x12d42ac8376804f) (w 0x10642d5817119da 0xfbc05a811701fe 0x6e400280130022 0xc606982fa8053)))) (q (q (q (w 0xcc420c8c2300ea 0x141c50181710176 0x19414281b90052 0x4c2c180050022) (w 0x1aec23f8d948053 0x1cdc3a287350d36 0xb6422f83c70372 0x140098021007a)) (q (w 0x273420e83808067 0x280c2aa85930836 0xddc159853b05ca 0x10642d581ab077a) (w 0x441f7826d016a 0xde0dc80050026 0x119c20c80311845 0x5c405d83310226))) (q (q (w 0xdc2838a030a5a 0xa401982850372 0x160c002801100ca 0x39b41c340298026) (w 0x3832018c0650eda 0x284c405403382ee 0x45c23b80270b8e 0x160c0198211013e)) (q (w 0x17d2013c0050a86 0x3fc01883f51b6a 0x1943b387790cfa 0x39ea018c5430022) (w 0x9c00280310b8e 0x2d443eb40318052 0xc43a9876d0d0e 0x9e0148065004e)))))) (q (q (q (q (q (w 0x1f1c36a82731015 0x4420685c70ec2 0x142a180270052 0x142013c0130c1a) (w 0x51400280211962 0x1403284628053 0x3a401340298052 0x12013c0130c0e)) (q (w 0x8440024031850a 0x9c07280048067 0x9c06a40378062 0x1201cc031000a) (w 0xc40138037042e 0x1401388ba807b 0x1dec10a867c807f 0x1943b3876d0ed6))) (q (q (w 0xc401c80330022 0x12605d84868087 0x5f431e8b53117d 0xc8c1c9404f9152) (w 0x443a687a10f46 0x1d8c10a867a80a7 0x3b8434940578ea2 0x3b846d140678ffe)) (q (w 0x2d4c34840699142 0x19c19180690462 0x1f3a02bc05300ae 0x1d4c3ca86871dc2) (w 0x10c027804900ae 0x9c0088033007a 0xe40028031006e 0x1dcc0248006807b)))) (q (q (q (w 0x1de43b5812b0b96 0x4403287490ece 0x1782021c027000a 0xfc0248903183a) (w 0x9c00880650a02 0x8c43b1403f800a 0x250c25f40498ec2 0x12a2027c6d70f92)) (q (w 0x13c11887c7019a 0xfc54d80530092 0xf416189050086 0x4403280310072) (w 0xc6009860d006e 0x108c0328033005d 0xbe018802100a2 0x241465785cb0951))) (q (q (w 0x38c1ae86f31536 0xbc068811f1992 0x51400880650052 0x9c00280390846) (w 0x1834010803100a2 0x1600986070026 0x14141ea401185fa 0xec446e4013800a)) (q (w 0xf240024021800a 0x140098103004f 0x2e0c0a6801c8027 0xccc002401d800a) (w 0xbe0f780048053 0x12018c1f10009 0x40c00240338502 0xe607d8004806f))))) (q (q (q (q (w 0x1201ec1010009 0x3cc002403f861e 0x12607e80048087 0x12027c0f70009) (w 0xc5c00240518626 0x15e18a800480a7 0x3ba032c3190009 0x24400240678022)) (q (w 0x1ae13d800480d3 0x1203ac3090009 0xc340024077866a 0x1fe4dd800480fb) (w 0x12047c8510009 0x1dbc002409193be 0x3163178004817b 0x12063cbcf0009))) (q (q (w 0x23e400240c991ee 0x34e3938004819b 0x1206ac2bb0009 0x2bf400240d791fa) (w 0x39e48d800481cb 0x12074cc290009 0x144400240eb921a 0x3c64b4800481df)) (q (w 0x12079c96b0009 0x25e400240f584ce 0x3e64bf800481ef 0x1207dc8c70009) (w 0xcf400240fd932a 0x406417800481ff 0x12081c5f70009 0xd2c00241058ca2)))) (q (q (q (w 0x42e1a980048213 0x12087ce4d0009 0x10dc002411186f2 0x45651880048227) (w 0x1208bc3850009 0x33f40024119852e 0x4864dc8004823f 0x12094c9a90009)) (q (w 0xe74002412b8732 0x5063948004827b 0x120a1ca790009 0x292c002414d855e) (w 0x25e04b800482af 0x120adc8230009 0x4400f408d811a 0x7e56e80048023))) (q (q (w 0x12031c0630009 0xedc002415d94aa 0x59622a800482c7 0x120b3c1f90009) (w 0x2334002416990ee 0x5be277800482db 0x120b8c32d0009 0xaf40024175877e)) (q (w 0x5ee1ea800482ef 0x120beca870009 0xf64002417f8d92 0x6260df8004830f) (w 0x120c7c3e50009 0x37c00241939652 0x32e065800481bf 0x1204ac0950009))))))) (q (q (q (q (q (q (w 0xd0400240c18182 0x51e0a380048333 0x120cfc4810009 0x48c00241a78812) (w 0x36606c80048247 0x120d4c1d70009 0x54400241ad8786 0x436086800482a3)) (q (w 0x6aa002c58f0009 0x2f3440541af8562 0x140c27941b38ffa 0x720decb350026) (w 0x15bc4334107820e 0x6f4281858304fe 0x3b43d641bf8026 0x140c03489f50356))) (q (q (w 0x6f40df841f0026 0x4c01b80648027 0x181c009c1bd00d6 0x59408741bd90ea) (w 0x3e448b41218242 0x140c051860704fe 0xdc0de80130332 0x1e8413b87fc8027)) (q (w 0xcc02840a38366 0x4cc01581a681f3 0xc405e80e31a46 0x5b40f44165966a) (w 0x59659a81650a06 0x7a20b6c07907d5 0x5960b28199801e 0xa5444383df0805)))) (q (q (q (w 0x1e404082b901ee 0x4a407883d30c26 0xc42c1806304fe 0x39c40b280150026) (w 0x181c0bd40f782ca 0x42619b8108834f 0x35340848b8b0d11 0x38043fb877101da)) (q (w 0x107c00a87ad0b9e 0x181c0a68505034e 0x2f7a0d3c16501ee 0x1a411181ab05ba) (w 0x69c10441b3883e 0x1efc47d87f6834f 0x4c0a685cf13c2 0x3dc3038165034e))) (q (q (w 0x6f600787ac834f 0x69e0de81a70411 0x18c018819f0881 0x5f20a6c607029a) (w 0x4c0a681bd8a06 0x5360b280f7034e 0x27c071831b0d61 0x4f4078819f02a2)) (q (w 0x1ee40de827f0062 0x5940d38013029a 0x5f402781468027 0x107c0d380131172) (w 0x4e0b2801501ee 0x3c600980cb03d1 0x32c28187ad02f9 0x12407880130222))))) (q (q (q (q (w 0x10c462140138026 0x18340bd40f18062 0xcac1a740f78a0a 0x1cb400186bb0e8e) (w 0x1d456c85a68223 0x9c07b801280eb 0x51e2008012804f 0x4c1e980f700c5)) (q (w 0xdc01340f7828e 0x18240b68866829b 0x4c0a680d50a0a 0x1d2013c02701ee) (w 0x160c13f81571192 0x1d60138503028e 0x51c03a85830251 0x287a03ac0130c12))) (q (q (w 0x1d401385030b06 0x27a009c0130c12 0x9e0c681070286 0x1d608284350a11) (w 0x2f142198993095d 0x1d44828243155a 0xd5c1818bdd01be 0x4f40c6816f0286)) (q (w 0x356309818900ae 0x4c06a80270c25 0x10cc24183a0804f 0x15c0138873155a) (w 0x9e03480130a86 0x2a742b38cd91be1 0x385c6fc8ea91156 0x9c2a1813d10e6)))) (q (q (q (w 0xca013c06503ba 0x6aa013c0270a86 0x2a7c3b5408d811a 0x16a206ac7730cfa) (w 0x21cc2198aad0eaa 0x4c2a180d30066 0xa7421985a881bf 0x164c02c858681ef)) (q (w 0xdb427f857d05ea 0x11c21985a915b2 0x6ac0dd853b049a 0x9c009860f01ee) (w 0xc42a1805700d2 0x150c01980df10e6 0x21ca013c543017a 0x15e00980270d72))) (q (q (w 0x3aa44558a891be1 0x27c46280599bf2 0x9c03e80370226 0x15e2a180570062) (w 0x27c308801d0319 0x11c04b401d8012 0x259a04bc2b70496 0x5c404640df80f2)) (q (w 0x184a046c0130826 0x2442d3852510fa 0xcdc11581af04f2 0x23c41b040f78212) (w 0x15c01380e3118a 0x3e410289ec820b 0x3dc309810505e2 0x15c0468027009e)))))) (q (q (q (q (q (w 0x21ca07bc0130a86 0x89450f852501be 0x9c009854300ae 0x13c02c809e820f) (w 0x234083822d0c92 0x9c01b80f700ae 0x16600985430182 0x164046c04f0039)) (q (w 0x1ba02cc543004e 0x22c0d582790122 0x4c02c8207020a 0x23401380570a86) (w 0x63a013c0270a86 0x24c283803100d6 0x68202bc013004e 0x6ac0b4838106d6))) (q (q (w 0x3cc047815701ce 0x28b4034806307a6 0x63c1e881b904fe 0x24c02b827f00b3) (w 0x56a02bc013004e 0x14a40d58177114e 0xc403485071406 0x4c01380570372)) (q (w 0xebc07f830680df 0x1bc11281630116 0x4c01380570372 0x9b402c80ea80af) (w 0x4c013805704fe 0x1cdc5808730804f 0x74439a40578e82 0x174c6f6873f0e8e)))) (q (q (q (w 0x1be2e9815e80b3 0x4c2938abf1429 0x2852045c0310a0e 0x22e009808b06fe) (w 0x23604580f11429 0x23448285d300ad 0x6ac30481010116 0x9c01885070036)) (q (w 0x22e2045c0690026 0x6c0d586090202 0x1a400980310a0e 0x6e04580270c16) (w 0x20450a806f08cd 0x285200dc01b00f2 0x19403d808309c6 0x14a018c01b0026))) (q (q (w 0x2c4029c1ab00ee 0x26d4377406f86fe 0x1bc437b89d50dd2 0x9c0378a1480ef) (w 0x9ba037c01b0026 0x22e06c87350842 0x22c4ea834f0dbd 0xc6c48289e9000e)) (q (w 0x27c041807b066e 0x4f4091812b0c12 0xc400980270c16 0xdfc293406f80de) (w 0x28542838013155a 0x1be00d819300de 0x22e0d481ad0355 0x22c28381d500a5))))) (q (q (q (q (w 0x1bc018801b0026 0x2d6c2358a1480a7 0x20c03d8b91044a 0x182c0bd813d0256) (w 0x164029801b004e 0x64c037803100a6 0x1ae450a40318036 0x2852029c0310026)) (q (w 0x8141128b5b01be 0x5ec062809719da 0x6c01880530026 0x1bc027805880df) (w 0x1be018803700a6 0x1c2fe818508c9 0x17440af87350e6e 0x5d407486090ba6))) (q (q (w 0x13c02c80e302f6 0xc4029803700de 0x6e00d8013004e 0xc60848337035d) (w 0x2f7200dc1d90035 0x2ff2029c3370496 0x65c008c8b30022 0x182c1bd837f000e)) (q (w 0x4c00d80270162 0x2f7402a812480b3 0x8e125802303b6 0x1dc06a85c3069d) (w 0xdcc0388023008e 0x1d0c2f685bb08ce 0x126c219837d0b52 0x2c43058609021a)))) (q (q (q (w 0x4c013853f036a 0x2ff458f80568047 0x6c45ee802b14ce 0xcea023c609000e) (w 0x6ac023824b14ea 0x182400381b100d2 0x14dc1dc8023115e 0xcc18d834300b2)) (q (w 0x6c060860b01a6 0x9c03481ab036a 0xcec0d840238026 0x15a023ca7500ee) (w 0x8c05e40558bb2 0x36c20540238036 0x6443a185ed00ee 0x1e4040807301ae))) (q (q (w 0x18241bf80530226 0x6d403e80e30c16 0x2c400d80c1007e 0x2552029c013004e) (w 0x1c1c080470496 0x35c3a185ed08ce 0x182c30480790102 0x2c401f807d0182)) (q (w 0x14c00981b5004e 0x8c03481ab0036 0x1440278342807f 0x11e013860b0066) (w 0xab4015813300ed 0x38c060860b0c12 0x3ec00980270036 0x8c00d8031008e)))))))) (q (q (q (q (q (q (q (w 0xd0c07c4031807e 0x287c29280de808f 0x3ea028c013044a 0x1540034053840a) (w 0x14c01b8051120a 0x182c304804f008e 0xc401f8023004e 0x1a011c3910036)) (q (w 0x11421a80118022 0x9c01185b90c16 0xa417640318036 0x16f4018801d128e) (w 0x1824305802304f2 0x9c30380270036 0x4ac0778b908037 0x8940e98015027a))) (q (q (w 0xa7c0d98129083e 0x9c0dc8bdf05ba 0x61a00ec01b0026 0x4c00d801d00f2) (w 0x6c0658a148037 0x1c2ec804c803b 0x9e00d80cb0047 0x6c013801d042d)) (q (w 0x35ac3d040138026 0x2fc4009401b9aa2 0x12dc08f86ba803b 0x274c58084c70746) (w 0xa60888736804f 0x1cb411c8747004e 0x1cd447d8028804f 0x1d1c3968239004e)))) (q (q (q (w 0x9c3058542804f 0x58400987310e82 0x82c2e980131932 0x9e2e9815f166a) (w 0xa642b82c1021d 0x26415140318fea 0xfcc5f88ad50bce 0xb045c48bde807f)) (q (w 0x204063404590ae 0x11a4233802f0a4a 0x3b43cf85f90356 0x1ac05c80e5021e) (w 0x9c00a8613008f 0xbc0d5404f942a 0xafc03280e7036e 0x543fa40518572))) (q (q (w 0x9c027860900a7 0x154014805c80ab 0x1ccc013804f0026 0x1db2014c04f0c12) (w 0x13e3ba8767007e 0x9c00980290215 0x2812014c0290f5a 0xfe3b3876d007e)) (q (w 0x15a40e3838f03e9 0x139c4a0858b0876 0x1f541f9885709d2 0x8e42e387fd0fce) (w 0x1daa02ac3a70a2e 0x2c0447d84b7003e 0x15e00a877b0eda 0x11611c803b0089))))) (q (q (q (q (w 0x8e41a7815310ad 0x116022805680b3 0x1ebc3d38df30f6d 0x11450282390ba2) (w 0x1643cd4045802a 0x1bf43d180150ece 0x11400985dd0a2e 0x1160148013004e)) (q (w 0x1fda027c04f1409 0x38042e7870300b2 0x542ee8045009e 0x1160148013004e) (w 0x160c00a8055007d 0xa40098027008a 0x11b408e86ae807f 0x1f443ef83970692))) (q (q (w 0x541a68774808b 0x11405986ae809f 0xd43ef83970692 0x2a1402740358fa2) (w 0x201438287df006a 0x4c00a87750466 0x148c23440458f3a 0x13e24983250166)) (q (w 0x2f7c02781550d5d 0x8bc11980450582 0x1e7438287df0026 0x1f4400a8775100a) (w 0x1140058034808b 0x20143ce87050026 0xfc3838d851b96 0x1bfc02c400b804e)))) (q (q (q (w 0x2a01ac7af0f6e 0x9c029803f8c12 0x1c2402c880a808b 0x145c02285c70ffa) (w 0x160c01f80290026 0x18246c2403f807e 0x1bda005c00b007e 0x1bbc3748ca512e6)) (q (w 0x9c00a86df0052 0x1824009800b0de2 0x181c005c00b15be 0x6540f2821c8053) (w 0x6404d8633034a 0x6601d8bf10466 0x264071806b00a1 0x4c01d8bf10266))) (q (q (w 0x128c4848066807f 0x13e1d2850a808b 0x3402780450f8d 0x188c31280a70002) (w 0x8cc1178b1305ae 0x1c2440585170032 0x4c15087fd0fce 0x12dc00f82588003)) (q (w 0x16cc1938603001b 0x4cc40587d50002 0x1812000c0130076 0x1b5419582190a92) (w 0x142c3e383a30aa6 0x11b42348375009e 0x202c3ea800d09ca 0x264000852b0076)))))) (q (q (q (q (q (w 0x141c3fe8ac1003a 0x174439987f5007e 0x2c01480150b8e 0x1834009803b004e) (w 0xa41d340018016 0x601485830002 0x6000802915bd 0x42c0138607008d)) (q (w 0x9c00985d1000e 0x283c636810e8017 0x1dc4303800d955a 0x662e78015140a) (w 0xd40098b89176d 0x17442ee80130472 0x6628380190b9e 0x174400c800d0f61))) (q (q (w 0x2c2e881370a0e 0x2e30380270002 0x1eb4013810b0025 0xc4399400b8016) (w 0x2c00a80131b0a 0x1ac08b400d804e 0x2ab42368aa48033 0x117430685c70e66)) (q (w 0x3400580270e66 0x76400585830002 0x42e9804c8003 0x362638cfe8017) (w 0xb0442b817f1409 0x1ac04280b50572 0x76400580010026 0x7e2a186070017)))) (q (q (q (w 0x19401781210e65 0x64005860700d6 0x4024801f0026 0xb046de400183ee) (w 0x1cb45f987668017 0x7e34f86df0033 0x4a013c8570a61 0x38c0b3402990ae)) (q (w 0x4c5f881330132 0x4c01d800100c6 0x1a7a018c00100c6 0xd63b6876716ca) (w 0x1cc2013c027000d 0x7401fc6a1058e 0x31f40098035004e 0x412d80a1000e))) (q (q (w 0x4a013c607128e 0x9c4394035868e 0x46a013c00104b6 0x31f40098035003a) (w 0x17cc12f40358002 0xe42668095108e 0x14040a28009029e 0xd2022c0010292)) (q (w 0x182416580450c1a 0x412d80a1004e 0x4c42b801e804f 0x116000810d128e) (w 0xf8439e8c910a35 0x43411c803b054a 0xfe01f80130002 0xfc34b82c70db5))))) (q (q (q (q (w 0x2cdc01380451d72 0xfe01381e9004e 0x1aea00fc01f0025 0xb8c3a380031212) (w 0x4c01d8135008b 0x9c01f801f1772 0x182459e404798fe 0x66401f801f008e)) (q (w 0x3f45244027804e 0x413f850111ca 0x9c01886de807f 0x1bd2027c947008f) (w 0xa4378860705c2 0x432028c6e9007e 0xa1c378405390ae 0x2f1c00286070636))) (q (q (w 0x13c01880510582 0x9c0098001128e 0x183401486f0809f 0x13c02380310346) (w 0x18244334029804e 0xfc0278029001e 0x251c00f4027804e 0x176464c8134803f)) (q (w 0x1cdc648896c8053 0x8e4432873f0e8e 0x11e0098001021a 0xec2e688910d65) (w 0x1d145928734809f 0x37e4027869b0272 0x4023860711b6 0x29ec08640478026)))) (q (q (q (w 0x7c4a380010026 0x22ac30387310d42 0x7c4a38027008e 0x1c0508028808f) (w 0x251c00980470053 0x2b6c522810c808f 0x181c027c0010026 0x1b8c01388c50dee)) (q (w 0x22bc023801f0dd2 0xb8c00e401f808e 0x11e19f8012803b 0x1cd200cc0190025) (w 0x1d1c09c8003039e 0x11e00080470e7e 0x6402386091155 0xa400f8027002e))) (q (q (w 0xcba00bc3910026 0x1b6c34b801314f6 0x5c36f86db0592 0x251c0188017803e) (w 0x402780628033 0x40a886e90c0e 0x1adc1fc8114803f 0x7c37a87f316b2)) (q (w 0x1ba434b800102a2 0x2b6c52286f0803f 0x1ba400f88c10c0e 0x4c0a880190dbe) (w 0x400b8063004e 0x5c00780308033 0x45435b401f8dbe 0xd3c013c31b0656))))))) (q (q (q (q (q (q (w 0x7c11c803102a2 0x4c007860d021a 0x7e00c80170002 0x33a00cc6090031) (w 0x6401884230b96 0x644604017802e 0x91200bc01f002e 0xf422540198002)) (q (w 0xf444e84b0803f 0x4343bd83cf001e 0x181c00787670002 0x400f8a508053) (w 0xa43bc847f001e 0x7e3b6869f002e 0x4c06880430231 0x7c45640298002))) (q (q (w 0x5a00fc8d90c12 0x59a023c01f02fe 0xf6000803d016a 0x13e00f803f156d) (w 0xf40be89ab0ed5 0x1dd4027877302a2 0x7c3b380170002 0x11e30380470ed2)) (q (w 0x59c02180d114a1 0x7c00b803d016a 0x11c3bc847f0002 0x98a01ec69f0eda) (w 0xf4304877902fe 0xfaa00fc017003e 0x2dc00080170032 0x1404066403d802e)))) (q (q (q (w 0x5ac1a240478002 0x1a9c53d8736809f 0xf402381e880a3 0xda429f892080ab) (w 0x324017870f0356 0x7a428084710a02 0xf6000803d00aa 0x7c000800f00a5)) (q (w 0xf4029c2cb0026 0x4c42b8e4280ab 0xb2c00f88db009e 0xf602a8007007a) (w 0xa1a027c00f10ad 0x1ce43a385db150a 0x4c16382d10df2 0x4086800f08a6))) (q (q (w 0x1ad41e686ac80ab 0x1774009804f00aa 0x14428b8001021a 0x4086800f0026) (w 0x3c557801f007a 0x4c00f8001021a 0x13c1638e1880a3 0x5c0868051009a)) (q (w 0x13e0008013003e 0x7cc3c585d90d35 0x5c01481790362 0xa60278007007a) (w 0x181c014887300a6 0x4bc1e5804c8053 0xa630480170052 0x1340148181002d))))) (q (q (q (q (w 0x10c0054029802e 0x9fc00981670572 0x5c00f80290002 0x2e0148017016a) (w 0x2c01ec55b01a1 0x27a027c029002e 0x2f540b380431212 0x54413f812f0176)) (q (w 0xfc30388670002 0x4c02481168087 0x10c028c00104fe 0xa4027801f002e) (w 0x18340148017007a 0x4c01f835c803f 0x7c005814500a2 0x4c2005c0170052))) (q (q (w 0x1a7c396876d013a 0xdfc1e980630dbe 0x43442b8aad08da 0xf4c03182cb0026) (w 0x3ae200bc0010016 0x400583d300c6 0x15b459986a6803f 0x1f6c141888d01ba)) (q (w 0x11b414c802b0002 0xf4c0318425155a 0x43ed8283111a 0x1b6a014caad08da) (w 0x298c014869714f6 0x4c14c810d0056 0x400583d300c6 0xf628083a88053)))) (q (q (q (w 0x5cc1d18a5f0199 0x2d6426d86bb0cf2 0x1cdc39f87470822 0x18c255869b0e82) (w 0x22b4000803d07a6 0x2c1e980630052 0x15e435d40438002 0x13e3a080030e8e)) (q (w 0xa400886090085 0x400583d300c6 0x401040298c0e 0x140c2b940438016) (w 0xf4c031804300a3 0x10e01480010016 0x62a00fc029003d 0x12540ac8427143a))) (q (q (w 0xac34480538cc6 0x4c2eb856d1516 0x41e980631c32 0x19e4015805280ab) (w 0x4c029ca8b026a 0x15400083d300c6 0x2fc504838c80ab 0xdc470c809d10ae)) (q (w 0xf4c03180550f22 0x4086800b0086 0x31fc0098029003e 0x400583d300c6) (w 0x15653d80128087 0xca40ce83390269 0xd441a782d1059a 0x1ce437c80130472)))))) (q (q (q (q (q (w 0xb34070813e80af 0x15c04d885705a2 0x159c02a87390e7a 0x18c3f783711c32) (w 0x4c000800b07a6 0x7a408680431a46 0x2c1e98063003e 0x7e30380290002)) (q (w 0x2c1e9806311b2 0x232405440298002 0x18c00980330be2 0x10e57f800107a6) (w 0x7f4020814b0fa9 0x41e9806310e6 0x5c512835e8083 0xfa200bc00b003e))) (q (q (w 0x1acc348840f102a 0x28941f440558b9a 0x5c02a8679081e 0x4c59080291516) (w 0x41e9806310e6 0x128200bc00b003e 0x27a44458427008a 0x2ab402080170132)) (q (w 0xb2c009887307f6 0xa41e98063003e 0x7c462800b0002 0x400583d300c6) (w 0xf4c031801f10ea 0x251a00bc0010016 0x18c00b800f0276 0x5e000800b07a6)))) (q (q (q (w 0x5c02689cb0955 0x400583d300c6 0x386453d8c5c803f 0x4c303804d1d6e) (w 0x5c00583d300c6 0x7c43a8001003e 0x2c00083d300c6 0xf4c0318390802f)) (q (w 0x2e00580170002 0x1cc200bcbf10f41 0x28400b85cd17e2 0x4c3058c7d04b6) (w 0x5e00580150002 0x21d400fc60b0015 0x5c00580150053 0x23ec02f86a4802f))) (q (q (w 0x116009803b0002 0x2d94003813904d5 0x1a9a026c0010026 0x4345f986b5008a) (w 0x4c00580010c1e 0x22ac009803b0186 0x11600f800b002a 0x22ac00580150039)) (q (w 0x2c00f8015008a 0x1cd409c8b76803b 0x1cdc00186bb1512 0x1d1c39f8741009a) (w 0x5400e87310d36 0x2c3078013002e 0x2c00a88c50002 0x28246f84017803e))))) (q (q (q (q (w 0x541c58df90082 0x18443058517049e 0x54462800b002e 0x54014800b0c16) (w 0x7c1e540178016 0x5c2238017025e 0x2c00a83910016 0x5e000893c8017)) (q (w 0x4c01a8bf11069 0x1d9c7368b00803b 0xa61da8012803f 0x1d9a01ac1eb0015) (w 0xd40f4404197e2 0x21d201ac613008e 0x40c01a8607008e 0x21945dc40358002))) (q (q (w 0x408680131d6e 0x1cf46488268808b 0xf84022872d1932 0x348c0098001021a) (w 0x11e000825a808b 0x62a01ac0350022 0x229433182270066 0x2c09a802b005a)) (q (w 0xb600981e90002 0x4c01682a710ad 0x4029402d98ba 0x2641e0404d8026) (w 0x11475c802d009a 0x400581e90926 0x72016cc7f006a 0x11c439401d814a)))) (q (q (q (w 0x365c00d4035805a 0xd443a401b8472 0x2ac318402d805a 0xd6000827f0016) (w 0xfc01a80311bbd 0x181c016c02d006b 0x22ac6a98486808b 0x4022801310e6)) (q (w 0xb400085010086 0x10e63f804510ea 0x181c01f8ddf0062 0x1824016c02d0086) (w 0x4c00d8028807f 0x1cb405280408037 0xf400b80070026 0xa6000802d0c1a))) (q (q (w 0xa4027803f0039 0x5c003860d007a 0x5e01680010026 0x2c000848d1065) (w 0x2ffc39680c3003b 0x29da014c013005a 0xa42d084050856 0xa60168001124e)) (q (w 0x2d1200dc60d0035 0x1d1c00186bb0af2 0x1c01080130036 0x400b8029003a) (w 0x4b2001c03f005a 0x5e000800b0866 0xfc001814910e9 0xd463f802d0002))))))))) (q (q (q (q (q (w 0x2a00dc3910007 0x7ec239401d8156 0xbc00e808f0572 0x2c000827f033e) (w 0x400180090036 0x6e00f87748007 0x2c00d84611159 0x15ac258401b8c0e)) (q (w 0x22b400ec0390002 0x6e75c876d0036 0x30ca00fc5350025 0x7c3cd8a831c62) (w 0x4230842f021a 0x1e5200fc4ab0016 0x6c44a2800708c2 0x4c00f87d10472))) (q (q (w 0x12aa00fc6070016 0x6c028801f003a 0x1b44df401b8006 0x2c00080130056) (w 0x1aec5f88731026a 0x33200ec013001a 0x19e40b983a3133a 0x11644b984db1922)) (q (w 0x159c00686bb003a 0x4c39f87410e8e 0x181c0008139000e 0x40e640078e5a) (w 0xc00d8737000e 0x2c2498016800f 0x4d2003c0070022 0x2914371400d923e)))) (q (q (q (w 0x1bdc56d88af08c2 0x1b7c009800b0de2 0x181c00180070dd2 0x1e00386db1a42) (w 0x184006401191b2 0x385c43282391156 0x1c005801110e6 0x2b4128400d8026)) (q (w 0x46439800b0002 0x1d143a080871922 0x1c006872d0e6e 0x14ac025400d8026) (w 0x4c455803b17e2 0x10e200dc001000e 0x400d8aad0506 0x16c00388730016))) (q (q (w 0x10e200dc0070002 0x1c7c55a841708f6 0x1a440718bf10132 0x23cc099822d0daa) (w 0xec4a283a51bd2 0x173400580010026 0x29ac556401d897a 0x37e425e801d1156)) (q (w 0x236446d8ea91be2 0x3400080070552 0x1c43980030036 0x60c0448126803b) (w 0x23cc099867901c6 0x2c0098c990e62 0x1cd400082a90706 0xc6c19586bb10e6))))) (q (q (q (q (w 0x1d1c39a84bd0bd2 0x1cb439b873f0e8a 0xc006801b003a 0x23140038875000e) (w 0x44294007800e 0x6e0188006801b 0x4c1a782391a19 0x2c17480050636)) (q (w 0x2302002c6df0002 0x9c118400d801a 0x1bd4006815118de 0x6c36f86e9000a) (w 0x160018001000e 0xb9407a40078722 0x36005800102ba 0x140018007004a))) (q (q (w 0x18c40a0815a8037 0x108c00585cb0336 0x1c13f80050012 0x1824002c01b0002) (w 0x2c2468016800f 0x1e003800510e6 0x5040ab40178062 0x172c051401b8072)) (q (w 0x340ee801b1c8a 0x3c2118009033e 0x18241e9860d002e 0x1c0318003000a) (w 0x94c00b40038002 0xe00286090006 0x2b34047852501d5 0x2c24680b319c2)))) (q (q (q (w 0x2304304800104fe 0xc00280070c12 0x1430480031bbe 0xc00c80228007) (w 0x4c0248118800b 0x1600280030002 0x4001867f0015 0x2cdc309800503d2)) (q (w 0x2c001807f000a 0x2bc0248166800b 0x2c0008003000a 0xa002c60b0007) (w 0x1d406940078452 0x1401b80010066 0x22ac47d8df08013 0x1c086838b1bf2))) (q (w 0xc00480150002 0x7fc001860f000a 0x5400840018006 0x60018001000a) (w 0x18440008baf0005 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h59 h67 h69 h73 h95 h126 h128 h136
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4162,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1108 82),Z2040,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u73 (R u65 Z450 65) 73),(R u73 Z1280 73),Z2247,Z3906⟩,⟨Z660,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2525,Z3997⟩,⟨Z813,(R (R Z1794 u67 67) u97 97),Z2859,Z4083⟩⟩,⟨⟨Z287,Z1161,Z2076,Z3427⟩,⟨Z522,Z1341,Z2275,Z3928⟩,⟨Z717,Z1503,Z2624,Z4029⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),Z2948,Z4112⟩⟩,⟨⟨Z336,Z1202,(R u98 Z2148 98),Z3632⟩,⟨Z593,Z1394,Z2339,Z3947⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1551 u126 126),Z2696,Z4046⟩,⟨Z970,(R u98 Z1937 98),(R Z3012 u126 126),Z4128⟩⟩,⟨⟨Z398,Z1231,Z2205,Z3823⟩,⟨Z617,Z1426,Z2435,Z3967⟩,⟨Z791,(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),Z4063⟩,⟨Z1027,Z1988,(R u59 Z3075 59),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4166 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),Z2044,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u73 Z486 73),(R u18 Z1299 18),Z2254,Z3912⟩,⟨Z674,Z1478,(R u34 (R u18 Z2551 18) 34),Z4013⟩,⟨Z817,(R u34 Z1801 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4095⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1180 u95 95) u119 119),(R u73 Z2094 73),Z3489⟩,⟨(R u73 Z539 73),(R u59 Z1356 59),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3933⟩,⟨Z721,Z1515,(R (R Z2642 u119 119) u123 123),(R Z4033 u126 126)⟩,⟨(R u82 Z914 82),Z1877,(R (R Z2961 u123 123) u125 125),Z4116⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1213,(R u98 Z2158 98),Z3639⟩,⟨Z601,Z1401,Z2356,Z3952⟩,⟨Z779,Z1623,Z2710,Z4050⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),(R u63 (R u59 Z3023 59) 63),(R Z4132 u126 126)⟩⟩,⟨⟨Z402,Z1248,(R (R Z2221 u111 111) u123 123),Z3856⟩,⟨Z628,Z1430,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3972⟩,⟨Z795,(R u98 Z1735 98),Z2756,Z4068⟩,⟨Z1048,(R (R Z2009 u111 111) u119 119),Z3087,Z4150⟩⟩⟩,⟨⟨⟨Z185,Z1126,Z2052,(R u128 (R u127 Z3300 127) 128)⟩,⟨(R u73 Z492 73),(R u82 Z1319 82),Z2258,Z3916⟩,⟨Z703,(R Z1494 u95 95),(R u98 (R u82 Z2583 82) 98),Z4019⟩,⟨Z827,(R u98 Z1826 98),Z2904,Z4103⟩⟩,⟨⟨Z310,Z1186,(R u73 Z2103 73),Z3498⟩,⟨Z545,Z1375,(R (R Z2325 u111 111) u125 125),Z3937⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z1529,Z2652,Z4038⟩,⟨Z941,Z1892,Z2966,Z4120⟩⟩,⟨⟨Z382,Z1217,Z2166,Z3670⟩,⟨Z607,Z1411,Z2364,Z3957⟩,⟨Z783,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4055⟩,⟨(R u82 Z1007 82),Z1955,(R u63 (R u59 Z3030 59) 63),Z4137⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u73 Z1264 73),Z2228,Z3895⟩,⟨(R u73 Z645 73),Z1440,(R u128 Z2478 128),Z3977⟩,⟨Z805,(R u98 Z1742 98),Z2782,Z4073⟩,⟨Z1064,Z2016,Z3112,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2058,Z3323⟩,⟨Z512,(R u82 Z1329 82),Z2267,Z3922⟩,⟨Z711,(R (R Z1499 u95 95) u125 125),(R u59 Z2596 59),Z4024⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R u59 Z2916 59),Z4108⟩⟩,⟨⟨Z318,Z1191,(R u34 Z2122 34),Z3559⟩,⟨(R u73 Z554 73),(R (R Z1390 u95 95) u123 123),Z2330,Z3943⟩,⟨(R Z771 u95 95),Z1540,Z2679,Z4042⟩,⟨Z961,(R (R Z1904 u69 69) u97 97),Z2989,Z4124⟩⟩,⟨⟨Z386,Z1225,(R u59 Z2180 59),Z3765⟩,⟨Z613,Z1421,(R Z2378 u126 126),Z3963⟩,⟨Z787,(R u128 Z1650 128),Z2745,Z4059⟩,⟨(R u82 Z1011 82),(R (R (R Z1982 u47 47) u55 55) u167 167),(R u63 (R u59 Z3037 59) 63),Z4141⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u73 Z1271 73),Z2236,Z3901⟩,⟨(R u73 Z651 73),Z1445,Z2499,Z3983⟩,⟨Z809,Z1777,(R Z2800 u126 126),Z4077⟩,⟨(R (R Z1075 u69 69) u81 81),Z2025,(R u128 Z3116 128),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4163,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u82 Z1109 82),Z2041,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u73 (R u65 Z452 65) 73),Z1288,Z2250,Z3907⟩,⟨(R u73 Z663 73),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2537 u81 81) u97 97),Z4005⟩,⟨Z814,(R (R Z1795 u67 67) u97 97),Z2878,Z4085⟩⟩,⟨⟨Z288,Z1167,(R Z2088 u9 9),Z3428⟩,⟨Z529,(R u59 Z1345 59),Z2276,Z3929⟩,⟨Z718,Z1504,Z2630,Z4030⟩,⟨(R u82 Z909 82),Z1852,Z2958,(R Z4113 u126 126)⟩⟩,⟨⟨Z346,Z1210,(R u98 Z2151 98),Z3633⟩,⟨Z594,Z1395,Z2341,Z3949⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1552 u126 126),Z2697,Z4047⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),(R Z3016 u126 126),Z4129⟩⟩,⟨⟨Z399,Z1234,Z2211,Z3848⟩,⟨Z618,Z1427,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3969⟩,⟨Z792,(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),(R Z4064 u126 126)⟩,⟨Z1038,Z1997,(R u59 Z3079 59),Z4147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4167 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),Z2045,(R u128 (R u127 Z3297 127) 128)⟩,⟨(R u73 Z488 73),(R u18 Z1303 18),Z2255,Z3913⟩,⟨(R Z694 u142 142),Z1479,(R u34 (R u18 Z2557 18) 34),(R Z4015 u126 126)⟩,⟨Z818,(R u34 Z1810 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4097⟩⟩,⟨⟨Z300,(R (R Z1181 u95 95) u119 119),Z2096,Z3491⟩,⟨(R u73 Z541 73),(R (R Z1362 u31 31) u155 155),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3934⟩,⟨Z722,Z1516,(R (R Z2645 u119 119) u123 123),Z4034⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1880,(R Z2962 u123 123),Z4117⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1214,(R u98 Z2160 98),Z3641⟩,⟨Z604,Z1404,Z2357,Z3954⟩,⟨Z780,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4051⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),(R u63 (R u59 Z3024 59) 63),Z4134⟩⟩,⟨⟨Z403,(R Z1259 u9 9),(R (R Z2222 u111 111) u123 123),Z3857⟩,⟨Z632,Z1432,(R (R Z2461 u64 64) u176 176),Z3974⟩,⟨Z796,(R u98 Z1736 98),Z2762,Z4069⟩,⟨Z1051,(R (R Z2010 u111 111) u119 119),(R u128 Z3108 128),(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1129,Z2053,(R u128 (R Z3316 u126 126) 128)⟩,⟨Z497,(R u82 Z1323 82),Z2259,(R Z3917 u126 126)⟩,⟨Z706,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z4020⟩,⟨Z829,(R u98 Z1827 98),(R Z2908 u119 119),Z4104⟩⟩,⟨⟨Z314,Z1187,(R u73 Z2106 73),Z3506⟩,⟨Z548,Z1381,(R (R Z2326 u111 111) u125 125),Z3938⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z1532,Z2666,Z4039⟩,⟨Z948,(R (R Z1900 u69 69) u97 97),Z2972,Z4121⟩⟩,⟨⟨Z383,Z1218,Z2170,Z3706⟩,⟨Z610,Z1412,Z2368,Z3958⟩,⟨Z784,(R (R Z1632 u64 64) u160 160),Z2732,Z4056⟩,⟨(R u82 Z1008 82),Z1958,(R u63 (R u59 Z3031 59) 63),Z4138⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1265,Z2229,Z3896⟩,⟨Z647,Z1442,(R u128 Z2480 128),Z3978⟩,⟨Z806,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2783,Z4074⟩,⟨(R (R Z1070 u69 69) u81 81),Z2019,Z3113,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2059,Z3325⟩,⟨Z517,(R u82 Z1331 82),Z2268,Z3923⟩,⟨Z713,Z1500,(R u59 Z2603 59),Z4025⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R u59 Z2927 59),Z4109⟩⟩,⟨⟨Z320,Z1192,(R u34 Z2128 34),Z3560⟩,⟨Z557,(R Z1391 u123 123),Z2331,Z3944⟩,⟨(R Z772 u111 111),(R Z1548 u126 126),Z2680,Z4043⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1906 34),Z2994,Z4125⟩⟩,⟨⟨Z391,Z1227,(R u59 Z2186 59),Z3774⟩,⟨Z614,Z1423,(R Z2379 u126 126),Z3964⟩,⟨Z788,(R u128 Z1651 128),(R (R Z2747 u119 119) u125 125),Z4060⟩,⟨Z1021,(R (R (R Z1983 u47 47) u55 55) u167 167),(R u59 Z3042 59),Z4142⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u73 Z1273 73),Z2240,Z3902⟩,⟨Z654,Z1446,Z2511,Z3985⟩,⟨Z810,Z1778,(R Z2801 u126 126),(R Z4078 u126 126)⟩,⟨Z1076,Z2028,Z3117,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),(R Z4164 u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),Z2042,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u73 Z455 73),(R u18 Z1290 18),Z2252,Z3908⟩,⟨(R Z668 u69 69),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2538 u81 81) u97 97),Z4009⟩,⟨Z815,(R (R Z1796 u67 67) u97 97),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4091⟩⟩,⟨⟨Z289,(R (R Z1177 u95 95) u119 119),Z2091,Z3447⟩,⟨Z531,(R u59 Z1350 59),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3930⟩,⟨Z719,Z1510,Z2636,Z4031⟩,⟨(R u82 Z910 82),Z1866,(R (R Z2959 u123 123) u125 125),Z4114⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1211,(R u98 Z2154 98),Z3635⟩,⟨Z598,Z1399,Z2343,Z3950⟩,⟨Z777,Z1606,Z2699,Z4048⟩,⟨(R u18 Z974 18),(R u98 Z1942 98),(R Z3017 u126 126),Z4130⟩⟩,⟨⟨Z400,Z1235,(R (R Z2217 u111 111) u123 123),Z3854⟩,⟨Z621,Z1428,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3970⟩,⟨Z793,(R u34 (R u1 Z1669 1) 34),Z2753,Z4065⟩,⟨Z1039,(R (R Z2005 u111 111) u119 119),(R u59 Z3080 59),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1120 82),Z2046,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u73 Z489 73),(R u18 Z1306 18),Z2256,Z3914⟩,⟨Z701,Z1481,(R u34 (R u18 Z2561 18) 34),Z4017⟩,⟨Z820,(R u34 Z1811 34),(R u128 Z2900 128),Z4099⟩⟩,⟨⟨Z308,Z1182,(R u73 Z2100 73),Z3495⟩,⟨(R u73 Z542 73),Z1369,Z2311,Z3935⟩,⟨Z723,Z1527,(R (R Z2646 u119 119) u123 123),Z4035⟩,⟨Z917,Z1881,(R (R Z2964 u123 123) u125 125),Z4118⟩⟩,⟨⟨Z353,Z1215,(R u98 Z2161 98),Z3644⟩,⟨Z605,Z1406,Z2359,Z3955⟩,⟨Z781,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4053⟩,⟨(R u82 Z999 82),(R u98 Z1949 98),(R u63 (R u59 Z3025 59) 63),Z4135⟩⟩,⟨⟨Z404,(R Z1260 u9 9),Z2223,Z3866⟩,⟨Z634,Z1436,(R u128 Z2473 128),Z3975⟩,⟨Z797,(R u98 Z1739 98),Z2767,Z4070⟩,⟨Z1053,Z2011,(R u128 Z3109 128),(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1135,Z2055,Z3317⟩,⟨Z498,(R u82 Z1325 82),Z2262,Z3918⟩,⟨Z707,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z4022⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2912,Z4105⟩⟩,⟨⟨Z315,Z1189,(R u73 Z2109 73),Z3521⟩,⟨(R u73 Z550 73),(R Z1388 u95 95),(R (R Z2328 u111 111) u125 125),(R Z3939 u126 126)⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),Z1534,Z2671,Z4040⟩,⟨Z950,(R (R Z1901 u69 69) u97 97),Z2977,Z4122⟩⟩,⟨⟨Z384,Z1222,(R u59 Z2173 59),Z3726⟩,⟨Z611,Z1413,Z2370,Z3959⟩,⟨Z785,(R u128 Z1645 128),Z2733,Z4057⟩,⟨(R u82 Z1009 82),Z1962,(R u63 (R u59 Z3035 59) 63),Z4139⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u73 Z1267 73),Z2230,Z3897⟩,⟨Z648,Z1443,(R Z2483 u111 111),Z3979⟩,⟨Z807,Z1746,Z2789,Z4075⟩,⟨(R (R Z1072 u69 69) u81 81),Z2020,(R u128 Z3114 128),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2063,Z3327⟩,⟨Z518,(R u82 Z1332 82),Z2269,Z3924⟩,⟨Z715,Z1501,(R u59 Z2609 59),Z4027⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),Z2946,Z4110⟩⟩,⟨⟨Z334,Z1197,(R u34 Z2131 34),Z3582⟩,⟨Z565,(R (R Z1392 u95 95) u123 123),Z2332,Z3945⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1549 u126 126),Z2681,Z4044⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1932 98),Z2995,Z4126⟩⟩,⟨⟨Z392,Z1228,(R (R Z2192 u47 47) u171 171),Z3799⟩,⟨Z615,Z1424,(R Z2380 u126 126),Z3965⟩,⟨Z789,(R Z1653 u95 95),(R (R Z2748 u119 119) u125 125),Z4061⟩,⟨Z1023,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3071,Z4144⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1274,Z2241,Z3903⟩,⟨(R u73 Z656 73),Z1447,Z2512,Z3993⟩,⟨Z811,Z1780,(R Z2804 u126 126),Z4079⟩,⟨(R u82 Z1103 82),Z2031,(R Z3121 u123 123),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4165,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),Z2043,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z459,(R u18 Z1297 18),Z2253,Z3909⟩,⟨Z671,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2539 u81 81) u97 97),Z4011⟩,⟨Z816,Z1799,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4093⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1179 u95 95) u119 119),Z2093,Z3488⟩,⟨(R Z536 u9 9),(R u59 Z1351 59),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3931⟩,⟨Z720,Z1513,(R (R Z2641 u119 119) u123 123),Z4032⟩,⟨(R u82 Z912 82),Z1875,(R (R Z2960 u123 123) u125 125),Z4115⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1212,(R u98 Z2157 98),Z3637⟩,⟨Z599,Z1400,Z2345,Z3951⟩,⟨Z778,Z1617,Z2700,(R Z4049 u126 126)⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),(R u63 (R u59 Z3019 59) 63),Z4131⟩⟩,⟨⟨Z401,Z1236,(R (R Z2219 u111 111) u123 123),Z3855⟩,⟨Z622,Z1429,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3971⟩,⟨Z794,(R u34 (R Z1729 u2 2) 34),Z2755,Z4067⟩,⟨Z1046,(R (R Z2008 u111 111) u119 119),(R u59 Z3081 59),Z4149⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1121 82),Z2047,(R u128 (R u127 Z3299 127) 128)⟩,⟨(R u73 Z491 73),(R u82 Z1316 82),Z2257,Z3915⟩,⟨Z702,Z1490,(R u98 (R u82 Z2577 82) 98),Z4018⟩,⟨Z821,(R u34 Z1813 34),(R u128 Z2903 128),(R Z4101 u126 126)⟩⟩,⟨⟨Z309,Z1184,Z2102,Z3496⟩,⟨Z544,Z1370,(R (R Z2323 u111 111) u125 125),Z3936⟩,⟨Z724,Z1528,Z2647,Z4036⟩,⟨Z935,Z1886,Z2965,Z4119⟩⟩,⟨⟨Z380,Z1216,(R u98 Z2163 98),Z3665⟩,⟨Z606,Z1407,Z2362,Z3956⟩,⟨Z782,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4054⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),(R u63 (R u59 Z3029 59) 63),Z4136⟩⟩,⟨⟨Z405,Z1262,Z2224,Z3868⟩,⟨(R Z643 u9 9),Z1437,(R u128 Z2477 128),Z3976⟩,⟨Z804,(R u98 Z1740 98),Z2768,Z4072⟩,⟨Z1058,Z2013,(R u128 Z3110 128),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2056,Z3318⟩,⟨(R Z511 u66 66),(R u82 Z1328 82),Z2265,Z3919⟩,⟨Z709,(R (R Z1497 u95 95) u125 125),Z2594,Z4023⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R u59 Z2914 59),Z4107⟩⟩,⟨⟨Z317,Z1190,(R u34 Z2119 34),Z3525⟩,⟨(R u73 Z551 73),(R (R Z1389 u95 95) u123 123),Z2329,Z3940⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z1538,Z2678,Z4041⟩,⟨Z952,(R (R Z1903 u69 69) u97 97),Z2978,(R Z4123 u126 126)⟩⟩,⟨⟨Z385,Z1224,(R u59 Z2178 59),Z3756⟩,⟨Z612,Z1418,(R Z2376 u126 126),(R Z3960 u126 126)⟩,⟨Z786,(R u128 Z1647 128),Z2736,Z4058⟩,⟨(R u82 Z1010 82),(R (R (R Z1979 u47 47) u55 55) u167 167),(R u63 (R u59 Z3036 59) 63),(R Z4140 u126 126)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1268,Z2233,Z3900⟩,⟨(R u73 Z650 73),Z1444,Z2488,(R Z3980 u126 126)⟩,⟨Z808,Z1770,Z2795,Z4076⟩,⟨(R (R Z1074 u69 69) u81 81),Z2021,(R u128 Z3115 128),(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1156,Z2064,Z3328⟩,⟨Z519,Z1337,Z2270,Z3925⟩,⟨Z716,Z1502,Z2623,Z4028⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),Z2947,Z4111⟩⟩,⟨⟨Z335,Z1200,(R u98 Z2145 98),Z3613⟩,⟨Z575,(R (R Z1393 u95 95) u123 123),Z2333,Z3946⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1550 u126 126),Z2682,Z4045⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1936 98),Z3001,Z4127⟩⟩,⟨⟨Z395,Z1230,Z2198,Z3800⟩,⟨Z616,Z1425,(R Z2381 u126 126),Z3966⟩,⟨Z790,(R u34 (R u1 Z1663 1) 34),(R Z2749 u119 119),Z4062⟩,⟨Z1025,Z1985,(R u59 Z3073 59),Z4145⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u73 Z1277 73),Z2242,Z3904⟩,⟨(R u73 Z657 73),Z1455,Z2513,Z3995⟩,⟨Z812,Z1789,(R Z2805 u126 126),Z4081⟩,⟨(R u82 Z1107 82),Z2039,(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z4161 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
