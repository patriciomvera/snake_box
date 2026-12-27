import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 90119) (lf 11879653513) (lf 66526963769417) (lf 3277113)) (node (lf 1812127763) (lf 132503030849681) (lf 958565) (lf 3408249)) (node (lf 32437673631771) (lf 8120639513) (lf 1666395641519816754) (lf 95668115193886)) (node (lf 53328528744465) (lf 1646665) (lf 1139544861982818492) (lf 12482986042))) (node (node (lf 11208417415) (lf 7315234859) (lf 136903761928345) (lf 3195205)) (node (lf 99516071190675) (lf 100617462112403) (lf 15504007335) (lf 86871082516496)) (node (lf 86871888846994) (lf 103916399648939) (lf 139104664576181) (lf 12214255651)) (node (lf 319523) (lf 7315628109) (lf 3211529) (lf 16912449603))) (node (node (lf 2885804043) (lf 1433647) (lf 68725987057749) (lf 3539291)) (node (lf 30238650327047) (lf 7852236853) (lf 1941675) (lf 86871619387416)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 1892567) (lf 16241680498)) (node (lf 1876137) (lf 6241820755) (lf 3408159) (lf 16643981402))) (node (node (lf 82208726765350394861289480) (lf 11745444006) (lf 1585320401323098144) (lf 3309933)) (node (lf 118208171532423) (lf 1396146674501828646) (lf 7584194665) (lf 10940022812)) (node (lf 1318945) (lf 175925887369248) (lf 1121530463204868280) (lf 136351119769646)) (node (lf 127005338427527) (lf 48934106587159) (lf 3309867) (lf 16912449637)))) (node (node (node (lf 1335431) (lf 8560118009301034123400) (lf 123709622509781) (lf 3506491)) (node (lf 10134659219) (lf 1080961228892078224) (lf 2007269) (lf 3539321)) (node (lf 50031738724379) (lf 101717107875993) (lf 1099011914909499570) (lf 117658348077086)) (node (lf 88521357631633) (lf 7047159881) (lf 3227907) (lf 126456320278586))) (node (node (lf 22541666230281) (lf 4094009357) (lf 190221686366290) (lf 3342661)) (node (lf 99516339658901) (lf 133602945163411) (lf 66527500755017) (lf 102264245534736)) (node (lf 85837127663781805736280084) (lf 103366643826842) (lf 139104664330421) (lf 1335363)) (node (lf 1368227) (lf 62128917192777) (lf 3277077) (lf 15369683030))) (node (node (lf 95118293082253) (lf 3288719399) (lf 68725718491165) (lf 3408225)) (node (lf 84023517546404981246148614) (lf 12148170901) (lf 68726792233005) (lf 102264782405656)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 2039929) (lf 16912769148)) (node (lf 1026919682631073954) (lf 5973385237) (lf 3522847) (lf 131956428636256))) (node (node (lf 97317584773257) (lf 3288719377) (lf 15101296856) (lf 3342703)) (node (lf 48932092846103) (lf 828762948696850582) (lf 7584161841) (lf 10469531676)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 1711436585663037532) (lf 117659958689846)) (node (lf 3288670247) (lf 188022327492630) (lf 3211569) (lf 136354877866086)))) (node (node (node (lf 1006706695) (lf 102816082665643) (lf 119311441666201) (lf 3375425)) (node (lf 14161207443) (lf 32439284424723) (lf 7047274535) (lf 3391869)) (node (lf 50029859659787) (lf 1116994424628740248) (lf 66528306159669) (lf 15369224222)) (node (lf 123705863954577) (lf 1908937) (lf 3326211) (lf 138550948364346))) (node (node (lf 84122371432583) (lf 12684992683) (lf 1810525) (lf 3424599)) (node (lf 30238247673875) (lf 8929061900174174208146) (lf 132506789404873) (lf 123154966773776)) (node (lf 86322065875085) (lf 1548349) (lf 9298262528114529304756) (lf 1335386)) (node (lf 368681) (lf 63228026200147) (lf 3424537) (lf 136353804124246))) (node (node (lf 17043571204103) (lf 3154436111) (lf 139103322218653) (lf 3539297)) (node (lf 87421443301511) (lf 16443187381) (lf 16980484269) (lf 123155503644696)) (node (lf 1288047087694561294) (lf 139100906021021) (lf 1693419988130136120) (lf 117659421818926)) (node (lf 56628540203047) (lf 14564368595) (lf 3260709) (lf 15435874405))) (node (node (lf 96767761850508) (lf 3288670225) (lf 15101264032) (lf 3424627)) (node (lf 84628054252200188107194376) (lf 3825655833) (lf 16175169768) (lf 15369207836)) (node (lf 6509830175) (lf 15302557896) (lf 139104664527069) (lf 15369420854)) (node (lf 7046832169) (lf 48934106603545) (lf 3309875) (lf 138554572243056)))) (node (node (node (lf 2617434119) (lf 837765199746654370) (lf 136903762026649) (lf 3506497)) (node (lf 15944596496403) (lf 92484965266054652776169490) (lf 1908967) (lf 3539325)) (node (lf 87421711769747) (lf 1414163272303001642) (lf 112434676543674628493180980) (lf 136350046027806)) (node (lf 123705863905425) (lf 15638012041) (lf 3514795) (lf 15435874371))) (node (node (lf 900812294115631238) (lf 15906250925) (lf 53332555816989) (lf 3359067)) (node (lf 47832447000599) (lf 7852171315) (lf 132506789159081) (lf 133050571571216)) (node (lf 121506572230797) (lf 8389107771) (lf 2039991) (lf 15436374118)) (node (lf 1417379) (lf 102158438020455122562727954) (lf 3391773) (lf 1876058))) (node (node (lf 1187857) (lf 96768768688294) (lf 138553297895580) (lf 3211625)) (node (lf 118207768879239) (lf 1499191) (lf 925743) (lf 133051108442136)) (node (lf 87971601793174) (lf 1135011022027194524) (lf 16712016089) (lf 15369355310)) (node (lf 96218610196615) (lf 16443482325) (lf 3309863) (lf 16241279077))) (node (node (lf 1543675923) (lf 97318524526737) (lf 1089997568963535010) (lf 3309941)) (node (lf 7969822186296669536392) (lf 3825639449) (lf 16175136944) (lf 136349911810076)) (node (lf 2214830097) (lf 1892567) (lf 139104597409980) (lf 136351656640566)) (node (lf 12416524455) (lf 66526426882121) (lf 3424567) (lf 12416524455))))) (node (node (node (node (lf 155659) (lf 15637815465) (lf 66526963769369) (lf 3359035)) (node (lf 3422740499) (lf 132503030833297) (lf 1876195) (lf 3424633)) (node (lf 50029859676187) (lf 94300641405253634983526424) (lf 1666395641519685682) (lf 100066161770526)) (node (lf 6509830169) (lf 5973352521) (lf 3162371) (lf 123157785346106))) (node (node (lf 1237127) (lf 4094042157) (lf 9150593986187843240136) (lf 3227973)) (node (lf 117108257235091) (lf 102816485367955) (lf 1892519) (lf 10939924496)) (node (lf 102265051635858) (lf 103916399583387) (lf 134706483601589) (lf 12215148598)) (node (lf 352291) (lf 6241755149) (lf 3293449) (lf 14362034262))) (node (node (lf 2885902347) (lf 26941189349415) (lf 68725987057741) (lf 3244381)) (node (lf 47830836371463) (lf 7852171285) (lf 1859755) (lf 10939990040)) (node (lf 8117414157133615939732) (lf 8389107757) (lf 1892535) (lf 16643981347)) (node (lf 1482925) (lf 7852433491) (lf 3440927) (lf 16912449626))) (node (node (lf 82209907429036952849072140) (lf 1450033) (lf 1585320401323032608) (lf 3342701)) (node (lf 118209782210711) (lf 1396146674501828630) (lf 7584194641) (lf 95667980976156)) (node (lf 18144022470681) (lf 175925618933792) (lf 2072701) (lf 138550143057966)) (node (lf 8486285992611741450374) (lf 188022394642514) (lf 3326251) (lf 16913309820)))) (node (node (node (lf 1335443) (lf 1400875) (lf 119311441764505) (lf 3522875)) (node (lf 10403094675) (lf 1466419) (lf 1892455) (lf 3187075)) (node (lf 32437673615379) (lf 136901614280857) (lf 2007157) (lf 10603937822)) (node (lf 123705863954589) (lf 5973286921) (lf 3260675) (lf 131953878499386))) (node (node (lf 40134926016521) (lf 7315365933) (lf 1558296054712647706) (lf 3162451)) (node (lf 117108525703317) (lf 133603213598867) (lf 66527500754985) (lf 9664225296)) (node (lf 85837127663781805736280076) (lf 103366643761306) (lf 9298276040563618513108) (lf 14362001443)) (node (lf 1400995) (lf 53331750363153) (lf 3326229) (lf 126458199326806))) (node (node (lf 11543904397) (lf 3288719375) (lf 105180088500219139439820828) (lf 3440993)) (node (lf 87421443301523) (lf 16443154611) (lf 13429734148748914294828) (lf 10201096216)) (node (lf 1302559) (lf 139100906021045) (lf 66528305946681) (lf 100067235512366)) (node (lf 1368103) (lf 7852499029) (lf 3178789) (lf 133055940280416))) (node (node (lf 792721505079361672) (lf 7583703087) (lf 123709823844512) (lf 3482023)) (node (lf 48932092846101) (lf 1515577) (lf 7583965233) (lf 117658213859356)) (node (lf 2214846489) (lf 1745097) (lf 1711436585663037500) (lf 12214550582)) (node (lf 7046766631) (lf 1777879) (lf 3162419) (lf 138553901154406)))) (node (node (node (lf 2617319431) (lf 11745468587) (lf 136903762043033) (lf 3408193)) (node (lf 12013756563) (lf 63225878470707) (lf 6913024039) (lf 3416479)) (node (lf 50031738740763) (lf 1116994424628641944) (lf 68727597867093) (lf 126454441230366)) (node (lf 88521223381137) (lf 1646729) (lf 3350935) (lf 14362001475))) (node (node (lf 92919001325703) (lf 15906218155) (lf 53332555817045) (lf 3490135)) (node (lf 17044108140551) (lf 1482805) (lf 132506789404841) (lf 15369109520)) (node (lf 103914386186389) (lf 4094124085) (lf 2040051) (lf 15033172003)) (node (lf 434217) (lf 63228026216531) (lf 3490073) (lf 138552827412566))) (node (node (lf 25840603766799) (lf 11142049619144025096206) (lf 139103053717661) (lf 3162467)) (node (lf 100615985504407) (lf 12685058197) (lf 139104396091565) (lf 15369175064)) (node (lf 1288046537603203086) (lf 139100905971869) (lf 1693419987324829752) (lf 11677679662)) (node (lf 56628540137479) (lf 14832804051) (lf 3309861) (lf 15436914790))) (node (node (lf 96767761850504) (lf 7583703081) (lf 1859683) (lf 3506547)) (node (lf 6789122479188201341064) (lf 8120639543) (lf 132506990739632) (lf 126454307012636)) (node (lf 18143888220177) (lf 1761481) (lf 139104664395965) (lf 126456051843126)) (node (lf 3825541129) (lf 53332287348809) (lf 3326259) (lf 136355683172466)))) (node (node (node (lf 9666265043505212620807) (lf 1417261) (lf 136904298930377) (lf 3522881)) (node (lf 10182981059645284720658) (lf 92487031301390908245950482) (lf 15638257831) (lf 3383707)) (node (lf 102815008792731) (lf 1414163272303001626) (lf 112434676557187076642734132) (lf 138549069316126)) (node (lf 725166411895472272) (lf 6241787981) (lf 3547567) (lf 16107044931))) (node (node (lf 900812294652502150) (lf 15906349229) (lf 68725718605909) (lf 3391835)) (node (lf 30238650327059) (lf 3825639445) (lf 9150666052579048063144) (lf 136349106503696)) (node (lf 121508719730843) (lf 68723570860077) (lf 1990887) (lf 16107044899)) (node (lf 1482915) (lf 118211795902611) (lf 3490077) (lf 15435874394))) (node (node (lf 26939175854093) (lf 96768768688294) (lf 1843297) (lf 3309929)) (node (lf 100615985488019) (lf 31339772796967) (lf 843823) (lf 136349643374616)) (node (lf 10738720922) (lf 4094107697) (lf 16712016057) (lf 126455514972206)) (node (lf 127005338443943) (lf 14832803989) (lf 3424553) (lf 16242221170))) (node (node (lf 1812111379) (lf 132503030849709) (lf 827491) (lf 3342709)) (node (lf 7969822190145161576584) (lf 8120639541) (lf 1990771) (lf 138548935098396)) (node (lf 53328528777233) (lf 1761415) (lf 139104597278908) (lf 138550679928886)) (node (lf 11342766217) (lf 48934106505241) (lf 3506487) (lf 11342766217))))) (node (node (node (node (lf 9518817198302440800262) (lf 15637881001) (lf 66526426767385) (lf 3391803)) (node (lf 3422773267) (lf 132503030800529) (lf 1908965) (lf 3449251)) (node (lf 32437539397651) (lf 101717107974297) (lf 1666395090623021106) (lf 102265185058846)) (node (lf 6509830161) (lf 7047094345) (lf 3187075) (lf 12483076154))) (node (node (lf 1368199) (lf 3288702989) (lf 9150562459341049888920) (lf 3260741)) (node (lf 99516339626131) (lf 133603213615283) (lf 1908841) (lf 95667175669776)) (node (lf 102265185853586) (lf 102816351084699) (lf 139104933028053) (lf 12482723875)) (node (lf 417827) (lf 7315496973) (lf 3457297) (lf 123159664394326))) (node (node (lf 15944059559947) (lf 3288719403) (lf 68725987057693) (lf 3318163)) (node (lf 47832447049751) (lf 12416622771) (lf 15839543466) (lf 95667712540696)) (node (lf 8117414157133615939724) (lf 8389107741) (lf 1761463) (lf 16644333688)) (node (lf 1876141) (lf 6241853525) (lf 3473695) (lf 15369764960))) (node (node (lf 82209907429036952849072136) (lf 3288719405) (lf 1585320401054597152) (lf 3211631)) (node (lf 7896026205551422750854) (lf 1396146674501730326) (lf 7584194609) (lf 100066027552796)) (node (lf 18144022470673) (lf 680003) (lf 68727329366077) (lf 102266795671606)) (node (lf 8486322021408760414342) (lf 1540279456911474710) (lf 3359023) (lf 131956831289446)))) (node (node (node (lf 10872832134) (lf 10994466657705893576714) (lf 123709622509769) (lf 3277117)) (node (lf 10403111059) (lf 32439284441139) (lf 7047274595) (lf 3219847)) (node (lf 50029859659795) (lf 136901614182553) (lf 68727597867123) (lf 123155906297886)) (node (lf 88521357598865) (lf 7047028745) (lf 3285391) (lf 133053390143546))) (node (node (lf 9740205152083657170950) (lf 7315234829) (lf 190221686366234) (lf 3359063)) (node (lf 1237015) (lf 6863008549520194945170) (lf 108807456308923179341512744) (lf 117657408552976)) (node (lf 103914654638235) (lf 846779546229620890) (lf 9298276040563618513076) (lf 14362632278)) (node (lf 1466531) (lf 62128917192721) (lf 3211543) (lf 131955757547606))) (node (node (lf 11544002701) (lf 3154468903) (lf 139103322218709) (lf 3490145)) (node (lf 100615582834835) (lf 12685090997) (lf 16980517101) (lf 117657945423896)) (node (lf 1288047087694594070) (lf 103916399599773) (lf 1693419988130267224) (lf 102266258800686)) (node (lf 56628540153895) (lf 6241820693) (lf 3195173) (lf 136354475212896))) (node (node (lf 87970662154376) (lf 3288702993) (lf 123709823844512) (lf 3359091)) (node (lf 84628054252200188107210772) (lf 3825655861) (lf 62129722695729) (lf 10469720092)) (node (lf 53328528793625) (lf 1876169) (lf 1711436585662906428) (lf 123157516910646)) (node (lf 3825606697) (lf 1777753) (lf 3227955) (lf 133057014022256)))) (node (node (node (lf 1543626759) (lf 12550774955) (lf 136904298930389) (lf 3440961)) (node (lf 7748434236364146507923) (lf 63225610002451) (lf 15638257891) (lf 3441021)) (node (lf 50031738707987) (lf 1531963) (lf 68727597867061) (lf 131951999451166)) (node (lf 123705863938201) (lf 15638143177) (lf 3449251) (lf 737347))) (node (node (lf 92919001391241) (lf 12685025453) (lf 53332555817037) (lf 3539287)) (node (lf 30238650343447) (lf 3825639475) (lf 136905372803273) (lf 126453501706256)) (node (lf 121506572230805) (lf 4094124077) (lf 2040039) (lf 15033720928)) (node (lf 10773348927599370633250) (lf 102157552558725185994768402) (lf 3522841) (lf 15033172058))) (node (node (lf 25840603750411) (lf 97318524510375) (lf 138553499295956) (lf 3309923)) (node (lf 118208171548823) (lf 16443220149) (lf 1135039063399366828) (lf 126454038577176)) (node (lf 88521357615255) (lf 139100905906333) (lf 16712114409) (lf 123156980039726)) (node (lf 88859811084653856798556166) (lf 14832836821) (lf 3326245) (lf 16107044965))) (node (node (lf 792721505079361672) (lf 7583703057) (lf 13060754226330580041762) (lf 3539315)) (node (lf 7969714099905612644488) (lf 66524279136297) (lf 132506990739632) (lf 131951865233436)) (node (lf 2214830105) (lf 1892553) (lf 139104127525053) (lf 131953610063926)) (node (lf 89464347826477860678582280) (lf 66526963769431) (lf 3359031) (lf 138554706460786)))) (node (node (node (lf 11208302727) (lf 3288703019) (lf 123709622395033) (lf 3547567)) (node (lf 10182981059645553156114) (lf 92487031319405306755432466) (lf 1892579) (lf 83572547584016)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 139104933028083) (lf 11677319203)) (node (lf 1008894837821505680) (lf 7315529805) (lf 3383707) (lf 16241279043))) (node (node (lf 2885787659) (lf 15906218125) (lf 68725718605901) (lf 3440987)) (node (lf 47830836371475) (lf 7852204085) (lf 9150634525732254580904) (lf 138548129792016)) (node (lf 121508719763613) (lf 68723570860061) (lf 1990871) (lf 16107462768)) (node (lf 1417385) (lf 133055269994707) (lf 3522845) (lf 16107044954))) (node (node (lf 44533509398543) (lf 11812593834) (lf 53332555800657) (lf 3342697)) (node (lf 118208171532435) (lf 31339772796951) (lf 201218144911406) (lf 138548666662936)) (node (lf 10738720918) (lf 175925887434800) (lf 136905641238745) (lf 131953073193006)) (node (lf 100617059360903) (lf 16443416725) (lf 3457321) (lf 16643981413))) (node (node (lf 3422724115) (lf 97318524493969) (lf 860261) (lf 3252619)) (node (lf 7969822190145161560200) (lf 3825541145) (lf 64329148424243) (lf 10603487262)) (node (lf 6509830173) (lf 1892487) (lf 139104060407996) (lf 12482797626)) (node (lf 15637749927) (lf 66526426882073) (lf 3522871) (lf 15637749927))))) (node (node (node (node (lf 1204359) (lf 15637749897) (lf 103972048106303450790821912) (lf 3440955)) (node (lf 5570453523) (lf 797232803100295312) (lf 1941733) (lf 3506553)) (node (lf 32437539397643) (lf 136901614297269) (lf 16443662563) (lf 10603749406)) (node (lf 88521357631641) (lf 5436416009) (lf 3195139) (lf 15369453626))) (node (node (lf 22541129293831) (lf 7315267629) (lf 9150593986187843141784) (lf 3293509)) (node (lf 117108525670547) (lf 102816619585683) (lf 66528037642343) (lf 100065222246416)) (node (lf 1286173) (lf 103366643826858) (lf 139104933028021) (lf 12483584058)) (node (lf 811043) (lf 53331750395921) (lf 3178773) (lf 14362124374))) (node (node (lf 42333143965709) (lf 26941189316623) (lf 68725718556701) (lf 3375457)) (node (lf 47832446984199) (lf 12685058227) (lf 1941613) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 95509714816837451367415836) (lf 1117025763931635894) (lf 16912449571)) (node (lf 1876149) (lf 7852466261) (lf 3490079) (lf 126458870415456))) (node (node (lf 97316510998665) (lf 3288719401) (lf 123709890961569) (lf 3285391)) (node (lf 1253401) (lf 1396146124410372118) (lf 7584161873) (lf 102265050841116)) (node (lf 2214846493) (lf 811075) (lf 68727329235005) (lf 12214362166)) (node (lf 1384489) (lf 188022394642454) (lf 3457327) (lf 133056342933606)))) (node (node (node (lf 1105927) (lf 10994520700901422022666) (lf 123709622509721) (lf 3350935)) (node (lf 12013723795) (lf 63225610018867) (lf 57731273482279) (lf 3375485)) (node (lf 32437673615371) (lf 1116994424628740264) (lf 66528306159701) (lf 10604027934)) (node (lf 123705863954585) (lf 1777865) (lf 3293443) (lf 136351925076026))) (node (node (lf 9740205152083657228297) (lf 11879686315) (lf 190221619183642) (lf 3408215)) (node (lf 17044108140563) (lf 8929043885775664726162) (lf 136905372803303) (lf 9664413712)) (node (lf 121506840682651) (lf 102816283967642) (lf 9150688575524852891828) (lf 737315)) (node (lf 1859747) (lf 1728595) (lf 3375385) (lf 133055269191766))) (node (node (lf 17043571204107) (lf 3154468879) (lf 123709890928797) (lf 3514795)) (node (lf 118207768879251) (lf 12416622741) (lf 16175177901) (lf 10201284632)) (node (lf 1288047087694594062) (lf 139100906021037) (lf 1693419988130267192) (lf 11677491246)) (node (lf 30239724199943) (lf 7852433429) (lf 3227941) (lf 138553498501216))) (node (node (lf 96766755176584) (lf 7583703085) (lf 15101296800) (lf 3391859)) (node (lf 84628054252200188107210760) (lf 3825655849) (lf 132507057856689) (lf 123155772080156)) (node (lf 2214846481) (lf 1876181) (lf 1711436585126035516) (lf 12214640694)) (node (lf 3288670217) (lf 53332287348821) (lf 3277107) (lf 136355548954736)))) (node (node (node (lf 2617368583) (lf 12550791339) (lf 123709622493337) (lf 3473729)) (node (lf 1220629) (lf 63225878437907) (lf 128108608643239) (lf 3506557)) (node (lf 50031738707979) (lf 33539064487963) (lf 112434528969722038816768052) (lf 133051511095326)) (node (lf 123705863938193) (lf 14564270217) (lf 3482023) (lf 15033172035))) (node (node (lf 110511187435657) (lf 11879686285) (lf 68725987057755) (lf 3293529)) (node (lf 47830836387863) (lf 4094074931) (lf 136905372803241) (lf 131951059927056)) (node (lf 103914386186381) (lf 4094124061) (lf 2040023) (lf 15435874339)) (node (lf 1384611) (lf 102158438002440724053245970) (lf 3375389) (lf 827482))) (node (node (lf 25840603750407) (lf 96768768688294) (lf 123160135106716) (lf 3342691)) (node (lf 100615582834823) (lf 9002857885867424759956) (lf 925799) (lf 131951596797976)) (node (lf 87971601793174) (lf 851282596235411612) (lf 16712114393) (lf 11677769774)) (node (lf 100617059377319) (lf 16443449557) (lf 3162407) (lf 16108003440))) (node (node (lf 1204243) (lf 91882494582086001678942224) (lf 16309346531) (lf 3277173)) (node (lf 7969822190145161576596) (lf 66524279136281) (lf 16175169712) (lf 133051376877596)) (node (lf 53328528777241) (lf 1646727) (lf 139104597410012) (lf 133053121708086)) (node (lf 11879653543) (lf 53332287348761) (lf 3408183) (lf 138555109113976)))) (node (node (node (lf 1122439) (lf 3020251149) (lf 136904298930329) (lf 3178821)) (node (lf 86321931657363) (lf 102816619602099) (lf 15504007335) (lf 85771570872336)) (node (lf 102815008776339) (lf 1414162721943142426) (lf 139104664576213) (lf 11678277678)) (node (lf 1008894837687255184) (lf 5436448781) (lf 3522823) (lf 16643981379))) (node (node (lf 1812062219) (lf 8707709976289488486540) (lf 68725718605853) (lf 3490139)) (node (lf 47832446984211) (lf 4094074901) (lf 1941731) (lf 85772107743256)) (node (lf 121506572181645) (lf 8389107765) (lf 1990839) (lf 16241279011)) (node (lf 1482921) (lf 1744981) (lf 3359007) (lf 16241279066))) (node (node (lf 44533509398537) (lf 11812593830) (lf 1585320401323098192) (lf 3244397)) (node (lf 100615985488007) (lf 30239992635415) (lf 1974385) (lf 86871887822876)) (node (lf 10671571094) (lf 175925887434784) (lf 136905641107641) (lf 133052584837166)) (node (lf 127005875364007) (lf 1761367) (lf 3244331) (lf 16644874360))) (node (node (lf 5570207763) (lf 132503030849705) (lf 893029) (lf 3375481)) (node (lf 1269787) (lf 8120639529) (lf 1666395641519816786) (lf 10940039198)) (node (lf 2214797329) (lf 126458200129670) (lf 1139544861982818492) (lf 117660227125306)) (node (lf 12416589993) (lf 66526963769429) (lf 3211577) (lf 12416589993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe613a826b0d49 0x1fee3f284d90eb5 0x1fec26b84db0eb9 0x16fe34d85be8ff7) (w 0x1ffe0a687fd8c22 0x1842400c4030da9 0x1ff41b048038d36 0x1f2420186d6900b)) (q (w 0x44c0a648078fde 0x186e2cd861a9013 0x20043e3480b86c6 0x166430c48018fd2) (w 0x1a0a406c5c706c6 0x204630a880f8d0a 0x20561b188138a9e 0x1f1a40bc1130f05))) (q (q (w 0x10441b8481989ae 0x179634d85e49037 0x1a0c40ec6850c95 0x208626b8712903f) (w 0x1e22253c4a70a99 0x191a411c7bb0226 0x135c38a48258b7e 0x20a61808550904f)) (q (w 0x20ae2ca86830aa1 0x180a416c4d70fdd 0x20be32386038d36 0x6d431386450ba5) (w 0xd8a419c3691063 0x1f2241ac5511022 0x13643a848199032 0x20e626b87aa906f)))) (q (q (q (w 0x1fa241dc5990d0d 0x20fe3f7883d89ae 0x9822e4c59b0b91 0x3fc1954841842e) (w 0x1ef421c86f49087 0x211e08c815a908b 0x21261b184eb08c9 0x212e2f3866b0b89)) (q (w 0x5c4426c0c51011 0x214619b86f4909f 0x214e0ae808d02b5 0x215638082170e09) (w 0x215e3c484d70f15 0x119242cc0d102b9 0x53a0c0c3ad0302 0x5bc358485b8226))) (q (q (w 0xaac006485d82e2 0x6440ae42ab835a 0x218634585ea90bf 0x218e0da829b0b96) (w 0x12f2432c2f305c1 0xd72433c3910936 0x2d40a848698672 0x8cc2bc486b82da)) (q (w 0x180c30842338462 0xd7c437c31910db 0x13c2438c1710672 0x1ff40a84873899a) (w 0x1074238487586c2 0x1a44349864890ef 0x21ee06a815c90f3 0x1a3a43ec72d0019))))) (q (q (q (q (w 0xc24079487f8b3a 0x220e327864c9103 0x221e23188858c32 0xb942fcc5950bf1) (w 0x1a4434986129113 0x18e2446c3611117 0x2246323888f8d36 0x1812449c5990c11)) (q (w 0x22562e086058d26 0x32449c8930c7d 0x1e0408e87318e62 0x2266447868e912f) (w 0x3244dc88706c1 0x1cd4006489d8e92 0x1c9e393800c8e6b 0x199c2e8489f8232))) (q (q (w 0x26e04d81b50b52 0x228620e841706e1 0x11341b848a388e2 0x206e205881a914b) (w 0x228a453c88506c1 0x165c2f348a98f72 0x179e34d85f48b2f 0x154241dc83b0aa1)) (q (w 0x186c1b048ab9022 0x22be2f38610915b 0x16642fd48b185ca 0x121c24485769167) (w 0x22de3428630916b 0x22ee1f388b98b86 0x19fc316c69b0c59 0x22fe2fc85c2917b)))) (q (q (q (w 0x18ca391c7230019 0xbcc3d8483b9076 0xfd43bc48c18ed2 0x191a461c76d0ed2) (w 0x1a4c34848c58c5a 0x16662cc85c6918f 0x171e3b682f30f99 0x6d42ff868d0b99)) (q (w 0xa742c685ee8bff 0x1cb40e4458d8ba2 0x187c1b4472d8f52 0x121c24485789193) (w 0x1f8c3a481c89197 0x136426d84ac8e93 0x6d42c985d4919b 0xda415d88308b27))) (q (q (w 0x20c606581588bab 0x18142fb48cf823e 0x234e23b84c491a3 0x18bc46ac6930c75) (w 0x23661d9842a91af 0x1eea46dc1df04c1 0x237e3f388dd8766 0x238619c83370df5)) (q (w 0x238e3c483370de5 0x239637b83370f19 0x239e37183450ec5 0xc0a474c80d02a1) (w 0x322ffc7dd0bfe 0x6a40f148eb8e3e 0x23b61ca84f883c7 0x23be3a883f50ec1)))))) (q (q (q (q (q (w 0x1bbc3e7843f0f69 0xc4c0df831091e3 0xc4e13483628623 0x181c338c6850ce1) (w 0x23d634d866c91e7 0x61c0ac48f78c22 0x7fc14348f981aa 0x23f6445835e91f7)) (q (w 0x222c2b648ff8ada 0x19bc34985f69203 0x21fe43f866c9207 0x1a0c2b685950d29) (w 0x38406e800c8b2b 0x1eb429e87ec8d07 0x150429e87e6920b 0x1eac29d87ae920f))) (q (q (w 0xb341944907920e 0x231c3404909858a 0x243634585829217 0x243e0da80050b96) (w 0x1542488c50f0aa1 0x143438c49138806 0x19be349866e922b 0x1ec248bc26309ed)) (q (w 0x1ecc3d5850d0a6a 0x19b42804919920e 0x1844145866d8b3a 0x24761cb80389237) (w 0x247e3f485410f61 0x248629a85370f55 0x245438d491f923e 0x14cc29b87ae922b)))) (q (q (q (w 0x1fcc29e87b09247 0x14fc3d749259246 0x14f43bb49278ed2 0x12493c9270a8a) (w 0xb8a2c1c5850b06 0x140a2c2c59d0bea 0x6ac13049298a1a 0xbcc36d492b8352)) (q (w 0x21b418e492d85e2 0x1d2a498c35f125f 0x166c305493385e6 0x182e263856e8b37) (w 0x244a49ac50d0ad9 0x120c23c491385ee 0x180c3474937835e 0x24ee26384c49273))) (q (q (w 0x131249ec2f306c5 0x142c280493f899a 0x72c10582609283 0x15f41ec84569287) (w 0x251e10b825c928b 0x15ea4a2c9450af1 0xb824a4c50b0662 0x13342bb494b91a2)) (q (w 0x14e429b8768929b 0x25461498504929f 0x254e29a853308f1 0x255629f854308f1) (w 0xd7c4abc8af05c5 0x256e468831892b3 0x25762be82d50aed 0x8c44afc23504b9))))) (q (q (q (q (w 0x258e0fb825c92c3 0x9840fb802103c9 0xa4c18d496584ba 0x142416382ac92cf) (w 0x13c24b4c53f0af6 0x131c278496b8962 0x25be1ec857c92db 0x187c315c68b0c55)) (q (w 0x25ce1b483b512e3 0x97a4bac50b0aa1 0x9a435b497784c6 0x90413589798eba) (w 0x1fe63fc897884d7 0xa224bcc3d506e1 0x80c25e497b8386 0xdc24bec4f109ee))) (q (q (w 0x10341b8497f87ae 0x62c23749818812 0x261620d83709307 0x245a4c3c38f06e1) (w 0xff42a84989898e 0x324c6c50d1317 0x1a3c2b746c38d86 0x243430f459d8b3a)) (q (w 0x32486c369000a 0xf5c2bb41b7836e 0x1e8c08486ea931f 0x264e0c8815a9323) (w 0x1192453c8a708c1 0x63c4674995875a 0xb8c4578362932f 0x26663a587611266)))) (q (q (q (w 0x1d8a4cdc0530d4d 0x26414e499d8af6 0x16c42f582e301da 0x1a6c342868b0bea) (w 0x6d430886150b96 0x14341a2851506be 0x16362c681b48133 0x20ca2f5c8b907c9)) (q (w 0xbfc1e783a5045a 0x4ac2b6856f05f6 0x16dc347835f0252 0x2dc0a645f58c22) (w 0x12862508936933f 0x11e24d0c6930b81 0x17d223cc53d0a82 0x17d60b383450206))) (q (q (w 0x267c4d1c8950639 0x22fc0a849a58202 0xd141af49a785c6 0x22ae455835e9353) (w 0x1676214859d0c71 0x26ae00f83930075 0x11924d6c4af09f1 0x18ea4d7c3e7118a)) (q (w 0x10b4404863b9342 0x129427c49a18226 0xd8c2a989b184c6 0x26124dac3011367) (w 0xb541934985882a 0x209423249b78596 0x5324dcc14f104b 0x10dc21649bb8202))))))) (q (q (q (q (q (q (w 0x258e4b18260937b 0x10ac4dfc89108c1 0x270e0c6815c9383 0xb8a459c8b30c65) (w 0x27160a688bf917e 0x2076318881d08c1 0x271e1f288b902a1 0x532412c8250299)) (q (w 0x272606288bb9176 0x10e43b183510dc5 0x10dc4ce89cb886e 0x18a41b4499d8862) (w 0x153c24882e48c53 0x273e445856e939b 0x7224e8c64f0c65 0x133c27c80fd0402))) (q (q (w 0xbac25286c502c2 0x153448984610eba 0x1a0432484a70aa2 0x10dc2b486910d26) (w 0x142c26387590e3e 0x1d8c1ee83d70a46 0x11a43aa43dd8a3e 0x1d2c3ad83dd094f)) (q (w 0x1d4c29987610a7e 0x273a1eec3d907ae 0x1b8c47389a9087e 0x11b40ca81611266) (w 0x23bc1fe87550d8a 0x147c1ec876307ba 0x1d4429f84c707ae 0x1d4c29987610a7a)))) (q (q (q (w 0x148e30d89a887bb 0x24cc37189d38ca2 0x5640b0818708c2 0x17f630e85fc93ab) (w 0x275e308867f1369 0x15ba4ecc53d06fd 0x276e326864f0d2e 0x27524eec33d0635)) (q (w 0x25a43b149d581a2 0x1c7c2188437133a 0x26f4198884292d3 0x1a6c34b86390ade) (w 0x193632686470c9e 0x60c38088590d89 0x1934230816102e2 0x14f429988ef0ea6))) (q (q (w 0x154c24888648c9b 0x1a4434986810bee 0x1d3449983390ade 0x1fec26687630c9a) (w 0x1304284828b12d2 0x131c3aa88ef097e 0x14fc3a580070eb6 0x27641ee85330ec2)) (q (w 0xf9a326c53d0ea6 0xb8c2fd864f0c66 0x18ce3a580c51266 0x22ac4cc826d0131) (w 0x1b8c47386a50172 0x63c0c581910d8a 0x24cc011815d02c2 0x7240f386330e02))))) (q (q (q (q (w 0x1c7c38e8315054a 0x14fc3a587590eae 0x14cc3b0853d0ea2 0x21a204cc7630516) (w 0x1d2c062893312ae 0x5740c882868c67 0x98c31987010046 0xab40df84bd09f2)) (q (w 0x133c3b180990e9a 0x1d6438f87fb099a 0x1d843a8853f000e 0x266145853d0a66) (w 0x17d2156c18f10b1 0x113c37189330b0a 0x133423487630862 0xab438080c50ff6))) (q (q (w 0xfb41fe83f90d8a 0x12fc284828b0132 0x1c743a787530c9a 0x1d4429f874b0eae) (w 0xf7429987610a7a 0x1d641b8853b13b2 0xab6062814c8133 0xda4329868b0c3d)) (q (w 0x189c322867887bb 0xda21fcc3690a32 0x14ec3fd45858c46 0x1a1431e84288beb) (w 0x3fc4e0461f8c62 0x1c0442c89d502c2 0xf9405c80c50d8a 0x1d443a5837f0c3e)))) (q (q (q (w 0x129c3b088ef086e 0xdc41e883d30ea6 0x14cc2fa84cd0ec6 0xebc29d853f0a7a) (w 0x10b204cc7590132 0x189c1b443d38226 0xc040ba835e894f 0x189e499835e8c47)) (q (w 0x5c4380868302b9 0xda2318c71f02c2 0x193c31f463392e2 0x18e640186388c7f) (w 0x51a326c0c505c5 0x25f43fd46838096 0x274c23046918eb2 0x1c760c381228d37))) (q (q (w 0x154c38fc81106bd 0x147c22685769007 0x11bc1ea84708a3f 0x14cc04c86909087) (w 0x1a4625284f28133 0xc8619082310431 0x153204cc53b0131 0x24e42b64957894a)) (q (w 0xac60d682b092d3 0x14ba295c4890a55 0x1224298452f8912 0xabe0d682ae8a63) (w 0x79210cc1ab0431 0x121443341e58352 0x14b6244852c90cf 0x135225dc4850975)))))) (q (q (q (q (q (w 0x121425e44d5890e 0x254e0d78952897b 0x11e24aac1af12a9 0x6b41904479835e) (w 0x8360d1820c8643 0x1462256c47d0959 0x68c10745198902 0x146e240851a841f)) (q (w 0xa7228bc4810a2d 0x69414d429d834a 0xa660d282988537 0xee2265c47f0995) (w 0xd941da43b986ca 0xede1b283b6876b 0x11d20eac1a103a9 0x11f44664475834e))) (q (q (w 0x24ae4958964919b 0x17fa431c1a510c5 0x163c00245ff8e86 0x16462c880048b1f) (w 0x122c3c5870009 0x162c00245898b12 0x6e2cf801a800b 0x6d22c5c5cb0369)) (q (w 0x173c0da459f8b9a 0x17362e881b48b97 0x7d20dac5d30369 0x176c0fa45cf8bba) (w 0x1746310836883eb 0x13721b4c62506d1 0x19a426e45d38cca 0x16e634985b889bb)))) (q (q (q (w 0x7d22d8c6850b61 0x19ac2d241f58d0a 0x173e33585ce8b4b 0x16ea2d9c64f0b65) (w 0x18742da45bb8c9e 0x16f630e85bc8b6b 0x194a00dc61d0035 0x1a2c2eb45db8d16)) (q (w 0x161e34685868baf 0x17422cfc68d0b3d 0x19f42f645d18d1a 0x162633e85888bbb) (w 0x16122e5c67d0b95 0x199c00245858cfa 0x173633385cc800b 0x168a1b4c66706d1))) (q (q (w 0x191431b45a38c8a 0x163e322858e8bdb 0x16aa253c645094d 0x183c2f145ab8c1e) (w 0x17ce30785f28bc7 0x322c8c60f0b21 0x6ec00641a98352 0x6be0d7800c8377)) (q (w 0x320d5c1ab0019 0x6e400641ad835a 0x183e394800c8373 0x3230ec6ff0019) (w 0x1d0400646218e72 0x18de39e800c8c4b 0x32322c6e10019 0x1a8c006464f8e8a))))) (q (q (q (q (w 0x2600481c8801b 0x11d2005c00b0391 0x219a0e4c47b06ce 0x58c4d2447583fa) (w 0x199601281a88ca7 0x6b2333c10913b9 0xcdc1af46698012 0x12a425588328cd7)) (q (w 0x1a1611883588cfb 0x17c2345c63b029d 0x22f41f245f18b1e 0x17f4171468d8aa2) (w 0x1a8e08182ac8d27 0x10ba370c8d7085d 0xd0c2c946ff8c76 0x15bc44c842c8e53))) (q (q (w 0xcf421f81090e73 0xce4180835e8e7b 0x1d162c886568e83 0xd82433c19708dd) (w 0x20442a9496584c6 0x98c252897186c6 0x23aa4ccc4f709e2 0x48a4cec00b0012)) (q (w 0x40c4cf49a5800e 0x190413188ac93a7 0x10b44eac4c709ee 0x277644c842a93b3) (w 0x2dc21588d707c9 0x10a24efc3b307fa 0x2643af87510766 0x27842a2862693c3)))) (q (q (q (w 0x1a3c30d888f11ce 0x25f426385690d32 0xf54218847102c2 0x1d7c2868753089e) (w 0xdc422687630132 0x189e3b087fb0eb2 0x58447389011351 0x10c42a188431266)) (q (w 0x1d8c286844f0dc6 0x2e43464901889a 0x1d8448086268d1b 0x2643af875906e2) (w 0x189c29a87fa8c4f 0x278631d842a9203 0x239c21489d50b39 0x1d441d9884302c2))) (q (q (w 0x11343b184310a6e 0xdc44808753089e 0x2643af86270eb2 0x4244ee856c8c4f) (w 0x13f42154901867a 0x27762b6866713ab 0x1d324f1c7fd06bd 0x27124f2c3390236)) (q (w 0x22342b649e78526 0x143421f8345111b 0x27ae1a8857a93d3 0xf924f6c17913d1) (w 0x15043fd49ef8172 0x27ce313846893e3 0xdc2346c2f70d19 0x27de3ac89f59086)))))))) (q (q (q (q (q (q (q (w 0xd142cac5950aa1 0x196a4fcc50d087e 0x5a44e3465b894e 0xf924fdc3fd016e) (w 0x25242a849fd816e 0x18b430d867f06be 0x129c33049ff8c6a 0x280e1158a018996)) (q (w 0x19662cf86590959 0xf8a3a2c7450391 0x154433f8a058c5a 0xf8a503c3010a1a) (w 0xc04503876313fe 0x105c3a886c50766 0x5844f983ed0812 0x189c3ac837113ee))) (q (q (w 0x102604c875f0ec2 0x267a313c03901f1 0x10243a9416982d2 0x240621f89008813) (w 0xdc4204841513e5 0x133c27944098eb2 0x10fc08489dc93e7 0x40c21f842a93bb)) (q (w 0x281e16a857c93ef 0x15dc2be82d50a5d 0x26763ac899c9413 0xeda505c17d114d) (w 0x272c2be43b78c66 0x114c1b849cb8862 0x118a507c57d141b 0xf544c74a118c62)))) (q (q (q (w 0x23aa509ca09131f 0x8ac2654a158232 0x132a50bc5690ada 0x15044be465f8cbe) (w 0x15a4252896c9433 0x61c4734a1b8a9a 0x287e1c884f0943b 0xed2510c26306c5)) (q (w 0xed628084ff010e 0x287a499c5451265 0x21e42304a23899a 0x1182513c56d144b) (w 0x28ae1af8a29910a 0x19862538661142d 0x23aa1dac6330769 0xcdc50546338196))) (q (q (w 0x25f425c84f0942f 0xcac16382ae945b 0xe544394a2f865e 0x1b8c47386229463) (w 0x1b14344861b0c47 0x28ce1f6841d0aa6 0x286e463880f1435 0x172c51ac5df0419)) (q (w 0x28e60c4815a946f 0xdc24edc9db08c5 0x10641b84a3b896a 0x7fc4ce44198842) (w 0x28fe19c835e947b 0x15f2520c33906c1 0xaba521c4d1069e 0xabe193832b0126))))) (q (q (q (q (w 0x15f2298c2d50a61 0x291e2688a4586aa 0x1022524c03501f5 0xd544ce4a4b86d6) (w 0xce44534a4d86a6 0x10e452386e2949f 0xcd42c54a518862 0x2956447842894a7)) (q (w 0x53252bc88508c9 0x25b42b44a59816a 0x1aa4b6c4370d1e 0x133c51e4a5b8092) (w 0x15e251ec4f109f2 0xcf44ee4a5d89a6 0x1c0451c86e293bb 0x297e07f81130212))) (q (q (w 0x1b8c38089e502b5 0x11840b0817d02e2 0x131c323868f0ade 0x1fec1f684f1140a) (w 0x15643a987510766 0x1d543b185350a6e 0x21cc3fd49e58ebe 0x27964f285350ab2)) (q (w 0x9de13b859f0bd1 0x13fc28282b90a35 0x129c33b86550392 0xfdc4f745e986d2) (w 0x98c2b283608cef 0x131c1ce84f70cc2 0x7c07c456589be 0x2ac4f7c37f0046)))) (q (q (q (w 0x156c25a837114c3 0x298e3ac85370a6a 0x142c2b0830b1479 0x16742b488e714c6) (w 0x1b141f983ef0aca 0x1a3c33b846108c6 0x223c30d88b70c92 0x10a4320863d11aa)) (q (w 0x14e43a5874f0eae 0x14dc3a887fb0766 0x5722b2c7630a6a 0x1b1438088590c66) (w 0x18ce0b0818302e2 0x15e410c834b1339 0x13142aa84b70466 0x18cc2b284cd10e6))) (q (q (w 0x1d644a985350ff6 0x1d543af89e50ea6 0x153427085688467 0xecc1f145658a1a) (w 0x255e4ab896c933b 0x25b63248a1b0c95 0x1334518898f0845 0x281433f895693cb)) (q (w 0x15924abc3b30a1a 0x192432588c7101e 0x13a41b1456588be 0x21e42b64a1b8aa6) (w 0x298e051809490f3 0x115a40fc81f08c1 0x24cc2a94a6586d6 0x14344b64a678ec2)))))) (q (q (q (q (q (w 0x299c25288730ec6 0x25b63b0864b101e 0x1d544b6863108c1 0x1d7c11985410ff6) (w 0x9bc13985928c63 0x2842139c36304df 0x1a3c2b48661073a 0x137c3a787570c8e)) (q (w 0x131c1b9897c8cc3 0x1d8428687590ad2 0x1b8c08189bc92db 0x25408f811d0e02) (w 0xdec1b888eb0146 0xa2c149874d06e6 0x2b427f8501075e 0x24cc2a789cd091a))) (q (q (w 0x15043ad85450e96 0x23d444785e70eb2 0x203c3a9850d0cc2 0x1d843b1896d0d2a) (w 0xdcc50c40a38a82 0xffc20080a3099a 0x18c44f884030d8a 0x1d543af82330ec2)) (q (w 0x288427c40a38eb2 0x15a4485854c8c63 0x14342b284e309ce 0x198627e82e28acb) (w 0x1d4a485c0c502a1 0x1d7c323862d133a 0x8cc05188ef0ea2 0xecc50249338eaa)))) (q (q (q (w 0x24cc319846092db 0x1d5411980a311de 0x8ce25286308147 0x145a318c2b510c5) (w 0xb041e384a70cf2 0xdc2160c56f0ad2 0xf1e2668a31131e 0x3ec07a82cf1479)) (q (w 0x18cc50e88a68c67 0x2e413187010d8a 0xf9c27c80ad018a 0x18b41c88393071e) (w 0x2643a584610c8e 0x1d4429988ef0ff6 0x28c29f853b0a7a 0x214c38046338eaa))) (q (q (w 0x5841bb88eb02e2 0x1d5405180990c66 0x133450f80988c67 0x28e05186330bea) (w 0x18ce230896d0c8d 0x1192345c68b0855 0xa4c4ac48eb87ea 0xdcc1b849338672)) (q (w 0x1d8c21b875292b3 0xd824e6c0a30eaa 0x15043a84a118662 0x28760c981429433) (w 0x272c510c2190989 0x1fec4e5c4cd14a2 0x2864528c937147b 0x28c4e687550ea6))))) (q (q (q (q (w 0xa6452f86a49433 0x265417d82f3010a 0x192c424842f0a0a 0x22dc30d88d50cde) (w 0x7241f186350c5e 0x18a446485f30bb6 0x17a41d9874f0eae 0x19bc32584650752)) (q (w 0x1d5c1f1862f116e 0x10cc21a85630e9e 0x28641d987550146 0x122c4e687530ebe) (w 0x98c50842998eba 0x12cc33a84f30c36 0x15f42858a4d09fe 0x272c266894d08e6))) (q (q (w 0x10e437184310532 0x28641d987550146 0x29444e687530ebe 0x1d4c3aa80a3139a) (w 0x1d5451e89cc8533 0x23bc29a89370146 0x1d4c50c83df0532 0x12e443942998eaa)) (q (w 0x13342be8a4d0132 0x17d421c86e30862 0x28c3a989cd0532 0xecc1f242998eaa) (w 0x17d608c81568bd3 0x1c0451c88591429 0x60c362816102e2 0x28c3a984390dc6)))) (q (q (q (w 0x61435287550532 0x22aa051c7550532 0xe3c20442998a1a 0xecc4e346a58146) (w 0x1a942344755816e 0x36c0ac47578146 0x10241c784708ebb 0x235c1f448498146)) (q (w 0xaac19648ef8852 0x1d7c3fd84f10982 0x26843a688ef0766 0xe441bb8751016e) (w 0x28c204837506e6 0x62c0ca87010d8a 0x21240b0812f027a 0x28c3ab84310ea6))) (q (q (w 0x1d644c080a28813 0x14344c287608e9b 0x281434788e70ada 0xfb43a687510766) (w 0x1d4c21f87590146 0x1b8e20486e30ec6 0x11a23a6c8930639 0x28c52586e308b2)) (q (w 0x2e417246e38812 0x28cc3a585e70922 0x188c180853f0c22 0x1d44362853b0eb6) (w 0x106c206841d0ec2 0x1024525845908d2 0x28c371875f0132 0x22941ba87fa8133))))))) (q (q (q (q (q (q (w 0x28c3ac86a508d2 0x288c45244098132 0x2643528469081b 0x26620480a30eb2) (w 0x11c4237841b1149 0x102605a89a68147 0x289a20dc55d09e1 0x5720bdc44502f6)) (q (w 0x424215462381a6 0x1b16286888c8d4b 0x1b92371c4d70ee5 0x10dc21c877b06a2) (w 0x1d6621b8a4e8eaf 0xf2415d807f0135 0x10ac0f6822501d6 0xd7c1b0812b0252))) (q (q (w 0x191c30d85bd111e 0x175203fc3370ca2 0x7b4112839f0792 0x1c8a04dc12b0252) (w 0x111434d40eb8232 0xd1422288a6844b 0xe7e18087788577 0x29021e4c217065d)) (q (w 0x9722eac437110e 0x290234dc31d0416 0x5e4372475b939e 0x1b1c1fb87688ec7) (w 0x28aa424c0cb01ba 0x1dca446c4030602 0x43c2c848e789b6 0xcfc1af49a78216)))) (q (q (q (w 0xaf42b649c785f6 0x162a4e5c33f06be 0x29024e6c26504ce 0x163a4e7c339125e) (w 0xdc2508c10d0222 0x28662348a15889e 0x28ce19982f906bd 0x28f613282670369)) (q (w 0x292e19582c7065d 0x9840fb802503c9 0x2c3914a4d84ba 0x143427f4a4f8ee2) (w 0x297e21c89c094a3 0x15f2527c009149d 0x10dc3194a6786a2 0x29ae140825c94d3))) (q (q (w 0x1da2536c2170655 0x1dec2a0877912ae 0x14ec3bb894d0a6a 0xecc21749578ee6) (w 0xecc2f5880894df 0x29c6065815e8bd7 0x982539c4a304c1 0x15ea53ac96303ca)) (q (w 0xecc3704a77858e 0x117e21b845e8dc3 0x1de4363850d1051 0x1de43a086c69053) (w 0x105420b81610e83 0x10a220ac3d508de 0x10543b68417886e 0x235431a861b0766))))) (q (q (q (q (w 0x10561f6899d0c5e 0x1db44c288a11051 0x18bc46a83b3082e 0x1dac4ce862d0cfe) (w 0xdc44c7877b07da 0x105e3bb8771071e 0x1d2c414c4c104c1 0x1dcc1bf84db004a)) (q (w 0x105e3b48417071e 0x105a53cc113085d 0x20a44c7441787d6 0x85c3b284150ef6) (w 0xfac3b484a304c2 0x1dc41c783710ed6 0x1b1a20ac4170eee 0x11bc4508161136a))) (q (q (w 0x14d44ab87790eda 0x18d430d83d707aa 0x1da44ce862d0cfe 0xe3c1b8876b07d6) (w 0x105c245877707da 0x10543a584d90eea 0x5c423044158ee2 0x21c4314417886e)) (q (w 0x15bc1af81ed044e 0xce4520831b1382 0x21e21b89cb0226 0x255e2b7898906c1) (w 0xaac4c4c02504c1 0x1d941988217064e 0x1dbc0b8808712ae 0x166c30d843709f6)))) (q (q (q (w 0x105c32488c70ca2 0x1dd41e3877b07da 0x1dcc26d874b09ae 0x1dc43b584150a76) (w 0xdfc0128828810f 0x1dd44c2898112fa 0x1dcc26d874b09ae 0x1dc41c784150a76)) (q (w 0x57c10b871c882f 0x8c526842702ba 0xfac1bf8533000e 0x105c3b680870e06) (w 0x14ec3b984db0e96 0x21e2043c38f082a 0xa0412f43eb8a1a 0x105e19c8298882b))) (q (q (w 0x46c213c18b02b5 0x118444884288e3b 0x10bc46b83e29053 0x224608f872290f3) (w 0x50a46bc771149d 0x29ee1a88a4f823a 0x1b403882011355 0xfdc4a787788403)) (q (w 0x294527494f8806 0x26ae25181e4814b 0x962527c1fd03c9 0x24c1934a7d83b6) (w 0x8d427b4a7f8656 0x2a0e081814e9503 0x13da542c2930a01 0x24bc1b04a8784f6)))))) (q (q (q (q (q (w 0x2a2e17886d09513 0x8d4546c2c706b1 0x2a464588362951f 0x982549c08f0359) (w 0x2a4254ac1ab0352 0x5e41b04a9185e2 0x252c18d4a97866e 0x2a6606e81589297)) (q (w 0xb8254dc2930a05 0xb2c2bc4a9d8526 0xd9c23d890e953f 0x2a86149831888f7) (w 0x2a8e30885e705c1 0x21f2298c5730a61 0x1f1a2b9c0df01b6 0x34439841d183a2))) (q (q (w 0xdd44524aa58196 0x2aa61c8837e954f 0x13c2555c38f06fd 0x7443b64aad896a) (w 0x2abe06283e483a3 0x1f5c558c4d70fa5 0x133c2624ab386e2 0x11c40978458956b)) (q (w 0x163c2f04ab788d2 0x1f6c00486249573 0x1e1c00487269577 0x2430e4abd8016) (w 0x2afe388800b0e22 0x2b062bc83d90a5d 0x47c0af4ac38afa 0x1542563c0cb158b)))) (q (q (q (w 0xb341934ac9903e 0x7fc0fc82589597 0x13445608a42959b 0xd3c1574a43869e) (w 0x14be4b7852e9583 0x2a1a4b7c21304c1 0x13442624acf89a6 0xcaa569c21315a3)) (q (w 0x2b2a4b0c21112c2 0x14bc29642c5858a 0x10dc21c86fa8a5b 0x1e0c08f87348a5f) (w 0x2b560c7815c9597 0x2b5e3e084030d9d 0x2b663c184390dcd 0x2a6256dc4cd09e5))) (q (q (w 0x3840af4a998232 0x2b7e21b89c095bb 0x14bc37684450f85 0x2b8628e85788a5f) (w 0x97a40ec81d0bd1 0x8442041f983f2 0xb5a572c15d15c7 0xdac22c4ae7812e)) (q (w 0x23c629788f095d3 0x29fa575cae908dd 0x78412f4aed842e 0x7660ec825e95df) (w 0x97a551caa306b9 0x9ec55f4af18042 0x136c3804af384fe 0x2bd61098ab48e03))))) (q (q (q (q (w 0xaa4150800b126e 0x7e60ff81f88553 0x2bde1418285157d 0x253257cc03701e9) (w 0x15e2503c4cd140e 0x133457dc5270696 0x2b6c579870095fb 0x2afc25b85350e26)) (q (w 0x2bcc10c470195fa 0x254c26684c515b6 0x1c0425b81bf0e22 0x2bf626685788433) (w 0x2bfe2938561059a 0xc6c580c33115f9 0x42435286410b36 0x283438586df0766))) (q (q (w 0x253438b87110862 0x1c0c38487170526 0x12d429c85370a66 0x86455f852715fe) (w 0x253210cc7010e0a 0x1c4425a89790aba 0x202a10cc8730432 0x10dc385455d84c6)) (q (w 0x2bfe19881468e03 0x1a32581c4d90e29 0x10c42be468d87fa 0x28341aa8580960b) (w 0x2c1e1d988ee8b03 0x2c263c783fd0d91 0x2c2e3bc83fd0d8d 0x2c361fa83fd0da1)))) (q (q (q (w 0x2c3436d83f70f99 0x1e9420186cc961f 0x2c4e58787b11623 0x2c5636c83f70f95) (w 0x97a58bc53b0e2d 0x13e258cc20303fa 0x58c52c4b1b896e 0x2c7606d815e94b3)) (q (w 0x1c3258fc3930071 0x217642e86a1030a 0x3f2590c98108e1 0x142c16b4b238152) (w 0xdc216bc0970516 0x5f444d4b258a52 0xc2c591489b866e 0x3443914b278832))) (q (q (w 0xe6407e4b298196 0x254a595c4bd072a 0x120c4aa49538906 0x11e6241847892ab) (w 0x15ca298c3d90a61 0x944d540e381c6 0x26ae5868b108ae7 0x2122586c0d31651)) (q (w 0xd24052484981b6 0x19a60058668814b 0x274a588c0d11385 0x69c23d49d382c6) (w 0x290e0e18a4288f7 0x261a1dbc365076d 0x5f415d498787aa 0x16060e285808577))))))))) (q (q (q (q (q (q (q (q (w 0x19f2593c1c7164d 0x60c446467d88fa 0x1fe084807e911b 0x23fa55ec7871579) (w 0x143441d4b29868a 0x126c527483b933a 0x121c279449b804a 0x150c0f144f3890a)) (q (w 0x8ec54341e3837e 0x2cb608c875c949f 0x24d2597c0ad05d1 0x562598c42d1132) (w 0x37c54a4b3381a6 0x2cde0ae8b3581b6 0x131259cc33d1269 0x2c54a44d589aa))) (q (q (w 0x24005864e9677 0x17a43d24b3d8fbe 0x2d063e58b3f8f6a 0x2d0e3d7850d0f65) (w 0x48240fc81f0aa5 0x84c12c4b45811a 0x27dc44c856c968f 0xee1cc803a9133)) (q (w 0x29725a4c08d0651 0x277a296c4d30a5a 0x1f8a4efc103087e 0x1f8e3ef87db0a1a) (w 0x193c44e850d1575 0x1f8e3f180090016 0x120c004800b035d 0xa7e14f86689697)))) (q (q (q (w 0x2d363f8850d0fd9 0x2d3e37c843f0f81 0x2d4637b843f0f7d 0xcaa306c5cd0c19) (w 0x1da25a9ca7f0242 0x78449b4b559616 0x2d661fe85e896af 0x13125adc2a7064d)) (q (w 0x2d625aec4d50472 0x21fc49a4b5f8c5a 0xfae1f5846090ff 0x14c629884670ac1) (w 0x1b0a5b0c29305c5 0x1b4c00486d30016 0x20ce0f9883296c7 0x6aa5b2c21114fd))) (q (q (w 0x1bb25b3c00b0012 0x9625b4c1130202 0x1b325b5c1cb0416 0x1cd25b6c0c5016a) (w 0x1b7a5b7c00b0012 0x1b9a5b8c1090226 0x2dc3bf4b738206 0x1da25bac6c90e0a)) (q (w 0x2dde5b686c7016e 0x18825b7c7c516dd 0x1f4e3e9800b0012 0x1d9255dc00b1575) (w 0x14f429f877f018a 0x2dee06282e496f3 0xab2568c21515a1 0x2e45484b7d8ffa))))) (q (q (q (q (w 0xbc40b5835e96ff 0xc6c021820c9703 0x3640d54b838632 0xf5c2954b85819e) (w 0x2e2626d87c6970f 0x2e2e134805311d1 0x14aa54dc3b31535 0x17cc33d452b90e6)) (q (w 0x145e15c829b0a2e 0x17ce36a816b0e25 0x22661a2843f1131 0x10b25c6c18f10ed) (w 0x97404c474d8e9a 0x2e464b18098971f 0x118a5c9c053029d 0x6d444184a7074e))) (q (q (w 0x23fc2b682fb0d2e 0x2e560c2840107fe 0x1ca25cbc441094d 0x136c3a84729867e) (w 0x2e6e42c887c9733 0x18a25cec11b02b5 0x2e5a5cfc4430882 0xa8c1944b978886)) (q (w 0x2e0c0d881d49743 0x2d841498a9d0032 0x7525d1c6030bce 0x46c51c4ba58032) (w 0x2ea608e887c974f 0xf225d5c1191061 0x82c18f4bad811a 0xd3c1a5872c975f)))) (q (q (q (w 0x1ebc5a18a849763 0x162c2eb81d4950b 0x1baa2ebc01903ab 0x136c3d54bb3888a) (w 0x2ede0ee825e976b 0xed2315c62b1399 0x100421b844311ea 0xa6447f861107fe)) (q (w 0x44c3a643b586be 0x160a5dcc339086e 0x135c4834bbb821e 0x2efe08987a2977b) (w 0x197a5e0cbbd0f59 0x130427b465f8b96 0x10c40b089569787 0x135c3d6846908e2))) (q (q (w 0x1cb24abc7ab0672 0x26f25e2c27f04f6 0x25f25e3c7a30226 0x223c5e34bc9943e) (w 0xce40b8835f0c22 0xe0425f897c9797 0x10ec1d783b70a12 0xf4c2178291087a)) (q (w 0x13ec301888f0636 0xebe08985330a76 0x2e044ab88a10d99 0xce43d486110d1e) (w 0x11a41c0897e897f 0x10c421e843b076e 0xc6c1e9842f0522 0x12fc301888f075e)))))) (q (q (q (q (q (w 0x2f2c3d287a30226 0x1ea43d384d70f5a 0x13ec483853b0672 0x1c243b485331182) (w 0x2f1c25f87a4875f 0xc6c30486030c7e 0xa4c19c87a30226 0x269c32b43b78f5e)) (q (w 0xc6c54280190392 0x180c47a886516c2 0x158c39587930bce 0x12fe3d782930672) (w 0xe241d084e51401 0x24d42b58227078a 0x1a3c43485510a9e 0x2d0c25f86110cfe))) (q (q (w 0x1e9c3c987b11182 0x1da43d783390ac6 0x17642f08ba2897f 0x12fa4abc0430b1e) (w 0x1da41db848b0a6a 0xebe38483af076f 0x11a24bfc5351181 0x23fc1f689a78862)) (q (w 0x158c5a18299150b 0xebc3bf4ba38f5e 0x5c445187a4875f 0x5ac36687a902c2) (w 0x15bc2638bc8978f 0x109c4c84bcb886e 0x258c2b94bcd81fe 0x2f3418e820b04c2)))) (q (q (q (w 0x1ea43d18bcb0f4a 0x231c3d584d70f5a 0xd7c30886130c06 0x21f25e5c5330672) (w 0x5740ad808d0046 0x2f2e29d8bcb02c2 0x2f2c5e6c5331181 0x2f3e07f815e9797)) (q (w 0x2d8418d8bd1815a 0x2f4e14985e70c06 0x97c578808d0351 0x584131815d02b6) (w 0x2f4c308835f10d2 0x61c0ad41a98672 0x26f25eac0ff1322 0x2f5418d86090c7e))) (q (q (w 0x63c2384bd58f46 0x2f5c5ea87a497af 0x6a417886cd0832 0xa4c19c87a90a8e) (w 0x255a5eac7690f5e 0xc6c18c80810032 0x179c3018b61153a 0x255e149835f0c22)) (q (w 0x2f544bf81a90f5d 0x6a63bf87691796 0x2bc443e43af875e 0x2f4c3084bcb811a) (w 0x166c34d4bd586be 0x2f6e29d87aa97b3 0x2efc18d4bdd89ae 0xd7c19c86110c06))))) (q (q (q (q (w 0xa2c19c85331182 0x1c245e3877f075e 0xebe384877f076e 0xeba1dbc0c10b05) (w 0x9fc5e041a98352 0xd5439643af89f6 0x180c34d4bdf86a6 0x2f862598ada8d37)) (q (w 0x13da5f1c4d309ed 0x148457e4be5899a 0xebc5ef827b0e5a 0x2f025f3c4fb1782) (w 0x2f9c5f4c4fb17ca 0x9825f3c1a90f66 0x180c18e820b0ae6 0xcdc1d783610c22))) (q (q (w 0x98c38486eb0202 0x24725f5c77f17ce 0xb4c07b80f3003a 0x1a6c308491d859a) (w 0xcdc5e68bed86be 0x2fac3bf86eb0202 0x2f7a5f3c70917ce 0x1ec25efc7b3075e)) (q (w 0x15ec285851d1226 0xebc3964bdf97be 0x15f42bd82390a42 0x6a45f487b2875f) (w 0x10c44d087a297d3 0x135c56d87ac97d7 0x76e0ed81fd0f56 0x1a920fec03700e5)))) (q (q (q (w 0x25fc3d54bef8872 0x1cac3c984d712ae 0x1cb24abc7af0ed2 0x1eb413d827f140e) (w 0x146a4abc24112ae 0x15ec3d943c38786 0x7ac2eb451b8662 0x153c4328b610922)) (q (w 0x1cac3d387b11182 0xcd43b487af0526 0x124c48f41eb8666 0x1040a744938a92) (w 0x30423d810f063e 0x2a7417382ef0176 0x142c28081eb0926 0x180c47a880f0a36))) (q (q (w 0x184430a85bf0bce 0xcd43b487af0526 0x135c48f447b8666 0x1cb413f87ad0927) (w 0xbcc2bd8527148e 0x1da423d83631182 0xcc413187b30482 0x11ee3d989570e12)) (q (w 0x1eaa28dcbbf0d35 0x1a6e26b85d78a6a 0x1a6c4abcbe50f59 0x18441af88c10d37) (w 0x6a43d9877f0a36 0x142c34d81ea8a37 0x18542f3880f0af6 0x6a43d982410c22))))))) (q (q (q (q (q (q (w 0x13e20f5c3310efe 0x724336497f8962 0x9bc2a786570cfe 0x1ec4460836309d2) (w 0x14d426b872b0f4e 0x13343d684d70f56 0x1ebc14981a90f66 0x15f4285877f0ed2)) (q (w 0x6a43d981eb0af6 0x1dfc28d83330662 0x640f481d483d7 0xcd4149886516c2) (w 0x11ec0f541d58666 0x2f9c38481a90efe 0x97c0ed857283d7 0x25940edc1a90f66))) (q (q (w 0xa4c18d86030c22 0xcdc08087690f5e 0x1c240f5877f0dd6 0x2dac18c41eb97ce) (w 0xa4c5f387ae88f7 0x97228dc7690efe 0x18fc1e9466d8982 0x44c18d8a478c12)) (q (w 0x2efe21887090f46 0xf4a5f3c4b509f1 0x2fce3088bf1911e 0x160c0208a47063d) (w 0x5340a780bb0182 0xec42034bf58226 0x2354323842b08c2 0x1ebc5fa85c10b7e)))) (q (q (q (w 0x162c0da85ed0a66 0x1e4c46082f305de 0x39c3b4872b0f4e 0x7f21d8c1130702) (w 0x162c13886ad0326 0x1cac3d3879317ea 0x23541e9440784c6 0xec41b184070b82)) (q (w 0x11443d187a517e6 0xcdc19986eb141a 0x1da43d48bbf066a 0x2faa1d8c4310e12) (w 0x146c0f583b116ee 0x1c240d487b30efe 0x1e920f5c709178e 0x1eba1d8c7b317be))) (q (q (w 0x2eac5cd440797aa 0x17b65e5815a8a37 0x7ac28dc1870a35 0x203c4c183b09737) (w 0xbc413183630c2a 0x3fc5d743b18d9a 0x2b40e5815f04c2 0x1ebc1498b61153a)) (q (w 0x18442f386030762 0x1b34178826306c6 0xd8c13a89568763 0x72c54e85e70c22) (w 0x1ebc0c486ad04be 0xec436682f117d2 0x6a43d981eb1736 0x5725d7c77f0ed2))))) (q (q (q (q (w 0xec45d785ed8bda 0x7ac5cd877f0352 0x11bc3d243b18ed2 0x146c36681831737) (w 0xf5c2bd4baf82c2 0x7ac5d783b0977f 0xb544a682888763 0x1ecc11a8357037e)) (q (w 0xc6a5d7c3b10352 0xebc3d782931322 0x184430183370ed2 0x98c0c686ad152e) (w 0x6a43d98baf0dd6 0xec43bf81eb031a 0x2f061408bc09797 0x1da418d8baf0526))) (q (q (w 0xcdc1b086110c06 0x98c3bf83b10dd6 0x3fc4b387af075e 0x6a43d9876902b6) (w 0x18443018bcb03d6 0xec4375833706c2 0x2e6a5e5c2630efe 0x1bac5e5816102fa)) (q (w 0x2f045d74b9b8762 0x1dfc19b81eb17aa 0x1b340ba876905e2 0x2ebe1d886eb1736) (w 0x1ecc5d783af080d 0x1da417881eb0352 0xcdc5cd86cd02ea 0x76c3bf83b10dd6)))) (q (q (q (w 0xebe23d8a9c83b7 0x13c450f849912f9 0x23409143b18f52 0x64442f840782b6) (w 0x6342f6447b83d6 0x220c23183ad0d5a 0x22341af86cd0c32 0x124a2f6c7b11182)) (q (w 0x12d44394b9b8a92 0x28e409c8200975f 0x1eb41d686ad0312 0x11842318b13175e) (w 0x98c1b186191106 0x60c3d48a0d0862 0x146c36684510f4a 0x1b341788be50403))) (q (q (w 0x7ac0ed87690a36 0xd8a5d7c1a90f66 0x1ebc30d85fd03aa 0x11845ee84d70ca2) (w 0x1e9c3d885ed1626 0x1e940c182410e56 0x2e6c3b486cd05e2 0xbc41008baf0f5a)) (q (w 0x1dfc228851b0d9a 0x7ac0d487b30ed2 0xec20eac1db0862 0x8060d487b3099a) (w 0x984491820b1541 0x1da413f85730402 0x5f41b086110c06 0x75437583370f4a)))))) (q (q (q (q (q (w 0x572100c2630efe 0x2f4c49143b1880e 0x6343668b1305e2 0x1eb41d686ad0762) (w 0x285c1b086110402 0x1da43d2889b02fa 0xcdc0ed843103d6 0x98c3bf81d50dd6)) (q (w 0x73425581f48403 0x28d42e58589004e 0x14cc3d587b11182 0xa4401e821f0a76) (w 0xc6c09587af051a 0x180c2dc8967063a 0x2a5c30886130c2a 0x11ec4c886ad02f2))) (q (q (w 0x1e9c3c982630402 0x10c412087690e56 0x754375833703b6 0x17b44ab40278efe) (w 0x6a43d987a502fa 0xcdc0ed843103d6 0x9c3bf81d50dd6 0x1ab40bc8bec83b7)) (q (w 0x23040ed847b1322 0x1dfc0ea86eb066e 0x1a6c3d941d5804e 0x9e0ea80270352) (w 0x6a6308860312cd 0x136c3d5853b097d 0x76e26d891e83ab 0x1ecc3a881d50a92)))) (q (q (q (w 0x76c3a841d58e12 0x7543bf41db8a92 0x110c1ee41d5804e 0x23fc20083ff0392) (w 0x21f20f5c299076a 0x1ab451c8b110232 0x60c0c286eb0d9a 0x2d0c0f581f582fa)) (q (w 0x1e9c3c9853b0f5e 0x1d4426d87ab0f66 0x1dfc3d983390f4a 0x75401387b11182) (w 0x16520eac02703b6 0x11c423783ed0862 0x23045a18ba302c2 0x14ec29a87b30f62))) (q (q (w 0x76e3a884db0f56 0x7520f5c8ed06e1 0x1ecc013833903b6 0x256c17041d58efe) (w 0x8060858bba83b7 0x2ec1db428d8b16 0xec626d8bda8523 0x7221dbc98508e1)) (q (w 0x9c5cc43dd8bb6 0x2a8c12281da880f 0x1dfc29d87af0526 0x76e01387510ed2) (w 0x924126886f06b9 0x76c5ed87af0526 0x9c3a887690efe 0x76e20388c10f56))))) (q (q (q (q (w 0x72428083c30a09 0x164c2ed83c38cf6 0x175c0ed447b8b16 0xec43a841db880e) (w 0x12c429543b1804e 0x15f42bc8453141a 0x1ea426c87ad099a 0x1d4426d87ab0762)) (q (w 0x1bac19881d5004e 0x7563bf81db066e 0x1d440ea84db0bad 0x1542c74027804e) (w 0x195c1e1405580ae 0x76e0c8846e83ab 0x7aa1d8cb770e11 0xfb423441eb87aa))) (q (q (w 0xf5629f80268787 0x1b34203c1610c45 0x195424681c88963 0x10044078b970a9e) (w 0x23fc14c83b50c2a 0x23fa1dac17106be 0xce43d2888d0962 0xa62246c0270efe)) (q (w 0x1e943668b130306 0x146c5d944b18f62 0xed438487a5091a 0x1dfc3d283390f5e) (w 0x2d0c25887930f4e 0x1ecc19c83d50f5e 0x1e8a1dac7b10efe 0x98c5ec448d886e)))) (q (q (q (w 0x44c49a86c50d32 0x1e8c0b88339086e 0x1e943d787b10efe 0x2ee412286c48963) (w 0x1e8c0b88339086e 0x1dfc3d284b10ea2 0x2e52258c7af0f62 0x1b14356817b04da)) (q (w 0x574375848d031a 0x1e9c3c9851b03ea 0x1dfc19c87a50e56 0x12c4384802701a6) (w 0x1b341ea87af1686 0x1ec41da830105fe 0x28ec27c417b8f66 0xa14141872c876b))) (q (q (w 0xc64042863087ab 0x12403844b1863a 0x9c29c817a80e3 0x1cb4527852c82f7) (w 0x266225fc3050612 0x1ec417584bf1626 0xba225fc0270a7e 0x1d340568331153e)) (q (w 0x1cb450384311342 0x1334013827f04aa 0x13dc3bf81130416 0x133449f87a3097e) (w 0x1c240138955159e 0xb441668578897f 0x1334543872d0a57 0x12fe25f87ac8b2b)))))))) (q (q (q (q (q (q (q (w 0x48a0fcc1f90b29 0xba40af82a9025e 0x9fc5e28255140e 0x38c2a187a9166e) (w 0x133449f84f7004e 0x12fc0fc802712aa 0x9c29c87ad02f6 0x9c2a1883882f7)) (q (w 0x9a0bdc75102f6 0x2ed40bd41f98a72 0x5ec2a1802682f7 0xaa64b58a0e82f7) (w 0x5ec0b881f50e11 0x654451417b8f4a 0x2e8c18086cd03eb 0x5ec01387a90a7e))) (q (q (w 0x2cc20bdc77f0672 0x1ebc3d18991087e 0x9c0bd853f0dd6 0x1ec43d9877f0672) (w 0x2f220bdc0270a72 0x1ea426b87ad099a 0x9c0bd85430f56 0x664237417b83f2)) (q (w 0x12fe0b0846e83f3 0x5722cac3051645 0x2f1c384816101c6 0x1bea071c17b004e) (w 0xd7a0bdc6f70a1a 0x17c414e45cb85e6 0x1fdc21b87c08baf 0xd7c2b385508bdb)))) (q (q (q (w 0x7407c45678cfe 0x18c6134893c8be3 0x140a33dc4371452 0x12cc27c45038766) (w 0xca4342832e8d37 0x129c1ce856e8d0b 0x1bd2362c2ed147a 0x136c3f4483989ae)) (q (w 0x18c1c3802c90df 0xd941f4402d80c2 0x23b612f809880c3 0x91e13181cb048e) (w 0x2160d280850bad 0x175e177827106c5 0x248e38a853b1041 0xab249ec20701f1))) (q (q (w 0xd1a45fc0c5117e 0x136c3dd43478c1a 0x255e21b856c8c1b 0x21d24adc4db0fd5) (w 0x258404c499180a6 0x26461348990941f 0x20721ccc3990071 0xa1427c4a29886e)) (q (w 0xe7c3634a35896e 0x10dc40f439f925a 0x2ddc05c86c0903f 0x85455a4a3b87be) (w 0x2a7e1258362949f 0x482550c1d704bd 0xa0c5f14aa38016 0x212e425890a956b))))) (q (q (q (q (w 0x1c52598c4cd0fdd 0x2aea59bc4d9099a 0x2d9c2624abb8fb6 0xbcc3534b959696) (w 0xd7c1348b978d76 0x12e427c4b9b86c2 0x1af421b86ae8973 0x1c06380871a9747)) (q (w 0x2ebe37a83450fe1 0x2ece37a81030f79 0x2a8e5b38aa3065d 0x184418e824506c1) (w 0x2ee62e085bf0c0a 0x23ce4b388f31535 0x2eee1fa82f31455 0x273a58bcb170e25))) (q (q (w 0x2ee442d824b049e 0x1bd2127c3390226 0x11f42a64bc197ca 0x3143b54bc98902) (w 0xe745014bcb8f46 0x2dea501c5690ada 0xa0c5ca4bd3915e 0x1c25cac4cd17ca)) (q (w 0x2f4c1b140718506 0x22225eac17117a7 0x54447485c30492 0x2f6e1288bd49113) (w 0x4820a2c0490289 0x19a45514bdf800e 0x2fa63948b9e9547 0x2fae004800b0019)))) (q (q (q (w 0x512092c0070249 0x2a4079414586aa 0x2a41a9814297db 0x29261848a4897eb) (w 0x12e25fbc2850d35 0x47439a44b9850a 0x854267823e97f3 0x136c389423f8092)) (q (w 0x5f40c2869e97f7 0x2ffe066861c97fb 0x300617983f50aa5 0x300e1a68349157d) (w 0x2cf2602c3490e59 0x28aa603c8d705e6 0x2c3224a2b87ea 0x2c31b4c098012))) (q (q (w 0xecc2824c0b8012 0x22b433a4c0d8526 0x72c05682e4981f 0x304e11c806a9823) (w 0x45608a81170b1d 0x1b5a60ac22f16cd 0x60c3604c178306 0x243984c1982e2)) (q (w 0x1f5c6054c1b8016 0x306e3dc8c1a9817 0x2faa60ec4030f1d 0x100c3fb4beb8d66) (w 0x30743644c1f8dba 0x1fdc22286f8983b 0x308e1fb86d49843 0x5de36b81770de9)))))) (q (q (q (q (q (w 0x1ecc3d88b430ad9 0x28862668a20984b 0x1eec3f58a690fcd 0x1e4408987c2984f) (w 0x151429c87b09853 0x30b656c87809857 0x30be4dd88090dd9 0x309a604c6f11811)) (q (w 0xfdc3d64c3189b6 0xfdc3bf4c338dae 0x37c0ae4c358d92 0xee103803a986f) (w 0x28ea11ec23d0099 0x61c5d54a3b85b2 0x2d260478b489873 0x8fa48ec1bf1239))) (q (q (w 0x70c296423f8506 0x30ee08f8b1c8a5b 0x197a500c47f1401 0x64c451465f88fe) (w 0x26460b78990987b 0xed25c5c16f1715 0xd3411f4c3f838a 0x7ae27981ea847f)) (q (w 0x892279c283187d 0x6b4197422582fa 0x297e0848a5e987f 0x26ea620c2210631) (w 0x150c3fd4c43816e 0x11c44218424988b 0x3126584877e988f 0x1b9a625c1090df5)))) (q (q (q (w 0xba2626c781087e 0x1bd20f1c2c703c6 0x311a627c71502c6 0x314e2388c51871e) (w 0x135262ac0610f25 0x4243dd4c578476 0xa9c0d64c598de6 0x1dfc1fa878298b7)) (q (w 0x15ac222817a8eff 0xfd43d9417b8ade 0x313c36b4c5d8f9e 0x317e080831a989f) (w 0x10fc59c4c61867a 0x318e10583189673 0x1cb459e83f516dd 0x1eb41fa87c898cb))) (q (q (w 0x1dfc3c74c678fde 0x31ae21c87c098d3 0x31b65b88b690e15 0x31be10b8b5d04b9) (w 0x1d72638c1830d91 0x135c310475d8312 0x6344674c738c6e 0x10dc512895698eb)) (q (w 0x31de2a280e2944b 0xa9c0d54c7987ea 0x2ffa195c32b0652 0x46c32240d381a6) (w 0xd4c0054bff823e 0xdc50681450286 0x1b0a63dc09f006a 0x2112069c08d01a6))))) (q (q (q (q (w 0x28cc1394c7d8232 0x16fc1d486110c52 0xcba139c14d104a 0x9ca153c217054e) (w 0x44c4d084350866 0x1b5438983010f76 0x1cdc05680cd01b6 0x9ce26b87d10f32)) (q (w 0x21e41d4c53f11bd 0x1c4c26b87bb0226 0x38c139815f18ff 0x9ce153885709ae) (w 0x192c30d880f1435 0x139c4b84a1b8ca2 0x25c650d846509d6 0xa9c63c854504e5))) (q (q (w 0x2702139c7fb18e6 0x1eec3d583f50752 0x1bcc21c85450753 0x3fc08e84d70f76) (w 0x31fa50dc27318e6 0xea421c86f30232 0x31cc63c80ff0f76 0x135c3d5878904e6)) (q (w 0x1b7a139c5451436 0x1c4a1d4c17d02e2 0xd441954a1b82e2 0x320626b8a1a98ff) (w 0x18840be8b2d0de5 0x320e139816109ae 0x474642c1710c39 0x320c6404c878752)))) (q (q (q (w 0x2c7431b427384e6 0x2f643284c8184e6 0x118419b8bd984c6 0x31e43c586f5142e) (w 0x18dc08f811918fa 0x9cc3fd8c8101fe 0x31f601b806c942f 0x9cc31b82a70ff5)) (q (w 0xecc29f87ec9903 0x44c3d688791907 0x285c38a87bd0a8a 0x320450bc2730f16) (w 0x319a640cc8118f2 0x15143d64c898a8a 0x21144e08c831917 0x285c07f811d0f7a))) (q (q (w 0x320431b845b1912 0x101c38a4a1784e6 0x9cc50b8c1702e2 0x136c3a94273907e) (w 0x6940d38504880f 0x69e48481e2834b 0x18cc63f84390de5 0x1eac3f383f5184e)) (q (w 0x78e04c854509b6 0xa9e1538217187d 0x1eea0f1c53f03c6 0xba20f1c1e3080e) (w 0xa9c0f14407819a 0x1d4e089887883c7 0x2a82484c4db0f11 0xfd46184a1784fe))))))) (q (q (q (q (q (q (w 0x24fc118852c9543 0xce45124c279442 0x2a8463b4c318a1a 0x78c04c8937184e) (w 0x227261fc53f04e6 0x1c9e39386251862 0xfd43c68a690f21 0x11843a9870098ff)) (q (w 0x2c744ce862d0c8e 0xecc63f83f50e4e 0x1c5a3a9c1e301c6 0x2c743238bf197e2) (w 0x1d4c3fa843708c2 0x38c1fa872718fe 0x285c55e475383c6 0xecc4148431140e))) (q (q (w 0x285c0054c818f1a 0x2fc2641ca07116a 0x20a432383b3163a 0x3204641843108c2) (w 0x1d4c567893f0356 0x30fc0f180e307ea 0x23fa3a9c93704e6 0x15143a94bf18672)) (q (w 0x75c12c47538a7e 0x133c5434c3f84fe 0xa8450b86689903 0x3e40c980389913) (w 0xef41b583d101ee 0x3224174809503ae 0x33451388f1013e 0xa6417583010d9e)))) (q (q (q (w 0x116c3e1850d0672 0xfd43df87810f72 0xcc4561409581c6 0xa8614582a10632) (w 0xc043678305080d 0x13dc131825506c6 0x166c1508a170016 0x82c23086510c36)) (q (w 0x320c266893f0862 0x2643988af5012a 0x9cc07183f50c1a 0x78c3a987810f72) (w 0x25629f8545126e 0x1f9a0f1c4db0c41 0xb2c53b43bd89b6 0xe3c1c980f88597))) (q (q (w 0xf4613486b48727 0x2b7a203c7270e61 0x189444e887d0766 0x18cc3d547278e62) (w 0x1d4e26d87bb0fce 0xcc4216817b0f85 0x85c2628a7f098e 0x223c46387530132)) (q (w 0x14bc23086470c92 0x24dc07f8727023a 0x264131894682f7 0x1ebc37584db13d2) (w 0xfd43d18ba90f56 0x116c2a2817b18ba 0x2a84071417b812a 0xbfc10e88628e4f))))) (q (q (q (q (w 0x166c1af831b063a 0x120428a86510c36 0x10dc512846107d6 0x21e23a9c7590672) (w 0x1d4c3fa8a778766 0x38c03b80ff18fe 0x2a8633684f68ea7 0x87433e4ac384aa)) (q (w 0x203c520831d0a9a 0x1a6434a861b0b36 0x2b0c26284c70ad6 0xbec221844105d2) (w 0xce44558a2705d6 0x1efc3e187810a1a 0x1d4c3ca872f0f76 0x3fc16c87270132))) (q (q (w 0x2340498273126e 0x151404a817b080e 0xfaa0bdc17b18f2 0x6ac49f4407867a) (w 0x24fc19189448e4f 0x1c9c08e8937099a 0x254139845b126e 0xbac174472782f6)) (q (w 0x289e131825c8ea7 0x194256fc75306c5 0x14ac174455d8aba 0x13dc21682551836) (w 0x11843238a17111e 0x23464183f50862 0x15140d580e30126 0x133449f8c27150e)))) (q (q (q (w 0x5ec49b809501fe 0xdfa049c72704e6 0x14fc04940958726 0x6140c1869c8127) (w 0x1c9e0b0815a82f7 0x1c9c63cc4db1435 0x2ffa63fc0930132 0x34c0ae4bff82fa)) (q (w 0x34e0a581610306 0x26263fcc7f0126 0x31e60498c7f18f2 0x191263fc1e30131) (w 0x2aa427a464582fa 0x217414085450cda 0x9cc63c866d88b6 0xdfa644c0930e4e))) (q (q (w 0x34c3364c8d806e 0x9cc63c80931912 0x34e0b887108127 0x24c3f484db0ec1) (w 0x1d86049864e8cdb 0x29bc3d84c79963a 0x17fa644c1130c7e 0x270411381ed07ee)) (q (w 0x29044e5856f06be 0x44c0b88339086e 0x14ac59745ff8e32 0x2b0c59e82a11342) (w 0x24fc50b84310416 0x17fc3fb8b311906 0x1864304869715ea 0xecc153878f1912)))))) (q (q (q (q (q (w 0x5c426f82d90f62 0x19b43b08c790e32 0x1f043f9893704e6 0xa8629f85450126) (w 0x13c22ffc92f152d 0x15aa336c485090e 0x3fc4b3476191fa 0x2b0e4c0846891fb)) (q (w 0x1a721d8ca3b0761 0x3840ae4a3b82f2 0x5d40bf869e965f 0x28ee51d86be9663) (w 0x31e61a2850d11fd 0x1b403982370099 0x320e0c7846c846f 0xaba644c11f0c6d))) (q (q (w 0x1f5c1b84c8f8a66 0x1d161b387449923 0x1f0a51dcb311475 0xbc44984b319896) (w 0x5bc0b3869e9263 0x324e089842a9897 0x1b0264ac8090c76 0x5c43854c9782fe)) (q (w 0x1c2c0b386ec9933 0x32760b586be9937 0x327e084833d0e99 0x32865c080b50ffd) (w 0x1ac222ac36b08a9 0x5ee0bd86d102fe 0x2afa64ccc990f69 0x13e427b84b7099e)))) (q (q (q (w 0x32961c08a149947 0xbd617a81cd05c9 0x3272653c2750d69 0x26fc1e94c9d82ce) (w 0x66423849bf82e2 0x42419b874c9953 0x1bbc0b3870c9957 0xa044bf4cad8752)) (q (w 0x27c06780f492ff 0x32be17d858a819f 0x278e19b89e31375 0x1b7a658c39f06c5) (w 0x327664e86c102ea 0x11c2659c11d035d 0x5e43504cb58322 0x3544e14cb78dbe))) (q (q (w 0x32ee51383629973 0x32f637a817d0f91 0x32fe3e681710e31 0x33063b681710e05) (w 0x232e46584cd12f9 0x11c2625cc4b196d 0x24e43334cb782c2 0x72c12d49399672)) (q (w 0x17f41b182e504c6 0x18ec2164b398c36 0x2ddc1d887029987 0x2dde21f8c9e8763) (w 0xfa264fc1090e99 0x194c3794cc59172 0x194e36a87890e26 0x1582663c8930d49))))) (q (q (q (q (w 0x20245b94cc9930a 0x85c5a94b73829a 0x333602981509997 0x1ae20a4ca0d0291) (w 0x4040a74ccf84ea 0xf3403d890c99a3 0x2a062698a80921b 0x53252bca570625)) (q (w 0x1ee05780ed00f6 0x334e0ac81190c49 0x13643f64cd59622 0x61466a86b899af) (w 0x60c36c817d0dee 0x33560b081710e2e 0x189266ccc7d1419 0x335466dc0cb01a2))) (q (q (w 0x5c40c187170db2 0x337626c875e99ab 0x1c5a66fc1130f7d 0x1bdc50a816f171a) (w 0x33543e587db02f2 0x336c0ae4ce18d72 0x1bda672c16119c7 0x339438b8167187a)) (q (w 0x33543e587db19c2 0x335425f87ca99c3 0xe3c65a4ce199c2 0x33543e587db142a) (w 0x5fc35c816b0e2e 0x338436c81750dee 0x58466a87cb08de 0x33861828aba99ab)))) (q (q (q (w 0x2102533c4cd14cd 0x22f44c54ce583ba 0xcba673cb590a1a 0xa4c45f4ce9853e) (w 0x33b6166857a99d7 0x262677c2190e31 0x2459d4cf184fe 0x262679cc811677)) (q (w 0x8f40374cf5882a 0xc341858b6680df 0x98c12e87f8847b 0x40c37f86a299ef) (w 0x33ee185856099f3 0x33f611582210639 0x11b24a5c2931295 0x11b267fc451032e))) (q (q (w 0x2292680c4510316 0x15c6234857112d6 0x2912681c26d0b25 0x14942794a4589a6) (w 0x1e02279c4d30b02 0x30ba292c78d160e 0x32742928b691346 0x26940af82190762)) (q (w 0x38c554802313de 0xf6c1058b6715f6 0xcc45408371127e 0x15dc2bc8431141a) (w 0x12dc2aa855b09de 0x14e4299866d096a 0x21cc29b8be512a6 0x2dcc3c045258a6a)))))))))) (q (q (q (q (w 0x5ac548455b985e 0x5ac6504577816a 0x30be10b8cba8b03 0x27f2650c2030975) (w 0xa2c19349fd87fa 0x19cc31f842e9977 0x267a682c1130a0a 0x40c52c4d0782d6)) (q (w 0x21041528b5694b3 0x1314263873896af 0x1ecc07f843f0942 0x2cec163834b065e) (w 0x85c19887a903ee 0x128610b8261046a 0x2625e6c53f1799 0xa544b94d09985e))) (q (q (w 0x13fc22384490712 0x309414c854f0a02 0x1e9c3d78b430942 0x23d43d987b10f26) (w 0x203c30988c70c22 0x98c198835d0c2a 0xfb423487a4888f 0x2ca44558431088a)) (q (w 0x1ecc21f87a28893 0x73401585ce8943 0x8b432f8a010cfa 0x12842b7812b008e) (w 0x11dc3d584490a26 0x5e42dc88c7088e 0x1bac3d986130c2e 0xcc41a4834b06ba)))) (q (q (w 0x85c1e4832701fe 0x11cc26f87930e56 0xacc14086ad04c6 0x1cb2015c7b1178a) (w 0x96453e849713e6 0x1ca116c217178a 0x2ea45d044478062 0x2c4443e449790fa)) (w 0x59c3d28709132e 0x5d436680e302fa 0x943 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(4,1026919682631073927),(5,1026919682631073939),(6,80274013601808),(13,15975051516713879273479),(19,117660227911766),(21,337600155583580851235932071861189479956535),(22,45199106531676837930013731261190864902),(29,128103306305670),(42,122406174417886809864421391),(48,188022327369750),(55,1067449879180222600),(56,1085462628690796689),(61,708186330525489717430808944659),(63,7159938205905548295119050396401693),(66,282270278373146871828672757766),(67,14564114486),(73,9150620989088540336225),(74,69521130663051179376935046),(76,1425454),(77,212523165492200682788326650029407069528578917757329434),(81,1139547610225057952),(82,8117409665079062012051),(103,65289927079803932852248712),(105,125904685375521),(113,14362820694),(117,6715331001493094449206),(138,122407096840672632358789126),(146,102265185853575),(162,76472675437228434505547921),(164,626466576029664847147148935308),(180,10551929440373620023313),(187,8855139800492855271457),(189,123155504037921),(192,12987016787981636935697),(210,203417369329699),(211,467997858884264306003884032134),(212,11843327642267988451354),(213,11476811910),(214,12013682822),(215,15234908294),(218,14905419600110310195234),(219,11342594182),(220,11611029638),(221,12147900550),(228,23757373539),(232,8486511180284925698087),(234,1010270902270517682980363075634),(236,96768768680071),(237,123709823377553),(241,126453636186159),(242,1035927981128999046),(245,132505983983792),(250,125359426347161),(252,123709823328401),(254,905320292863385745),(256,117570471193471488694116358),(262,1342097980676988938),(263,1342104577746755594),(268,9335174030106943537182),(274,563003285641297949),(278,596756922777421719937029103702),(281,1441284378956595232),(283,87971400392840),(286,9187505471138766872729),(287,1085470326144606353),(291,3288653839),(295,4612095878432226017311),(309,131951059410991),(311,15089945614031377539106),(313,9150666050926625734753),(315,2271877479334687806636249575604240),(326,16616688732437931716369072554770653190),(328,117570471175457090184601610),(332,37783396492985339107278880),(333,11289920813158069854226),(334,11289920815357093109778),(335,8412557571359201657000),(336,9150620989089882620001),(339,842273747377537158),(340,76473450484245344258850973),(341,133603213598854),(342,10551929453568162258970),(343,8929070911221921120426),(344,1089973376486105234),(349,563003285641232413),(352,517249969341432039186687935647780430217282),(354,102816753819818),(357,139102986346675),(363,6936804533559882047509),(378,11437526317883373985814),(392,136351858475160),(393,1441182670238515217),(400,103915862737067),(405,846779546565034118),(419,2515266397298923014271456770277404),(436,14794739153262386675778),(457,905324690440110228),(460,1049431081818857606),(463,136351656902713),(468,86871888371745),(471,52178486817342868605389232924977979442),(472,963870386419859479),(474,1121528813668958384),(475,136904500322464),(476,12470512453668838203410),(478,133056342933551),(481,15101296729),(483,139104396017881),(484,102816284008602),(488,1035907085977919535),(489,1558296054712459295),(490,8892294512816187121750),(494,26106183779),(501,309521584070576447957808676896),(508,2515308503280075497729613917339700),(515,2535600816706162261670368614023197),(516,16926990841650492131713038),(518,1139543212178546909),(522,132502896558225),(523,37783396492985339040170016),(524,136904500256921),(525,1121531013564825817),(531,123705729720474),(547,792721505616273543),(548,4340745176765564891103626768154653),(554,138553499295945),(559,12987070831177367224400),(570,16644907175),(572,1859799),(573,503638508511097501600358499547805483597858),(582,963839046244343894),(585,8053989462),(587,64684468167427022295973974),(589,15637856423),(592,963850040621932573),(595,14942313105852063088706),(598,13282160193960348811304),(600,52174511276858908223245567086349860904),(604,132504641413265),(605,1117024664621465768),(606,1117020816129196200),(607,15101296673),(613,1639371844329504812),(618,1135039062660710570),(622,224307889094702),(633,76473745654651475627057297),(641,13651113095329869389874),(651,36272091640008663909163026),(652,13724936101522781667380),(653,963857741969039446),(655,1139544312227045589),(657,1950127361886519325),(658,139104932995288),(661,139104060121269),(662,9335169527061702738093),(663,138548934877277),(664,616567288136508743590943850657),(685,10552375365456609140758),(686,194075681030176),(690,37783396492999085485949016),(691,1020159311048953521966351319072),(696,76473598080715932072419544),(697,12215189671),(699,247724370334834713),(704,270246216292581401),(705,14351864145614343323654),(706,14647165200672710262850),(707,14499438098204019736582),(708,14647012050793696149510),(709,14315123789751604543522),(710,2312442300355490579888528234397714),(711,14942159955973048975366),(712,15089733908562725388294),(713,15089887040847405711394),(714,65288746582760457151651976),(715,3481903),(716,3514655),(717,3547451),(718,4612172457770786373692),(719,14499591230488700059682),(721,3318025),(722,3481873),(725,3350805),(728,3449113),(729,3514649),(730,3547417),(732,3416349),(733,3514653),(734,3547421),(735,3383583),(739,1117015865104793657),(740,3547423),(741,1441218405239021600),(742,14794739135668052885538),(744,14499591248083033849922),(745,215511796072494),(746,37782510941179011878223904),(747,1441182120080048145),(749,3187043),(750,3252531),(753,3350827),(754,3383599),(755,3383607),(756,12618090910408166268950),(757,284753715345052498618726211606),(758,1135043453593067613),(760,65288783413194361027068039),(761,1035914785915191329),(762,720663362091008147),(764,3449143),(766,3547447),(767,18136064226216009152020497),(769,3383611),(770,3416379),(773,1711498158918041660),(774,15435776047),(775,9798991939),(781,3547457),(782,86871217586206),(783,188572418924626),(784,126453636186214),(785,100616052662425),(786,133050705952882),(787,4381495706021261461097490666356870),(788,15052993570294320398402),(789,12507342870528404086818),(790,3383639),(792,11806461172968749006865),(793,34760196396652087829258272),(795,131951194325104),(796,2842945),(797,2842911),(799,3514715),(802,702641815212007457),(806,11437373169657520209951),(807,136349240836216),(809,4665414770292824302502204343287850),(812,2271889873848535090615370251567138),(813,13318999627365622546498),(815,33853944681719847509622818),(816,93696068076206599713513494),(818,1368210),(819,11585118278274758623261),(820,1026919683100868776),(821,1441184320109936669),(822,1974501),(823,3416435),(824,3449203),(827,12618009843415447429145),(829,2535600811265774694443111556579345),(830,2454431560583041301546289728946210),(833,66497856829281777306730640),(834,9298001285247925452954),(837,27808651527870649867649038),(838,4464634531228745654297),(840,132506990280809),(841,1950089428668399638),(845,132506654736553),(849,86441553801710807428620317),(850,12765561280206010277917),(865,83572682702872),(866,284361177655804617240852458975203653532041354454360098),(880,1544797900214296602),(881,126456051933238),(895,157786026164250),(896,1134993974026280990),(910,123707608785053),(911,207261968826400),(913,100065357119542),(915,10671570977),(916,15089999657227509891106),(918,963869287847886934),(920,9798991962),(922,123155101302880),(924,4612172457770786193434),(926,563009333156601885),(928,792356585258758941641344991264),(930,3763581666092763922438),(932,1135006073687965820),(934,3394610770117956812826),(937,824256599484973113),(938,284753715345052483775252078606),(939,57128644878783260614418486),(940,37782510941183409924735008),(941,37782916774041237999452192),(942,6752224489640446550161),(944,4612208495361817772064),(945,819740897712545809),(959,8265105217604838694970),(1001,1035926881885814886),(1009,76171477310752275358351477),(1020,131953073455153),(1021,16108011694),(1022,2629919),(1023,1445673074652561430),(1024,9150621011629736509529),(1025,4464580488581496635424),(1026,157783945510944),(1027,9150666047626010296409),(1028,10551947470165694996502),(1029,238048025903136),(1030,157783677075488),(1031,3449209),(1032,3088705),(1033,1445722008624889912),(1034,4464634540572849602592),(1035,8264979067335235330075),(1036,131956832206944),(1037,125358889951385),(1038,284755528881373903497283764246),(1039,309521583664748077786442694688),(1040,126454441320478),(1041,1035930175721955355),(1042,29319698112917294823981078),(1043,131951999377438),(1044,3579082731499056414752),(1045,1896081971361808440),(1046,136355548954727),(1047,2892091),(1048,720663361889706131),(1049,16617053857906804222971016431100248073),(1050,4464634531776756580384),(1051,117659422040150),(1052,131951865159708),(1053,37783396492986990254022712),(1054,136354877866097),(1055,136355549855864),(1056,12550791334),(1057,15101239456),(1058,1080949679992873053),(1059,87971601817747),(1060,5866744739803985289270),(1061,11179118752074287013902),(1062,86441553801713007995387935),(1063,86441775180671684450902047),(1064,1080949679992578107),(1065,10738720915),(1066,770202401591640094),(1067,131956831895610),(1068,87971601784967),(1069,10551947470165694996494),(1070,123155906691105),(1071,123705729663121),(1072,3186995),(1073,282280554095039643588122443794),(1074,1396182408629731366),(1075,123709823361169),(1076,1441220604195176496),(1077,10551974489564368805902),(1078,2629947),(1079,136354877866031),(1080,37782510797050629058805791),(1081,16980517096),(1082,2213825479221526577166),(1083,123708548317337),(1084,409875950441480218),(1085,118208238706841),(1086,117657543163990),(1087,13688047119174080364604),(1088,55314591967526261657600136),(1089,3514721),(1090,2892097),(1091,1445708812874547232),(1092,16926990828139693249576974),(1093,3121473),(1094,544988887400284185),(1095,3383643),(1096,6899902026121131114550),(1097,2842939),(1098,2580767),(1099,707150362641645626),(1100,4612208486017445126173),(1101,3579082725449796026397),(1102,138548264091772),(1103,6862904954082770862138),(1104,125359426838681),(1105,125359426371737),(1106,1139536065151606984),(1107,3579082729847909646368),(1108,123705796796506),(1109,4464634531777025081376),(1110,238048294338592),(1111,2629943),(1112,1445686270402805782),(1113,2810167),(1114,16980418780),(1115,3449175),(1116,2810143),(1117,3247018787734728949782),(1118,3088727),(1119,26296202859679909463449626),(1120,1117010367546572857),(1121,9150593984536427307062),(1122,2892119),(1123,3416445),(1124,14315123807345938333762),(1125,9335169526511208825020),(1126,1621353595046060072),(1127,842261101920067731),(1128,2580791),(1129,133606502359210),(1130,3416411),(1131,819754099772031030),(1132,12765664863547799822362),(1133,127005875364010),(1134,1035891143059628115),(1135,1089997560506671187),(1136,138548934582331),(1137,1035930179346415677),(1138,1089973374874959933),(1139,126456051449903),(1140,2066251526631850164238),(1141,12987052816778589241376),(1142,11812519982),(1143,414381199336292374),(1144,138553498763357),(1145,287236849089221411937397956634),(1146,3383667),(1147,3039553),(1148,968361341596418201),(1149,833263249520951440),(1150,11585253399457786454071),(1151,4612208486565724749856),(1152,4612208486017445355549),(1153,3039543),(1154,131949046661206),(1155,7651246166),(1156,126456319918127),(1157,10551929453568162258958),(1158,16617236399593237087901235419493253126),(1159,2028404384168011861222355525255174),(1160,13872496542212319518776),(1161,13872496542762679066649),(1162,9298275992726473170974),(1163,16175169585),(1164,1135024761694109782),(1165,1445753894462185570),(1166,57128423450335020332531856),(1167,8053899350),(1168,16710942806),(1169,133606770196510),(1170,8053997654),(1171,7651115062),(1172,13651153631026661179442),(1173,1035927981598785687),(1174,136349642858551),(1175,1445688469694529562),(1176,18136064257741206744940569),(1177,37783174879837282938126358),(1178,14020088512500852293692),(1179,16242229475),(1180,37783396492986988307562525),(1181,15167996013),(1182,70427898814747242390536340),(1183,139104396001450),(1184,1666466560019808306),(1185,11744403495),(1186,1139540463130738844),(1187,12550799535),(1188,139102985822269),(1189,34758831188952601950732314),(1190,139104597450972),(1191,819708464468508697),(1192,13651108582383788974135),(1193,2040035),(1194,1859767),(1195,14020088509750865256508),(1196,15302582484),(1197,138553901154351),(1198,139104060407989),(1199,103915594293418),(1200,102816082665626),(1201,11745444009),(1202,175933739204640),(1203,11585073225236054728730),(1204,1418702609883824188),(1205,132506990731465),(1206,1860049874130239575),(1207,11745468582),(1208,4464621025927824343072),(1210,1693488158186602552),(1211,11745411121),(1212,125359158403272),(1213,1080963428250878096),(1214,9150670557827942875336),(1215,1085494517279613073),(1216,125359426838743),(1217,123709823377565),(1218,136904500322521),(1219,15302631641),(1220,11745443975),(1221,13872496542762007986201),(1222,113643639274792352479641625),(1223,139104060383445),(1224,270241818246037521),(1225,123705729695889),(1226,12987016787981636993041),(1228,8892393559566422835232),(1229,6715263390866586460175),(1230,1540294300586934359),(1231,10551929440923711389721),(1232,3394610769566388969494),(1233,1292566082363932698),(1234,102265051635847),(1235,15101263965),(1236,1441220603993653277),(1237,1008923974476701785),(1238,136905372786864),(1239,3579064714900986396694),(1240,16174096433),(1241,113650834045416353091223584),(1242,113650834045416353091026969),(1243,134702725243050),(1244,29319698112917294823981070),(1245,10551803340134145040406),(1246,1558314197057232922),(1247,3579082731499056226335),(1248,29319845736440270149648410),(1249,87421443293329),(1250,16926990841650492131721238),(1251,1441220608355901472),(1252,3247018800379179819034),(1253,14020966716625668972576),(1254,14315123789751940145186),(1255,4611951757196500664346),(1256,3514711),(1257,10551947485558790660121),(1258,104576400452743212436971546),(1259,15201202550773226143769),(1260,72841802436370673982242842),(1261,37782916796576829731733536),(1262,940939013525403965817992208413),(1263,309521584070549423607439925273),(1264,1292583676697788442),(1265,2176968019871126495254),(1266,9335169526510806311126),(1267,284744042757759830836367278102),(1268,37783396492986987569217565),(1269,1139544860908806301),(1270,37783396492986987569192977),(1271,69521204585161303841251476),(1272,16107888814),(1274,125359426699424),(1275,12765709898993713274909),(1276,37783396492986990253768733),(1277,36573216146123571549315086),(1278,12618117929806504124441),(1279,103674724075314193145200672),(1280,33853944717761840547381292),(1281,63140865388219903148654454255768895554),(1282,227055057428562),(1283,139104395952309),(1284,9335169527061367455956),(1285,3579082729847909646365),(1286,1139536064882999453),(1287,102815948292142),(1288,122407096840658888262115334),(1289,9335169527061367455961),(1290,1026944424931295389),(1291,132503433502889),(1292,1026944424595751069),(1293,1035914782559707169),(1294,66497856761726133561622673),(1295,16175169737),(1296,9335137993064527020204),(1297,16980517065),(1298,37783211944481459865616416),(1299,11745443889),(1300,309519770017737215563647942678),(1301,36573585126071830688759840),(1302,9150670557827942875305),(1303,8929066404872709161106),(1304,139104395927753),(1305,1441184319908610073),(1306,136905372278929),(1307,247603725590029681966163705866),(1308,87421711761553),(1309,85772108693537),(1310,14905419600110645796898),(1311,1441220604195176480),(1312,1441220604195110944),(1313,1139547061408456877),(1314,1139543211641249949),(1315,1418684466263973919),(1316,65288746528717261354746001),(1317,102816485294234),(1318,126456052441258),(1319,132506319282349),(1320,13651153631026661310546),(1321,117269494126185788209430562),(1322,227055325896786),(1323,29319698112930490037305361),(1324,10551947467966604615705),(1325,6494033124652764766344),(1326,1139544862318100653),(1327,29319808829438023770046493),(1328,569517707961699956660861378713),(1329,64383048328715367900954771),(1330,123160135016604),(1331,1139543211641364637),(1332,37783175050993312446734368),(1333,132502896590993),(1334,103366643802266),(1335,1558308699096408090),(1336,87421510426771),(1337,15503581354),(1338,1035927981598785670),(1339,517963990832963610),(1340,1558295504352665631),(1341,76472675500278829288685715),(1342,1040428282691272873),(1343,103366643761299),(1344,139104395698349),(1345,10551947455322220896270),(1346,68006689561807807534530592),(1347,132506990272685),(1348,2213875027614258954266),(1349,1008889885857620023),(1350,1135011021960085660),(1351,1135011021960126620),(1352,2029358041783033077782),(1353,12013723782),(1354,11745247366),(1355,1441184319573041169),(1356,968361891486474387),(1357,111829918476942290041921591),(1358,11437499272096421175334),(1359,1441182670238515215),(1360,16174678191),(1361,68915671611059932532818076),(1362,87421443301466),(1363,1139537714620408029),(1364,128108541427846),(1365,126458401570950),(1366,136905372827849),(1367,12617969311018801094687),(1368,15436914801),(1369,131956832108744),(1370,139104395567249),(1371,1135030815652741275),(1372,11031450212346624032774),(1373,1089970077414260850),(1374,837768498281513018),(1375,810742502202261534),(1376,76473487157030168680571050),(1377,125359426863319),(1378,102815008735379),(1379,102815008759955),(1380,36574286124867380446691360),(1381,8264857502583775559738),(1382,101716571013289),(1383,139104395583661),(1384,139103389049005),(1385,139103388950701),(1386,123705729687702),(1387,1116976276981891161),(1388,8264979100320718872634),(1389,139104396050608),(1390,118208171556999),(1391,96720817879233314876162080),(1392,1139547611231781052),(1393,102816082485383),(1394,842269348324434055),(1395,9002857885867424759829),(1396,138553297805468),(1397,1135030814645682332),(1398,103366643802259),(1399,127005405601927),(1400,96768768532615),(1401,8892141388779454971934),(1402,132506319184045),(1403,8892141388778314014750),(1404,65289410570967669760229521),(1405,1139547610761617589),(1406,139104597450940),(1407,8117274542246028476477),(1408,139104597450813),(1409,131951998918686),(1410,139104060145757),(1411,517964540790104086),(1412,9150422813659485626426),(1413,9150404799260976144438),(1414,87421443301430),(1415,1117015863091470423),(1416,87421443252359),(1417,1117015867252736089),(1418,8929233021562488823895),(1419,86869069840414),(1420,15637799081),(1421,136905372336297),(1422,100615985512595),(1423,92368641532038),(1424,125359426822304),(1425,65288783476248604570755208),(1426,1139545411201597621),(1427,9187293788211378331784),(1428,4612208486565456117789),(1429,614088687900872197106937569428),(1430,824246703410618515),(1431,118208238706823),(1432,1134992876326314011),(1433,824246703410593945),(1434,100617059295383),(1435,1139541008456212510),(1436,130872677099352133174820886),(1437,1026919682832433320),(1438,1116991675178483832),(1439,103371422682229364935557142),(1440,103372086810106440578695190),(1441,9298249001915302977622),(1442,86871888846999),(1443,96768768712870),(1444,103366643605651),(1445,124806650757288),(1446,9298249016208954138736),(1447,1116978477884440669),(1448,1089956880120168541),(1449,846779545692651676),(1450,9150548930945954291766),(1451,8375664082112270950535),(1452,103367622207080622914215958),(1453,846779546565165203),(1454,1135039062660751530),(1455,124826055505240290765250582),(1456,11437499272096421175318),(1457,810742502202212376),(1458,846779546028318867),(1459,1026919682631098536),(1460,85765866643483),(1461,96768767647783),(1462,963853886832238615),(1463,1008905284121591904),(1464,711654509138894875),(1465,86445058993852977741291542),(1466,7896044219949998620695),(1467,562999985160142877),(1468,1094476967924981783),(1469,11437373169657520111647),(1470,11843201538727830872090),(1471,3209981193195796824089),(1472,1441184869798633497),(1473,94911671369464737698267180),(1474,118208976855191),(1475,1135043461982863577),(1476,126458870366255),(1477,252227419736555537),(1478,123708548309145),(1479,11812552750),(1480,11409891374),(1481,10551749296938616569873),(1482,9335137994163635945617),(1483,1116992772810154000),(1484,117659421958230),(1485,96723215973965194959642656),(1486,102815075917981),(1487,123315045737123898500644930),(1489,1134986277444886544),(1490,10847144907794660253719),(1491,102815008792721),(1492,7896048723000072126550),(1493,720663362091032723),(1494,842270998598443155),(1495,1135039057962598461),(1496,9335016375533689962582),(1497,1080949679992332315),(1498,126458199195695),(1499,100617126535303),(1500,10588701346725672255514),(1501,36573585126071830688751648),(1502,7651336278),(1503,1139531666568159420),(1504,1139507473217880092),(1505,16174678187),(1506,8892294512816187367510),(1507,117653515804703),(1508,206716307021912),(1509,963870381855465495),(1510,133605024776249),(1511,10671538203),(1512,10670530583),(1513,26296202859678810354483231),(1514,29319661111355401872654367),(1515,123709554942105),(1516,13024189478963041935386),(1517,240186663824223452141388554255),(1518,133605024997462),(1519,86871888846983),(1520,1139543212379472041),(1521,139104395591853),(1522,16980517040),(1523,136905372541104),(1524,2535548817784198423396314847182882),(1525,810742502202146832),(1526,55617266144289887205113992),(1527,12765583798204147130397),(1528,4612208486565657640992),(1529,1445706064028196895),(1530,76472675473257231524511897),(1531,132506654679185),(1532,8264983604474263158880),(1533,126454440779806),(1534,85771571437601),(1535,6899798441129268748321),(1536,13872496536165609562167),(1537,6973711525362110013470),(1538,64684505060910222651138134),(1539,9150404814659709632569),(1540,810742502202245148),(1541,1080962878159519856),(1542,111829881506892948957519927),(1543,203963433877536),(1544,1396207703839670327),(1545,8744535901644524716168),(1546,1026919682966642856),(1547,1080947480969617441),(1548,86871619936289),(1549,98967590600794),(1550,9150422813660022513722),(1551,9298275989428407902297),(1552,9298275991627162722397),(1553,8486186877131357364311),(1555,76473708765689471380701358),(1556,1135009369000501275),(1557,12281905238),(1558,1008908581582118970),(1559,1441254696840265760),(1560,309521584070576447408052854816),(1561,8855401009271242760281),(1562,7896044216647773003834),(1563,100616052662407),(1564,87421711753363),(1565,102816619421843),(1566,1026944420635943057),(1567,1085468127255675049),(1568,11585046203638290464813),(1569,86441406101644783734988825),(1570,16107626670),(1571,9150598488137263218840),(1572,9150548933144977547322),(1573,86871888756769),(1574,837755300987248698),(1575,8855148809893817745441),(1576,9150598489787470184600),(1577,1117016417008615576),(1578,188030850195478),(1579,9298240007367478976682),(1580,1035913683047768091),(1581,102816619585670),(1582,9298167937122211668057),(1583,11584825526706189361181),(1584,11585118260681968443421),(1585,1414224295265525810),(1586,74961665921321318558793817),(1587,9150666047630171045977),(1588,9150593984536695742522),(1589,1116958684795871261),(1590,86871888060443),(1591,1135039062660833455),(1592,837753100084658209),(1593,131956831568006),(1594,842260551761551505),(1595,12483747926),(1596,37783396492987537861902365),(1597,5132014178744612506526785484234889),(1598,905311496300535948),(1599,126455515332742),(1600,16174669997),(1601,1013430876934234265),(1602,711649014466748449),(1603,6899793937529641377825),(1604,8855279415932480438384),(1605,131953677172822),(1606,8486466128349022462086),(1607,9187325328253854843050),(1608,131955624050800),(1609,12765561280206010277919),(1610,27808651527885493341773846),(1611,711652306223087633),(1612,123155906248737),(1613,86871888314401),(1614,86871888822305),(1615,3394610770117956812829),(1616,1117024664621465777),(1617,9187564015185411948574),(1618,1026944424930943049),(1619,1035907086716551217),(1620,123709554892945),(1621,414381197456916509),(1622,123155906789409),(1623,117270269065076169429549090),(1624,11807033199947459985440),(1625,1022419930287661190),(1626,123709554942097),(1627,15101263905),(1628,118208171548817),(1629,103366643761203),(1630,1080987066341130273),(1631,1117015863494377505),(1632,1008906382692761633),(1633,157786093346842),(1634,157785757728790),(1635,11621863147636018077725),(1636,9187577554575086592184),(1637,846779546028195996),(1638,10551749296938616537105),(1639,1089950282312196145),(1640,10551803340134145040398),(1641,73145915760947314608357490),(1642,16241279009),(1643,133057014022191),(1644,626466576804301995803847827596),(1645,1089958531266961522),(1646,133052584837233),(1647,1089933785946120219),(1648,73146838206245638688153714),(1649,1089959081425444978),(1650,102816619552903),(1651,309521584070549423609117614102),(1652,68915671624570731549229210),(1653,284752505349182113926925770778),(1654,1139544860908789941),(1655,9335137963375833579550),(1656,132503030800430),(1657,1085492866602885288),(1658,132502292406318),(1659,131952805019697),(1660,27506272499027047348428829),(1661,9187577554574280925337),(1662,1414190210337841178),(1663,1139534415279661201),(1664,1139534415279677597),(1665,123616354638624696366809105),(1666,34760233285631685872205855),(1667,1288077324264357913),(1668,1441254688854229024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173e2508a390dd5 0x173c30bcbc70e11 0x173c08d86168b9f 0x128607184a10dd6) (w 0x128435681850f49 0x21dc50a846e8b9f 0x1bac38e87088c2f 0x173c071817902de)) (q (w 0x2202250c4a10d5a 0x24622e7c03301ae 0x1ec44558acd1732 0x3d4175830d07da) (w 0x1fe2186c4a101e6 0x8240358257096e 0xd8417588c104c6 0x5342df861106be))) (q (q (w 0x173c18680ad0042 0xc8c09b872d0066 0xd341a883490266 0x3fc38484a10662) (w 0x10dc23041339752 0x38c0118ba88413 0x136427c87ac84af 0x7fc10281d90ea2)) (q (w 0x82430b87a4861b 0x191c25087a907da 0x11bc4de87a48c2f 0x3ec09a8617111e) (w 0xcc07f830d01e6 0x38c3d182571752 0x28345df84228d9b 0xc345d4472b871e)))) (q (q (q (w 0x155c395430d81c6 0x15ec07d87a908de 0x95c18680f3026a 0x146c0998ba90066) (w 0xce07186cd0f66 0x2a40988c130e59 0x157c168830e84af 0x1ec4460882a861b)) (q (w 0xdc40a684210b86 0xc3412b80f3015a 0x12843d4850b07ae 0x202a187c3ed01fe) (w 0x106432882631182 0x10c409c846100ea 0x12843d4830f0af6 0xfb43d28ba90062))) (q (q (w 0xc3e447842c80eb 0xf5e3d984370c2e 0x1e8c07f870900ea 0x38c019851b0266) (w 0x1d63d48c3d0f4a 0x534056825701e9 0x111a210c0ff0942 0x95c07e455784c6)) (q (w 0x18442ab836305d6 0x128403a84210b7e 0xc4019851b0e12 0x1b203ac0e31752) (w 0x95e5d480310262 0xbac05687ff06c5 0x128412b80fd01ea 0x3f65d4803101fe))))) (q (q (q (q (w 0x18643d988830411 0xbac18683630af2 0x15f212bc3ed0942 0x185c03687b30272) (w 0x1284056814d0b7e 0x4cc3d180ff0e12 0x38c5d480310a36 0x223c4de413980ea)) (q (w 0x4d42be83d68843 0x3f412b813901e6 0x4cc3d180ff0e12 0x2ea401880330a36) (w 0x1ea461e87a501c6 0x38c5d4855700ea 0x1d63d48c3c8067 0x301207ec80d029d))) (q (q (w 0x9f441b4133869a 0x4e601a819300e6 0x4e43d683d500e5 0x4e601a81bf0326) (w 0xdc212bc28109ed 0x1240a080ab18fa 0x9c09c81330f52 0x1ca0a0c1930066)) (q (w 0x10c41f684610aba 0x4cc24b872c869b 0x5060a080270272 0x12403643d58046) (w 0x64c054872d0093 0x3d4175834c87af 0xf541eb814301e6 0x1e9425081410062)))) (q (q (q (w 0xcc01381390266 0x228a019c19300ea 0x10746544075831e 0x5060fc88a50273) (w 0x1eba0a1c2b70b19 0xbcc249434d97ba 0x85c65d43d58ed2 0x30ba1ebc5e705c2)) (q (w 0x10e4216441d8c22 0xf54250841c8927 0x210228dc027106e 0x1cb42abc25d03ee) (w 0xf5c10b834f0696 0x9c41b87690a36 0x78413043d787aa 0x10fc4ea8b288a37))) (q (q (w 0x1e8c28d8ba90dd6 0xa2c3d583c901fe 0x179c44782e109ae 0x128410b8c2f0c22) (w 0xd341ea83d70f66 0xd3601388370ed2 0x20dc1a681cb1081 0x26dc2bc434d804e)) (q (w 0x85c49f43d58696 0x15760f8865887af 0xd343d683d7004d 0x185e245891e8abf) (w 0x125a32cc4ef04b9 0xd1422444978266 0x146c224c4970dd6 0x12845e2827f1182)))))) (q (q (q (q (q (w 0x1524013834d0f5a 0x1122366c7b304ba 0x2f1413f88c106fa 0xd343d684a1004e) (w 0x204c4d444498a92 0x1cae2a484a11182 0x1a6c3d984970dd6 0xd343d68aef094a)) (q (w 0x1a6c39684f9004e 0x9c108834d0f5a 0x185c5a186cd0892 0x151a108c55f0f66) (w 0x125a108c2110a92 0xfb415d86eb1312 0x13bc66485610f4a 0x1ea426282c5136e))) (q (q (w 0x85c13f8bc504c6 0x9c4a387b10f5a 0x8442af87b3069a 0xd8c48d802a8423) (w 0x1da425082631182 0x9c239834d0f5a 0x1ec43d78b4304ba 0x84410b89370a6a)) (q (w 0x13341ea4449804e 0x24dc11682170892 0xd343d680270422 0x98c25288148423) (w 0x2304116c4f709e2 0x128439685270f62 0x1eb426685790a16 0x9c396834b069a)))) (q (q (q (w 0x11a424687a48893 0x15a42a8843107da 0x184c30a88c7101e 0x1ec45a188c106c6) (w 0x14d4246c7b30942 0x98c26d87ab10e6 0x1eb427884f9098e 0x125e1088751069a)) (q (w 0x142c5a18bb10af1 0xec2293c4a1045a 0xb9401987a50e3a 0x15a412486ad086e) (w 0x231c24687a30c62 0x1a24340861b0bfa 0x2d0c395854f0dd6 0x149c26384cd0f66))) (q (q (w 0x1da425080271182 0x12cc25282110ea2 0x1eb424b84af0f62 0x8443a88bb5069a) (w 0x846250822c8067 0x14743d888c1099a 0xcc1a687ad0a16 0x15d429d8a2c891b)) (q (w 0x2bf44a685490f52 0x24941a687ad0066 0x1cb4246803309f6 0x12340df8448891b) (w 0x1ec446082108893 0x134c52e8ae10a16 0xd343d68449069e 0x241a108c0270066))))) (q (q (q (q (w 0xcc27d844989b6 0x125e5e68032891b 0x1234257c9470131 0x85c19344b3804e) (w 0x15bc015893a8a3b 0x85c29987a3087e 0x1bac30988c7092e 0x1284198834906c2)) (q (w 0x98c10887b30ed2 0xcc0138bc5054a 0xa9428e834d0f5a 0xcc1a687ad178a) (w 0x12343a84027804e 0x2a6a013c4b3004e 0x3145578b610a96 0x19c445b86410bfa))) (q (q (w 0x262015c3b30c7a 0xfcc314403384c2 0x14d43bc421187de 0xf240108a92869b) (w 0x12360af80219082 0xfdc23244979122 0x119446285e88967 0x8c0af451d87ee)) (q (w 0x1dec260857c8a4f 0x1db4363894f0eb2 0x62c097812d030e 0x149c003876b0246) (w 0x984011815d02c2 0x21043b2825f04c6 0x15d619b85fe8abf 0x29d22afc0250abd)))) (q (q (q (w 0x185e2af85ff94e6 0x26ba318c6e30ee9 0x124a31ec161015a 0x126455444938212) (w 0x8243ba877b10e6 0x1b9451c86a7075a 0x18b446a86470926 0x9c1f3863d0c5e)) (q (w 0x2b40aa80dd1092 0x5843b587230eca 0x1dec198894482ab 0x1b9421c8b77193e) (w 0x56a1d6c76d0ed6 0xeb408c815f02aa 0x82c24b87650eda 0x185c260855f0e46))) (q (q (w 0xeb60c5884682ab 0xcdc64f8087134d 0x1dac0aa83ad0dca 0x1d9430b820b0e46) (w 0x7620aac55f092e 0x7ac237455f84fe 0x185e286890083d7 0x19e01b80670291)) (q (w 0x4411182bf121d 0xd8c03d80ed03de 0x32ba03dc15101de 0xd841af826d04e2) (w 0xe9c1d588c88293 0x88e4c3847083df 0x2ecc216427188de 0x1f2231ec4310f7a))))))) (q (q (q (q (q (q (w 0x29fc31b469b82e2 0x302a356c21703ba 0x75c356834b069e 0xf2419184d48d5b) (w 0x75c3eb829f12aa 0x2554262429f8d5a 0x8c614f82310476 0x8c431b821716b5)) (q (w 0xd7a118c84103ba 0x1ffc1af407b80f6 0x135626b87ba853f 0x187e4ce83b30c3d) (w 0x1fb2356c2f30f1d 0x1b8e3f386cd89ae 0x242a375c1670df1 0x1c763bb871719aa))) (q (q (w 0x1cae3de81130f15 0x29f2396c89518c1 0x22cc5b0475184fe 0x2e43d1c3e70ed3) (w 0x14923d4c3fd0f4f 0x15043d747b3878e 0x1ffe26c80988ff3 0x1fe2405c5350fe5)) (q (w 0x24fc3f6480d818a 0x204e3f3893709ae 0x21ca40ac19315f1 0x23a2415cbe50406) (w 0xa2241bc2f1016a 0x85c2ab484792c6 0x21264a984c48aaf 0x1022440c51b0c49)))) (q (q (q (w 0x2f82448c2f102d6 0x5bc66648b384c6 0x231610b80989183 0x24060628cc51215) (w 0x1c3248cc27b0cd1 0x246e60c86d102d6 0x222e1b0888b12ad 0x264249dc4d90f91)) (q (w 0x1fac37986b5068a 0x253e61987c8928b 0x1c324aacbaf06c1 0x34c3e249738e02) (w 0x584035885c81a7 0x1c4c4c886b480d7 0x265e10b84c49323 0x1e4437d8cd10e35))) (q (q (w 0x275605c83e6934f 0xddc1b849f387ee 0x1cb639689ba945b 0x11c4237838f1149) (w 0x13f44ab4a5d8cda 0x231c18d8a7d9926 0x44c2e0860511aa 0x2b02554c43710b6)) (q (w 0xd3c55d4aaf8386 0x2b061fa8460869f 0x57a57cc0df02bd 0x58c6214b439692) (w 0x1d7608c875c82c7 0x9c25a4c4511305 0x5ac41b4b5b8332 0x2e6629c8c8e906f))))) (q (q (q (q (w 0x2e525d0c66d12f9 0x68c51b4b959056 0x11f623e855c8347 0x33622aec2f70f51) (w 0x12242b847a98326 0x1b161ad86c48ae3 0x53a049c5490125 0x28de0298269100a)) (q (w 0xf925d4c0d102bd 0xfd45644bb193fe 0x2f161798702977f 0x2dea515ca2b0e19) (w 0xbdc5644bc7848e 0x2f7608486ee979b 0x1732602c8210e29 0x1e0a605c2671396))) (q (q (w 0xb2c3344c1398e2 0x309650d87c68cd3 0x1fdc36e89130ef5 0xc043c74c438f9e) (w 0x84c12e4c618d92 0xad615a808498e3 0x1c6234dc69b0e29 0x1ab43b24c8f978a)) (q (w 0x1dd417987ee8d5b 0x32be1798a3e9953 0x33a65dc3390b01 0x79412f40cf9036) (w 0x1b9c1a287909037 0x9fc48c4ccd91c2 0x33660c48c369233 0x96a3adc3390eb5)))) (q (q (q (w 0x12f44be82030982 0x197a12dc4750722 0x2bac4fa422b8456 0x10bc449831e88eb) (w 0x7d24bec3b30526 0x47c33249f58cda 0x135c3f546659082 0x1fd2685c7f115d7)) (q (w 0xc7418f83390526 0x1e0c31987809a1b 0x2d443fa4d0f8f1a 0x1bbc0bc86b096a3) (w 0x9fc58d46b197fa 0xc40c680f49637 0x272c113858a9a23 0xd841af81ed0ade))) (q (q (w 0x10c10e81a2844f 0x68a689c31b0632 0x120425888630006 0xc0438c4003857a) (w 0xe0c04d42bd8d82 0x9e413e8abe8137 0x9f601a807304f3 0x9f2240c03500e5)) (q (w 0x9e44a3427d82c2 0x2082431cc9d0692 0x187438a884103c2 0x251c5368281023a) (w 0x9f2431cc9d10c6 0x32b213ec863037e 0x218c3888d1596b6 0x18745ab8b5c9a2f)))))) (q (q (q (q (q (w 0x29fc1408279064e 0xc541208855128e 0x2d5e68b827d1806 0xb1430e8ae301e5) (w 0xc54120885514fe 0x2a4601871100ce 0x1c440fe8a0c80cf 0x29ec223861c83fb)) (q (w 0x19e054806703fa 0x2d9430e803114b5 0x2d5c0338279157e 0x218c13e8d171806) (w 0x2bcc651406782c2 0x1b7c64e89a883fb 0x27a213ec6c10602 0x1504384486384d2))) (q (q (w 0x13a427c871494f7 0x153c1ae84a504c6 0x2d5e449896689d3 0x1a9619e8b710d4a) (w 0x13a249cc2931271 0x203c34c861b122a 0x10c438b89350d2a 0x1c6c29d85350e32)) (q (w 0x1a32274c711114a 0xd142744b5d8766 0x1c6c2a18535191e 0x1c4450a86df114a) (w 0x2ca41f68cb689d3 0x1c2c2188c8f13f2 0x1c6450a86df0e36 0x1c5c38888a5122a)))) (q (q (q (w 0x13e450b84bc93f3 0x228465b89e904c6 0x26438a861b04fa 0x24d426d84d70d32) (w 0x10c438c89f9068a 0x1b7c452871b0e16 0x1c4c38b8711142a 0x1c444bc427d89d2)) (q (w 0x2ca629c827c93f3 0x11c25b2c4e91809 0x13bc29849f993f2 0x265c0fe82c504ba) (w 0x136c04c88551996 0x1c4c49b8711142a 0x27e45b2827d09d2 0x14dc01341fd862a))) (q (q (w 0x1c1435283b309df 0x9f4594870303fa 0x1c6c38584310e2e 0x1c4450a86df114a) (w 0x15ba13ec53303fb 0x1b7c38d8431068a 0x9f45d084c7142a 0x13a638888a509d2)) (q (w 0x1b7c38d8c8f1351 0x1a6430d8161142a 0x229413e84e90a7e 0x9f64fc81fd0e22) (w 0x2f020fec1fd1246 0x19ac13188e309ae 0x329a274c36306be 0x20e4471453189ae))))) (q (q (q (q (w 0x20e642b86a5866e 0x11344528ab11921 0x274c0818cc290ab 0x1eec37987ab0daa) (w 0x18ec4e949f98e26 0x1eb43de86d70c7a 0x27e426b87150dea 0x4e44c38373196a)) (q (w 0x21541b684510862 0x1fbc41c81488c77 0x1dd429c85830462 0x5341568015009e) (w 0x190430d85c9029e 0x1dc2288bb30c7a 0x5843fd837718e6 0x18ec35b838f08e2))) (q (q (w 0x1f5442a83730f5a 0x187a0a4c73b0f36 0x14fc3f787ed07fa 0x13a442b463d8a72) (w 0x29d43ba821705e2 0xddc35b81730c7a 0x215431d86f50f7a 0x13a622884310ff6)) (q (w 0x13a4558c66d0819 0x1032274c6410c36 0x1e2a206c6d70da6 0x10b42ff8109042e) (w 0x1ef41bb84e90c7a 0x2ac43fd88550dea 0x1c52274c4510862 0x2ac43eb814900ea)))) (q (q (q (w 0x10362748149881a 0xd841988aed1071 0x14c421686410c36 0x1b545c687130206) (w 0x52426b87bb0de6 0x18ec3fd84510862 0x11c40b0837718e6 0x5265588855071e)) (q (w 0x20e41788c3b092d 0x125e3fd836106c6 0x4240af802110ad 0x1844447842d01fe) (w 0x1bcc4fc8531092e 0x31cc3fd84d70f76 0x1eb2010c0e702c2 0x11c40a48021081a))) (q (q (w 0x18ec1b98377071e 0x11442188ab110aa 0x52631c842c8043 0x1bc21c7c10906c2) (w 0x8b2206c71102ce 0xb3c07a449785e6 0x59c1b142cf81f6 0x714336828889d3)) (q (w 0x2dc4373463b8382 0x1bc4452463d8206 0x18f43c0483988a2 0x22e44fe463d96d2) (w 0x22e64f0814c90ab 0x275a4f0c4d312d5 0x252454d49f987fa 0x2526337860512ce)))))))) (q (q (q (q (q (q (q (w 0x1a9a558c2f10d9d 0x5bc3574aed82de 0x2d9613f8be09653 0x2da638a81670de9) (w 0x2dc638c83fd0d81 0x11825e0c2d119d9 0xd841af84630136 0x16fc2dc86110c8e)) (q (w 0x1aea61dc3370b82 0x1a72648c7cd030a 0x1acc42e816b1142 0x5d43774ca38d42) (w 0x1db445f870c994f 0x119427385529987 0x332e1c3890c89cf 0x260a4b4c9690639))) (q (q (w 0x32c0d54983942a 0x33b64e18a6b10b2 0x345e5f2882b050d 0xe62155c2ab0791) (w 0x5bc38a4207840e 0x2bb438143998d6e 0x1a7435981f495db 0x324a359c16b02de)) (q (w 0x2a6a68cc3b30056 0x3440ab4d1b8a1a 0x58461b891a9a3b 0x34860cb88429a3f) (w 0x1bca691c3b314f1 0x19a2692c7eb068a 0x2edc04c4669916a 0xddc29c84bc9a4f)))) (q (q (q (w 0x1fea102c543040a 0x14e425d8ca103b2 0x12ee1fa83e283b3 0x10dc3798a670fd5) (w 0xfd431984310872 0x1eec3f387e90f8e 0x1bcc43187ea94cf 0x1ad43dd87e70fd2)) (q (w 0x46c192893f09b6 0x24dc61b8af902c2 0x339404c853f0a86 0x1bcc4fa86d4864b) (w 0x14c4f489fb10c7 0x237c53387eb04d2 0x1ad43dd87e70fd2 0x232a57cc4db0e26))) (q (q (w 0x1aa190c93f0642 0x2ed2035c1611086 0xc94190806b15f2 0x12f41b882e90406) (w 0xddc012801f0046 0x339452780990096 0x150c49b81d90a72 0x1ae10284850a7e)) (q (w 0x7660b08c3710b9 0x1fea101cb290e15 0x14c38a42058482 0x33943fd43218d6e) (w 0x299c3d54af98a86 0x1b52533c53f09b6 0x14c37989fb03ea 0x237c3f5871313da))))) (q (q (q (q (w 0x1eec3d587e70fd2 0x14fc26d8a670d6a 0x1acc64b8ca291bf 0x764625847103ea) (w 0xba419288df02c2 0xa1c29c81f71056 0x13c4131823911f6 0x26401184f90c76)) (q (w 0x339457c806b0a86 0x7de0c88c3680d7 0x8e636d816b0e31 0x275a192c4db0da9) (w 0x2ed41de899d0c5a 0xc9468f8b130c1a 0x13041428ce88c1b 0x65c5ef806f149e))) (q (q (w 0x19b45d08c47003e 0x7de03581f706ee 0x1fec0fb860d10dd 0x7de29f89370132) (w 0x136c3e38a1b14cd 0x7dc04c806b1622 0x6644fa82368c1b 0x1ac0fb80310c1a)) (q (w 0x14e467285430ff6 0x183626c878a83ef 0x1c543958d070dad 0x28fc3fe88088c77) (w 0x1c6c614899e91bf 0x93c3dd48fb8dba 0x2fb24cec4db0e26 0x14fc15849ed860a)))) (q (q (q (w 0x2ac1bb84228563 0x12400485cf1492 0x30dc65680d313da 0x5840ec80310a8a) (w 0xba2004c0d70a72 0x2468f40498562 0x312c68a8c9c8013 0x58413841d9881a)) (q (w 0x29b2158ccad0de2 0x25ea206c3c9151a 0x24c0f24423837e 0x242a0fdc01d03f6) (w 0x17242fe8363178e 0x186c2b345cf8c36 0x24a22b3c6350c5a 0x24cc30883e111ea))) (q (q (w 0xd74276856a92f7 0x27b60b0815c89db 0x276a4facc570989 0x193a4edc4e509d6) (w 0x193a4fdc0e101ba 0x221451f4a498232 0x299e05a8808910b 0x2cb257ccc230f8d)) (q (w 0x63c5994b298316 0x207e201881e9667 0x5440a680510401 0x2f1e0cb8b20976b) (w 0xa325f6c197199d 0x20343bb428d9466 0x16fc0a68c238a86 0x189262bc3610c22)))))) (q (q (q (q (q (w 0x14d43f34c97823e 0x233c58886249943 0x328e02f80ee919f 0x333e48383f50fe5) (w 0x32863af84db1941 0x339658a84031249 0x272674c45b0db2 0x144c07780f100f2)) (q (w 0x16a44d4847d071a 0x302c180881f0aa2 0x26b43fa87f31396 0x1cfc131826517ca) (w 0x137c3df875f0fb2 0x19442da861b0916 0x192c4078649118e 0x202a40fc18308c2))) (q (q (w 0x207c1b18c0b8602 0x60c23086510c36 0x1fd45038b94903f 0x1f6c40f8431086e) (w 0x335c3af83bd0f7e 0x1b6422d8ce50ebe 0x136c60587e6877b 0x196c466481f8ebe)) (q (w 0x1fcc2a885530796 0x203c44184610a6a 0x207c18986150c32 0x1e741d383ab19d2) (w 0x1ae436c81830fb2 0x1d7c26d87e7077a 0xc042018a568797 0xf2c32dc80b0306)))) (q (q (q (w 0x1b643af84db0fce 0x14621e5c3bd0d72 0x16ac33c809d044a 0x1e42a88629094e) (w 0x3bc07887f3079a 0xeac674853508c2 0x6cc3ec879d074e 0x18542d8880f0052)) (q (w 0x1f9c18986191106 0xbf40c186b909b6 0x1d7c36c83bd0796 0x1ae426d87e70cb6) (w 0xa636c875f077a 0x1b643af83fd0891 0x1bdc65288cc80f3 0x15bc39483450cba))) (q (q (w 0x1f6c3ec873f0862 0x27543bb40f18ebe 0x3c456187af0a86 0x18b43ed84db0fce) (w 0x131c30988c70c22 0x79c4cc84cd0fea 0xc4c30a880f0aa6 0x1e43af86d902fe)) (q (w 0xa1c01487cb0fe6 0x266425284cf09f2 0x32843f980790aa6 0x1d7c1898615101e) (w 0x207c36c86b902fe 0x1e63af8cd70db2 0x3c60c8822303b5 0x249a0d9c7db04e1))))) (q (q (q (q (w 0x1b643df8a5913a6 0x1f6c07887170b7e 0xa43e581970dee 0x18440d980f180f2) (w 0xa43e58cd506c6 0x26a40788610877b 0x1fd466a81970dee 0x1f2c1de826317ca)) (q (w 0x11c203cc0790052 0x1f2c03c80f183d6 0x335c1de82630052 0x14e43f940298ebe) (w 0xa417887770602 0x21dc4bc40298db2 0x20345c5407988e2 0x1c5c2a1877705e6))) (q (q (w 0x14d43f98079031e 0x2d6c35c84db0fce 0x1e63ed80290ebe 0x1f6c03c88a108d1) (w 0x150c3bb40798052 0x1f9a1dec0c503d7 0xf2e3af84db1846 0x2b0410483c10771)) (q (w 0x271c31583f507ca 0x16fc45b86110c8e 0x5443f987f50b86 0x92c1e589ad17ca) (w 0x1f2c3ec873f04c6 0x15043d7807719aa 0x136c3f3837d0c4a 0x1e466e87ed0ebe)))) (q (q (q (w 0x335410487be8773 0x1e43e583f50783 0xd8c17981ea8797 0x33541e586510c36) (w 0x3da0f5c5410f5e 0xbac05080f900d2 0x133414189991576 0x1fd45f2882b13ca)) (q (w 0x1fcc1fa8cd503d6 0x18942a087af0f96 0x1a6014807906fa 0x1ddc1798bdb11d1) (w 0x1fcc03480ad019a 0x15043d783b91942 0x136c3f3837d0c4a 0x1e466a87cb0ebe))) (q (q (w 0x1a666e87ed0052 0x2f9468b82350af9 0xcac38e41eb899a 0x343c45385c90662) (w 0x82421b87590ca2 0x14c134814b0f96 0x335403486b90f7e 0x14b21dcc75f00f2)) (q (w 0x1fe21e6cd171502 0x172438e444987ea 0xf2c1dc865100d6 0x52c3e587af07ea) (w 0x93c3c687f300a6 0x1f9c29a83cd0fea 0x1efc26c87ed09b6 0x1e466a80690d72))))))) (q (q (q (q (q (q (w 0x136c3f385410ebe 0x23544de406b8ebe 0x1ac07f8b930b82 0x1efc3e583cd0fea) (w 0x1f9c26c87ed0a6a 0x335403486b909b6 0x334a034c75f00f2 0x2c440c6806b99b6)) (q (w 0xee603487170052 0x1e3437b81871739 0x1c5c0148339068a 0xf2c3fc451980d2) (w 0x136c3f385350fe6 0x14641b086191106 0x9a41e5c75f19aa 0x14663af83b90d72))) (q (q (w 0x233c3c6824516ed 0xf2c13486b9031a 0x1d7c28c86f70f7e 0xf2e03487170052) (w 0x1fd428cc26317c9 0x1d7c26c87ed0796 0x1fcc60087768b57 0x14d42a18907094a)) (q (w 0x136c40787e710e6 0x1fb42d583610c2a 0x33543e5875f09b2 0x1e61e587f500f2) (w 0x6341dc88cf11c9 0x1e403487170052 0x2bf42aa83cc8053 0xcc40148cd710e6)))) (q (q (q (w 0x1d7c1e587f500f2 0x2b1c44088128053 0xa40c388e5042e 0x8c312406999c6) (w 0x56c0ae808d00f3 0x47c57286248773 0x25c21e5c02914da 0x1fcc1cf85411356)) (q (w 0x1f2c409853503be 0x33543f688e50316 0xa413083b900d2 0x18940f088128aab) (w 0x9842aa8a6d023e 0x25c20f0c3310052 0x14d43f983010806 0x62c3e584d70fce))) (q (q (w 0x7822aaccd511ca 0x1fb40148555042e 0x1a61dc80690db2 0x78600883170109) (w 0x1fb426b85430fcd 0x1e3440487be8773 0x31415680ff14da 0xbcc4b845558052)) (q (w 0x33541dc87770892 0x135c3f385350fe6 0xafc0f043b98fda 0x3b407782e3007e) (w 0x16d42fe871d055a 0x31466a879d0b92 0xf9a0f0c7170eee 0xff417b81e10c6a))))) (q (q (q (q (w 0x78638b8777018a 0x85c4a38aaf108d 0x228c0a0819511ca 0x150c48381e10db2) (w 0x14d43f983b90f96 0xa43ed84d70fce 0x1aa034c0690fda 0x67a035c18710b2)) (q (w 0x2a4c5d641e1882a 0xafe0148ae30c4a 0x2bd21dcc2f705c9 0x20344dd4449893e) (w 0xc743bb86090b32 0x97412f820b03be 0x40419e81610052 0x135c5e187ec8b57))) (q (q (w 0xa412e85ab0fce 0x1c5c37b878d0fea 0x1efc5a883d28b57 0xcf41b08611111e) (w 0x1bdc38b816104c6 0x16ae3c685ab0fea 0x83426585e30cc5 0x15bc10f803d008e)) (q (w 0x184c2dc88c70256 0x82c12e826306c2 0x131c27b40478482 0x180c131868f0ade) (w 0xcf4023831d0aea 0x2f0a023c7ed0052 0x87e0148a6b0502 0x11c265c1090f7d)))) (q (q (q (w 0x5845a8821f0d72 0x1fb43fa878d0dee 0x87e4568640808f 0x5843df8b51071d) (w 0x1fd437b8263067a 0x15d646a842c871f 0x18ae0b0861306c1 0x1ae413a84cb139d)) (q (w 0x18aa32dc1610322 0x58418e89db0c0a 0x196c3e584450996 0x11c1c7825d0416) (w 0x1e3437b833d0052 0x2752023c5ab0fea 0xc689433d87fa 0x229c328826d0b36))) (q (q (w 0x65435c87cb08c2 0xbcc2a586d90326 0x9043ec830105fe 0xa6a001c1610052) (w 0x21c408582010182 0x33f41108861176a 0x280446486b90e2e 0x138c1ce8193030e)) (q (w 0x118423186d90706 0x1f643ce873f111a 0x220c30886030b7e 0x8860b08a3f0c32) (w 0x1e321c7ca670f7d 0x17742ef45ab99be 0x10410680830536 0xc6c67e814f029a)))))) (q (q (q (q (q (w 0x1c5c1c785ab063a 0x1f2c0ca818b0db2 0x18442df86030442 0x144c28a8003147e) (w 0x5843c680290482 0x2ae2001c0470fea 0xc6c67e820d0106 0x14e43bb4221863a)) (q (w 0x15bc00185138fe6 0x26da001c7f50ada 0x155c1ab45dd842e 0x4b401481bf037a) (w 0xd3e1a5834e8c57 0x1fd43df8b510e71 0xa449b8997098e 0xd3c096833101fe))) (q (q (w 0x98c62b462b8c56 0x1c5c31589470662 0x18ae01480ff02c2 0x98432dc0250c49) (w 0xa410b862b023e 0x4b4097857c8c57 0x13c057890e825b 0x534519826d002a)) (q (w 0x1c5c36c86b9029e 0x11c0c58195032e 0xc543ec879d0e7e 0x18441af81ed0366) (w 0xc7430486030b32 0x6ce2b189cf0672 0x1efa331c80d0299 0xc74304863f137a)))) (q (q (q (w 0x19e60d987cb0672 0x180c30889651541 0x283238ec029063a 0x2aec3ed8a07143e) (w 0x1334014827f04f6 0x1c745f288e50ebf 0x1c7633c87f5062a 0x2a22405c3010fe5)) (q (w 0x1c7433c87f500d2 0x1c74371480d84c6 0xc261848ce0903f 0x1e32423c2f317a9) (w 0xa410582170366 0x21c619c87f48367 0x22062458535199d 0xa46178a3f0f19))) (q (q (w 0x233617988ad99aa 0x144e17782ff0a25 0x233e0ee81df0125 0xd8224dc49b04bd) (w 0x124c320861b11ca 0xc541318cd50f7e 0x18e44de4493824e 0x24fa4bcca41121f)) (q (w 0xe7c4b8449d893a 0x127429a87ed0fe6 0x1fd44098ce911b6 0x1efc0148cd512f2) (w 0x124c37b806b04c6 0x124e66a880d0416 0x12761a4811b14d9 0xaec42083ed0be1))))) (q (q (q (q (w 0xb243fa8625033e 0xc9c57e8a7f0796 0xb142ee82bf08b6 0xa424e86f7042e) (w 0x1034315815c8577 0x2aec24e82bb069e 0xa413f827b0502 0x325a15dc2bf04c6)) (q (w 0x135c3f3815f0a36 0xafc10b82bb0fda 0x26543f642bb8052 0x1fd430c875f1106) (w 0x1ae4178875906c6 0x132c3df86f71472 0x124c07f826319aa 0x1ebc58a82bb0f1a))) (q (q (w 0x32c06e87770db2 0x3fc0af845b01b6 0xf2e15d878d0926 0x57a206ccdb02bd) (w 0x124c07f83cb00f2 0x119203cc2bb0f1a 0x16cc44180ef00be 0x1ebc1728b150bf6)) (q (w 0x1ddc06e8a9105e2 0x2b45788b350c4a 0x72c36c845b19aa 0x17e014807904be) (w 0x46440f8aef0c49 0x1e341058cd501fe 0xaee014825d042e 0x57c51c805f0d71)))) (q (q (q (w 0x139a02fc0790576 0x181c17b8883101e 0x1ddc18e87f30c12 0x1fb467480690a6a) (w 0x207c38e87f503be 0x17c37b84cb0cf2 0x1b6466a82170f1a 0xa412f825d0416)) (q (w 0x126c27c405f80f2 0xaee15f815e83bf 0x47c312802504bd 0xaee03c80290576) (w 0x1fb403482751511 0x82c0ae871d008e 0x1e340358cd504ba 0x336c4e186b90576))) (q (q (w 0x3fc02f802900f2 0x18d202fc05f081a 0x128c12f406b8b9e 0x337c33140798052) (w 0x44c40f42bb99aa 0xa412e820b0f7e 0x1e402f871719aa 0x1e601489470f1a)) (q (w 0xe8c114838b1065 0x18c0328463078a 0x191c2e285a51372 0x2fa2031c14f0b7e) (w 0x10c450387f50a26 0x2aec3ec879d0e7e 0x98c1b1827b04fe 0x1ae41d58cd512ca))))))))) (q (q (q (q (q (q (q (q (w 0x19603c80290502 0x98c66a851306c5 0x152c2b4422980f2 0xb063ec879d0582) (w 0x13342bc85dd11c9 0xb043fa838b8ebe 0x19423082290456 0xcc403183ab074e)) (q (w 0x1844323896506c6 0x53c2e085bf118e 0x33543ec879d0e7e 0x137c131805f0e2e) (w 0x2aec15982810d72 0x1e4014827b04fe 0x9fc1c58aba80c7 0xcc403c802904f6))) (q (q (w 0x47432d884080cb 0xd143c686f714da 0xcc403287f51482 0xa41318cd512ca) (w 0x7ec181422980f2 0xa44420848b01f2 0x1e3426e80a90c02 0x1ca437b85cd0b16)) (q (w 0x1cfc1a283430672 0xa412087d90f3a 0xbac159805f0e2e 0x18920fdc6d9015a) (w 0x2a453f80f9003a 0x25c07b422b8692 0x67422282c18252 0x17c22d8cd50dee)))) (q (q (q (w 0xc0e03c80290502 0xa410b822b1081 0xf142a585168457 0x15bc2b582dd0106) (w 0x8ac3c682210636 0x1e7439f81fb0606 0x9fc55d84df0482 0xfb4027805104f6)) (q (w 0x231c2dc860305d6 0x3a436c80ad0c26 0x8a430885bf029a 0x1e401482810d72) (w 0x17c38b8cd500c6 0x67421882c083f7 0x1d7c50380650dee 0x3a436c81fb0fea))) (q (q (w 0x16fc2dc814d015a 0x335411486110c26 0x9ec13f8abb08b6 0xa4140805f0e2e) (w 0x144c17583ed00f2 0xc6c409887081d3 0x162426e80830916 0x82c10685df0bc6)) (q (w 0x9043ce873f101a 0x53430180790052 0x17c38b8cd50b7e 0x2474164832683f7) (w 0x2104115819d01ee 0x17c22d8029042e 0xc0c05480f8833b 0x204c53a87f5003a))))) (q (q (q (q (w 0x137414d848b05b2 0x20c00285910bde 0x82c19a82610636 0x6743c6880d03f6) (w 0x137c120879d0e7e 0x9ec13f8abb0566 0x1ae4031804f00a2 0x16e430183ed0502)) (q (w 0x16fc0a680ad0c26 0xa407483630c22 0x1c5c66a807904c6 0x2d4493400580be) (w 0x116c00286d9162a 0xd8c30885bf029a 0x335403c826301d2 0x1fca002c05f0e2e))) (q (q (w 0x2d42018777060e 0x118a00ec05f0e2e 0xffc0f78591173e 0x1fcc14880bb0802) (w 0x1b64184830b0eee 0xb4457e87f5003a 0x220c0a68005059a 0xd8c30886190b7e)) (q (w 0x1f643ce873f01d2 0x9fc55d826319aa 0x18c027805104f6 0x1e401482810d72) (w 0x8a2002c05f0e2e 0x761e086510c36 0x281c0328431114d 0x2aec002801d0fea)))) (q (q (q (w 0x3354014827f04f6 0x22ea002c07904c6 0x33541bc87af077a 0x135c3f3805f0e2e) (w 0x1f9c44080050fda 0x1600287ed09ae 0xa411a8a6d0b55 0x3fc03c805f0e2e)) (q (w 0x155c55d401d800a 0x85c536832f058e 0x7400280ff0052 0x1402f87170b56) (w 0x44c2df8168800b 0x1ae436c87170c22 0x65c0ca818b1482 0x1f2c66a804717da))) (q (q (w 0x763fa878d000a 0x3fc089815b0e2d 0x984608815c80bf 0x16fc2f3884d0e2e) (w 0x1ddc46682f30c22 0x7402f81b30a86 0x1f2c66a87f50f7e 0x1e343fc8029000a)) (q (w 0x763f685350fe6 0x1b640e5826316fd 0x82c03a826104ba 0x180c426831d0e2e) (w 0xbcc1af86110b7e 0x143e58cd50fb6 0x1ddc3c687f90052 0x62c37b40638a86)))))) (q (q (q (q (q (w 0x44c084805f0e2e 0x1e3400287cb00c6 0x7403485350fe6 0x31443a401d8f7e) (w 0x18e24f884080bf 0x189453f8557069d 0xa400e821706fa 0x1940318c6e80cb)) (q (w 0x1b6200ec01d0052 0x179c56a82e30172 0xd8c45f86110e2e 0x98c07f828b05e6) (w 0x33544a38a6d064e 0x85c15f80050f96 0x57438b40638052 0x335407f862b055a))) (q (q (w 0x112412c4065857e 0xf245258abb1232 0x233430885bf00ca 0x1ddc031834f0fea) (w 0x14d42a187510fe6 0x1fe401487db042e 0xf1c2384063803a 0x1a6539802880cb)) (q (w 0x1f2c21384cb0ded 0x82c38e80ff000a 0x1c5a03cc78d19aa 0x18442df80790576) (w 0x14d43f982f306be 0x7403483310eee 0x150c031878d19aa 0x2f9402380f080d3)))) (q (q (q (w 0x18c00287cb003a 0x82c265871c80f3 0x2bf2041c78d19aa 0x1f6c02383c70ae2) (w 0x1f2c00e806900c6 0x11c43e540e9800a 0xa2c573419d800a 0xc4405c82e301da)) (q (w 0xfb45c388a10db2 0x1ddc3f982f3033a 0x179c3fc85430a6a 0xd8430a85b10c22) (w 0x2aec4728cd504c6 0x1e40348c8104fe 0x1f2c00e80e900ca 0x18c3ed8029000a))) (q (q (w 0x3a60a48a4080f3 0x143e580f10039 0x22ac16b82e2833b 0xff42f385b101da) (w 0x1fcc30886150172 0x29043bb8311073e 0x2aec2a185350672 0x674131827f04f6)) (q (w 0x335401480650fea 0x1a4031878d0ff2 0x1f6c03c81f50db2 0x19600287cb003a) (w 0x32c430885bf0aa9 0x33542a185350eee 0x1f6c0fa80690ff2 0x1e4032818b0e2e))))) (q (q (q (q (w 0xe3a034c0050f96 0xc043bb835f0ffa 0xce429a87f30a86 0x1a41318be50fea) (w 0x1b64032818b0e2e 0x18c3c6807903ea 0x1f2c66a87db003a 0x4bc536401d800a)) (q (w 0x96c2ac8a1880c7 0x13c404186f7143e 0x1f2c01487db0982 0x1f9c26b87ed000a) (w 0xb640148a4d003a 0x10c41874065803a 0x151c4668ac30c22 0x292c66480ff0fe6))) (q (q (w 0x9fc55d85dd058a 0x293c32c89470f7e 0x1fd40328217132e 0xb6449b80290fb6) (w 0x743f384d70fda 0x2aea032c0050f96 0x845698a071056 0xa426b87ed00ca)) (q (w 0x24dc3f380050f96 0x14e45d04065803a 0x1b62034c4cd1446 0x1f6c1f688a113ae) (w 0x1e600287cb19aa 0x1943bb801d00d1 0x20e00e87e70d9a 0x26120cec01d0dc5)))) (q (q (q (w 0x6ce00287cb0fb6 0x6cc3f980790339 0x57c332804680f3 0x2b405b87170316) (w 0x1ebc45086d907ce 0x11bc03c862d1586 0x143e580290fb6 0x88a03cc3ed0106)) (q (w 0x143e584670fb6 0x18c3c6407980f2 0xcc41a283390dee 0x11a404187f50052) (w 0x143e5807908e2 0x1b641da880a80c7 0x22b43ed81f5089e 0x18c4b280830fea))) (q (q (w 0x1f2c03c846919aa 0x251c023419d800a 0x20c66a8965033a 0x1f2c03c84710052) (w 0xa023c063000a 0x231c2b784c7132e 0x10c403180470c26 0x1f2c014846908e2)) (q (w 0x19400e8937000a 0x1b3403c80830fea 0x2602001c01d0fce 0x4244ec40058da6) (w 0x7619c843f0e7a 0x15a434c861b1961 0x251c28684c704c6 0x10c40b08003132e))))))) (q (q (q (q (q (q (w 0x11a4238853d08f2 0x142a284db0132 0xa636e86db0daa 0x10c40b0839f17e1) (w 0x1b74002846908e2 0xa014c0290d92 0xa428680478a7a 0x14dc2a286db0dba)) (q (w 0x8423440298a82 0x1504002802900c7 0xa6228846c800b 0x1334518898f0849) (w 0x17f42cd83ae80cb 0x8c36140798526 0x20e0ad815d011a 0x6aa0cec53b0005))) (q (q (w 0x10d446441b38232 0x20c60c41ef8866 0xa041c1610da2 0x90c18c41fb8a66) (w 0x1b3a106c293153a 0x2e43ba42218bd2 0x2e45a042238dae 0x2d400242298da2)) (q (w 0xe4c00f8038800b 0x10c464a401f81f2 0x27dc37c422b9292 0x160028b6c8487) (w 0xa12cc3b319f1 0x2d3c216425b8a0e 0x18e43e0893f0fee 0x14fc131893706c2)))) (q (q (q (w 0xcc44168a7504ba 0x3fc245800714fe 0x47c38c86eb023a 0x29bc001429b823a) (w 0xab42e088d50a76 0x15042a187b10ef2 0x1f04375829b0fd2 0x3fc08f811d0e32)) (q (w 0xaee4c4864e8537 0x29fc525895f1679 0xa6e15d89630536 0x21dc15dc1fd03f1) (w 0xb061e48098857f 0x9e2168c0b90105 0x5bc35a427982e2 0x1c6c434870485af))) (q (q (w 0x1a840b5869c85bb 0x5fc0b786c08607 0xce418d43038606 0xbb468943078226) (w 0x2d1a184c1ed0526 0x234c001430f84f6 0xd3e468831e8623 0xa1c5c53f0005)) (q (w 0x148400142a5854a 0xe4e2848002871f 0x151a1d1c4770005 0x13ec49b43af89f6) (w 0xf0628f8002877b 0x284a1e5c4fb1411 0x13ec521440d89f6 0x109e27d852c884b))))) (q (q (q (q (w 0x1f8a224c4fb1699 0x2b84001446789f6 0x11e65bc800288ef 0xaba249c9230005) (w 0x13ec61342af89f6 0x127627d8a2e8937 0xf3224fc4fb1a19 0xaac00143cd89f6)) (q (w 0x8a627d82288007 0x1f32155c8510f15 0x47c54a44a398d6 0xdec54a44cb86f6) (w 0x139e1798c7889bb 0x137427dc0dd02bd 0x10fc21644cb8996 0x141e663866689bb))) (q (q (w 0x14264538bd908c1 0x144e30885e716c1 0x145e0e38b250af5 0x147e3da83f50f81) (w 0x10e452f807f08c5 0x1f743a187cd0df2 0x2fbc37c45218f1e 0x60c041452d8f9a)) (q (w 0x14ee59787348a67 0x14f64cf83b310a9 0xe7a29fc1410d4d 0x106c2bf4547831e) (w 0x152e0ba86e48837 0x1b1c0c1876d08a2 0x5e429f876c8aab 0x155429fc77102fa)))) (q (q (q (w 0x11440c2876c8ab3 0x56a2b8c5590dca 0x4d440a457f81d6 0x28342bf8d1d01a2) (w 0x2c340ab41358ee2 0x3304043813482af 0x1b9422885710d4e 0x4d60b085550ab2)) (q (w 0x15563b881411981 0x3cc2bd81ff0619 0x4c409b8b0d1a22 0x1cc036815701d6) (w 0x5145fa88d681e7 0x3cc018803501d6 0xd609a81610aaa 0xd601a853f0dc9))) (q (q (w 0x3ae01a854b0d8d 0x60c3b6808719fd 0xd607580350d8e 0x21c68040eb95da) (w 0x1a9c07581850eda 0xd43538763006a 0x5f43b6816108ea 0x1c8a01ac7710dca)) (q (w 0x3d404f81311a3a 0xd40438161161a 0x3ac61e8cc081d7 0x1b2075c0350ee2) (w 0xd2036c0eb02c2 0x3302075c771187a 0xc401a81610afe 0x1db2036c0eb00da)))))) (q (q (q (q (q (w 0x1a9c0b0818508de 0x2e3450a40eb80da 0x1dc457681850eda 0x3ac03686a7006a) (w 0x1b60bf86a6806b 0x3ae01a816b0d8d 0x3ac3818cb500d9 0x1b604380350d8e)) (q (w 0x1b1c03681830ed9 0xa045f34035806a 0x21c0cb847080db 0x3ce01a874081d7) (w 0xec45c58a6d0131 0x3ca098c70306e6 0x1c0c098876517e6 0x1dac238818b027a))) (q (q (w 0x2854227877b156e 0x1a9c3b8843108a2 0x3ae1cf808701d6 0x3ae075808708d1) (w 0x1d6a079c45108d1 0x1d94098c263098e 0x3ac5368be7155a 0x4bc09e84db0e96)) (q (w 0x1dec2348431142a 0xd43b8819501e6 0x11c43188773010e 0x14d407540f3810e) (w 0x3cc0438471032a 0x3ce272856a81d7 0x13d2097ca810af9 0x2a0421341358506)))) (q (q (q (w 0x5161aa8426826f 0x13120abcab50d61 0x15e427b825b182a 0x7140de81c3084e) (w 0x28a12dca8109a6 0x12d409a40a382c2 0x149209ac4d309e6 0x2ab4506430d8832)) (q (w 0x4d4186817a884f 0x28c12d81c502ae 0x106a051c1c504b6 0x109c1aa852509a6) (w 0x51409ac4d3038a 0x55e13d8098828b 0x264188849710dd 0x70c5f2827b182a))) (q (q (w 0x4d405181c5037a 0xd540a285790a16 0x2b443c4413589a6 0x6f657a8098828b) (w 0x5161de814509b6 0x134c26d8a870131 0x184448b83608387 0x1bcc19b89670c06)) (q (w 0x28c26981c318b2 0x1ed2051c145026a 0x4243e0414597ba 0x96e38f854e8387) (w 0x28e0518535026d 0x1be209bc2f304b5 0x6745d041c38386 0x15f40518a6508ee))))) (q (q (q (q (w 0x4d42698be3046a 0x229209ac0210147 0x28c09a81c513c2 0x10b2051c4d3025e) (w 0xcdc18d86090c7e 0xb82097c2930212 0x2a09ac2e3174a 0x2ab41418b2b0a56)) (q (w 0x13344b584f709e2 0x34c50681610972 0x8d648d809f10ba 0x32b212dc28314b5) (w 0x36439a4235846a 0xdc3d4813f01ea 0x21740b881611236 0x32b4229823506e2))) (q (q (w 0xb3c01180e481b3 0x8d41428b6f0b2a 0x584656803704b6 0xdc0b080d900e6) (w 0xdc442e81711236 0xdc45188cad08a6 0xdc206cccad08a6 0x39665684531462)) (q (w 0x2645918b370a55 0x394039828115ee 0x58442e891b006e 0x32b422980d906e2) (w 0x60435740d381a6 0x27444418b3f0bd2 0x3961788b6081b3 0xfa207ac183167d)))) (q (q (q (w 0xfdc3da813f8766 0x3942fd89d101ea 0x28e2072c4a105a2 0x2c4a0c0c42b01fe) (w 0x20c07280350a72 0x6040bd40e588a2 0x235448d87b50766 0x39407a81830c5e)) (q (w 0x114421884a10106 0x394056815c81cb 0x114448d81611826 0x11440b0891b173a) (w 0x60c3e2895881cb 0x114422980e50106 0x20c0c18ca681cb 0x1b4c0ba86f081eb))) (q (q (w 0xe5c0b082368303 0x28ec07a8c9d196a 0x39407a8181114a 0x2fac0bc8c0881cb) (w 0x70443b837082f3 0x1134072816102f2 0x58445141798d62 0x3943588179038e)) (q (w 0x5e40e288a282f3 0x5e635880e502c2 0x6063e3817d0de5 0x1a3211acb191675) (w 0x240c60642378a1a 0x21fc68d425b953a 0x1e2c52f86f484f7 0xa165ab8bee8507)))))))) (q (q (q (q (q (q (w 0x1e2c37a87750556 0xc361d9867685a3 0x2a52188c5ed0f99 0x146c2ff439786fa) (w 0x106e04c8543042e 0xdbc1b684f11565 0x14d4213c487090a 0x11360ad87108857)) (q (w 0x1b4c07f8113032a 0x24e45ae897d0de2 0x265c3dc820b0f0e 0x119c3b88027098a) (w 0x6742a185410132 0x121c241842709b2 0x7043a4842b0fbe 0x1f5a213c1c7038a))) (q (q (w 0x1ffa213c4270cda 0x327c3eb8787132e 0x120c262820b0cda 0x15e4198836d1072) (w 0x22d421884870912 0x1132213c4270f72 0x1314105874d0226 0x12242bc83310906)) (q (w 0x1e1c45a8431090e 0xd5c09d813d0f72 0x12242bc81c5038e 0x115a09dc8b5090e) (w 0x15e445a813b06a2 0x109c243836f0912 0x159421b87b88277 0x2acc0ce854118ca)))) (q (q (q (w 0x1f141b7836d0fae 0x7140e08749084e 0x121427887df038e 0x4ee09d842b090e) (w 0x2a7209ec9970131 0xfd44b841c18bce 0x4ec0a041c585e6 0x71e64287348283)) (q (w 0x154a1abc5350e31 0x1bfa1b6c3e5117a 0x1fda1b7c8090226 0x13543de442798ba) (w 0x113626d89448857 0xca229c19d0ff5 0x2a5463f44678396 0xdc2241c54108ef))) (q (q (w 0x4ec45243718276 0x121e09d8984890b 0x2a244c13b1141 0x4ec1e3400b8276) (w 0x106609d8418878f 0xaa224bc13b1419 0x4ec1db42a98276 0x12e609d8c3c876f)) (q (w 0x2d9a269c13b1545 0x4ec56144d58276 0x13ce09d8a1489cb 0x8f227ac13b19e5) (w 0x4ec59d423d8276 0x7d609d81f48a7f 0x2c822a5c13b130d 0x4ec5ad45558276))))) (q (q (q (q (w 0x1d609d80748ab3 0x1eca2b2c13b1829 0x4ec51645718276 0xed609d83b48aff) (w 0x246223ac13b08e9 0x4ec13845898276 0x165609d8bc684e3 0x2a9a2d5c13b1305)) (q (w 0x4ec63d45b18276 0x33e09d80ce8b73 0xee209dc13b0469 0x3144f142358172) (w 0x332c07743b982ce 0x2c5a1cdc39b01da 0x13b42a745cd89b6 0x29b447a83310cfe))) (q (q (w 0x146c2398cb309fe 0x14342b1821718de 0x136404c84d70e26 0x13b634a86150e2a) (w 0x158c16e833901e5 0x13b438286950c2a 0x29ec38a850d0766 0x135c389843f0dbe)) (q (w 0x15d2079c70b0e2a 0x217216ec43f18da 0x31462a406780ce 0xd9c52844ed8f26) (w 0x15043c945cf86ca 0x16c62d884688bbf 0x61c4b383370dd1 0x1b2c0af815d01fe)))) (q (q (q (w 0x2b406280b90e0e 0x19cc2cd89d100c2 0xd9c14985050cea 0xc5c32645e386ca) (w 0x17be1788b811a0e 0x5c4156831706bd 0x193437481f50f2e 0xc5e2f786cb0772)) (q (w 0xbcc2f7c5350f3d 0x186c2e485fd062e 0x18606280610c6a 0xc5e04c82f1153d) (w 0x1466179851906c5 0x17c61b2836712a1 0x1862a080610f25 0x17fe03089470ef9))) (q (q (w 0x18d2300c0610ef9 0x3141798c551672 0x150429a87930f3e 0xa04355816f042e) (w 0x29e22ffc6010bfe 0x2fdc005460186ca 0x8fc30780a50c0f 0x10c40b088c10d56)) (q (w 0x1b2c1988a1c814b 0xdc4053831706c2 0x14c12586ab0c1e 0xdf41ba80a51202) (w 0x10bc07f81030dd2 0x10c430d85c911aa 0x315447786350c5e 0x1d3c1b283df018a)))))) (q (q (q (q (q (w 0x1e54030877d0bfe 0xf1c3d040618bbe 0xf8c317866f0b9e 0x1e4c3cf836507da) (w 0x1e4c30f8794814b 0x29e218819d0a82 0x1b2c3cb818f14b9 0x25d211fc3fd07ea)) (q (w 0x29c316894d0cfe 0xd94179823f07c6 0x15043c985350f3e 0x1e52053c0610e0e) (w 0x1e5c64184310852 0x274431f83e307ea 0x173c11b86730d96 0x1e4c05280a70f42))) (q (q (w 0xd9429a85410f3e 0x1860308707033a 0x214c0ae80230c1d 0x26ca053c161014b) (w 0x18d4316861b0cfe 0x8fe1b283f507c6 0xc5e19e862d13f1 0x8fc3cb818f0d96)) (q (w 0x7ec3cf80a7014a 0x1df43008794814b 0x2dec0e587071082 0x18d431785fd11aa) (w 0x29438380c518aa 0x1c1a052c0470f26 0x1e54300842f179e 0x17f431f8b61015a)))) (q (q (q (w 0xd942f886750ce6 0x15cc42040a7814a 0x196427c827f0bbf 0x18405283bd132e) (w 0xb64053877d042e 0x29426d874e814b 0x1e62052c0610f32 0x177a030c06109b6)) (q (w 0x1d3c4a3827f05b2 0xbcc3cf406180c2 0x7ec2f18792814f 0x29c05245df8a6e) (w 0x186030877d0bbe 0x1d3a052c3650975 0x29e030879b09b2 0x1843cd84d70f31))) (q (q (w 0x19cc2f8819d00c3 0x1e4c37084ec8977 0x47c2a087070f2a 0x141414583c901fe) (w 0xd9c3398061033a 0x29c25d877d06ca 0x1df410b851b0c1e 0x29e05380610976)) (q (w 0x57c07f842f0f29 0x315438380ad0793 0x18fc4e8836509da 0x1860308541014e) (w 0x29e030838b0ecd 0x1e7a25dc3010d95 0x15143b344ed8a72 0x2cb4307451b80c2))))) (q (q (w 0x1843b381610012 0x2cb461b860e8bbf 0x13b22f1c0610ece 0x19fc4ca879b136a) (w 0x18d4316861b0c8e 0x1aac36583f707c6 0x177c2f18189030e 0x1e4c030876706ca)) (w 0x1d9a2efc7970a36 0x2f1c0610a86 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,842269347921576050),(2,1013393482733314071),(4,123157584338977),(5,98967590600851),(6,80274013601808),(13,15975051516713879273479),(14,8891893643513163939869),(15,65288783417697960654438544),(16,139103657795805),(19,14362787926),(20,1139534415279685789),(21,859166961513258265664530341919),(22,45199106531676837930013731261190864902),(25,11409866798),(26,12214255649),(29,128103306305670),(35,1761394),(36,56221839838157080735432850),(42,122406174417886809864421391),(47,26296350433631399628234766),(48,548919),(49,139103657795800),(50,9335169526510336524440),(51,8264983614370068307998),(52,139104396034231),(53,12654858278522350469151),(54,1121528811856715921),(55,1067449879180222600),(56,1085462628690796689),(58,15100797081),(60,1072109273214080734491128037431),(61,29233222134314316329596796922178171858345584148490),(63,7159938205905548295119050396401693),(65,123155503128600),(66,282270278373146871828672757766),(67,14564114486),(73,1035928528602734689),(74,69521130663051179376935046),(76,1425454),(77,25942769225122153660669548427196984680334556897306),(81,139104395567159),(82,1540297599524462659),(83,933955),(103,7932820613957418115208),(105,9335137991967364071457),(108,71284395063599194045550594194376171542),(113,14362820694),(114,1139532211961094177),(116,37782326473726729172287514),(117,123707273224246),(120,132506252083360),(121,8519206292509740666384859980562462),(122,123155772538913),(126,2066251526631850197006),(138,122407096840672632358789126),(146,102265185853575),(150,1139540458902626459),(151,4243165518150653894685),(152,8744553896798023278624),(153,7896057746692873887830),(154,767611684168065468537604784168),(155,4464634540573118095392),(156,123708548259985),(157,128105185665196),(158,129757540212782),(159,1540294300586926102),(160,139103321661585),(161,2312442301262406305528384630046738),(162,1008892084880891931),(164,176477791019034),(170,100067303481398),(171,132503030833198),(177,10551929455767118389273),(180,10551929440373620023313),(187,8855139800492855271457),(188,9335047882586253582369),(189,123155504037921),(192,1035951070067343393),(206,1892466),(209,30225064158939170161885194),(210,203417369329699),(211,467997858884264306003884032134),(212,11843327642267988451354),(213,11476811910),(214,12013682822),(215,15234908294),(217,770202957992124550),(218,14905419600110310195234),(219,11342594182),(220,11611029638),(221,12147900550),(222,132506319167534),(224,15237528551280588808230),(225,1116978477548396571),(226,4464621025927757226016),(227,1008893187748577313),(228,23757373539),(232,8486511180284925698087),(234,1010270902270517682980363075634),(236,10604478497),(237,123709823377553),(239,132503366402223),(240,72846045561347634715918488),(241,126453636186159),(242,1035927981128999046),(245,1139543211641258128),(247,117269494288334069109948482),(250,15100780697),(251,117660295028871),(252,123709823328401),(253,2039922),(254,1013431425616298014),(256,117570471193471488694116358),(257,86871083008033),(258,16108011567),(259,128102769434758),(260,12987070831177367224352),(262,6369444173129812637842476311650351),(263,1342104577746755594),(264,123314123386405015691821122),(268,9335174030106943537182),(271,190769294344224),(272,103368765905211543638966294),(273,8855256894083166822423),(274,563003285641297949),(275,7870515857365382719099762496520224),(276,6937138746269610812900922909974583),(277,4650049758758457268843672161872494016852082710),(278,8892393559568301883424),(280,1080966727188471920),(281,1441284378956595232),(282,11437526309087280939033),(283,37783396492984790827851801),(284,1116979579208007713),(286,1121498023584948377),(287,72842245180744242595037216),(289,856729466342246424166632407071),(291,3288653839),(295,4612095878432226017311),(299,132506990272657),(300,34759975013185410209931293),(301,284755831075917288663650066470),(309,131951059410991),(311,15089945614031377539106),(312,1843360),(313,9150666050926625734753),(315,2271877479334687806636249575604240),(316,54408192818277211983061025),(317,2535600816705977789725482202652727),(318,8892344074953620176926),(321,4868238865723254535751849076211744),(322,2332717292293651395036583345496090),(326,3568255355678995814374085643310471410817900550),(328,117570471175457090184601610),(332,37783396492985339107278880),(333,1116995523670524024),(334,11289920815357093109778),(335,2213861508018545573910),(336,9150620989089882620001),(338,102816485367922),(339,842273747377537158),(340,9335137998565105172637),(341,1080966175620202557),(342,10551929453568162258970),(343,6936818044912748806259),(344,86871887847452),(346,282270278373169389826809610246),(349,8301935639966459764766),(350,1116979579207491614),(351,8301755495981364944926),(352,102816283836462),(354,102816753819818),(357,139102986346675),(359,7969808679346279465096),(360,39880612852391082047912050042128187418),(363,1035907085977788447),(366,126036346568582651135352861),(378,11437526317883373985814),(385,86871620321313),(387,11585118278274758623263),(388,6368961371981019515980956003868718),(390,103367400765086945107173401),(391,132502896615590),(392,1135043460572577885),(393,1441182670238515217),(395,8891875626915362766873),(400,8855148803294063091727),(402,126454038126616),(405,846779546565034118),(414,1540297598853111833),(419,2515266397298923014271456770277404),(422,127005807804470),(423,1400651923061030938),(427,127004197191710),(436,14794739153262386675778),(438,36573843362474465589395478),(439,3357676749022323531798),(440,1736904),(453,1499250),(455,139104664068210),(457,1099002567986659442),(459,15503581330),(460,1080950781652107297),(461,209530010150096005081521412084636491548285924710367238),(463,136351656902713),(465,15504007282),(468,86871888371745),(470,123705729720467),(471,1117019165787865203),(472,963870386419859479),(474,136905372631216),(475,16711950496),(476,3209999211993493659677),(478,15436898419),(480,1139540463198052466),(481,15101296729),(483,16980517081),(484,1558332892311601219),(485,9335169523761758765171),(486,9335169526507450269811),(488,1035907085977919535),(489,1558296054712459295),(490,1139540460647653546),(491,1139543212044017839),(494,26106183779),(501,309521584070576447957808676896),(508,2515308503280075497729613917339700),(515,2535600816706162261670368614023197),(516,16926990841650492131713038),(518,9335169523761758806131),(522,132502896558225),(523,37783396492985339040170016),(524,16711884953),(525,15503679534),(526,1855585862558351392),(528,1860055372091056154),(529,131953543487632),(530,1139547057717354611),(531,9298276029016866521177),(533,16108011610),(547,792721505616273543),(548,9298239943588489093232),(550,76170812840636254261600278),(553,16107552882),(554,138553499295945),(559,12987070831177367224400),(563,11408883751),(570,138553565905052),(571,15436234886),(572,837732206746263575),(573,503638508511097501600358499547805483597858),(574,277330306866150144393750085666),(576,792726453888426129),(577,14429601926),(578,139103322218696),(579,16711950553),(580,15101272217),(582,102816082550938),(585,131951999467550),(587,139103053611165),(589,76473708761177622731669619),(590,6899902032168378056819),(591,94909974516707936260407322),(592,14362001441),(593,1117015860944019485),(595,14942313105852063088706),(598,13282160193960348811304),(599,12550799406),(600,52174511276858908223245567086349860904),(601,12986944724889504055321),(604,123705595469969),(605,83571004432441),(606,1117020816129196200),(607,15101296673),(613,118210050777247),(617,6899893026069574566044),(618,98967590625448),(622,1558314196654071834),(626,15101296855),(627,37783396492987537794793501),(628,1441182670305615901),(630,12281905219),(631,16711598166),(633,123709890822301),(634,132503232176296),(637,118208171557011),(641,13651113095329869389874),(643,37782326473739374294351901),(644,433308333595606010291254722586),(649,11843327641718031310870),(651,1139531665427103925),(652,11807055750379109539872),(653,1761347),(654,284755528844462396549617623062),(655,1117015858930720855),(656,5030592235064020652215315697631264),(657,1950127361886519325),(658,139104932995288),(659,10671571079),(661,139104060121269),(662,856729468851143229779579912251),(663,138548934877277),(664,126453501796401),(665,123155503652897),(669,8265109706913365508192),(670,299616249482075199291347124249),(671,98967791960232),(675,9150598470542459920441),(677,1810649),(682,15101255840),(683,12550791337),(684,15100747921),(685,10552375365456609140758),(686,4464630027627574779929),(687,132502896582791),(690,98967926169768),(691,103670001262959567227519008),(696,16980582641),(697,12215189671),(698,229254349152282),(699,247724370334834713),(703,1736839),(704,270246216292581401),(705,14351864145614343323654),(706,14647165200672710262850),(707,14499438098204019736582),(708,1085466478256726191),(709,14315123789751604543522),(710,2312442300355490579888528234397714),(711,14942159955973048975366),(712,15089733908562725388294),(713,15089887040847405711394),(714,123709487816849),(715,3481903),(716,3514655),(717,3547451),(718,4612172457770786373692),(719,14499591230488700059682),(721,3318025),(722,3481873),(725,123708481200285),(728,139103724904664),(729,3514649),(730,3547417),(732,626446022704158281875865084041),(733,3514653),(734,3547421),(735,3383583),(739,1117015865104793657),(740,3547423),(741,1441218405239021600),(742,86869069389854),(743,1666400589724934211),(744,14499591248083033849922),(745,215511796072494),(746,37782510941179011878223904),(747,1441182120080048145),(749,3187043),(750,134702725243055),(751,123155973906499),(753,1892419),(754,3383599),(755,3383607),(756,12618090910408166268950),(757,284753715345052498618726211606),(758,1135043453593067613),(759,15503130691),(761,1035914785915191329),(762,720663362091008147),(764,3449143),(766,3547447),(769,3383611),(770,3416379),(771,8892371074009516892305),(773,1711498158918041660),(774,131953878057007),(779,37783396492986989851140125),(781,3547457),(782,86871217586206),(784,126453636186214),(785,100616052662425),(787,4381495706021261461097490666356870),(788,15052993570294320398402),(790,3383639),(792,131956831862838),(793,34760196396652087829258272),(795,131951194325104),(797,86447051377357768887238743),(798,837756402578743323),(799,3514715),(802,702641815212007457),(806,11437373169657520209951),(807,136349240836216),(809,4665414770292824302502204343287850),(812,1085497817961980074),(815,33853944681719847509622818),(816,93696068076206599713513494),(818,102816082550939),(820,1139531664017686696),(821,1441184320109936669),(823,3416435),(824,3449203),(827,12618009843415447429145),(829,2535600811265774694443111556579345),(830,2454431560583041301546289728946210),(833,66497856829281777306730640),(834,9298001285247925452954),(837,27808651527870649867649038),(840,132506990280809),(841,1950089428668399638),(845,1080987066475348001),(849,86441553801710807428620317),(850,8855473085559930855483),(854,1116994974383554617),(856,123155772473377),(857,1013396237485088799),(866,34712057819312087065533747433496526225899220492322),(896,1134993974026280990),(915,10671570977),(916,15089999657227509891106),(917,1080966172666748955),(918,37781108803955435071840278),(920,9798991962),(922,123155101302880),(924,4612172457770786193434),(930,3763581666092763922438),(932,1135006073687965820),(937,824256599484973113),(938,284753715345052483775252078606),(939,57128644878783260614418486),(940,37782510941183409924735008),(941,4612172457768638611488),(942,824246153520504977),(944,4612208495361817772064),(948,12654984380961251581974),(959,8265105217604838694970),(977,34759864332723168586686486),(979,34759864332723168586686489),(1001,1035926881885814886),(1021,16108011694),(1022,2629919),(1024,9150621011629736509529),(1025,4464580488581496635424),(1026,157783945510944),(1027,9150666047626010296409),(1028,10551947470165694996502),(1031,3449209),(1032,3088705),(1035,8264979067335235330075),(1036,131956832206944),(1037,8486322025807343845510),(1038,284755528881373903497283764246),(1040,126454441320478),(1041,1035930175721955355),(1042,29319698112917294823981078),(1043,131951999377438),(1044,3579082731499056414752),(1045,16980517033),(1047,2892091),(1048,720663361889706131),(1050,4464634531776756580384),(1051,247724369865023502),(1053,37783396492986990254022712),(1054,136354877866097),(1055,136355549855864),(1056,12550791334),(1057,15101239456),(1058,1080949679992873053),(1059,36573585103536239560409119),(1060,16712040618),(1061,11179118752074287013902),(1062,86441553801713007995387935),(1063,86441775180671684450902047),(1064,1080949679992578107),(1065,10738720915),(1067,131956831895610),(1068,87971601784967),(1069,10551947470165694996494),(1070,123155906691105),(1071,123705729663121),(1072,3186995),(1073,8892366595144202551320),(1074,1396182408629731366),(1075,123709823361169),(1076,1441220604195176496),(1077,10551974489564368805902),(1078,2629947),(1079,136354877866031),(1081,16980517096),(1084,409875950441480218),(1085,118208238706841),(1086,117657543163990),(1089,3514721),(1090,1589839391898402848),(1091,1445708812874547232),(1092,16926990828139693249576974),(1093,37783211944481457986469920),(1094,544988887400284185),(1095,3383643),(1096,247725469376651278),(1097,2842939),(1098,2580767),(1099,707150362641645626),(1100,4612208486017445126173),(1101,3579082725449796026397),(1102,138548264091772),(1103,6862904954082770862138),(1107,3579082729847909646368),(1108,123705796796506),(1109,4464634531777025081376),(1111,2629943),(1112,1445686270402805782),(1113,1139543212379414577),(1115,3449175),(1116,27808651527870649867649046),(1119,26296202859679909463449626),(1121,9150593984536427307062),(1122,12550758446),(1123,3416445),(1124,14315123807345938333762),(1125,9335169526511208825020),(1127,824254950284402785),(1130,3416411),(1131,819754099772031030),(1132,12765664863547799822362),(1134,1035891143059628115),(1135,37782289436121743336136726),(1136,138548934582331),(1137,1035930179346415677),(1139,126456051449903),(1140,2066251526631850164238),(1141,12987052816778589241376),(1142,11812519982),(1143,414381199336292374),(1144,138553498763357),(1145,287236849089221411937397956634),(1146,3383667),(1147,3039553),(1148,968361341596418201),(1149,708177871660773686612589207584),(1150,11585253399457786454071),(1151,4612208486565724749856),(1152,3210102794233623863310),(1154,131949046661206),(1155,7651246166),(1156,126456319918127),(1157,10551929453568162258958),(1158,16617236399593237087901235419493253126),(1159,1445724206372970522),(1160,13872496542212319518776),(1161,13872496542762679066649),(1162,9298275992726473170974),(1163,16175169585),(1165,123155906756641),(1167,8053899350),(1168,16710942806),(1170,8053997654),(1172,13651153631026661179442),(1173,1035927981598785687),(1174,136349642858551),(1175,1445688469694529562),(1176,18136064257741206744940569),(1177,37783174879837282938126358),(1178,14020088512500852293692),(1180,37783396492986988307603485),(1181,131956428505135),(1182,70427898814747242390536340),(1183,139104396001450),(1184,1666466560019808306),(1185,11744403495),(1187,12550799535),(1189,34758831188952601950732314),(1190,139104597450972),(1191,8855446079355061403737),(1193,2040035),(1194,96723363809133163582980128),(1195,14020088509750865256508),(1197,138553901154351),(1198,139104060407989),(1200,102816082665626),(1203,11585073225236054728730),(1204,37783211921946417352228890),(1205,132506990731465),(1206,1860049874130239575),(1207,11745468582),(1208,4464621025927824343072),(1209,1135030262003638302),(1211,11745411121),(1213,436943330768375441550184362326044099100704),(1215,1085494517279613073),(1221,13872496542762007986201),(1222,113643639274792352479641625),(1224,69519064447542895225200662),(1225,123705729695889),(1228,8892393559566422835232),(1229,6715263390866586460175),(1230,8486213911370954825760),(1231,10551929440923711389721),(1232,3394610769566388969494),(1233,1292566082363932698),(1234,102265051635847),(1235,708177871660773688811612012558),(1236,1441220603993653277),(1237,1008923974476701785),(1239,3579064714900986396694),(1240,16174096433),(1243,134702725243050),(1245,10551803340134145040406),(1246,1558314197057232922),(1247,3579082731499056226335),(1248,29319845736440270149648410),(1250,16926990841650492131721238),(1251,1441220608355901472),(1252,3247018800379179819034),(1253,14020966716625668972576),(1254,14315123789751940145186),(1255,4611951757196500664346),(1256,3514711),(1261,37783101264017565484982304),(1262,940939013525403965817992208413),(1263,309521584070549423607439925273),(1267,284744042757759830836367278102),(1268,37783396492986987569217565),(1269,1139544860908806301),(1270,10671538209),(1271,69521204585161303841251476),(1272,16107888814),(1273,1540284404713578521),(1274,1135039062660849834),(1276,15201202550773159034905),(1277,1117010915759415416),(1278,12618117929806504124441),(1279,103674724075314193145200672),(1280,33853944717761840547381292),(1281,63140865388219903148654454255768895554),(1282,227055057428562),(1283,139104395952309),(1285,3579082729847909646365),(1287,102815948292142),(1288,122407096840658888262115334),(1291,132503433502889),(1293,1035914782559707169),(1295,16175169737),(1296,9335137993064527020204),(1298,37783211944481459865616416),(1299,11745443889),(1300,309519770017737215563647942678),(1301,4543650976843788991229304192106526),(1306,136905372278929),(1307,2213820975621899239441),(1308,87421711761553),(1309,85772108693537),(1310,14905419600110645796898),(1311,1441220604195176480),(1312,1441220604195110944),(1314,1139543211641249949),(1315,1418684466263973919),(1316,9150301219222755262584),(1317,102816485294234),(1319,132506319282349),(1321,117269494126185788209430562),(1322,227055325896786),(1324,10551947467966604615705),(1326,139104395993248),(1327,29319808829438023770046493),(1328,569517707961699956660861378713),(1329,64383048328715367900954771),(1330,123160135016604),(1331,86441553675610017862246425),(1332,37783175050993312446734368),(1333,132502896590993),(1334,103366643802266),(1335,1558308699096408090),(1336,87421510426771),(1338,1035927981598785670),(1339,517963990832963610),(1342,517286689366230118061172669833153459150879),(1345,10551947455322220896270),(1346,68006689561807807534530592),(1348,2213875027614258954266),(1349,1008889885857620023),(1350,1135011021960085660),(1351,1135011021960126620),(1352,2029358041783033077782),(1354,11745247366),(1355,1441184319573041169),(1356,968361891486474387),(1357,111829918476942290041921591),(1358,11437499272096421175334),(1360,16174678191),(1362,87421443301466),(1364,2535585955985303143781221217329166),(1365,126458401570950),(1366,136905372827849),(1368,83568923975735),(1371,1135030815652741275),(1374,837768498281513018),(1375,810742502202261534),(1376,12987052816778924843040),(1378,102815008735379),(1379,102815008759955),(1380,36574286124867380446691360),(1381,8264857502583775559738),(1382,101716571013289),(1383,139104395583661),(1385,139103388950701),(1387,1116976276981891161),(1388,8264979100320718872634),(1389,139104396050608),(1390,118208171556999),(1391,96720817879233314876162080),(1396,138553297805468),(1397,138553901154417),(1399,127005405601927),(1401,8892141388779454971934),(1402,132506319184045),(1403,8892141388778314014750),(1404,8486511163792654278743),(1405,1139547610761617589),(1406,139104597450940),(1407,8117274542246028476477),(1408,139104597450813),(1409,131951998918686),(1410,139104060145757),(1411,517964540790104086),(1412,9150422813659485626426),(1413,9150404799260976144438),(1415,1117015863091470423),(1416,87421443252359),(1417,1117015867252736089),(1420,15637799081),(1421,136905372328105),(1422,100615985512595),(1423,92368641532038),(1427,9187293788211378331784),(1428,1013410532143898771),(1430,824246703410618515),(1431,118208238706823),(1432,1134992876326314011),(1433,1013410532143874201),(1434,100617059295383),(1438,1116991675178483832),(1441,846779544954421395),(1442,86871888846999),(1444,139103321710749),(1445,124806650757288),(1449,846779545692651676),(1450,9150548930945954291766),(1451,12802558334100885135386),(1452,103367622207080622914215958),(1454,36574286205931623916429337),(1455,124826055505240290765250582),(1456,11437499272096421175318),(1457,810742502202212376),(1458,1139543212379463849),(1460,1080950782457413665),(1461,96768767647783),(1463,1008905284121591904),(1464,9150296712869919252510),(1465,86445058993852977741291542),(1466,7896044219949998620695),(1467,562999985160142877),(1469,11437373169657520111647),(1470,11843201538727830872090),(1473,94911671369464737698267180),(1474,118208976855191),(1476,126458870366255),(1477,252227419736555537),(1479,11812552750),(1480,11409891374),(1483,1116992772810154000),(1484,1121499673859096746),(1485,96723215973965194959642656),(1486,102815075917981),(1487,123315045737123898500644930),(1488,1117025214578606280),(1489,1134986277444886544),(1491,102815008792721),(1492,87421510426759),(1493,720663362091032723),(1495,1135039057962598461),(1496,5131994359914411246737366922297366),(1497,1080949679992332315),(1498,7890565457472423925014783756255249),(1499,100617126535303),(1500,10588701346725672255514),(1501,36573585126071830688751648),(1502,7651336278),(1503,36574286124867380379582496),(1504,139102986379445),(1506,819742001720664094),(1508,206716307021912),(1509,963870381855465495),(1510,299616551934913580619228512281),(1511,10671538203),(1512,10670530583),(1513,26296202859678810354483231),(1515,123709554942105),(1519,86871888846983),(1520,1139543212379472041),(1522,16980517040),(1523,136905372541104),(1524,2535548817784198423396314847182882),(1530,76472675473257231524511897),(1531,132506654679185),(1532,8264983604474263158880),(1533,126454440779806),(1534,85771571437601),(1535,6899798441129268748321),(1536,13872496536165609562167),(1537,6973711525362110013470),(1538,131956831666206),(1539,9150404814659709632569),(1542,111829881506892948957519927),(1543,203963433877536),(1547,1080947480969617441),(1548,86871619936289),(1549,98967590600794),(1550,9150422813660022513722),(1551,9298275989428407902297),(1552,9298275991627162722397),(1554,1035951070201561121),(1556,1135009369000501275),(1557,12281905238),(1558,1008908581582118970),(1559,1441254696840265760),(1560,309521584070576447408052854816),(1561,8855401009271242760281),(1562,7896044216647773003834),(1563,100616052662407),(1564,87421711753363),(1565,47688082829932397457917331615655370778),(1567,1085468127255675049),(1568,11585046203638290464813),(1569,931007081019835655304376189044),(1570,16107626670),(1571,9150598488137263218840),(1572,9150548933144977547322),(1573,86871888756769),(1574,837755300987248698),(1575,8855148809893817745441),(1576,9150598489787470184600),(1577,1117016417008615576),(1580,1035913683047768091),(1581,102816619585670),(1583,11584825526706189361181),(1584,1116994972370288697),(1585,1414224295265525810),(1586,74961665921321318558793817),(1587,9150666047630171045977),(1588,9150593984536695742522),(1590,86871888060443),(1591,1135039062660833455),(1592,11812593837),(1593,131956831568006),(1594,842260551761551505),(1595,12483747926),(1598,905311496300535948),(1600,16174669997),(1601,1013430876934234265),(1603,6899793937529641377825),(1604,8855279415932480438384),(1605,131953677172822),(1606,8486466128349022462086),(1607,1116992773749678110),(1608,1117015862554853409),(1609,12765561280206010277919),(1610,27808651527885493341773846),(1612,123155906248737),(1613,86871888314401),(1614,86871888822305),(1617,5679292590952196048860084468629521),(1620,1117024661197946937),(1621,414381197456916509),(1622,123155906789409),(1623,11806479223651947700256),(1624,11807033199947459985440),(1627,15101263905),(1628,118208171548817),(1629,4611951761044053114905),(1630,1080987066341130273),(1631,1117015863494377505),(1633,4543710409148386094868209466605594),(1634,157785757728790),(1638,138550948626493),(1640,10551803340134145040398),(1644,824246153520488583),(1651,309521584070549423609117614102),(1653,284752505349182113926925770778),(1654,8892118861434395500689),(1655,9335137963375833579550),(1656,132503030800430),(1658,132502292406318),(1659,131952805019697),(1661,9187577554574280925337),(1662,1414190210337841178),(1664,1139534415279677597),(1665,123616354638624696366809105),(1666,34760233285631685872205855),(1667,1288077324264357913),(1668,1441254688854229024),(1669,138554573111420),(1673,6368924221690545833409223779008552),(1676,299616249518986732075724759071),(1677,916113412467674390415538610231),(1680,123709353599121),(1681,12765664862997775343647),(1682,1135033560404377661),(1683,100617126207534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x786174830503c1 0x1e5c0f088cf09d9 0x57426b879b0bbe 0x1d9c26d874f166a) (w 0x285c27a41e180c2 0x136c3cd874f03c2 0x786030876709ae 0x7860f085e30f31)) (q (w 0x15043c980a50bdd 0x1d3c59a83c8860b 0x18fc182879909b6 0xa2c282867313a2) (w 0x1d9c1b2836703c2 0x7863cb80a700c2 0x1e7a182c33718bd 0x151429c8793014a))) (q (q (w 0x2963cb80610ece 0x1e7c4678753047d 0xa2c2a285390f26 0x294317866f0a0a) (w 0x1c1c0b8836506ce 0x1e6c053879703c2 0x1e6426d874f09ae 0x12ea052c0610ece)) (q (w 0x1e7c049823f01ae 0x5c42a285390f26 0x1843b381e10e0e 0x1e6426b879b0f2e) (w 0xd8a052c5e3014a 0x1d9a0f0c61b12ee 0x135c3cd806100d2 0xd14374423f8f32)))) (q (q (q (w 0x1b2c21881f50ada 0xf8c1f683fd08d2 0x19cc47a89d10d1e 0x8fc3d0850d0b9e) (w 0x2941b2851b0f26 0x14e42f180a70f3e 0xdc2030c0610ece 0x8c43c540a586ea)) (q (w 0x1544288847c814f 0x37444e423f8aa6 0x155c0f240e181c2 0x292c29f43659082) (w 0x85e10b855712c2 0x5321b3c3bb14c5 0xfc15a43bb9346 0xab448582e716f6))) (q (q (w 0xad603085c90bfa 0x18421a843307f1 0x5d60ba866a8793 0x1e2a0bfc17f0625) (w 0x1fc43ba87ef195e 0xfe62a0802687c7 0xd8c30885e716f6 0xfe223ec2510496)) (q (w 0x11f44448775018a 0x11f61028ca90eea 0x101a25dc1890be9 0x3fc10b4407888a) (w 0xe9432f44ed855a 0x5221d2c12b1396 0x1a3c1d24149887e 0x1374320888f0b7a))))) (q (q (q (q (w 0x99421f8739087e 0x7b413189470132 0x2ebc0a489a912aa 0x1ef437a873b0fe2) (w 0x13761558580874b 0xd841af81ed0961 0x2b220f6c61b0b36 0x12c63f787c9100e)) (q (w 0x1c52256c65d0959 0x5ac49944f582e2 0x19aa282c2f1016a 0x150c13945118a26) (w 0x146e0c788528a27 0x1c29c85130f92 0x211403a87c88a27 0x11a2abca710232))) (q (q (w 0x1bd43c587bd025e 0x1c64487ad0eea 0x144c53881190aae 0xb461d982d0825f) (w 0x7ea2e7c20b19ed 0xaac5dd87ef05a2 0x1c64480ff0f7a 0x46465e812f0eea)) (q (w 0x144c2ab851b0f92 0x24bc335412f94e2 0x82c3c582ab0212 0xc041c58a7506ca) (w 0x62c0fd86f50fde 0x4bc36b87bd000e 0xb460ce885302c2 0x4243c582ab1261)))) (q (q (q (w 0x29d41b2820b0f16 0x1bd40b086d70eea 0x10c457f41098f7a 0x142c3f784b11156) (w 0x130c025839303f6 0x23c06e82f11866 0x6240af80910112 0x29d410981090232)) (q (w 0xb443e4838b0eea 0x1c0ce885302c2 0x226229812f0dae 0x186c2da8ca306c5) (w 0x17a428e863505e2 0x57c58e80ad0eea 0x46409786d70f7a 0x305c3d68c330d6e))) (q (q (w 0x1a4a047c12f0112 0x19dc149863505e2 0x2e9c3ba82230f16 0x4bc36b808f0eba) (w 0x1ef404487ad0766 0x246178817e811f 0x23e04783ad0f91 0x2364c9808d10bd)) (q (w 0x207414180ad1589 0x1f244a7884502ee 0x1eb41d9812f011a 0x23604787bd0112) (w 0x1442084c2311889 0x1adc0b9817785e2 0x2d7c3f7417f8eea 0x1fec04885350c22)))))) (q (q (q (q (q (w 0x5fc3c5848d0132 0x1b5c58e87750446 0x1bd43de87ad025e 0x224047808d0d6e) (w 0xd842e7831c82ff 0x10ba109c61b0b36 0x1e2c15582130c82 0x5cc0bf80ff1912)) (q (w 0x23c37a808d0d6e 0x1ef400387ad0766 0x236044812f0dae 0x221c51f408f8a8a) (w 0x4640af4173886e 0x23406e81750dea 0x1b5c047877505e2 0xaac4b3412f825e))) (q (q (w 0x180c0af80ff0232 0x23406e812f0c22 0x23c3ba8089062a 0x23426589f08113) (w 0x234044878a811b 0x2361b287fa8113 0x23e3c5872b1975 0x264003811d0005)) (q (w 0x1adc36b82f11716 0xe2c3ba8005032e 0x22438a8271032a 0x142c1e185508007) (w 0x203c3f780dd8af6 0x170c19881fb08a2 0x23c53385810fe2 0xbc4001878b0e56)))) (q (q (q (w 0x65436b838b0eea 0x1c543de827102c2 0x7d436b40038112 0xc29c87ef0a7a) (w 0x1c5439585450f5a 0x23e08487bd0112 0x5ac36b84b90731 0x23e0448715011e)) (q (w 0x1fba084c2170131 0x11443f88237076e 0x7d436b808f0eea 0xc2aa87ad0766) (w 0x262097c46f0f7a 0xef4637417589da 0xd44536417f8a82 0x1cac4f34213823a))) (q (q (w 0x84c0bf42d18f16 0x65c35b8b8b0132 0x58436b82f105a2 0x1dd40fa8005025e) (w 0x22438a8003011e 0x17242da807a82ff 0x1d5431a804f0c36 0x2c1a1c9c0610bd2)) (q (w 0x1442c188c9087a 0x1dc0b4890b0222 0x1c543de87d50e76 0x1072028c0610112) (w 0x2e2c04c80510b7e 0xe4c1fd83f105a2 0x5840cb86b705e2 0x23c3ba8005025e))))) (q (q (q (q (w 0x1ef404487150006 0x7d436b873b0faa 0x1fc2028c17f0f5a 0x26416880510426) (w 0x65c35b82f11716 0x1b5c002812f02c2 0xc047877503ea 0x1ef2001c0890e2a)) (q (w 0x5342e088d514de 0x22438a80031766 0xb64003808c80a3 0x23465482d0811b) (w 0x1524044871505b2 0x23602887ad0a82 0x234047c5370fdd 0xc5b480510f5a))) (q (q (w 0x103c23440518112 0x1eb400285410042 0x22438a8051018a 0x23e49c808e811b) (w 0x1fc40478c6f0f15 0xef406287ad0f7a 0xc37a87fb011a 0x14406287ad0a82)) (q (w 0x1dd2028c0890e2a 0x1fba046c0510a8a 0xecc44c84490a72 0x1ef43f8808d0f5a) (w 0x1443ba87150dea 0x4aa046c0890006 0xaac54b805b80b6 0xc8404c8231014e)))) (q (q (q (w 0x16f436b81410d6e 0x1a2c32080b70c36 0x1bd438a88d91172 0x11a2047c3b316d2) (w 0x1dd404784310912 0x1ef40018bb300a2 0x22438a80b70dae 0x2354537408d811a)) (q (w 0x2340a6808f8b82 0x2da438a8bb30f7a 0x1dd464580890006 0x2361c5805180a2) (w 0xd0430885d70b19 0x271414f85bf056e 0x32a406286a30772 0x7ec04680a78eea))) (q (q (w 0x1ef43ea873b00ee 0x1c540018bb30dea 0x11b40b080510112 0x14448281f90d6e) (w 0x1f5439d80a6825f 0x7e435b838b02ca 0x4bc207841f0f5a 0x2ecc37a87bd00ee)) (q (w 0x14404487150006 0xe940a483e2814f 0x1bd43de87f10716 0x4be0ec87151766) (w 0x29c097819d0041 0x7ec001808900a2 0xbc461740a780a2 0x114c1c5877509ba))))))) (q (q (q (q (q (q (w 0x29642df86111766 0x1b5c3de808d0eea 0x1c5437a80a7189e 0xe044800300a2) (w 0x2363ba81711391 0x82415c83850791 0x191c2a8855308c2 0x27142e185bf101e)) (q (w 0x163a053c14d104a 0x1842c8412f80c2 0x5a6030858482cb 0x129a0bfc06106d1) (w 0x18446441f980c2 0x8c603086288427 0x160a15bc0610ba1 0x1842c3432180c2))) (q (q (w 0xda60308a108683 0x28021c9c0610cf9 0x1845cf43a580c2 0x1560308054875b) (w 0x802148c0610521 0x184362420180c2 0xfee0308a0287e3 0x452042c0610109)) (q (w 0x184486411580c2 0x1ee030807a883b 0x26a108c0610421 0x18461d409b80c2) (w 0xa36030828c88a7 0x2fa2236c0611769 0x1840f7448d80c2 0x186030839a83df)))) (q (q (q (w 0x38a1cdc31501c5 0x52c31e41338266 0x12c622d8532894f 0x85a261cbff190d) (w 0x8a43d242178cca 0x21743598c4a8453 0x31466282ac8997 0x111622288fe89bb)) (q (w 0x144e6478a2b0e31 0x14763e781710e35 0x244414a83210425 0x19842a8421385c6) (w 0x7fc29f429585e6 0x18ea0ffc25f0092 0x3334402865309ae 0x15fc2ac8d21193a))) (q (q (w 0x217c13182610416 0x1c4b781ff0846 0x1514071854304be 0x19a22abc1dd1082) (w 0x6fc17485570042 0x150c003896f03fe 0x2f022abc1dd1082 0x584544457b8042)) (q (w 0x210c6908ccd18da 0x155c2bd857f10ae 0x82c211885f0a86 0x7fc12f826304c2) (w 0x1c0ee884112de 0xddc2608ba084bf 0x97c29c854304c2 0x18da12fc02303ba))))) (q (q (q (q (w 0x1b5c0c3826190b2 0xc8438a80770162 0xaac199858b0522 0x2c639d87d50f16) (w 0xc6e18c80430635 0x5ac3e484b90dad 0x1c545b4839902e2 0x27c01886368973)) (q (w 0x3de0c980f701f6 0xb4207dc1a906c1 0x38a0c9c2f1016a 0x155e45f81a98a82) (w 0x15ee395878b0526 0x3da2bfc0410345 0x160e10584191256 0x38c056841301ed))) (q (q (w 0x18242cc82ad029a 0xa4c1558583063e 0x64c36b872b0f16 0x161616c8ca905d6) (w 0x1664156853701c5 0x1e2c2c289670c12 0x150416c8ca90e56 0xab4071826d0d6e)) (q (w 0x264301861106be 0x18242cc814f0496 0x1cac3c580fb12ce 0x161e02782908b0b) (w 0xbb42c2858b04ee 0x5341af824b05de 0x180c2cc8611029e 0x1f544b380fb0c12)))) (q (q (q (w 0x1616395878b0e76 0x104c02780f70d6d 0x53407180ad0522 0x3de39d814f055a) (w 0x10401e802d0d6d 0x1fec0d185830002 0x167c2d086d709b6 0x11ec245873b0faa)) (q (w 0x181433785a5063e 0x162c07b85c10b8a 0xbbc65482f306b6 0xb6439d87d505d6) (w 0x64c36b872b0526 0xce415583350666 0x15ba000c78b0b0a 0x1072016c33b19fa))) (q (q (w 0x11941c38011086a 0x220c07780ed08c2 0x271401f85fb0b66 0x2d40b6840905c6) (w 0x440888060807b 0x534435846108ca 0x16cc2cc888301de 0x2702008c0b502da)) (q (w 0xa74088843509fa 0x16a4430832102fe 0x1f41e7809d0b4e 0x3bc076838d0026) (w 0x212009c2b902da 0x5c21a83850426 0x21ac23084650222 0x16d42df8651029a)))))) (q (q (q (q (q (w 0xb9415c80130b5e 0x1a1c2fd89130aa6 0x5b405a803d0022 0x214c54a40118806) (w 0x26401ec8590027 0x3406589ec807f 0x20c42e816110b2 0x360c2845b0306)) (q (w 0x26426c808904c1 0x60c0418161007a 0x32c0ae403d88b6 0x20c0b0864500c3) (w 0x1f61be845b0306 0x67204ec0cb0975 0x3194603889d1076 0x6bc29a8b3d1442))) (q (q (w 0x2740dd8731036e 0x128403e8071174e 0xf4676837d06f2 0x20c00681610c46) (w 0x187201ec45b0306 0x1f60b8803d06fa 0xe5a07bc1710e09 0x120442e416d90a6)) (q (w 0x9fc0b08c1908b6 0xc7444988d882ff 0x9860c5815c8427 0x271214ec48f0a01) (w 0xc7a155c2f7016a 0xaaa15cc8651286 0x21b42e542ab8526 0x2dac18f433b92ce)))) (q (q (q (w 0xde62fd860910ca 0xd3e105834f1539 0x1e3c60e8bcd0d91 0x10dc5038790871b) (w 0x125c28b43978862 0x2a6429d43cf86a6 0x1ad40c287c68807 0x3de07b8782830b)) (q (w 0x3272204c4db1849 0x11c2209c91b0b2a 0x3544f6440f881e 0x100c240c0f5083b) (w 0x354299440382c2 0x12ec23b44038806 0x12041bd84030a82 0x61626d81848807))) (q (q (w 0x100e201841d02f5 0x155220eca6b0131 0x13d2201c40302c2 0x217223bcc2509ae) (w 0x103e0b08303081e 0x12f2240c5450b8d 0x26414084f91632 0x103c26b84db0972)) (q (w 0x123e2018cb7184a 0x123c01b80cf038d 0xdec0b08cb7195a 0xdc201bc403081e) (w 0x104c01b84110816 0x150429b8403081e 0x33e13c8098806f 0x120a13cc2810131))))) (q (q (q (q (w 0x100e0c48a99165e 0xb9a205c45d0f45 0x16fc2f3890b002e 0x17a43e04017818a) (w 0x10463b485e8881f 0xf22209c8850411 0x2f244c582c3070e 0x3b407784610412)) (q (w 0x18b42da86470cfe 0x2e44f989af0c6a 0x236046849281db 0x26461787fd09d9) (w 0xb0e673878081df 0x23ea1e4cc2f0e09 0xa541f242c38586 0xa5640785f9116e))) (q (q (w 0xf963c08a290f21 0x11761d984371929 0xbc44cf811100f5 0x1e1430d85c90b6a) (w 0x17ac31a87650e4a 0x1ea241c0b70bd2 0x43c2d985990c22 0x2d844e285fb0bce)) (q (w 0x1dac3c082f10526 0x2dc241872f0f6e 0x2de1f2878280f7 0x1ed21f2cb1b0131) (w 0xd6c1844483902e 0xd6e63480b68613 0x103e45b8295081d 0x44c3ee81ef1171)))) (q (q (q (w 0xfd41f980c50766 0x7be1cd88c30a3e 0x2afa1cdc1c50f79 0xfd4618448f940e) (w 0xfd441e8c668927 0x323c4b887148977 0x8ac2e044ed8e32 0x13d606285ea8457)) (q (w 0x1f0c3bd884d0f21 0x11ae279846a8a2f 0x185c19d80eb0dc9 0x143447945338672) (w 0xf2665783c88a77 0x160e2538ad91171 0xee22c7c3b30c2d 0x1dac37687c105e6))) (q (q (w 0x31417980a68773 0x2eec2b383e6814f 0x2bf21f3c2f30672 0xf9a1c7c38f06a6) (w 0xcdc19d43e787ea 0xaa626682a88acf 0xd541b088b31679 0xd4e154833106a6)) (q (w 0xd56522895d1695 0x1de43fb833912cd 0x5ac0fa86ce8b23 0xcea2cac14b1936) (w 0xa04078459f8672 0x169602380e28b43 0xc0414c45a7818a 0x16a63e086cf15ae)))))))) (q (q (q (q (q (q (q (w 0x16560a585951931 0x2f8427f8263181d 0x15f41aa850b0662 0x18cc2188c2d129a) (w 0x11cc266878318d2 0x2dca2d7c0e30766 0x31a458485b383ea 0x184430a840f0b7e)) (q (w 0x1e3c3b28519018a 0x121423445b581c6 0xdb430a8232890b 0x3143c78c69052a) (w 0x16cc364423381c6 0xfb414a807b0b86 0xecc06282330b62 0x1d94356854101c6))) (q (q (w 0xdba03dc5430f1e 0x8ce1d98779018a 0xfd414982f31985 0x52c43c836d9186) (w 0x8cc2d9c3b30226 0xfb427a80868467 0x150407182330b62 0xd6a03dc54300f6)) (q (w 0x226436486e703ea 0x38c1d98b5d018a 0x1d943c8850d0a82 0x8ce2a1807b0f1e) (w 0x18242cc884d0351 0xd6e08987790b22 0x1dec14982f3117d 0xecc08985b30a66)))) (q (q (q (w 0xd6c2a085b181c6 0x67403d85430466 0x1e0c634820880f7 0x173e4fc86c88467) (w 0x193460081f10b19 0x17f4407834306c6 0x2eec08685150c36 0x27245df86510c96)) (q (w 0x1e0c6348233086e 0x1e3c392878501c6 0x129c666829e8a2b 0x1746316833c8b1b) (w 0x109c3e780a70ef5 0x237a053c7f70fc2 0x7d436e45df818a 0x3144fc858d0bc7))) (q (q (w 0x145c3bd85bf05e6 0x20442a645178fee 0x13c413184a51482 0x1532278c50d09ee) (w 0x186c4078a411362 0x131c2b586990d2a 0x13c6286833909e2 0x30044758385047d)) (q (w 0xbcc39787b50a3e 0x27e4367423f8f82 0xd8c19a823f03ea 0x220c308867f0b96) (w 0xee432685fb0bce 0x137c245854101c6 0x1dac14987c105e6 0x67403d87810a86))))) (q (q (q (q (w 0x13341aa849a80f7 0x120c0158a6e847f 0x58452e80f7197e 0x150c01a814b0b2a) (w 0x1ec0b880370942 0x120c19c853a86ab 0x52c07b8cbf0a3a 0xe160b880370942)) (q (w 0x8e436484311a31 0xd541c2855908de 0xdc250816102d6 0xd40a584cb0b2a) (w 0x77a03dc07b0a86 0x1ec0ce42398502 0xd562a08c6880f7 0x2921c2c3f50351))) (q (q (w 0x32a42bd40a5877e 0x14ee2a1807b0eea 0x1e3c35689710f05 0x161c404454d86aa) (w 0x11ec33a85c910b6 0x155a23dc2930b16 0xcd4199847b05de 0x44c245827501f6)) (q (w 0xf740f7447b8526 0x38c1d984f51a0a 0x15043bc82930f9a 0x150c29d854d0916) (w 0xf764478a6e83df 0x29da0d4c1c50351 0xbcc2a080e31186 0x25c43b645578226)))) (q (q (q (w 0x1504071836d09ea 0x153408981ef0aae 0x7be2a1814b0a76 0x1ef43da81a90ed5) (w 0x150c03d81ef0f82 0x1d0c3ee847a8353 0x27120f7c7790f1e 0x1aec0a0839f000a)) (q (w 0x44c149856303de 0x7be3c7877906b6 0xecc062806b07d1 0x1d94356854101c6) (w 0xf74308406b8a86 0x1b940718a9706b7 0x2e5c07582750a82 0xdb608981ef05e6))) (q (q (w 0x1b9413a835b09d1 0x33ac08980eb0d4e 0x44c1b6854101c6 0x2c2c0a0877a86b7) (w 0xecc43c84dd0a66 0x44c1ad854101c6 0x150c29d81ef00d6 0x2f2c5b0406b8352)) (q (w 0xd8c30885410bce 0x7be3b587bd04ea 0x15740cb88a90d9d 0x1abc2a080e30772) (w 0x1f043b582f303de 0x150c0d4806b0f02 0xac217406b80f6 0x120c1d98543006a)))))) (q (q (q (q (q (w 0x52c07b8cbf1932 0x1ac01b81710942 0xe642ac86d68057 0x1aa42ac86c880f7) (w 0xfb41ba846a8353 0xac40d4811310f2 0x12840b0814b0766 0xdc0b5816702de)) (q (w 0x1b3a0b7c02b00d6 0xac0b782030ab2 0x6740a5806b02d6 0x1ae2a6878a8057) (w 0x17820b7c45108dd 0x5941d641a9825e 0x80e26c847c83df 0x2dba158c4cd0795))) (q (q (w 0xd6e5038a4516ca 0x20a21b6cbc105d1 0x31a429f83b3072e 0x24c2a2855f01c6) (w 0xef43c0849b15ea 0x10b21ccc7830f1e 0xeb63c084a7185a 0x2e1429580a9003d)) (q (w 0x9fc14086c90a7e 0xeb40938be50022 0x16d428c8611111e 0x1e0c1cc87650d5a) (w 0x1e043c287250f1e 0xf1c24d8af5127e 0x4601583bd099a 0xa2c131825515bd)))) (q (q (q (w 0x166c056831f09ee 0xecc320836f0c36 0x7e10581131a46 0xcc421884a70a11) (w 0x14fc4658a07079e 0x147c049855f06ee 0x38c00f87c10f6a 0x126c57a893f0a8a)) (q (w 0x32aa00fc3bd099a 0x4ec56d42558872 0x2bd450388d704fe 0xdcc24b413b877a) (w 0x16cc071413b8276 0x1dac12a86e50276 0x82c24d876d0ef2 0x7e00f83bd127e))) (q (q (w 0x10c4158836b1741 0xc7c304863f07a6 0x133449f820b0226 0x294a09dc293077a) (w 0xacc0e681d30402 0x14fc432831f0632 0x184413f85e70c06 0x1f043dd851917ca)) (q (w 0xa4c09d872f0f6e 0x2bd41058011003e 0xac1de849b127e 0x166413183788023) (w 0x15fa00fc85b01fa 0x180c432831f039a 0xac42b413b8bce 0xb2c1b642018022))))) (q (q (q (q (w 0x2704056843103fe 0x38c1fa83b30bd6 0x24c4678545000e 0xbcc00f42b18226) (w 0x97200fc2930226 0xd8c1318247069e 0x1f9400f813b0c22 0xccc3fd82410faa)) (q (w 0x44c179833b066a 0xae200fc2930856 0x8c2123c5e70c06 0x13ac1378463086a) (w 0x91c308864706c6 0x1f4439b83ff0802 0xccc00f84d712e2 0x18c414982f30676))) (q (q (w 0x44c3fd8ad30562 0x20fc40c83bd0856 0x46008802b0402 0x974105821318ed) (w 0x7e19c8a4104c6 0x223c4638a7d060d 0xce430886130c06 0x7c52385908403)) (q (w 0x1f042f681130402 0x136c04c878f0fee 0x29a200fc02b0fd2 0x153a118c0e318d2) (w 0x118c325880f0d22 0x137c2b483fb098e 0x10dc564840107fe 0xe4c1d3827684bb)))) (q (q (q (w 0x203c231854f0956 0x97434b86951106 0xffc26d84df04c6 0x118a12ec4371592) (w 0x1864463888307f6 0x100412e83630c26 0x2b2419f834307fe 0x8c42a286ad11fe)) (q (w 0x1c943c284df086e 0x9763c087890a1a 0x4400f802b0f22 0x38c2138a7684df) (w 0xac661487c30a8a 0x219424f81e90afd 0x17242fe859b10b6 0xcec19a83330526))) (q (q (w 0x7a432083d283d3 0xd8c09d86108573 0x206a09dc2f301fa 0x7e40da81e706f6) (w 0x10cc1c985530802 0x7a415c8689086a 0xccc19a813b04c6 0x1dec14982f30676)) (q (w 0x136c04c82b10b62 0x1fac61487e10e8e 0x4400f802b0f86 0xb1c341413b84de) (w 0x12417484150152 0x35c04c88cf061e 0xbac376843109b6 0x101c1f587bb0b52))))))) (q (q (q (q (q (q (w 0x38c1fa8493082e 0x24c00381250a8a 0xbfc0d140078672 0x1dbc020821d138e) (w 0x167c4b4820111fe 0x44c21b8aa91116 0x702024c3390a1a 0x32bc09b86110922)) (q (w 0x14343dd876b05e6 0x93c02440d78672 0x4ec00380d70093 0x4400f802b0296) (w 0x289c074400784de 0xce428689690416 0x223c691401f8132 0x3a652080d78c22))) (q (q (w 0x1cd4066809f0129 0x38c0748263176e 0xbac18086d10902 0x167c3b6801f11e2) (w 0x136c3da84830132 0x1f343e7802b0f8e 0x25600880070f06 0x153c67e84a90749)) (q (w 0x180c463880f0ad6 0x28fc30886130c2a 0x7c21e843b012a 0x143426f87b50906) (w 0x443e783390f9a 0x1c3e384db0f06 0x289421540078056 0x1514024842a812b)))) (q (q (q (w 0xce404a83f501c6 0x342c015883f0a1a 0x1c008802b10ae 0x1e01580071032) (w 0x1c008c3c700c5 0x20fc3fb80498056 0x13c0a740958056 0x2cc057828d025e)) (q (w 0x6d42c5827708da 0x151447d80e2813f 0x145b040af83ea 0x14057877a800b) (w 0x1e440a585bf0bce 0x98c550400583ea 0xc04002861106c6 0x3e2002c1f50dba))) (q (q (w 0x6ec05080af8912 0x26ec3a48b1f015a 0x184410585bf187e 0x97c08083611512) (w 0x2b41dd40a18ab2 0x25c02280f90346 0x11608081290256 0x269c18e804f0345)) (q (w 0x1142db85bf0c06 0x81c24484690862 0x284131826d09f2 0xbfc36e85590d7a) (w 0x52c17582fb0602 0x1e4437d81010fc2 0x322022c09904be 0x66c2d68d2301ce))))) (q (q (q (q (w 0x9c41a08a6b0f86 0x5414b820b0082 0x223c4d38305063a 0xa7c30885bf0c06) (w 0xcec3bd804506be 0x1466686fb0202 0x1d1c26d80991902 0x52c02487910fd6)) (q (w 0x1600380950056 0x1bcc24481950051 0x1b5c0c98774802b 0x214463981f504be) (w 0xe3fd88570006 0xaac07185450c61 0xa642b81130a7a 0xc26b80150da9))) (q (q (w 0xd82001c857066e 0x1b540a0853101ae 0x31cc071805109ae 0xcec318825f0a8a) (w 0x10ac08980290006 0x1468588570ff6 0xe04a80070056 0x162df81631855)) (q (w 0x13dc0cd803b00dd 0x290413180f109f2 0x52c37c80050c22 0x30aa002c25f0db6) (w 0x13f4217401581d2 0x23544638d130ad6 0x170404f40298c0a 0x1aec13680290c26)))) (q (q (q (w 0x3c427b8197098e 0x1f04089801504c6 0x137c17c82fd000a 0x1de419c87430fba) (w 0x1604c86db0a0a 0x223c30189dd0f81 0x5630988c70c22 0x1f040898d071855)) (q (w 0x1451f86110b7e 0xc36d85050ef2 0x1fa426d80070f1e 0x16c66840058056) (w 0x15bc34c85c90b7a 0x131c24484690862 0x5454b826309ee 0x156437c86bb0202))) (q (q (w 0x1e3c19c800503ea 0x38a002c0070006 0x15a44c5843109ca 0x184c30a88c7101e) (w 0x38c5ba82c2802b 0x231c2b4843109ca 0x153c34486810b92 0xd8c13184f9094a)) (q (w 0x1b2411684c7002a 0x56286856318c2 0x1e0444c83b318ed 0x7d4373850d0d5a) (w 0x8b426387608053 0x540fa8ccd0052 0x143400385630296 0x7a00ac003000a)))))) (q (q (q (q (q (w 0x1b3c23481130862 0x1b5426d84f107da 0x2a1420b401f8602 0xce4286801f0053) (w 0xee1e184f0803f 0x184c463856d0862 0x10619c850d1482 0x2b41ed893d0979)) (q (w 0x17242ad845915d2 0xfb4263856b0d32 0x13c427b803b09f2 0xbac19c850d0ac6) (w 0x5400f804104c6 0x1401580070006 0xce400f81f50052 0xac002850d002a))) (q (q (w 0x31da002c003000e 0x1564298401581d2 0x135c21586d5002a 0x18c412f8c7300a2) (w 0x1fec41f82f30602 0x44c080844a802b 0xe940b48cfd0c86 0x203c2a784e10712)) (q (w 0x185423f83a10c06 0x23fc3b083c50c22 0xce400a8417147e 0x1441f850d10ae) (w 0xac003845b0006 0x1622083928007 0x1f1a003c1cd10c9 0x11e40a6401590c6)))) (q (q (q (w 0x1d9428c86110b7e 0xa61b98370803f 0x10604983771741 0x133443983911741) (w 0x1260fa85ce808b 0x16e17a814305c5 0xa4404280070b15 0x444086805b0182)) (q (w 0x16e51e8360800f 0xe3c5f2827f1579 0x2b3c1c5801f094e 0x26442b878f0006) (w 0x7e015878909b6 0xd7c4e38343000d 0x1b22003c6190bf6 0x38c11981f5067a))) (q (q (w 0x1c4e88883008e 0x1c943c28781094e 0x1e3c3c4838b0eca 0x1b9c0a4835e800f) (w 0x122037c791199a 0x38c28a82ad0b7e 0x1c3b2806f008e 0x1e3c42b838b0d5a)) (q (w 0xac001801f0f22 0x20ac59e40078f02 0x114c427401f871e 0x1f3402384a301c6) (w 0x44c3bc87430fba 0x7c37c80630f82 0x2641c58c81078e 0x1fa43fb883f09b6))))) (q (q (q (q (w 0xcc45828ac0803f 0x1262df8bb90c8e 0x2a0c54b805d08c5 0x15d422986130c92) (w 0xc023405d8872 0x2f9413f8c1a80df 0x21608984a7071e 0x1c84353805d0dc9)) (q (w 0x20ac603405d8ede 0x171c3b5805d071e 0x176266825705e6 0x146204ac3f51331) (w 0x17404a876d16fa 0x1c1c584cd010a 0x1bc0718acf0006 0x213c089804880bb))) (q (q (w 0x1dcc3dd87c7120e 0x17404c84db099a 0xac00180070716 0x21cc1ca83708093) (w 0x17626683c100c6 0x126001802b0092 0x38c25d81c50119 0x7c0a58819008e)) (q (w 0x44c01586310006 0x203c06e4063800e 0xab414f85c30662 0x8402380e3018a) (w 0x18c408982f300c6 0x7c1c580490856 0x7e0158003000e 0x30a402380a701c5)))) (q (q (q (w 0x1692024c38b0f86 0x1fc41c580490a2e 0xc00f87eb09ae 0x3144d0401f8056) (w 0x1bc071838b0ef2 0x158c00187c10622 0x26fa024c007003e 0xfd4179876b086e)) (q (w 0x1dac5e583e680c7 0x18e1fa80630826 0x1ed43b685c70bbd 0xc024838b00c6) (w 0x1bc0718007003e 0x18e00e86f88093 0x44c2c086db03ea 0x1be19c87c10ef2))) (q (q (w 0xbcc0fa801d0dc9 0xb743724085873e 0x184c1d880c503ea 0x52c0428a3f11be) (w 0x18442e886ce810b 0x1dac1dc8caf03ea 0x1bc02380e3010a 0x1c00f80030716)) (q (w 0x169c46f40498092 0x20fc1c5863105e6 0xc01580490856 0x3232001c01f000e) (w 0x2641408073088e 0x246c42e84db1032 0x584015814b184a 0x1e0018171006e))))))))) (q (q (q (q (q (q (q (q (w 0x52c16b85590be5 0xc0c2d086d6803f 0x1564265404982c2 0x264024806f8296) (w 0x1c00f84d709b6 0xc0b5802b0296 0x28841178be48007 0x14343e04007927e)) (q (w 0x1dea00fc5010f86 0x1263b6876b08ba 0x1b5a039c43f0a0d 0x3032042c4d7067a) (w 0x1b3a046c0c70e8a 0xfd45344097846a 0x1e2462c842c813f 0x27c39840a18f76))) (q (q (w 0x216432740b38c9e 0xa4c606801e8193 0x3362a08800803f 0x2a7206bc6330dd9) (w 0x1fdc17b85530922 0x19442fe86dd0fd6 0x1f0a06ec64b101e 0x2c4a073c6dd061a)) (q (w 0xa742a740cd819a 0x3a6149850d153a 0x3e600989a502b5 0x262080c1d70131) (w 0x904143410d83ba 0x4a653a8098824b 0x262095ca950131 0x25bc04c413795e6)))) (q (q (q (w 0x50e56680988277 0x2620a5c2410935 0x9040034163987e 0x5a612081a6800f) (w 0x2620c9c2a70131 0x25fc04c419595de 0x69e29f80988347 0x2620aac1550131)) (q (w 0xf5c04c41c195a6 0x77659a809883af 0x2620f4c5890131 0x9040f54207842e) (w 0x85e2ee809883d7 0x26210ec2410799 0x31bc04c422f99da 0x93e32c80988467))) (q (q (w 0x262136c29b0131 0x77c04c407980f2 0x9be284809883bf 0x262036c06d0131) (w 0x78404c406780ce 0x9de1b2809883c3 0x311213fcc710131 0xf2404c42818482)) (q (w 0x7fe0ff8098850f 0x26212fc25f0131 0x5fc04c416d82da 0xa365b2809882ff) (w 0x26211fc241047d 0x8e404c40138026 0x90612b80988473 0x262123c2470131))))) (q (q (q (q (w 0x3e404c425786b6 0x3e601b84a08133 0xe8a14bc9151535 0x301214dc473181a) (w 0x4540da429d8006 0xacc0e981cd066a 0x4dc54e8319063e 0x18445f285e70c06)) (q (w 0x904385885d0a32 0xa4c266870f0dfa 0xef40a584c50416 0x323c38987190e0a) (w 0xa7426682d90006 0xe3c57b84f6836b 0x133438683a910ba 0xe3c09b8be483a7))) (q (q (w 0x31b421c8574826f 0x184c26d81370dbe 0x1c1438581d30a32 0x1c6414e81b50e1a) (w 0x3e209bc0030e26 0x1c2c4b988ff04f6 0x6d648a871b0672 0xb6464781370e0a)) (q (w 0x1c220e9c0030e32 0xa7e19c8513008e 0x9e467a844703c9 0x58442e84db02fe) (w 0x25cc44686c1053e 0xce438987190e1a 0xc38a87050e36 0x1c4c09b84d703a6)))) (q (q (q (w 0x9a09bc00305b2 0x2b745d4862d010a 0xcec1af80ff0c22 0x23b20e9c2f305b2) (w 0x18441b18263004a 0x45c0e680b083cb 0x179c123886516c2 0x3c0e9833503ca)) (q (w 0xbcc26b808918e6 0xcea007c2050526 0x57c0c380ff0d4a 0x9c40080d510f6) (w 0x3c3f281c512e2 0xb6442b88190856 0x12c2007c2f3026e 0x2c640c801310b2))) (q (q (w 0x3c08bc161040a 0x61c01f41cd826e 0x7360e6883e807f 0x30742b2839708c1) (w 0x220c5f2803f19e2 0x7963c085190c32 0x67c21680d5179d 0x1e040f28c2d0132)) (q (w 0x223c26682410f06 0xdc49f85190c22 0x7341de814b075e 0x91a06ac2d9026e) (w 0x3541498b6117a2 0xbcc28c86110bce 0x52c16c83af006e 0x35609b81cd077a)))))) (q (q (q (q (q (w 0x57c12a812d0df1 0x1f344fd87c102ba 0x82c26680d50f1e 0x7341de83af127e) (w 0x9a06ac2d9026e 0xb640e2812d808e 0xfc4d28ba88297 0x1ef407686d7033f)) (q (w 0x31cc023802718ce 0x35440c814b0112 0x35609b82d905e6 0x4dc06a81610161) (w 0x2c6022883f040a 0x356009885902f5 0x21645fe8bab0255 0x5840c18083045e))) (q (q (w 0x1fc4209842a8297 0x215c17981c507ea 0x2c40078047004e 0x4dc08b881905b2) (w 0xe9c1c9400f907e 0x1af428784650aa6 0xfc2018c43183e 0xcd419986470cfe)) (q (w 0x3fc19d8247199a 0xbcc16c80e102be 0x3863c882930e8e 0x23842888bd10675) (w 0x2b020e6c2f30df6 0x37405c84b30816 0x109c0e6803f0dba 0xbcc16c80e1004e)))) (q (q (q (w 0x2eea06ec7eb0f22 0x1f0a070c8e111e2 0x38401f86dd01da 0x3740238027084e) (w 0x4dc17980b10f22 0x3b43c040dd85b2 0x894373803f0d92 0x97402380270efe)) (q (w 0xb6409b82f3001e 0x255c3dd40e181ba 0x25a076c50d01d2 0x23c43dd803f0922) (w 0xfd45dd8c010826 0x203c0768047004e 0x18542f388f5118e 0x32bc19c86110c26))) (q (q (w 0x4dc16c80dd01c2 0x1eea04bc2f30162 0x3b448383f50826 0x23d4463880f09b6) (w 0x184430986150bce 0x256c4848caf0672 0x25e17980b1012e 0xfc47881450ae9)) (q (w 0x200a06ec7b50f06 0x26ac070c2350922 0x11c01380dd0da2 0x23d440784db01d2) (w 0x184430986150bce 0x1f1c3e78caf0672 0xb6417980970f06 0x78a04bc0b1026e))))) (q (q (q (q (w 0x136c0c0809d10b2 0x60c0418161001a 0x4dc00780970296 0x1cd45d586b081bb) (w 0x3b60b08859045e 0x56c47680250365 0x5ec07a841d04f2 0x1f1c26d816101da)) (q (w 0x3c09b809701ba 0x11c07f8590804b 0xd7c308860302be 0x25e4fd87f70672) (w 0x16ec441809b08c5 0x30842c880fb0c12 0x57c01f80ff0df2 0xce43ee8743124a))) (q (q (w 0x25c49689fb0fee 0x1f34007814b004e 0xb6409b80b10f1e 0x3084137409b804a) (w 0x26c0af803f01fe 0x9c4fd8097125a 0x2c43fb878f0672 0x3c01287cd0296)) (q (w 0xb204bc2d9026e 0xe7401f83a50386 0x15bc1c183ef161e 0x1f0418881730412) (w 0x186430188c71106 0x1f341af86110c26 0x322016c7f70672 0x340c108409b90a6)))) (q (q (q (w 0x118c30983a71482 0x1f040e1807f0aea 0x308404d818d0d76 0x1d0c3e6803f0df2) (w 0x9ba03fc7f70fba 0x1fc01f8c210386 0xb449682ef05da 0x137c09b814b012e)) (q (w 0x1e3c19c87cd001e 0x136c01280b10fee 0x11a2007c0250fd2 0x133402e8021081a) (w 0xb63898827004b 0x7f42b784c7143d 0x1c6c24484690862 0x1b045b880e080ff))) (q (q (w 0x3a4023802700fe 0x179c47a88c7101e 0x184430986150e2a 0x1c6c19c8caf09ae) (w 0x1c4c382800f005a 0xb616c8003191e 0x3c40fa82790605 0x208438a807f83b2)) (q (w 0xc007802d02c2 0xb6001871309b6 0x25e007802510ad 0x62c2aa81f500c9) (w 0x18b404240659a02 0x19ac0e98611120a 0x31cc5a486f510a2 0x1d417984d70112))))))) (q (q (q (q (q (q (w 0x82c23382348137 0x316419d831d120e 0x172c30885e70c06 0x26c36a8b4911c6) (w 0x3c04b802500ea 0x76c0f54097805a 0x3c04b8021040a 0x8c0094097805a)) (q (w 0x4e102818b04c2 0x1bcc62c843f0ae9 0x3a4023409b8fd6 0x135c04287f1004e) (w 0x10ac04c818f0136 0x179c31688f5101e 0x172c30886130c2a 0x215c1798013199a))) (q (q (w 0x4b2042c2d9040a 0x3334626833d126a 0x9c40c7818b0d92 0x1844309862d118e) (w 0x1e440ef826306c6 0x9c204dc2f305b2 0xcf401340b18316 0xb640e686dd008e)) (q (w 0x1afc5bb86ce8193 0x9c019833d0416 0x37616c80470ae6 0x3742cf80e918b1) (w 0xbcc16c81df19e2 0x184447a862d0bce 0x3242e58615101e 0x18443168271031e)))) (q (q (q (w 0x26c0588ccd0b96 0x3c0168097010a 0x10c430589988137 0x62c238846f07da) (w 0x1eec21f80a08193 0x223c46380c90de6 0xce465786110c26 0x136c3c487eb05e6)) (q (w 0x3c04b80850136 0x584138402d805a 0xb6007802d010b 0x940074097907e) (w 0x18c3e04025812e 0x1fdc04282710316 0x1c643c7800f004a 0x3e04b802d0006))) (q (q (w 0x532012c823117d 0x208c3dd88dd0456 0x3c29b8027018a 0x4168402d85b2) (w 0x215c062802d09ae 0xb640078537004e 0xb40fd800e805b 0x135c25c402d980a)) (q (w 0xb60168063984a 0x25e2988c5901f5 0xfc04c86a5031a 0x215c007802d03f6) (w 0xbc43d3409b89ae 0x26c36a8af90143 0x14dc01381fb09ae 0x26e42b82d9001e))))) (q (q (q (q (w 0x67c36b894f0141 0x215c04d808918e6 0xb429b802703f6 0xb408b82d9001e) (w 0x121c234402d840a 0x86016800f0042 0x3c2a48025123d 0x1612012cc050526)) (q (w 0x9426b87f10672 0x9660288570042 0x208c21b89db01f5 0x2bac19c84d70856) (w 0x206460280250002 0x1752012c8570042 0x10dc4ed875b09c6 0xb626b87eb0672))) (q (q (w 0x2b430188fd02bd 0xce451f89330c22 0xfc0918ba88137 0x31cc04d82f10dae) (w 0x10ac01687f10112 0x8442b80251032 0x45c0318025840a 0xc1c3f54025804a)) (q (w 0x1704000860509ae 0xa4c010814d138a 0x13ba000c42b0226 0x3014000802d818a) (w 0x642b800f05b2 0x1bd2031c4d7012d 0x64403187f100e6 0x10ac66680990766)))) (q (q (q (w 0x8429b80270026 0x416c800f004a 0xeda000c8570526 0x3c000801382c2) (w 0x62c1db4001804a 0x610280008043 0x7ea012c19108e9 0x782000c00f0002)) (q (w 0x14dc007406385e2 0x2665308370812f 0x33ec02582d5028d 0x2a425a806d08aa) (w 0xf9455e830b0132 0x30d42c188b901fe 0x2dc21b83b307da 0x1e443c181bd0f02))) (q (q (w 0x3c00083bd0ae2 0x9c062878909b6 0x12e382809705b2 0x1b61d286031881) (w 0x1f0c61483b309b9 0x10644f740998e36 0xdac37686cf0156 0xbac28282930e5a)) (q (w 0xb6401380c51266 0x213444a83068143 0xb6401382930142 0x2a611e89ee8143) (w 0x2ae26284c70b39 0xc64304863f0851 0xecc064c0ab0416 0x1c34380870b0672)))))) (q (q (q (q (q (w 0xa4c1de85710142 0x7ba050c2d9004e 0x120c00b872f0f6e 0x25cc08781130216) (w 0x29043ad80fb0c22 0x2ab413184c70672 0x2841b883b50702 0x12c14985710132)) (q (w 0x25c013800f0002 0x55c13f401785b2 0x10641d8881c8097 0x2aa04bc02707da) (w 0x26941bf40a18416 0x2ea4065812a81bb 0x32e01f80dd02be 0x1b2461a80b9016d))) (q (q (w 0x2de3c182d9004e 0x333455684c10155 0x10dc05b803f0196 0x1e0c3c887810766) (w 0x41de8571002e 0xb640078537004e 0xbc405c8692816f 0x32e07386dd0c6a)) (q (w 0x333437d8b310509 0x1f0c1d980cb007e 0x2a206ec2930f9e 0x4a404584c1155a) (w 0x2a940af89a50246 0x26c558803f0832 0x9c05b80dd0096 0x15c400b82d90a6e)))) (q (q (q (w 0x322054c00f0002 0x3261d984370672 0x1bbc04d803f1515 0x2a41d980730192) (w 0x9c05b829301ba 0x15c400b82d90a6e 0x5e000800f077a 0x131c2cd8c631091)) (q (w 0x2374214859d0c82 0xce43dd8549123e 0x1eec14984370f12 0x136c3c487c70fd6) (w 0x3c0008571002e 0x217200bc00f03f6 0x2a611c816101aa 0x1f4c3108031164d))) (q (q (w 0x6040418071013a 0x3426d8183146a 0x3c054840902c2 0x2e2400b82d90002) (w 0xb6400080170152 0x18c31a83e8801b 0x129c0fa86c90ae6 0x1e0406283b31172)) (q (w 0x9c21883e50e0a 0x156a00bc2d90a6e 0x9f430480c50b32 0xc66368ae912ce) (w 0x13cc556813117cd 0x5c04c83390062 0x15c416c8537004e 0x11a421883b702c2))))) (q (q (q (q (w 0x3c000800d090e 0x8c4d2815e802f 0x8c29b837e8047 0x15c400b802115d2) (w 0x34007848708d2 0x5e00781fb0002 0x15c4484899d12b5 0xc600b800f0002)) (q (w 0x252a031c41f17ad 0x1b5407d82f10492 0x242403184db18b2 0x15c40188021199a) (w 0x40068013002e 0x600781fb001e 0x24ca006c18d045d 0x562007c2f10172))) (q (q (w 0xfd42764017815a 0x1f02010c7190e1a 0x36411040318736 0x2b45b085fb13a2) (w 0x624044811902be 0xe7c589816d0256 0xdf416c8027007e 0xc601887b480c7)) (q (w 0x148419b84eb01f5 0xe1463386f90386 0xb6401380310766 0x297c0e286f880e3) (w 0xc41d980710506 0x159a018c2d9004e 0xc43e686ef028a 0x1ac013802100c6)))) (q (q (q (w 0x150416c80010056 0x150400040218002 0x2dc41d88bb08063 0x1c64013845103ea) (w 0xa5c47b8cae80c7 0x1c2c1d980630e36 0x18e38c82d9004e 0x18c63685670dbd)) (q (w 0xac38c8bc50e0a 0xb6401880210002 0x1ae0c5816c80c7 0x103c13a86151961) (w 0x1b240c880b90d52 0x9c03a816d1892 0x18c3c582d90062 0x2d62038c0010042))) (q (q (w 0x2e40bb40838ed2 0x159a04cc6cf0dda 0x2e40af86bf01fe 0x27445ac409d815a) (w 0x2d8428885fb0d7e 0x26603a8099013a 0x1d428880b90db5 0x1ae03580990df2)) (q (w 0x1c403580751259 0x9c010800100c6 0xb3a010c2d90062 0x18e5fa85b90a96) (w 0x33c03180ff10f1 0xc7a031c0f902c2 0x7243028655022a 0x82c54e825b0bee)))))))) (q (q (q (q (q (w 0x18c4768b8f0396 0xecc14980ad018e 0x6d438c406381f2 0x1c2c208806300d7) (w 0x32b438683f500fa 0x3e4245885d1236 0xb6438c8bc50042 0x401586fd0e0a)) (q (w 0x9ec33880f280c7 0x1c6438d82970672 0x1c422884be80e3 0x1c645e280f90e16) (w 0x1c1403181d905b2 0x18e01080010056 0x320a038c4891a01 0x1f6244814102f2))) (q (q (w 0x584000816d00c5 0x25401340218042 0x252031c4cd0a82 0xfd420b871b099a) (w 0xb6438c8bc507f2 0x34c24740998e1a 0x1e434440a98146 0x1c6c48a83390aa2)) (q (w 0x5fc1fa82790152 0x1c3404c80f910ba 0x1e616c8719178a 0x28c228828d091d) (w 0x10141d0806c8133 0x1d8447f8611078a 0x24546578339082e 0x7d436080990e36)))) (q (q (q (w 0x1b6149871909be 0x178409a81b11705 0x6404cc12f0bb2 0x4142f3860310ca) (w 0x144419d8611020e 0x1b436f83370cd6 0xa4c37e87190916 0xc0c0d18c4680db)) (q (w 0x312a05bc03702c2 0x58405b81f5057e 0x2f14382807900da 0x401582d90e32) (w 0xb64031406d8042 0x23e442c889e80c7 0x10dc3c04079830e 0x1e0c03c838d016f))) (q (q (w 0x9c05b8bbe80f3 0x1ab43c7878300f2 0x1114373407985b2 0x1e442868079199a) (w 0x1e0c3c786ad00c6 0x1e6010800105b2 0x18c12b8375092d 0x2eac44e40c985e6)) (q (w 0x105c065818710b2 0x32e179829307ea 0x32bc067c97b082d 0x150401380cb0f9e) (w 0xbcc14982d90192 0x31c05f80988193 0x180c19b85110636 0x9c39986ef0bce))))) (q (q (q (q (w 0x14642a080630c22 0xbcc149848b05b2 0x64040809880c7 0x2a745b0831b0342) (w 0xcec30885e70c06 0x18c66680198b96 0x424582f30192 0x1b403c82930042)) (q (w 0x2cf41ba83ce80c7 0x1fda040c0a3051a 0x20c432740998136 0x24b40c388591492) (w 0x752040c0810132 0x180c47a831b02ca 0x144430880c7017e 0x26619b829306be))) (q (q (w 0x1f040e18b5711b1 0x2cf448f8a070862 0xcdc24580a3051a 0x20bc18440c78df2) (w 0xada064c89b08c6 0xe9c1d585d3014a 0x24b400686bb0192 0x31c3fb8c210136)) (q (w 0x1f743e680810df2 0x4245807900c6 0x18e036802109be 0x10740ad81950365) (w 0x52c076817b04f2 0x3407a407982c2 0x403180790d62 0x1e02006c06d0042)))) (q (q (q (w 0x1b24013850d16ba 0x1940fa85550f22 0x1b401082d90316 0x25b2031c78f001a) (w 0x11c40c787811892 0x15041e38611004e 0x8400082d90a32 0x1e63c7800d00da)) (q (w 0xfb464185411891 0x1e4427382990862 0x18c3738079199a 0x416c878f0d5a) (w 0x20a031c00d00da 0x1e62f187c30172 0x167c49980ff002d 0x1b6a00bc18b00f2))) (w 0x9c00b87f7001e 0x1940fa8555073e 0xbc2d90316 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15436562487),(1,16644522015),(2,20771641865699894035115444214281109538),(3,1139543212044009519),(4,123157584338977),(5,98967590600851),(6,9150593969138767945774),(7,37783175005939721771941913),(8,139104396034273),(9,16711950369),(10,8892366527523834789912),(11,5030634336812493943498117787082784),(12,20106906165909176598248663754465460256),(13,15975051516713879273479),(14,8891893643513163939869),(15,916151800547920153462352338999),(16,9150666026732805873710),(17,102265252970631),(18,1135030811827077265),(19,14362787926),(20,1761492),(21,136354945515551),(22,1121496366464622615),(24,14429929527),(25,11409866798),(26,12214255649),(27,1761313),(29,596755109130037024306250604576),(30,127004264112161),(31,87421711753262),(32,74962293209726505014206561),(34,139104865886438),(35,1761394),(36,41875225577621002097836438127611469846),(37,16174653486),(40,1080987615492989040),(42,14942074387581001416719),(45,1000352269497775491762478137376),(46,1139543212312764530),(47,26296350433631399628234766),(48,87971601784979),(49,74960263522848275461160992),(51,8264983605016703279134),(52,139104396034231),(53,5111781306085382082943979790721054),(54,9150422816959765078062),(55,123705326051359),(56,1139534411454455961),(57,4612095891077415190557),(58,15100797081),(60,41875245798136325122962797980685893687),(61,8855450552165678194712),(62,76472859841616577525866529),(63,8892344041415696039969),(66,1843233),(67,14564114486),(68,131952066846832),(70,503637012764459445047401273813714778341386),(71,1292596321081548826),(72,1441182120482643985),(73,1035928528602734689),(74,72846488039973085749116960),(75,41376623181582847725237309170883715104),(76,1382809556954742145844815653869781210607386653),(78,26421570848493718826491229756203466775),(79,37783396492990288990232608),(80,68308920908626174759370795),(81,139104395567159),(83,2810231492345568855069737275295586033913290778),(84,626470505923932237131120123934),(85,68310581264212146682216508),(87,8301863579623441465480),(88,15100797085),(89,614062390222254975250852405280),(91,837738256677969978),(102,1117015863091576921),(103,53337808931686455193443410808014258208),(107,386272052453435296207021015068),(113,14362820694),(114,1139532211961094177),(115,846827154806204537658933960759),(117,123707273224246),(119,56520492052684558169276447),(122,123155772538913),(123,1008908581716049953),(124,704545),(126,2066251526631850197006),(128,100616656707630),(132,12550619182),(134,100616522227758),(146,797231703320035375),(148,1035927981262946350),(149,9798991918),(150,12214747222),(151,1823976541990764550),(153,963874235381686358),(156,123708548259985),(157,11611193390),(158,129757540212782),(159,1540294300586926102),(161,101716235460654),(162,1008892084880891931),(164,1445724205969809434),(170,100066228879406),(177,1085468126920122414),(180,467997858884264295008499187759),(183,139103321718941),(186,86445095576572960602062879),(194,1035951069261586465),(201,842273745968087086),(206,1892466),(210,203417369329699),(211,98967590600750),(212,1346594981489491974),(213,11476811910),(214,12013682822),(215,15234908294),(219,11342594182),(220,11611029638),(221,12147900550),(224,139103388934190),(227,1008893187748577313),(228,23757373539),(232,8486511180284925698087),(235,1139543212044017710),(236,10604478497),(238,100615985487918),(241,126453636186159),(244,1085466478256726062),(245,1139543211641012271),(246,8782565638935489725668479102959648),(250,15100780697),(251,117660295028871),(252,1824012830304206920),(253,2039922),(255,460569009612011408488095957038),(256,794795288396265130347641397279),(257,9150666024529219026975),(258,16108011567),(259,12550660142),(260,12987070831177367224352),(262,6369444173129812637842476311650351),(263,1342104577746755594),(265,284754017687187867269845041178),(267,134702725242926),(268,9335174030106943537182),(270,9335169526505436766255),(271,190769294344224),(273,8855256894083166822423),(275,7870515857365382719099762496520224),(276,846818694612989601184194691127),(278,8892393559568301883424),(280,41210611658978166511151806683384594464),(281,1135039062660833326),(282,11437526309087280939033),(283,37783396492984790827851801),(284,132503366148142),(287,5132063720829256202810744724414511),(289,856729466342246424166632407071),(295,1085497817961938990),(300,34759975013185410209931293),(301,284755831075917288663650066470),(303,123707340152878),(304,123705729720470),(309,131951059410991),(310,1116995523334570030),(312,1843360),(313,9150666050926625734753),(315,1035930730847322158),(318,8892344074953620176926),(320,16107626543),(323,6490762300004344943084806745620510),(326,1139543212379414574),(328,14351814606019314769930),(330,127243907144467899847467030),(333,111834161732482401504288823),(334,1117024664419778718),(336,9150620989089882620001),(338,102816485367922),(340,1139543212379570333),(343,6936818044912748806259),(346,71946777681972486200700469567958466566),(349,8301935639966459764766),(350,1116979579207491614),(352,102816283836462),(354,102816753819818),(385,86871620321313),(392,1135043460572577885),(393,1441182670238515217),(395,8891875626915362766873),(397,1414163272303001611),(400,1751918947952836614),(402,126454038126616),(405,846779546565034118),(413,36574249064727902658232346),(419,2515266397298923014271456770277404),(422,127005807804470),(425,792358098851404556305003642912),(426,9150625515231645474874),(427,127004197191710),(435,64987621918987124745617555),(436,14942272545964605792262),(440,1736904),(450,1040433776624935001),(453,1499250),(455,1139543209023873138),(457,299613227610234533879222730786),(463,136351656902713),(465,15504007282),(471,1117019165787865203),(475,16711950496),(478,15436898419),(483,16980517081),(488,1035907085977919535),(490,1139540460647653546),(497,792357796619945124310748626976),(498,136905372278830),(504,4237311745521495003116912528462460427499331618),(516,1035951070201110561),(519,127248592617462622073577494),(523,37783396492985339040170016),(524,16711884953),(525,15503679534),(526,132502560841774),(528,1860055372091056154),(529,131953543487632),(530,1139547057717354611),(531,9298276029016866521177),(533,16108011610),(548,9298239943588489093232),(550,76170812840636254261600278),(559,12987070831177367224400),(570,138553565905052),(571,8855473106450786295841),(578,139103322177736),(579,16711950553),(580,15101272217),(582,309515236545922659105659748386),(590,6899902032168378056819),(598,15053047625036465766440),(599,12550799406),(609,842258351462817825),(613,86871082541087),(617,6899893026069574566044),(618,98967590625448),(622,3210102794233623863322),(627,37783396492987537794793501),(632,72842392862798617900441632),(637,118208171557011),(641,13651113095329869389874),(648,34758794281953104350126102),(652,11807055750379109539872),(653,123705729687699),(654,1135030262003892257),(655,1117015858930720855),(657,1950127361886519325),(658,139104932995288),(659,10671571079),(662,856729468851143229779579912251),(663,138548934877277),(664,126453501796401),(670,299616249482075199291347124249),(675,9150598470542459920441),(684,15100747921),(696,16980582641),(699,247724370334834713),(709,14315123789751604543522),(711,37783396492986990186684445),(713,15089887040847405711394),(714,6040068127),(715,3481903),(717,3547451),(721,3318025),(724,614064203278897957975494197280),(725,123708481200285),(727,2821381867769788570091543813700969894955663392),(735,3383583),(739,1117015865104793657),(740,3547423),(741,1441218405239021600),(742,86869069389854),(747,1441182120080048145),(749,3187043),(754,3383599),(755,3383607),(761,1035914785915191329),(764,3449143),(766,3547447),(769,3383611),(771,8892371074009516892305),(774,131953878057007),(781,3547457),(784,126453636186214),(787,4381495706021261461097490666356870),(790,3383639),(792,131956831862838),(793,34760196396652087829258272),(799,3514715),(807,136349240836216),(823,3416435),(829,2535600811265774694443111556579345),(834,9298001285247925452954),(837,27808651527870649867649038),(845,1080987066475348001),(850,8855473085559930855483),(854,1116994974383554617),(856,123155772473377),(896,1134993974026280990),(915,10671570977),(916,15089999657227509891106),(922,123155101302880),(932,1135006073687965820),(939,57128644878783260614418486),(940,37782510941183409924735008),(941,4612172457768638611488),(942,824246153520504977),(944,4612208495361817772064),(1001,1035926881885814886),(1031,3449209),(1036,131956832206944),(1044,3579082731499056414752),(1045,16980517033),(1050,4464634531776756580384),(1051,247724369865023502),(1059,36573585103536239560409119),(1060,16712040618),(1061,11179118752074287013902),(1067,131956831895610),(1070,123155906691105),(1071,123705729663121),(1074,1396182408629731366),(1075,123709823361169),(1076,1441220604195176496),(1079,136354877866031),(1086,117657543163990),(1089,3514721),(1092,16926990828139693249576974),(1095,3383643),(1096,247725469376651278),(1099,707150362641645626),(1100,4612208486017445126173),(1102,138548264091772),(1107,3579082729847909646368),(1111,2629943),(1112,1445686270402805782),(1115,3449175),(1121,9150593984536427307062),(1122,12550758446),(1123,3416445),(1125,9335169526511208825020),(1130,3416411),(1132,12765664863547799822362),(1134,1035891143059628115),(1139,126456051449903),(1140,2066251526631850164238),(1143,414381199336292374),(1144,138553498763357),(1146,3383667),(1147,3039553),(1151,4612208486565724749856),(1152,3210102794233623863310),(1156,126456319918127),(1157,10551929453568162258958),(1159,1445724206372970522),(1162,9298275992726473170974),(1163,16175169585),(1167,8053899350),(1168,16710942806),(1172,13651153631026661179442),(1174,136349642858551),(1177,37783174879837282938126358),(1181,131956428505135),(1183,139104396001450),(1184,1666466560019808306),(1190,139104597450972),(1193,2040035),(1205,132506990731465),(1206,1860049874130239575),(1222,113643639274792352479641625),(1224,69519064447542895225200662),(1225,123705729695889),(1228,8892393559566422835232),(1229,6715263390866586460175),(1234,102265051635847),(1243,134702725243050),(1246,1558314197057232922),(1254,14315123789751940145186),(1255,4611951757196500664346),(1263,309521584070549423607439925273),(1268,37783396492986987569217565),(1269,1139544860908806301),(1270,10671538209),(1271,69521204585161303841251476),(1274,1135039062660849834),(1276,15201202550773159034905),(1278,12618117929806504124441),(1279,103674724075314193145200672),(1282,227055057428562),(1283,139104395952309),(1285,3579082729847909646365),(1287,102815948292142),(1293,1035914782559707169),(1295,16175169737),(1306,136905372278929),(1307,2213820975621899239441),(1308,87421711761553),(1309,85772108693537),(1311,1441220604195176480),(1312,1441220604195110944),(1317,102816485294234),(1319,132506319282349),(1322,227055325896786),(1326,139104395993248),(1330,123160135016604),(1332,37783175050993312446734368),(1335,1558308699096408090),(1339,517963990832963610),(1345,10551947455322220896270),(1350,1135011021960085660),(1351,1135011021960126620),(1352,2029358041783033077782),(1364,2535585955985303143781221217329166),(1365,126458401570950),(1368,83568923975735),(1371,1135030815652741275),(1376,12987052816778924843040),(1379,102815008759955),(1380,36574286124867380446691360),(1381,8264857502583775559738),(1396,138553297805468),(1404,8486511163792654278743),(1405,1139547610761617589),(1406,139104597450940),(1408,139104597450813),(1409,131951998918686),(1411,517964540790104086),(1416,87421443252359),(1417,1117015867252736089),(1428,1013410532143898771),(1430,824246703410618515),(1432,1134992876326314011),(1433,1013410532143874201),(1438,1116991675178483832),(1441,846779544954421395),(1442,86871888846999),(1449,846779545692651676),(1450,9150548930945954291766),(1452,103367622207080622914215958),(1454,36574286205931623916429337),(1456,11437499272096421175318),(1457,810742502202212376),(1464,9150296712869919252510),(1469,11437373169657520111647),(1479,11812552750),(1480,11409891374),(1484,1121499673859096746),(1485,96723215973965194959642656),(1486,102815075917981),(1488,1117025214578606280),(1489,1134986277444886544),(1491,102815008792721),(1502,7651336278),(1513,26296202859678810354483231),(1515,123709554942105),(1519,86871888846983),(1531,132506654679185),(1532,8264983604474263158880),(1533,126454440779806),(1537,6973711525362110013470),(1538,131956831666206),(1539,9150404814659709632569),(1542,111829881506892948957519927),(1563,100616052662407),(1564,87421711753363),(1573,86871888756769),(1576,9150598489787470184600),(1577,1117016417008615576),(1581,102816619585670),(1587,9150666047630171045977),(1594,842260551761551505),(1598,905311496300535948),(1604,8855279415932480438384),(1607,1116992773749678110),(1608,1117015862554853409),(1609,12765561280206010277919),(1614,86871888822305),(1620,1117024661197946937),(1622,123155906789409),(1624,11807033199947459985440),(1628,118208171548817),(1631,1117015863494377505),(1634,157785757728790),(1638,138550948626493),(1644,824246153520488583),(1655,9335137963375833579550),(1656,132503030800430),(1661,9187577554574280925337),(1664,1139534415279677597),(1668,1441254688854229024),(1677,916113412467674390415538610231),(1682,1135033560404377661),(1683,100617126207534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18442f3809d16c1 0x11c40c785470a32 0xb642a083c7004e 0xbcc00c4065802e) (w 0x42458065199a 0x3403180170526 0x26200cc02100da 0x9c23882b30a8e)) (q (w 0xa342a083c7167a 0x122c16c85630146 0xecc48f40658e86 0x1943fb87c100e6) (w 0xa4c00b80190df2 0x84000848b00c6 0x34042800d00da 0x184200bc60d001b))) (q (q (w 0x92412d4019940a 0xccc4e685db0392 0xecc00c85cb06c6 0x1ef400cc2f30916) (w 0x1f54018802718ce 0x3416c84d90e76 0x1fba010c0170002 0x34010803189b2)) (q (w 0x27fc5ac87bc8043 0x1c41f686d70446 0x88a031c4511a02 0x18c37a851100ea) (w 0x18e26c82f305b2 0x18c3f880cf07c5 0xbcc26c8541004e 0xac0068b0305b2)))) (q (q (q (w 0x8400b82930002 0x1f2010c00d0062 0xf449d406380e2 0x4015800d1606) (w 0x39423740658042 0x21a2031c16100c6 0x186c2fe859b041a 0x140c3de406d8672)) (q (w 0x1fc4224806d0cea 0x5c14984d900c6 0x3458182f300ca 0x8407c80010056) (w 0x1e0200bc00d0062 0x8600385410b5e 0x1e4428680b71591 0x1ab43c183550042))) (q (q (w 0x2c0418c40218f1e 0x2194280824d0a16 0x18442f3860311ea 0x14b2018c2930a32) (w 0x19cc30d863f06a6 0x1f041d98c0d0cea 0x11cc0188541004e 0x3400b8021000e)) (q (w 0x1f0a031c2d90002 0x1d1c3f084270032 0x24a200cc2d9004e 0x24cc03683e10cea) (w 0x15040138019082e 0xa4c00082d905e6 0xc6c0464019801a 0x184405f86750c06))))) (q (q (q (q (w 0xa4c51f893300da 0x13243ad40658672 0x176c0fc8593139a 0x118a038c6550cae) (w 0x1a3c520807d87e2 0x19cc47a861b1106 0x1c40e4801f0cea 0xfcc03282ef05da)) (q (w 0x1f04188863307de 0x1f343fb8541004e 0x18c00c87430fba 0x424582d90042) (w 0x87200cc00d002e 0x1b2200fca5d0322 0x7c3c8823700ea 0x150401387810766))) (q (q (w 0x401582d90e0a 0x8600b8019001a 0xc600384730061 0x1e46668b310675) (w 0x10c447f406385e6 0x18c28683390076 0x840188541004e 0x3400082d905e6)) (q (w 0x1be2010c019002e 0x3c03986db03ea 0x9c3e087f70766 0x1c641498541003e) (w 0xb6400c80210f1e 0x5c00680010056 0x3dc01e8782801f 0x21745fb80a88033)))) (q (q (q (w 0xcc415481448043 0x924126835d063e 0x171c3da829304b6 0xa6c33a861b0b36) (w 0x11cc010803d0f6a 0x6407c800d000e 0x40158017001e 0x346c3da401785b2)) (q (w 0xf43e7806d0cea 0x5c07c82f300d6 0xac007800d0032 0xf43e6400d8002) (w 0x4015800d0e32 0x25b433f400d801e 0x3200cc551002f 0x36007816104e2))) (q (q (w 0x191c347807d06c1 0x340ce400f8c22 0x14d4000400d8002 0x136434d4001801a) (w 0x860018914801b 0xa015c19702dd 0x1ca425640318a6a 0x26941398818807b)) (q (w 0x196000863080c7 0x349c09d842303fd 0x62408c812b021a 0x57c031815f02ba) (w 0xc602806503ba 0x42a1870280c7 0x1b6031800300d7 0x1b42a1800102a9)))))) (q (q (q (q (q (w 0x19429c806380c6 0x572031c0630a6a 0x150c01a406d83ba 0x19429c829c80e3) (w 0x29bc298821e80e7 0x1514071812b00a2 0x97c42b842b0d4a 0x3fc031885f04c2)) (q (w 0x1cc03281dd02be 0xa72028c0650716 0x58401a806d0026 0x146031800100a2) (w 0x402880310e05 0x1442a1800102aa 0x1c0c29b80028063 0x1a3c11340518002))) (q (q (w 0x324c1008321111e 0x10dc05e80c3009e 0x1dac0248aa90766 0x1dbc390805101c6) (w 0x1dec19c82390d4e 0xc438180030ae2 0x7ec000876d0eca 0x12600087030006)) (q (w 0x1dec3b2801d0ed5 0x1c0c00186e50ae2 0x402480eb0062 0x10200ec00102aa) (w 0x1c2a020c719099a 0xfd4020871b14d2 0x74018854501c6 0x2ba2020c0030e32)))) (q (q (q (w 0x9f447f82bd03ea 0x8419c803b0862 0x10438680690e36 0xc400187190e0a) (w 0x14e400e4021803a 0x11401840218042 0x1e0411887908083 0x163c37740498f06)) (q (w 0x13e3e687cf0f6a 0x1f041d980a10425 0x23c402780930fee 0x3fc0958119199a) (w 0x12407181dd02be 0x7402083bd0042 0x273c53b87c2809f 0x98c01f820b1626))) (q (q (w 0x43469389a50066 0x3fc0718049009e 0x840ee815f0082 0xce00e8545003a) (w 0x2aac1bf836b156d 0x57c019825f0a8a 0x104010801d03ba 0x741c5801d0a72)) (q (w 0x1c3200ec01d0a86 0x1c6403f80090126 0xd4018816100da 0x150c0018001003a) (w 0x14e4000801d006a 0x26000801d006a 0x2fec004401d840a 0x447340218006))))) (q (q (q (q (w 0xc0436a40318012 0xfb42188bd711fe 0xce428684f10076 0x1f1c1c5801f0fd6) (w 0x136c3c487e90126 0x84018801d0012 0xee48480088067 0xfe1bb85ab1349)) (q (w 0x1fac66c83d10eb1 0xfd402280230f76 0xec26d87e90f8e 0xfc2a280e30012) (w 0xcc01880df02be 0x1be2011c01d0042 0x5f4648864f0eba 0x27b2018c45b0126))) (q (q (w 0x58461b873501b6 0x11d459681e28067 0x30dc018803314ba 0x58400e80090042) (w 0x760008023006a 0x22001c00300d6 0x86000877509b2 0x84011c5430039)) (q (w 0x13fc47b8b9a8043 0x11cc2858bf70662 0x1c4a6823f0552 0x10e43bd84310dca) (w 0x1dac53486330766 0xe14004854101c6 0xc60008779003a 0x99412281ed0ca1)))) (q (q (q (w 0x1dec19c87590412 0xc41d180070ed6 0xe143b787650012 0x1db40008779003a) (w 0x742a180210002 0x1dec5aa8416800f 0x11c400f8bd70a8e 0x2404384d90eea)) (q (w 0x1c2a087650006 0x740ce8001003a 0x1de2001c01d0a86 0x1c400080030046) (w 0x239a001c001003a 0xc00080090a6a 0xaea000c0030a72 0xc5400040038272))) (q (q (w 0x32a407787ac800f 0x43ba80470e2a 0x7615180008013 0x2010c2a50001) (w 0xd2400040238696 0xce10a80008063 0x201dc8c50001 0x47c000403f8236)) (q (w 0x11608e80008083 0x2024c3270001 0xca4000404f865a 0x18e1a8800080a3) (w 0x83a032c32f0001 0xc8c0004069800e 0x1b6003889680d7 0x2038c9b70001))))))) (q (q (q (q (q (q (w 0x1c56540738eae 0x1f6563800080f3 0x2040c4250001 0x2bec0004083941e) (w 0x2661628000811b 0x204dc007068d 0x300c000409d97f2 0x2965a980008143)) (q (w 0x2054c1690001 0x31d400040b78326 0x2f619580008173 0x205fc6850001) (w 0x134c00040c39912 0x3261578000818f 0x2065c2c10001 0x4f400040cf87aa))) (q (q (w 0x3560eb800081a7 0x206ccd090001 0x12bc00040dd9732 0x3865a1800081bf) (w 0x2071c49d0001 0x81c00040e9949e 0x3c64f5800081db 0x2079c2170001)) (q (w 0x7dc00040f78466 0x416525800081f7 0x2083c26d0001 0x130c000410b973a) (w 0x43e5d38000821b 0x2089c41b0001 0x316c000406780ce 0x45e13b8000822b)))) (q (q (q (w 0xad2084c1090001 0x5d40004007800e 0x607780008233 0x20c077cb91034d) (w 0x151407d4083820a 0x2f7c07980f08237 0x10b4218811701de 0xbcc06c8611111e)) (q (w 0x3dc0e086310856 0x4241de810701fe 0x45de40f18076 0x301431882f30012) (w 0x2601d80f1020e 0x462078c81908ee 0x9c318842b011e 0x14dc08480ff180a))) (q (q (w 0x422047c0f103f6 0x5c403340f181fe 0x3ba033c819011e 0x23e01d84cd019e) (w 0x15a42a784430009 0xd0c19f88c7101e 0x3643b086130c2a 0x1eec3e1850d05e6)) (q (w 0x10b2002c76b0e5e 0xdec44e40cf81e2 0x33c4788109008a 0x43088027111e) (w 0x33a078c2f301b2 0x10dc2b4868f111e 0x3c43bd40cf8a1a 0x13142638005019e))))) (q (q (q (q (w 0x41c025808f077a 0x409640058076 0x3c63b582f3019f 0x16fc3238209014d) (w 0x11c01383f50232 0x20c07f804b011e 0xec083800501e2 0x108432340a780ce)) (q (w 0x10dc02380271582 0x3fc07880a70ef6 0x12c04780050106 0x1601d810700ce) (w 0x3fc647890f050d 0x1c0c385871b0106 0x23c01d8107000a 0x372002c0670096))) (q (q (w 0x142c038856b0662 0xbac55884190ac2 0x212426387c30002 0x4642e088c70076) (w 0x4642e188b7027e 0x3cc67d4001818a 0xfdc06e86c700e3 0x10dc05588290662)) (q (w 0x1dac043877b0766 0x254c29b802703f6 0x1c436040838076 0x20a419883f701ba) (w 0x1c6c1d980970156 0x20c000870b0e02 0x14dc4248027049e 0xec00281fb12a6)))) (q (q (q (w 0x6033804b011e 0x153c21e843b0725 0xcfc463880f0ad2 0x1d8430986150686) (w 0x143426385c701b2 0x1ccc3e383bd098a 0x1ed4025808f0f9e 0x33a002c03b020e)) (q (w 0x163b680050b8e 0x31408c83b31989 0x140fd8537004e 0x43b6870d0f6a) (w 0x107442e400180ce 0x601d80670002 0xec08d8093020d 0x2ac1d987a4800b))) (q (q (w 0x3543e788f10a8a 0x27402483311032 0x408d80b7022a 0x143da83bd0076) (w 0x16000838b0002 0x12022c0450375 0x607680010a72 0xa22002c10d00f1)) (q (w 0x2e4406f8bdf0056 0xdec094402b822e 0xe2033c03b075e 0x1224057846915d2) (w 0x2f7c23a8b450336 0x264024803105a6 0x2e3c0778cf10042 0x24025808f0472)))))) (q (q (q (q (q (w 0x19c08480010076 0x5840fa8c528013 0x400481d9006e 0x860b0807e8013) (w 0x3dc268802b0211 0xef4000803b01a6 0x2424385248057 0x7a201cc02b0002)) (q (w 0xec0658b8f020a 0x29416680c680cf 0x11a422783d90ac2 0x121c0338ab7049e) (w 0x241f2803b01a6 0xac02583bd0002 0x3b400481fb0072 0x4040a182e88013))) (q (q (w 0x18c0118b45018e 0x189a015c03b0092 0x11a4045809915d2 0x15645a28121018e) (w 0x2d8a01cc1f50912 0x1b405081330a7a 0x11d2018c0ff0062 0xe420e80310336)) (q (w 0x3dc0b180210a8a 0x2dc024823b0056 0x14e40698107022a 0x412f838b077a) (w 0x4aa010c03b0012 0x4084804104be 0x6aa000c0210012 0x44c000400986fa)))) (q (q (q (w 0xb82010c2050003 0x1352015c28f05da 0xef4074893f1056 0xe2401e40318042) (w 0x19541b487ba8073 0xb7c47a85010392 0xd8c47480fd0c22 0x136c39b81cf0492)) (q (w 0x154201dc2f30a1a 0x19fc2e5854f0072 0x23fa01cc2f30c22 0xa4421b858b0686) (w 0xac08880b5002a 0x1eec0a781511506 0x179c2df82f30076 0x1f443f5850d0072))) (q (q (w 0x137c00084db0e6e 0xa41b386208057 0x9c05686d506f6 0x2dec17285770516) (w 0x944125802990ca 0x79c01c85e70056 0x1fac3e9850d05e6 0x136c39b87d10fd2)) (q (w 0x3a401884df0002 0x45fd8021077a 0x201ec00111ce 0x28d435a404b89b6) (w 0x25042b0406780a6 0x1b5432b84190392 0xbac4c888910e52 0x79c3e8873705c6))))) (q (q (q (q (w 0x17e42e0866f096e 0x403381510b86 0x1b416d88e880db 0x19c51a8249005a) (w 0x82c027406d8002 0x2644134833104a6 0x17e42cb82e70516 0xb40a885c30b8a)) (q (w 0x19c51a86b500da 0x402587eb0fa6 0x8401e80e90062 0x239c0008bfb077a) (w 0x5ac00a402d8002 0x12c018ca1b02ce 0x2fec0168021007b 0xddc4f7402d8002))) (q (q (w 0x7416481ad0a6e 0x1b5420c80510616 0x43898251106e 0x13e4258252803b) (w 0x15643e38437160d 0x13c02986b50f76 0x15dc36a8921018a 0x2482027c7eb0002)) (q (w 0x94400e833100be 0x1c4c0168001009e 0x13dc2608104803b 0x84016801d04c6) (w 0x741058104803b 0x1334046401d805a 0x76010802d003a 0x18442f2803b04a5)))) (q (q (q (w 0xa201dc2f306c6 0x179c000871304a2 0xa617983630c22 0x30402181a900d1) (w 0x3f401d81b10176 0x16fc014802b02a2 0x8400083630c22 0x1fa417987130e6e)) (q (w 0xaa014c7eb003a 0x401482670496 0x743f487130042 0x2bf4285822c8053) (w 0xbcc0148023099a 0x84016801d0fd2 0x4473800109b6 0xa626d8030803b))) (q (q (w 0x74000803d17f5 0x32200ec001040a 0x123446c402b93ea 0x543dd820907e6) (w 0x2442eb8a37068a 0x1f4439b80ff0002 0x18442e088d50fd6 0x1eea016c5bf0c8e)) (q (w 0x170446a802714de 0xc600e80ff029e 0x153c01c81f106c5 0x14dc3f4850d05e6) (w 0x16fc40786110062 0x1cdc26f814f0b86 0x7407f87eb0fa2 0xee46e84dc8063)))))))) (q (q (q (q (q (q (q (w 0x349402a814900b5 0x188402280770de6 0x1eec01d802706f6 0x1f4439b82b30062) (w 0x7407f80010fd6 0xe628680388063 0x28d4013802d0d69 0x16fc01c87e90a6e)) (q (w 0x1f4439b84df029e 0xb60f380ff0fd6 0x26f405a89e90029 0x223c3dd814d0496) (w 0x19c3f480390b7e 0xc43e981e7005a 0x137c39b87d10fd6 0x3fc00083bd01d2))) (q (q (w 0x2fec00084db003a 0x81400088e70002 0x287c1b8402d8002 0x1ac2be857907b2) (w 0xc61de893f099a 0xb400e8001040a 0x26642ac8b70803b 0x1c2404a870d043a)) (q (w 0x323c26680010a82 0x74051821919de 0x72016c0011606 0x150400e40398a6a) (w 0xe410180008077 0xecc480403d805a 0x184428c87c10087 0x32c2022c90b0b7e)))) (q (q (q (w 0x94412582e5115e 0x14a457e404f925a 0x25ac59e83710046 0x14626686bb17ee) (w 0x14417988b10a31 0x28c022805304a2 0xec01380c5007a 0x74000802d0072)) (q (w 0xf626c8000805b 0x18cc21880730af9 0x1214013876d1186 0xf43ba84cd12d6) (w 0x21c01c85410ed6 0x147a016c01d005a 0x170c062840f0086 0x222201cc0271216))) (q (q (w 0x90a01ec7f705e6 0x24b43e081f50766 0xe401e888905e6 0x242c2e088d50a6a) (w 0x401d8027018a 0x1f0201cc01d005a 0x2f4a01ec7b5108e 0xecc477831105e6)) (q (w 0x1a7a01ec0c5007a 0x6640fa86af04b2 0x14d401e8271009e 0x92c01d8027018a) (w 0x401c805304a2 0x201cc01d005a 0x10e01c803d9606 0x1c6c386809f06ad))))) (q (q (q (q (w 0xec384801d005a 0x1d82022c0390e16 0x323c11684c7068a 0x1b040fa86df0e32) (w 0x14d448a871916ba 0x1c2c01d8709008a 0x74016871b0086 0x27c1a640398072)) (q (w 0x9c3bd876d0ed6 0x15644cd403b8a82 0x40c1d986c70d16 0x1b943b5843113be) (w 0x14d407584690ef2 0x9c3bd80010076 0xe438180870a82 0x14e400ec01d005a))) (q (q (w 0x4140801c805b 0xee2a2801c8073 0x27f2021c5430039 0x226400a89f90c5a) (w 0x237400887eb0a1a 0x1eac04987c70f76 0x136c01680430fd2 0xec07d80390002)) (q (w 0x10c5fd4011803a 0x2008c0110002 0x1ea006c011001a 0x4400084d902d6) (w 0x18c154400d801a 0xfd41c3845e802b 0x2dec0f985c7005e 0x168c09781cf0036)))) (q (q (q (w 0x69427f81c90caa 0x18b42fe866f0c8e 0xecc1f486350c5e 0x54c088850d018a) (w 0x13fc0e4865500aa 0x18bc2e4866f034a 0x147428683e90c6a 0x3140e38077002a)) (q (w 0x5ac02c8001006a 0x14d465f837d0916 0x16541d984cb195a 0x150c00880f9001a) (w 0x4400680010052 0x11c40098c50801b 0xdc0b0800d00de 0x4e01e800d8022))) (q (q (w 0x1c2c00a89150031 0x14d438c83f5191e 0x4407c8013195a 0x2fec2a1800d0e1a) (w 0x312a009c00d0002 0x2632001cc9d0006 0x5c38c86c1057a 0x2dc443380e50e36)) (q (w 0xedc0fa870b0606 0x3e40b080130006 0x38a001c00d0022 0x14d4102400d8356) (w 0x136406140118002 0x150c00480e28027 0x241be80c28013 0x426c8089040a)))))) (q (q (q (q (q (w 0x13ec00640098006 0x63410e40178006 0x426d80cd00c2 0x6600480030a6a) (w 0x2e503882b0015 0xcc401186071735 0xf643288afd0c36 0x2c218845708c2)) (q (w 0x400a80810032 0xa005c0090a6a 0x2c4c114401580fa 0x1464308862d002a) (w 0x14d4005876d0f9a 0x2954308400b8012 0xecc1a28b9b002b 0x109c030818d0df2))) (q (q (w 0x9c06683f50a3e 0x16a43e140198a5e 0x2e4070896d0662 0x1f0a00dc4610c8e) (w 0x6c5cd83450c66 0x118406b86510c36 0x66013852f0032 0x143431680e70ef5)) (q (w 0x9a418988350c22 0x1a7200dc3111746 0x92435386bb046a 0x186c2fe8cb10626) (w 0xe7c00d84610ca2 0x6451c8c391626 0x1bba00cc02709b6 0x1b4461c88f109ce)))) (q (q (q (w 0x1f343e783b3046e 0x2c00c876d0f6a 0x9c00080030a6a 0x662b883ae8017) (w 0x3494134801506c1 0x2be405c8c390d6a 0x643f584370c66 0x2c3dd88dd0f8e)) (q (w 0x136c0048003001a 0x2e00b80270002 0x14e42a182a10f8d 0x149c005800109b6) (w 0x2cc43e400b8006 0x24fc3a485410a6a 0x6dc0dd81b90c42 0x10403c81af0356))) (q (q (w 0x2c1be80178006 0x6e004800109b6 0x1dcc48f84e70fd5 0x1bcc1ef85450062) (w 0x148a00ec003007e 0xfcc320888f001e 0x18cc46c87eb1a4a 0x3ec3d580190ee6)) (q (w 0x10e41b883bf003a 0x1f4439b87c70de6 0xfc07f801b0f76 0x136c005801706ee) (w 0x2600480030002 0x1ac407a8b110009 0xc0048727007e 0x4540d58064800b))))) (q (q (q (q (w 0xac2678a8c8013 0x41403280c9098a 0x3e27d80028017 0x5e00085710439) (w 0xbc4189843f0029 0x237435a86d50fd6 0x14d43b987bb0de6 0x5600b80270002)) (q (w 0x2c547849509f1 0x2e08280650192 0x38200cc49909f1 0x6409281bf06b2) (w 0x541d7800b0066 0x136c26c8089002e 0x144c98001001e 0x14058800d0006))) (q (q (w 0x7c140400b8006 0x2ca406d80a9017e 0x14e408a80bd0012 0x1400180010016) (w 0x32004c0030a4e 0x2ccc0c7815901a2 0x1400180090a36 0x122004c0030e4e)) (q (w 0x6e40d581bb06b2 0x24020803f035a 0x15c4102400b8006 0x9c2006c0010a6a) (w 0x88c14a400f8322 0x32c4013861507fa 0x1fbc3ba86d70a82 0x9ac08d84d9040a)))) (q (q (q (w 0x7c009800f1476 0x2401f8001001a 0x52006c003000a 0x429b853909b6) (w 0x1400680251476 0x440018009007e 0xdec07d83ae8013 0x24006800b06fa)) (q (w 0xe001800500ea 0xc0ce4005808e 0x2e26d85f28013 0x1c62006c0090041) (w 0x3e266870d012a 0x2a42008c00303f5 0x2d4444824b04a2 0x426d87730daa))) (q (q (w 0xe2c0088009073e 0x173400040138006 0x4e00980158006 0x4c00080090015) (w 0x4e43780008017 0x1401383170019 0xe2c00480110026 0x2400083250006)) (q (w 0xe2c004800111ce 0xfc07a40138006 0x2c00980850e4e 0x2dec04a81d08017) (w 0xbcc28c86110bce 0x86c04d4013899a 0x229c17f82fb180e 0x15f421889991056))))))) (q (q (q (q (w 0xc372838f00c6 0x1c8400884cd0ac6 0x29942be40178ede 0x10e450583311196) (w 0x242668017024e 0x14461876b0eda 0x21bc00989170022 0x13340008005004e)) (q (w 0x4e00680110012 0x323c0078005004d 0x3e00680110026 0x194402b8251000d) (w 0xbcc1fa82091112 0x1fa43e387bb0fd6 0xc00080c50096 0x24002802711ce))) (q (q (w 0x54008800f0002 0x812003c0030716 0xc0ce800100ba 0x7d42ac844c801f) (w 0x3c0028027018a 0xc0ce800b0002 0x40ce88e7000e 0xc00085cd0006)) (q (w 0x1022003c0030716 0x7d400380010012 0x1e005800703b2 0x3e00581870215) (w 0xdfc0dc804d18f9 0x2c4405c8cb9021e 0x24003800b031a 0x4e0f580008023)))) (q (q (w 0x13340098a651741 0x240fd800f0022 0x36003800d0006 0x1ad43dd83f50cf5) (w 0x1dcc3f487c70fd6 0x7ec002802709b6 0x4400480030002 0x240088185001a)) (q (w 0x1d400540018002 0xc1c580070002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h95 h96 h97 h103 h104 h117 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u101 := (R (R (R (R u103 (R Z2008 u71 71) 103) u104 104) u111 111) u119 119)
  have u99 := (R (R (R (R u103 (R Z2009 u71 71) 103) u104 104) u111 111) u119 119)
  have u35 := (R u99 Z1746 99)
  have u37 := (R u101 Z1852 101)
  have u102 := (R u117 (R u103 (R u101 Z1881 101) 103) 117)
  have u109 := (R u117 (R u103 (R u101 Z1892 101) 103) 117)
  have u69 := (R u117 (R u103 (R u101 Z1894 101) 103) 117)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1008 82),Z2240,Z3585⟩,⟨(R u1 Z417 1),Z1218,(R u34 (R u18 Z2561 18) 34),Z3859⟩,⟨Z621,(R u32 Z1413 32),(R (R Z2934 u59 59) u61 61),Z3963⟩,⟨Z795,Z1799,(R Z3229 u128 128),(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1083 18),Z2269,Z3633⟩,⟨Z488,Z1264,(R u99 Z2636 99),Z3897⟩,⟨(R (R Z666 u69 69) u109 109),Z1478,Z2998,Z3983⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),Z3352,Z4101⟩⟩,⟨⟨(R u1 Z206 1),Z1129,Z2341,Z3741⟩,⟨Z529,(R u18 Z1306 18),(R u117 (R u101 Z2736 101) 117),Z3919⟩,⟨Z718,(R u32 Z1514 32),(R u127 (R u123 Z3061 123) 127),Z4012⟩,⟨(R u82 Z909 82),(R u34 Z2122 34),Z3462,(R Z4131 u109 109)⟩⟩,⟨⟨Z374,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2458 u47 47) u64 64),Z3816⟩,⟨Z556,(R (R Z1363 u31 31) u59 59),(R u55 Z2860 55),Z3942⟩,⟨Z777,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z3123 u128 128),Z4032⟩,⟨Z962,Z2174,Z3524,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1021,Z2250,Z3595⟩,⟨(R u65 Z434 65),(R Z1234 u96 96),(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨Z628,Z1428,(R Z2963 u125 125),Z3970⟩,⟨Z805,(R u34 Z1813 34),Z3321,Z4059⟩⟩,⟨⟨Z158,(R u18 Z1093 18),(R (R (R Z2297 u37 37) u47 47) u61 61),Z3641⟩,⟨Z497,Z1277,Z2655,Z3902⟩,⟨Z694,(R (R Z1496 u95 95) u125 125),Z3010,Z3991⟩,⟨(R u82 (R u65 Z859 65) 82),Z2028,Z3417,Z4117⟩⟩,⟨⟨Z287,(R u55 Z1136 55),Z2349,Z3759⟩,⟨Z536,(R u82 Z1322 82),Z2773,Z3924⟩,⟨Z723,Z1532,Z3071,Z4016⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2132 34),Z3467,Z4137⟩⟩,⟨⟨Z396,(R u32 Z1190 32),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3825⟩,⟨Z575,(R Z1388 u95 95),(R u55 Z2866 55),Z3947⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),(R (R Z3198 u61 61) u64 64),Z4039⟩,⟨(R u18 Z971 18),(R (R (R Z2196 u35 35) u47 47) u59 59),Z3546,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1051,Z2258,Z3614⟩,⟨(R u65 Z447 65),Z1247,(R u55 Z2601 55),Z3874⟩,⟨Z633,(R Z1443 u96 96),Z2969,Z3974⟩,⟨Z812,(R u99 (R u98 Z1828 98) 99),Z3327,Z4064⟩⟩,⟨⟨Z172,(R u82 Z1107 82),Z2329,Z3719⟩,⟨Z515,Z1286,Z2679,Z3909⟩,⟨Z702,Z1500,Z3016,(R Z3998 u109 109)⟩,⟨(R u18 Z890 18),Z2070,Z3434,Z4122⟩⟩,⟨⟨Z305,(R u55 Z1148 55),Z2371,Z3764⟩,⟨Z543,(R u82 Z1329 82),(R u117 Z2788 117),Z3931⟩,⟨(R (R Z749 u31 31) u47 47),Z1536,(R (R Z3094 u59 59) u64 64),Z4023⟩,⟨Z935,(R u98 Z2145 98),Z3493,Z4141⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R u32 Z1199 32),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3837⟩,⟨Z591,(R u32 Z1400 32),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3954⟩,⟨(R u32 Z787 32),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102),Z3220,Z4043⟩,⟨(R u18 Z983 18),Z2227,Z3560,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1070 u69 69),Z2265,Z3618⟩,⟨Z460,Z1256,(R u123 (R u99 Z2628 99) 123),Z3879⟩,⟨Z645,(R (R Z1469 u31 31) u61 61),Z2990,Z3979⟩,⟨Z821,(R u98 Z1841 98),Z3337,Z4091⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1115 82),Z2333,Z3733⟩,⟨Z522,(R u18 Z1297 18),Z2692,Z3915⟩,⟨Z706,(R u32 Z1504 32),(R u127 (R u123 Z3051 123) 127),Z4006⟩,⟨(R u82 Z902 82),Z2089,Z3452,(R Z4126 u109 109)⟩⟩,⟨⟨Z353,(R (R Z1177 u95 95) u119 119),(R (R Z2380 u102 102) u109 109),Z3794⟩,⟨Z547,Z1341,(R u63 (R u55 Z2815 55) 63),Z3937⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1552 u96 96),(R u123 Z3105 123),Z4027⟩,⟨Z949,(R u98 Z2160 98),Z3505,Z4147⟩⟩,⟨⟨(R u1 Z408 1),Z1211,(R Z2538 u97 97),Z3848⟩,⟨Z615,(R u32 Z1406 32),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3959⟩,⟨(R u32 Z791 32),(R u103 (R u99 Z1789 99) 103),(R (R Z3225 u125 125) u128 128),Z4048⟩,⟨(R u82 Z998 82),Z2231,Z3575,(R u82 Z998 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1009 82),Z2242,Z3589⟩,⟨(R u1 Z420 1),Z1224,(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z622,Z1418,(R (R Z2935 u59 59) u61 61),Z3964⟩,⟨(R u32 Z796 32),(R u34 Z1810 34),Z3317,Z4056⟩⟩,⟨⟨(R u99 (R u65 Z129 65) 99),(R u18 Z1087 18),Z2270,Z3635⟩,⟨Z489,Z1267,(R u123 (R u99 Z2640 99) 123),Z3899⟩,⟨(R (R Z669 u69 69) u109 109),Z1481,Z3001,Z3984⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1923 34),Z3357,(R Z4114 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),Z1130,Z2343,Z3745⟩,⟨Z530,(R u18 Z1308 18),(R u117 (R u101 Z2745 101) 117),Z3921⟩,⟨Z720,(R u32 Z1515 32),(R u127 (R u123 Z3062 123) 127),Z4013⟩,⟨(R u82 Z910 82),(R u34 Z2125 34),Z3463,(R Z4132 u109 109)⟩⟩,⟨⟨Z377,Z1182,(R (R Z2459 u47 47) u64 64),Z3817⟩,⟨Z557,(R (R Z1364 u31 31) u59 59),(R u55 Z2862 55),Z3943⟩,⟨Z778,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3177,Z4033⟩,⟨Z966,(R (R (R Z2191 u35 35) u47 47) u59 59),Z3525,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1023,Z2253,Z3596⟩,⟨(R u65 Z437 65),Z1235,Z2594,Z3866⟩,⟨Z630,Z1436,Z2965,(R Z3971 u109 109)⟩,⟨Z807,(R u34 Z1814 34),Z3323,Z4061⟩⟩,⟨⟨Z160,(R u18 Z1094 18),(R (R Z2299 u47 47) u61 61),Z3697⟩,⟨Z498,Z1280,Z2656,Z3904⟩,⟨Z695,(R (R Z1497 u95 95) u125 125),Z3012,Z3995⟩,⟨(R u82 (R u65 Z862 65) 82),Z2029,Z3420,Z4118⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R u55 Z1139 55),Z2351,Z3760⟩,⟨Z539,(R u82 Z1323 82),(R Z2776 u53 53),Z3926⟩,⟨Z724,Z1533,Z3087,Z4017⟩,⟨Z917,(R u34 Z2134 34),Z3488,Z4138⟩⟩,⟨⟨(R Z400 u71 71),(R u32 Z1191 32),(R (R Z2483 u104 104) u111 111),Z3830⟩,⟨Z581,Z1394,(R u55 Z2869 55),Z3950⟩,⟨(R u32 Z783 32),(R u98 Z1736 98),(R (R Z3199 u61 61) u64 64),(R Z4040 u109 109)⟩,⟨(R u18 Z974 18),(R u123 (R u99 Z2204 99) 123),Z3553,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u117 Z1053 117),Z2259,Z3615⟩,⟨(R u65 Z449 65),Z1248,(R u55 Z2607 55),Z3875⟩,⟨Z634,(R Z1445 u96 96),Z2977,Z3975⟩,⟨Z814,(R u99 (R u98 Z1829 98) 99),Z3328,Z4081⟩⟩,⟨⟨Z175,(R u82 Z1109 82),Z2330,Z3722⟩,⟨Z517,Z1288,Z2680,Z3911⟩,⟨Z703,(R u32 Z1501 32),(R u127 (R u123 Z3045 123) 127),Z3999⟩,⟨(R u18 Z891 18),Z2076,Z3437,Z4123⟩⟩,⟨⟨Z308,(R Z1150 u31 31),Z2374,Z3765⟩,⟨Z544,(R u82 Z1331 82),Z2794,Z3933⟩,⟨(R (R Z750 u31 31) u47 47),Z1545,(R (R Z3096 u59 59) u64 64),(R Z4024 u109 109)⟩,⟨Z937,(R u98 Z2148 98),Z3495,Z4142⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R u32 Z1200 32),Z2488,Z3840⟩,⟨Z612,(R u32 Z1401 32),(R (R Z2907 u119 119) u128 128),Z3955⟩,⟨Z788,(R u103 (R u99 Z1777 99) 103),Z3222,Z4044⟩,⟨(R u18 Z984 18),Z2228,Z3561,Z4165⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z1076,Z2266,Z3619⟩,⟨(R Z483 u2 2),Z1259,(R u99 Z2630 99),Z3881⟩,⟨Z647,(R (R Z1470 u31 31) u61 61),Z2991,Z3980⟩,⟨(R Z824 u96 96),(R u34 Z1916 34),Z3339,Z4095⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1120 82),Z2335,Z3735⟩,⟨Z524,(R u18 Z1302 18),Z2695,Z3916⟩,⟨Z707,Z1509,(R u127 (R u123 Z3055 123) 127),Z4009⟩,⟨(R u82 Z903 82),Z2094,Z3456,(R Z4127 u109 109)⟩⟩,⟨⟨Z356,(R (R Z1178 u71 71) u119 119),Z2435,Z3799⟩,⟨Z550,Z1343,(R u63 (R u55 Z2824 55) 63),Z3938⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u32 Z1617 32),(R u123 Z3106 123),Z4028⟩,⟨Z950,(R u98 Z2161 98),Z3510,Z4148⟩⟩,⟨⟨(R u1 Z411 1),Z1212,(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨Z616,(R u32 Z1407 32),Z2912,Z3960⟩,⟨Z792,(R u103 (R u99 Z1790 99) 103),(R (R Z3226 u125 125) u128 128),Z4049⟩,⟨(R u82 Z999 82),Z2232,Z3578,(R u82 Z999 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1011 82),Z2243,Z3591⟩,⟨(R u1 Z423 1),Z1227,(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z624,Z1423,(R (R Z2938 u59 59) u61 61),Z3965⟩,⟨(R u32 Z797 32),(R u34 Z1811 34),Z3318,Z4057⟩⟩,⟨⟨(R u99 (R u65 Z130 65) 99),(R u18 Z1088 18),Z2273,Z3637⟩,⟨Z491,Z1268,Z2647,Z3900⟩,⟨(R (R Z670 u69 69) u109 109),Z1490,Z3003,Z3985⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1924 34),Z3395,Z4115⟩⟩,⟨⟨Z249,(R u55 Z1133 55),Z2345,Z3756⟩,⟨Z531,(R u82 Z1316 82),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3922⟩,⟨Z721,(R u32 Z1516 32),(R u127 (R u123 Z3063 123) 127),Z4014⟩,⟨(R u82 Z912 82),(R u34 Z2128 34),Z3464,Z4134⟩⟩,⟨⟨Z378,(R u32 Z1184 32),(R (R Z2460 u47 47) u64 64),Z3820⟩,⟨Z564,(R (R Z1366 u31 31) u59 59),(R u55 Z2863 55),Z3944⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),Z3195,Z4034⟩,⟨Z967,(R (R Z2193 u47 47) u59 59),Z3536,Z4154⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R Z1046 u53 53),Z2254,Z3602⟩,⟨(R u65 Z443 65),Z1236,(R u55 Z2595 55),Z3868⟩,⟨Z631,Z1440,Z2966,Z3972⟩,⟨Z808,(R u34 Z1815 34),Z3324,Z4062⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1095 18),(R (R (R Z2300 u37 37) u47 47) u61 61),Z3716⟩,⟨Z512,Z1282,Z2670,Z3907⟩,⟨Z700,(R Z1498 u125 125),Z3013,Z3996⟩,⟨(R u82 (R u65 Z864 65) 82),Z2031,Z3424,Z4120⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R u55 Z1142 55),Z2367,Z3762⟩,⟨Z541,(R u82 Z1325 82),(R u117 Z2781 117),Z3929⟩,⟨(R (R Z747 u31 31) u47 47),Z1534,(R (R Z3092 u59 59) u64 64),Z4018⟩,⟨Z926,(R u34 Z2135 34),Z3489,Z4139⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R u32 Z1196 32),(R (R Z2484 u111 111) u128 128),Z3833⟩,⟨Z588,(R u32 Z1395 32),Z2872,(R Z3951 u109 109)⟩,⟨Z784,(R u98 Z1737 98),(R (R Z3200 u61 61) u64 64),Z4041⟩,⟨(R u18 Z981 18),Z2223,Z3557,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u117 Z1058 117),Z2261,Z3616⟩,⟨Z455,Z1251,(R u123 Z2622 123),Z3876⟩,⟨Z637,Z1447,Z2978,Z3977⟩,⟨Z816,(R u98 Z1839 98),Z3333,(R Z4083 u109 109)⟩⟩,⟨⟨Z184,(R u82 Z1113 82),Z2331,Z3724⟩,⟨Z518,(R u18 Z1290 18),Z2690,Z3912⟩,⟨Z704,(R u32 Z1502 32),(R u127 (R u123 Z3049 123) 127),Z4000⟩,⟨(R u18 (R Z900 u2 2) 18),Z2086,Z3439,(R Z4124 u109 109)⟩⟩,⟨⟨Z314,Z1156,(R (R Z2376 u102 102) u109 109),Z3773⟩,⟨Z545,(R u82 Z1332 82),(R Z2805 u102 102),Z3934⟩,⟨Z751,Z1546,(R u123 Z3099 123),Z4025⟩,⟨Z940,(R u98 Z2154 98),Z3496,Z4145⟩⟩,⟨⟨(R Z405 u104 104),(R u32 Z1202 32),(R Z2511 u53 53),Z3841⟩,⟨Z613,Z1403,(R (R Z2908 u104 104) u119 119),Z3957⟩,⟨(R u32 Z789 32),(R u103 (R u99 Z1778 99) 103),Z3223,Z4046⟩,⟨Z995,Z2229,Z3572,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1077 18),Z2267,Z3620⟩,⟨(R Z484 u2 2),Z1260,(R u123 (R u99 Z2634 99) 123),Z3895⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),Z2992,Z3981⟩,⟨(R Z827 u96 96),(R u34 Z1917 34),Z3341,Z4097⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1121 82),Z2337,Z3737⟩,⟨Z525,(R u18 Z1303 18),Z2697,Z3917⟩,⟨Z713,Z1510,(R u127 (R u123 Z3056 123) 127),Z4010⟩,⟨(R u82 Z906 82),(R (R Z2111 u97 97) u109 109),Z3458,(R Z4129 u109 109)⟩⟩,⟨⟨Z363,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2446,Z3800⟩,⟨Z551,Z1344,(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3939⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3111,Z4030⟩,⟨Z960,(R u98 Z2163 98),Z3512,Z4149⟩⟩,⟨⟨(R u1 Z414 1),Z1214,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z617,(R u32 Z1411 32),Z2922,Z3961⟩,⟨(R u32 Z793 32),(R u103 (R u99 Z1791 99) 103),(R (R Z3227 u125 125) u128 128),Z4051⟩,⟨(R u82 Z1000 82),Z2233,Z3579,(R u82 Z1000 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1012 82),Z2247,Z3593⟩,⟨(R u1 Z426 1),(R Z1229 u96 96),(R u98 (R u82 Z2586 82) 98),Z3863⟩,⟨Z626,Z1424,(R u123 Z2940 123),Z3967⟩,⟨Z804,(R u34 Z1812 34),Z3319,Z4058⟩⟩,⟨⟨Z147,(R u18 Z1089 18),Z2274,Z3639⟩,⟨Z492,Z1273,Z2652,Z3901⟩,⟨Z671,(R (R Z1495 u95 95) u125 125),Z3004,Z3986⟩,⟨(R u18 (R u1 Z840 1) 18),Z2026,Z3412,Z4116⟩⟩,⟨⟨Z262,Z1135,Z2348,Z3758⟩,⟨Z532,(R u82 Z1319 82),Z2753,Z3923⟩,⟨Z722,Z1525,(R u123 Z3068 123),Z4015⟩,⟨(R u82 Z914 82),(R u34 Z2131 34),Z3465,Z4135⟩⟩,⟨⟨Z391,(R u32 Z1187 32),Z2474,Z3823⟩,⟨Z565,(R (R Z1367 u31 31) u59 59),(R u55 Z2865 55),Z3945⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1669 1) 34),Z3196,Z4036⟩,⟨Z970,(R (R (R Z2195 u35 35) u47 47) u59 59),Z3540,Z4155⟩⟩⟩,⟨⟨⟨Z88,(R Z1048 u53 53),Z2256,Z3613⟩,⟨(R u65 Z446 65),Z1239,Z2598,Z3873⟩,⟨Z632,(R Z1442 u96 96),Z2968,Z3973⟩,⟨Z810,(R u99 (R u98 Z1827 98) 99),Z3325,Z4063⟩⟩,⟨⟨(R Z167 u2 2),(R u82 Z1103 82),(R (R (R Z2302 u37 37) u47 47) u61 61),Z3718⟩,⟨Z513,Z1285,Z2678,(R Z3908 u109 109)⟩,⟨Z701,(R (R Z1499 u95 95) u125 125),Z3015,(R Z3997 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,Z3432,Z4121⟩⟩,⟨⟨Z302,(R u55 Z1145 55),Z2368,Z3763⟩,⟨Z542,(R u82 Z1328 82),(R u117 Z2783 117),(R Z3930 u109 109)⟩,⟨(R (R Z748 u31 31) u47 47),Z1535,(R (R Z3093 u59 59) u64 64),Z4020⟩,⟨Z934,(R u34 Z2137 34),Z3491,Z4140⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R u32 Z1197 32),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3835⟩,⟨Z590,(R u32 Z1399 32),Z2898,Z3952⟩,⟨(R u32 Z785 32),(R u98 Z1742 98),(R (R Z3201 u61 61) u64 64),Z4042⟩,⟨(R u18 Z982 18),Z2224,Z3559,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u117 Z1064 117),Z2262,Z3617⟩,⟨Z459,Z1254,Z2624,Z3878⟩,⟨Z638,Z1453,Z2989,Z3978⟩,⟨Z818,(R u98 Z1840 98),Z3335,Z4085⟩⟩,⟨⟨Z185,(R u82 Z1114 82),Z2332,Z3730⟩,⟨Z519,(R u18 Z1293 18),Z2691,Z3914⟩,⟨Z705,(R u32 Z1503 32),(R u127 (R u123 Z3050 123) 127),Z4005⟩,⟨(R u82 Z901 82),Z2088,Z3451,(R Z4125 u109 109)⟩⟩,⟨⟨Z317,(R (R Z1176 u71 71) u95 95),(R (R Z2377 u102 102) u109 109),Z3774⟩,⟨Z546,Z1337,(R u63 (R u55 Z2811 55) 63),Z3936⟩,⟨(R (R Z772 u71 71) u111 111),(R Z1547 u96 96),(R u123 Z3100 123),Z4026⟩,⟨Z948,(R u98 Z2157 98),Z3498,Z4146⟩⟩,⟨⟨Z406,Z1205,(R u117 Z2525 117),Z3847⟩,⟨Z614,Z1404,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3958⟩,⟨Z790,(R u103 (R u99 Z1779 99) 103),(R (R Z3224 u125 125) u128 128),Z4047⟩,⟨(R u82 Z997 82),Z2230,Z3574,Z4167⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R u18 Z1082 18),Z2268,Z3632⟩,⟨Z486,Z1262,(R u123 Z2635 123),Z3896⟩,⟨Z656,(R (R Z1473 u31 31) u61 61),Z2997,Z3982⟩,⟨(R Z829 u96 96),(R u34 Z1918 34),Z3349,Z4099⟩⟩,⟨⟨(R u1 Z205 1),Z1126,Z2339,Z3739⟩,⟨Z528,(R u18 Z1305 18),(R u117 (R u101 Z2732 101) 117),Z3918⟩,⟨Z715,(R u32 Z1513 32),(R u127 (R u123 Z3057 123) 127),Z4011⟩,⟨(R u82 Z907 82),Z2117,Z3460,(R Z4130 u109 109)⟩⟩,⟨⟨Z372,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2456 u47 47) u64 64),Z3813⟩,⟨Z555,Z1355,Z2859,Z3940⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3113,Z4031⟩,⟨Z961,Z2170,Z3521,Z4150⟩⟩,⟨⟨(R u1 Z415 1),Z1215,(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨Z618,(R u32 Z1412 32),(R (R Z2933 u59 59) u61 61),Z3962⟩,⟨(R u32 Z794 32),(R u99 (R Z1796 u97 97) 99),(R Z3228 u125 125),Z4054⟩,⟨(R u82 Z1007 82),Z2235,Z3582,(R u82 Z1007 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
