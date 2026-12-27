import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2577098 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119856968712216) (lf 155655) (lf 155655)) (lf 819747502366670982) (lf 12027736542807803314182) (lf 68726792233005)) (node (node (lf 5435957261) (lf 16241680498) (lf 5435957261) (lf 5435957261)) (lf 96768768688294) (lf 14027432081) (lf 1693419988130267224)) (node (node (lf 118208171532423) (lf 15033983072) (lf 118208171532423) (lf 118208171532423)) (lf 16443187381) (lf 53332287348821) (lf 3260709)) (node (lf 18144022470673) (lf 35738222026797) (lf 1135030266232520916) (lf 3514795))) (node (node (node (lf 319495) (lf 14362001436) (lf 319495) (lf 319495)) (lf 12416524425) (lf 15638012103) (lf 15906709681)) (node (node (lf 1812127763) (lf 128654538260526) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 63228026216531) (lf 1711436585663037500)) (node (node (lf 6789122479188201341064) (lf 14362132566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828762948696850582) (lf 119311441666201) (lf 3506487)) (node (lf 53328528744465) (lf 139100906021045) (lf 123709823844560) (lf 3506547))) (node (node (node (lf 110511187435657) (lf 13087522846) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 129207314768011) (lf 16443662515)) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225878470707) (lf 8929206034056095482002) (lf 3260675)) (node (node (lf 32437673615371) (lf 128657893703776) (lf 32437673615371) (lf 32437673615371)) (lf 106115288719541) (lf 1558296054712647706) (lf 3506497)) (node (lf 1008911880453030032) (lf 106115557171361) (lf 2007269) (lf 3506557))) (node (node (node (lf 11476885643) (lf 12483584058) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 15906513101) (lf 139104933028053)) (node (node (lf 30238650327047) (lf 13087801408) (lf 30238650327047) (lf 30238650327047)) (lf 8929043885775664726162) (lf 14832803989) (lf 3375385)) (node (node (lf 85835946946058649289785356) (lf 16643981414) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1531963) (lf 68725718605909) (lf 3359063)) (node (lf 1482925) (lf 1859779) (lf 1925227) (lf 9664512016)))) (node (node (node (node (lf 1335431) (lf 128653061865496) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 963880284776317062) (lf 15906726061)) (node (node (lf 114910844690577) (lf 16912769148) (lf 114910844690577) (lf 114910844690577)) (lf 11745444006) (lf 1843409) (lf 16712114409)) (node (node (lf 7896026202252887867526) (lf 15704342595) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 66526426882121) (lf 3424553)) (node (lf 35736342749209) (lf 68723570860085) (lf 1843297) (lf 3309923))) (node (node (node (lf 10134560903) (lf 835612) (lf 10134560903) (lf 10134560903)) (lf 1400875) (lf 14027399305) (lf 15839592624)) (node (node (lf 5570256915) (lf 102266795671606) (lf 5570256915) (lf 5570256915)) (lf 106114751766673) (lf 102157552558725185994768402) (lf 139104664527037)) (node (node (lf 7969822190145161576584) (lf 138552827412566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558569) (lf 136903762026649) (lf 3309881)) (node (lf 106113677910169) (lf 864795044787683500) (lf 1013430876934635680) (lf 3375481))) (node (node (node (lf 900812294652559497) (lf 10604027934) (lf 900812294652559497) (lf 900812294652559497)) (lf 8633913990596238000266) (lf 7315497035) (lf 2007157)) (node (node (lf 10182981059645284720658) (lf 13087752250) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 92487031319405306755432466) (lf 7852433491) (lf 3449251)) (node (node (lf 102815008776339) (lf 835685) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719513) (lf 121510733439131) (lf 3195205)) (node (lf 811043) (lf 106115490054320) (lf 7047274535) (lf 9663905808))) (node (node (node (lf 24740957921293) (lf 1597603) (lf 24740957921293) (lf 24740957921293)) (lf 12684992653) (lf 14027415751) (lf 9298276040563618513076)) (node (node (lf 84023517546404981246148614) (lf 12885729344) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3825639475) (lf 1540279456911474758) (lf 3375389)) (node (node (lf 85837127663781805736230924) (lf 138554169589866) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1414163272302936090) (lf 53332555767837) (lf 3539287)) (node (lf 1368103) (lf 1679555) (lf 59930565173323) (lf 138548129792016)))) (node (node (node (node (lf 1597579) (lf 10603446300) (lf 1597579) (lf 1597579)) (lf 89464347826477860678582280) (lf 7047028807) (lf 16980484269)) (node (node (lf 936845490254913676) (lf 11677491246) (lf 936845490254913676) (lf 936845490254913676)) (lf 35737416622097) (lf 123709085556881) (lf 16712016057)) (node (node (lf 48932092846103) (lf 16643981379) (lf 48932092846103) (lf 48932092846103)) (lf 1396146124410372118) (lf 66526963769369) (lf 3211569)) (node (lf 53330676293663) (lf 35738221977629) (lf 1585320401323098144) (lf 3309933))) (node (node (node (lf 13355901063) (lf 16912449564) (lf 13355901063) (lf 13355901063)) (lf 90068884478223274941366282) (lf 1663051) (lf 1990771)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (lf 12953460905) (lf 118211795902611) (lf 139104597409980)) (node (node (lf 17044376608779) (lf 14630568026) (lf 17044376608779) (lf 17044376608779)) (lf 66524279136281) (lf 136903761928345) (lf 3440955)) (node (lf 123708011454623) (lf 35738222010417) (lf 1089996469384528034) (lf 3506553))) (node (node (node (lf 221195) (lf 133051511095326) (lf 221195) (lf 221195)) (lf 7315234859) (lf 5436448781) (lf 68727329415221)) (node (node (lf 117110136316053) (lf 12483076154) (lf 117110136316053) (lf 117110136316053)) (lf 133603213615283) (lf 7852433429) (lf 3211535)) (node (node (lf 120409073901723) (lf 16241279077) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184565) (lf 120960977617050) (lf 3342663)) (node (lf 1859747) (lf 1597507) (lf 1908841) (lf 100065222246416))) (node (node (node (lf 2080514059) (lf 14631067738) (lf 2080514059) (lf 2080514059)) (lf 3288719403) (lf 1704134) (lf 2040051)) (node (node (lf 87421443301511) (lf 133053792796736) (lf 87421443301511) (lf 87421443301511)) (lf 7852204085) (lf 1540278906820018198) (lf 3359007)) (node (lf 88521357615255) (lf 103916399583387) (lf 123709890978005) (lf 3490139)) (node (lf 56628540137479) (lf 1876169) (lf 130307900137643) (lf 10939990040)))) (node (node (node (node (lf 1105927) (lf 12482723868) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 7047159881) (lf 876591)) (node (node (lf 1543675923) (lf 123156980039726) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 15101206673) (lf 2072701)) (node (node (lf 84628054252200188107210760) (lf 119861129461846) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 100617327796375) (lf 123709622509769) (lf 3309875)) (node (lf 35736342732817) (lf 68723570745373) (lf 123709890961617) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 100066161770526) (lf 22541666230281) (lf 22541666230281)) (lf 129205167038635) (lf 129207314784459) (lf 1666395641519685682)) (node (node (lf 14161207443) (lf 15369420854) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 120410953375891) (lf 3162371)) (node (node (lf 50029725442059) (lf 138553095848026) (lf 50029725442059) (lf 50029725442059)) (lf 66524816023577) (lf 9150593986187843141784) (lf 3375425)) (node (lf 123708011454609) (lf 1441187618913386528) (lf 958565) (lf 3375485))) (node (node (node (lf 5033385995) (lf 11678277678) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 14832738507) (lf 139104933028083)) (node (node (lf 47830836387863) (lf 133053390143546) (lf 47830836387863) (lf 47830836387863)) (lf 133602945163411) (lf 14295916693) (lf 3277077)) (node (node (lf 981871590588432522) (lf 16912449637) (lf 981871590588432522) (lf 981871590588432522)) (lf 136902151184537) (lf 53332555817045) (lf 3211601)) (node (lf 1482915) (lf 811075) (lf 16712016073) (lf 117657408552976))) (node (node (node (lf 3154370567) (lf 1335398) (lf 3154370567) (lf 3154370567)) (lf 3154468903) (lf 53331750363153) (lf 1990839)) (node (node (lf 118207768879239) (lf 14362894422) (lf 118207768879239) (lf 118207768879239)) (lf 12148170901) (lf 14430134423) (lf 3522847)) (node (lf 10738720918) (lf 103366643761306) (lf 139103053766861) (lf 3408225)) (node (lf 100616656707719) (lf 1026937276964864194) (lf 1062978719843958954) (lf 105563317338136))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155503644696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 819750800901554310) (lf 14430052551) (lf 13429720636300764741676)) (node (node (lf 5436219409) (lf 16643981347) (lf 5436219409) (lf 5436219409)) (lf 96768768688294) (lf 15101206729) (lf 1693419988130267192)) (node (node (lf 118209782210711) (lf 1876163) (lf 118209782210711) (lf 118209782210711)) (lf 12685058197) (lf 53332287348809) (lf 3309861)) (node (lf 35736342749213) (lf 35738222026781) (lf 1135030266232520908) (lf 3539297))) (node (node (node (lf 581639) (lf 14630469660) (lf 581639) (lf 581639)) (lf 15637881001) (lf 13490512009) (lf 15906513073)) (node (node (lf 3422740499) (lf 133052584837166) (lf 3422740499) (lf 3422740499)) (lf 106114751783057) (lf 50033618214931) (lf 1711436585662906428)) (node (node (lf 7969714099905612644488) (lf 128657222615126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 136903762043033) (lf 3522871)) (node (lf 53330676293657) (lf 139100906021037) (lf 123709823844512) (lf 3539315))) (node (node (node (lf 900803498022609030) (lf 117658348077086) (lf 900803498022609030) (lf 900803498022609030)) (lf 6862972516324592599178) (lf 8634058123378647646346) (lf 16309313747)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 63225610002451) (lf 1744981) (lf 3293443)) (node (node (lf 50029859659787) (lf 133055940280416) (lf 50029859659787) (lf 50029859659787)) (lf 101717107974297) (lf 1558296054712582170) (lf 3522881)) (node (lf 319523) (lf 106115557105825) (lf 7047274595) (lf 3539325))) (node (node (node (lf 13624369291) (lf 12885426211) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 15906611405) (lf 139104933028021)) (node (node (lf 47830836371463) (lf 117660629778496) (lf 47830836371463) (lf 47830836371463)) (lf 8929061900174174208146) (lf 16443416725) (lf 3424537)) (node (node (lf 85837127537679366701088780) (lf 16912449638) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 33539064487963) (lf 68725718605901) (lf 3408215)) (node (lf 1876141) (lf 630857) (lf 7315742819) (lf 128652524994576)))) (node (node (node (node (lf 1597575) (lf 133051108442136) (lf 1597575) (lf 1597575)) (lf 3825606697) (lf 1646665) (lf 139104127639757)) (node (node (lf 792721505079361672) (lf 100067235512366) (lf 792721505079361672) (lf 792721505079361672)) (lf 1450033) (lf 15101206673) (lf 16712114393)) (node (node (lf 7896026205551489900678) (lf 15705071722) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1396146674501828646) (lf 66526426882073) (lf 3457321)) (node (lf 53328528793625) (lf 33539064438813) (lf 53332555800657) (lf 3211625))) (node (node (node (lf 11208302727) (lf 15704342556) (lf 11208302727) (lf 11208302727)) (lf 58827831877675) (lf 15638143177) (lf 15839396016)) (node (node (lf 5570453523) (lf 105565330604086) (lf 5570453523) (lf 5570453523)) (lf 12953460909) (lf 102158438002440724053245970) (lf 139104664395965)) (node (node (lf 7969822190145161560200) (lf 123159932829786) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558553) (lf 136904298930377) (lf 3326265)) (node (lf 123705863954585) (lf 1135011022429913260) (lf 63229100089443) (lf 3408249))) (node (node (node (lf 1138699) (lf 15369224222) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 5167996941) (lf 68727597867123)) (node (node (lf 10182981059645553156114) (lf 117660227125306) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 102816619602099) (lf 5973385237) (lf 3514795)) (node (node (lf 120407194820755) (lf 1876070) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184567) (lf 121510733373595) (lf 3260741)) (node (lf 1368227) (lf 106115490054304) (lf 6913024071) (lf 86871082516496))) (node (node (node (lf 42333143965709) (lf 14362001443) (lf 42333143965709) (lf 42333143965709)) (lf 15906349229) (lf 13960298694) (lf 9150688575524852891828)) (node (node (lf 87421443301523) (lf 15369502784) (lf 87421443301523) (lf 87421443301523)) (lf 7852171315) (lf 12617969311018801217558) (lf 3391773)) (node (node (lf 1302559) (lf 136355683172466) (lf 1302559) (lf 1302559)) (lf 1414162721943142426) (lf 68725987057741) (lf 3359067)) (node (lf 30239724216359) (lf 1745091) (lf 59930564976683) (lf 10200776728)))) (node (node (node (node (lf 1335443) (lf 1335324) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 5973352521) (lf 139104127393965)) (node (node (lf 936845490254913672) (lf 13087653934) (lf 936845490254913672) (lf 936845490254913672)) (lf 35737416605713) (lf 15101206729) (lf 136905641238745)) (node (node (lf 31337759285257) (lf 16644595832) (lf 31337759285257) (lf 31337759285257)) (lf 12416639155) (lf 123709622509781) (lf 3162419)) (node (lf 18143888220177) (lf 68723839311925) (lf 1585320401323032608) (lf 3342701))) (node (node (node (lf 13356032135) (lf 10603487262) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 12175328511995280900106) (lf 64329148424243)) (node (node (lf 14161191059) (lf 119858981978166) (lf 14161191059) (lf 14161191059)) (lf 11879653521) (lf 133605361361107) (lf 139104597278908)) (node (node (lf 32437673631771) (lf 128657491050586) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023605) (lf 9150593986187843240136) (lf 3506491)) (node (lf 106113677861009) (lf 11806208974138999439392) (lf 827491) (lf 3539321))) (node (node (node (lf 352267) (lf 136350046027806) (lf 352267) (lf 352267)) (lf 4094042157) (lf 7315496973) (lf 68727597867093)) (node (node (lf 116560313360530) (lf 15369453626) (lf 116560313360530) (lf 116560313360530)) (lf 133602810945683) (lf 14564368595) (lf 3244303)) (node (node (lf 120409073868947) (lf 16242221170) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 120960977551514) (lf 3162443)) (node (lf 10773348927599370633250) (lf 581699) (lf 66527500755017) (lf 102264245534736))) (node (node (node (lf 2080514055) (lf 15033172003) (lf 2080514055) (lf 2080514055)) (lf 3288719399) (lf 1654982) (lf 2040023)) (node (node (lf 100615985504407) (lf 136352327729216) (lf 100615985504407) (lf 100615985504407)) (lf 7852171285) (lf 14564384967) (lf 3408159)) (node (lf 87971601793174) (lf 102816351084699) (lf 123709890977997) (lf 3539291)) (node (lf 88859811084653856798556166) (lf 1745101) (lf 129207851638955) (lf 95667712540696)))) (node (node (node (node (lf 73735) (lf 12885426204) (lf 73735) (lf 73735)) (lf 12416589993) (lf 7047028745) (lf 843823)) (node (node (lf 1812111379) (lf 11677769774) (lf 1812111379) (lf 1812111379)) (lf 97318524526737) (lf 1728595) (lf 68727329366077)) (node (node (lf 101715631349911) (lf 123159664394326) (lf 101715631349911) (lf 101715631349911)) (lf 12282388647) (lf 136904298930391) (lf 3359031)) (node (lf 53328528777233) (lf 106115557187765) (lf 123709890961569) (lf 3359091))) (node (node (node (lf 40134926016521) (lf 102265185058846) (lf 40134926016521) (lf 40134926016521)) (lf 102816082649227) (lf 15772377291) (lf 1666395090623021106)) (node (node (lf 12013756563) (lf 12214648886) (lf 12013756563) (lf 12013756563)) (lf 32439284441139) (lf 133605361344659) (lf 3187075)) (node (node (lf 50031738724379) (lf 15033213024) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 1794139) (lf 3408193)) (node (lf 864779649745617040) (lf 1441187618644951072) (lf 1876195) (lf 3391869))) (node (node (node (lf 5033517067) (lf 12214255651) (lf 5033517067) (lf 5033517067)) (lf 7315234829) (lf 15906480331) (lf 139104664576213)) (node (node (lf 47832447000599) (lf 136351925076026) (lf 47832447000599) (lf 47832447000599)) (lf 133603213598867) (lf 14832836821) (lf 3326229)) (node (node (lf 981886983751221386) (lf 16913309820) (lf 981886983751221386) (lf 981886983751221386)) (lf 136901614182553) (lf 53332555817037) (lf 3162451)) (node (lf 1417385) (lf 1630403) (lf 16712016041) (lf 119856431841296))) (node (node (node (lf 1215997189231296518) (lf 15704342563) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 385067) (lf 1513254010118275088) (lf 1761463)) (node (node (lf 100615985488019) (lf 14630469699) (lf 100615985488019) (lf 100615985488019)) (lf 16443154611) (lf 14430036119) (lf 3178789)) (node (lf 10671571094) (lf 102816283967642) (lf 139103322218709) (lf 3440993)) (node (lf 100617059360903) (lf 1630279) (lf 129758144315562) (lf 10201096216))))) (node (node (node (node (node (lf 1138823) (lf 15369175064) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 13490512007) (lf 16980484331)) (node (node (lf 44533509398541) (lf 16644333688) (lf 44533509398541) (lf 44533509398541)) (lf 11812593834) (lf 1712329) (lf 1693419988130136120)) (node (node (lf 7895918115861830975622) (lf 835651) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16443220149) (lf 66526963769431) (lf 3326245)) (node (lf 53328528793629) (lf 68723839311931) (lf 1135028616763703500) (lf 3162467))) (node (node (node (lf 4764917767) (lf 15033171996) (lf 4764917767) (lf 4764917767)) (lf 15637749897) (lf 14564335817) (lf 15638077617)) (node (node (lf 5570224147) (lf 136351119769646) (lf 5570224147) (lf 5570224147)) (lf 12953460911) (lf 63227757748243) (lf 1711436585126035516)) (node (node (lf 7969822190145161576596) (lf 133055269191766) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558581) (lf 136904298930389) (lf 3178809)) (node (lf 53330676293649) (lf 139101174472885) (lf 123709823778976) (lf 3309941))) (node (node (node (lf 900812294115631238) (lf 119857371365406) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913991695816810658) (lf 5436448843) (lf 16309313715)) (node (node (lf 15944596496403) (lf 105565599039546) (lf 15944596496403) (lf 15944596496403)) (lf 63225878437907) (lf 5973385299) (lf 3326211)) (node (node (lf 50031738740763) (lf 136354475212896) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297269) (lf 1558295504352788506) (lf 3547567)) (node (lf 352291) (lf 106115288670369) (lf 57731273482279) (lf 3383707))) (node (node (node (lf 13624500363) (lf 12886237248) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 14832738445) (lf 136905641074869)) (node (node (lf 47832447049751) (lf 119859653066816) (lf 47832447049751) (lf 47832447049751)) (lf 8929061901273685835922) (lf 9003002018649834406036) (lf 3490073)) (node (node (lf 85837127663781805736280084) (lf 133056611369066) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414163272303001642) (lf 68725718605853) (lf 3424599)) (node (lf 1876149) (lf 11953940565911115726914) (lf 7315742795) (lf 133050571571216)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 5436416071) (lf 139104127639725)) (node (node (lf 936836693155217544) (lf 102266258800686) (lf 936836693155217544) (lf 936836693155217544)) (lf 35737416622125) (lf 1712273) (lf 16712114361)) (node (node (lf 7896026205551422750854) (lf 16241279043) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146674501828630) (lf 66526963769429) (lf 3244331)) (node (lf 35736342749201) (lf 68723570860077) (lf 1585320401323098192) (lf 3342697))) (node (node (node (lf 13355786375) (lf 16241279004) (lf 13355786375) (lf 13355786375)) (lf 58827831894059) (lf 14564270217) (lf 15570960560)) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (lf 11879686289) (lf 102158438020455122562727954) (lf 139104127525053)) (node (node (lf 1269787) (lf 14630559834) (lf 1269787) (lf 1269787)) (lf 66524816023607) (lf 123709622395033) (lf 3359035)) (node (lf 106113677910161) (lf 1135012671898681516) (lf 106993846205060452603936802) (lf 3424633))) (node (node (node (lf 106507) (lf 10604036126) (lf 106507) (lf 106507)) (lf 4094009387) (lf 6241787981) (lf 66528306159701)) (node (node (lf 99516071190675) (lf 119859250413626) (lf 99516071190675) (lf 99516071190675)) (lf 100617462112403) (lf 7852499029) (lf 3547567)) (node (node (lf 102815008776331) (lf 15704342629) (lf 102815008776331) (lf 102815008776331)) (lf 101717107875993) (lf 120410684874907) (lf 3293509)) (node (lf 1400995) (lf 106115489988768) (lf 6913024039) (lf 10939924496))) (node (node (node (lf 112711552868493) (lf 14362632278) (lf 112711552868493) (lf 112711552868493)) (lf 15906218125) (lf 13960298694) (lf 9298262528114529304756)) (node (node (lf 100615582834835) (lf 12885737536) (lf 100615582834835) (lf 100615582834835)) (lf 4094107701) (lf 1540279456911474710) (lf 3490077)) (node (node (lf 2080595991) (lf 138554706460786) (lf 2080595991) (lf 2080595991)) (lf 103916399648939) (lf 53332555702301) (lf 3391835)) (node (lf 56628540153895) (lf 1679561) (lf 130307900334283) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 11677319196) (lf 1597587) (lf 1597587)) (lf 12416524455) (lf 7047094345) (lf 9298226494919463764140)) (node (node (lf 7674638256168252833928) (lf 117659421818926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 123709085524113) (lf 136904835801273)) (node (node (lf 48932092846101) (lf 16912449603) (lf 48932092846101) (lf 48932092846101)) (lf 12416639143) (lf 136903762043093) (lf 3195187)) (node (lf 35736342732825) (lf 68723839311917) (lf 1585320401054597152) (lf 3211631))) (node (node (node (lf 891803995751907463) (lf 10940039198) (lf 891803995751907463) (lf 891803995751907463)) (lf 96218878664843) (lf 14698520779) (lf 1666395641519816786)) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (lf 12953460881) (lf 120410819158163) (lf 139104060407996)) (node (node (lf 50029859676187) (lf 133055537627226) (lf 50029859676187) (lf 50029859676187)) (lf 66524279119897) (lf 8265118743802991411352) (lf 3522875)) (node (lf 123705863905425) (lf 1441187618913452080) (lf 860261) (lf 3187075))) (node (node (node (lf 614411) (lf 138549069316126) (lf 614411) (lf 614411)) (lf 3288702989) (lf 100344827939109294114947084) (lf 68727597867061)) (node (node (lf 1237015) (lf 12483084346) (lf 1237015) (lf 1237015)) (lf 102816619585683) (lf 14832804051) (lf 3522833)) (node (node (lf 120409073868939) (lf 16643981413) (lf 120409073868939) (lf 120409073868939)) (lf 106115288604825) (lf 120410617757850) (lf 3342667)) (node (lf 1384611) (lf 614467) (lf 66527500754985) (lf 105562780467216))) (node (node (node (lf 3154370577) (lf 15033720928) (lf 3154370577) (lf 3154370577)) (lf 3288719399) (lf 1712209) (lf 2039991)) (node (node (lf 118208171548823) (lf 138551351017536) (lf 118208171548823) (lf 118208171548823)) (lf 12416622771) (lf 14430134471) (lf 3440927)) (node (lf 87971601793174) (lf 103366643826858) (lf 139103322218715) (lf 3318163)) (node (lf 100617059377319) (lf 1876173) (lf 129758144512202) (lf 100065759117336)))) (node (node (node (node (lf 2617319431) (lf 548892) (lf 2617319431) (lf 2617319431)) (lf 11879653513) (lf 14027399367) (lf 201217742258222)) (node (node (lf 3422724115) (lf 15369355310) (lf 3422724115) (lf 3422724115)) (lf 11879702701) (lf 50033618231379) (lf 68727329235005)) (node (node (lf 101715094462601) (lf 14362124374) (lf 101715094462601) (lf 101715094462601)) (lf 12282388631) (lf 123709622509721) (lf 3408183)) (node (lf 53330676293661) (lf 106115557187757) (lf 123709890896033) (lf 3391859))) (node (node (node (lf 84122371432583) (lf 105563719991326) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 14698504331) (lf 16443662563)) (node (node (lf 14161240211) (lf 128655075131446) (lf 14161240211) (lf 14161240211)) (lf 63225610018867) (lf 8043744303020015894674) (lf 3195139)) (node (node (lf 32437673615379) (lf 15369764960) (lf 32437673615379) (lf 32437673615379)) (lf 94300641405253634983526424) (lf 1558296054712647754) (lf 3440961)) (node (lf 1008894837821472912) (lf 11806208974138999439392) (lf 1908965) (lf 3416479))) (node (node (node (lf 10403029131) (lf 12215148598) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 13758980237) (lf 139104664576181)) (node (node (lf 30238650327059) (lf 138550948364346) (lf 30238650327059) (lf 30238650327059)) (lf 6863008549520194945170) (lf 16443449557) (lf 3211543)) (node (node (lf 33537319477275) (lf 15704342630) (lf 33537319477275) (lf 33537319477275)) (lf 7084382990303170461848) (lf 68725987057755) (lf 3277139)) (node (lf 1482921) (lf 1663171) (lf 15638012073) (lf 123154966773776))) (node (node (node (lf 1187857) (lf 15704809578) (lf 1187857) (lf 1187857)) (lf 385063) (lf 15101206733) (lf 136355683942582)) (node (node (lf 118208171532435) (lf 14631329882) (lf 118208171532435) (lf 118208171532435)) (lf 12685090997) (lf 972895731106496662) (lf 3195173)) (node (lf 1318945) (lf 1548349) (lf 139103322218701) (lf 3473761)) (node (lf 819750800968704162) (lf 56630687899719) (lf 129207784521898) (lf 13087473688))))) (node (node (node (node (node (lf 1204359) (lf 10201382936) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 14430036103) (lf 15906726093)) (node (node (lf 82209907429036952849055752) (lf 16912449571) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11812593830) (lf 14027399313) (lf 1693419987324829752)) (node (node (lf 7896026205551489900690) (lf 1597542) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 9002857885867424759956) (lf 53332287348761) (lf 3162407)) (node (lf 18144022437905) (lf 33539064504349) (lf 1135030266232471756) (lf 3195235))) (node (node (node (lf 4765048839) (lf 1875996) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123400) (lf 15638077641) (lf 15839592656)) (node (node (lf 3422773267) (lf 138550143057966) (lf 3422773267) (lf 3422773267)) (lf 11879702673) (lf 63228026183699) (lf 139104664527069)) (node (node (lf 7969822186296669536392) (lf 136353804124246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136309) (lf 123709622493337) (lf 3211577)) (node (lf 88521357598865) (lf 139101174472877) (lf 123709555343520) (lf 3252619))) (node (node (node (lf 900812294652502150) (lf 123155906297886) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633859947400709554314) (lf 6241755211) (lf 1099011914909499570)) (node (node (lf 46731190542357) (lf 12482797626) (lf 46731190542357) (lf 46731190542357)) (lf 92487031301390908245950482) (lf 6241820755) (lf 3350935)) (node (node (lf 50031738707979) (lf 138553498501216) (lf 50031738707979) (lf 50031738707979)) (lf 106115288719529) (lf 121510733439179) (lf 3178821)) (node (lf 417827) (lf 869298094524989600) (lf 7047274567) (lf 83572547584016))) (node (node (node (lf 15944059559947) (lf 1335363) (lf 15944059559947) (lf 15944059559947)) (lf 15906250925) (lf 15906480269) (lf 139104664330421)) (node (node (lf 84022336846697872777953286) (lf 123158187999296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482805) (lf 1761367) (lf 3522841)) (node (node (lf 85837127663781805736280076) (lf 136355146301546) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414163272303001626) (lf 68725987057749) (lf 3490135)) (node (lf 1026919682631073954) (lf 1646787) (lf 7315742763) (lf 136349106503696)))) (node (node (node (node (lf 1335435) (lf 138548666662936) (lf 1335435) (lf 1335435)) (lf 7046766601) (lf 5973286983) (lf 16980484301)) (node (node (lf 936845489248239752) (lf 105564793733166) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737416622121) (lf 15101206733) (lf 16712016089)) (node (node (lf 1253401) (lf 16241942642) (lf 1253401) (lf 1253401)) (lf 1396146674501730326) (lf 66526963769417) (lf 3326251)) (node (lf 53328528793617) (lf 68723570860061) (lf 12986944727638820388896) (lf 3244397))) (node (node (node (lf 11208417415) (lf 16643981340) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 15638012041) (lf 129757943038128)) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 120410953392339) (lf 139104597410012)) (node (node (lf 17044376608787) (lf 15369715802) (lf 17044376608787) (lf 17044376608787)) (lf 66524279136297) (lf 136904298930329) (lf 3391803)) (node (lf 123705863954577) (lf 1581121) (lf 1053967672365564066) (lf 3449251))) (node (node (node (lf 2885787659) (lf 128653464518686) (lf 2885787659) (lf 2885787659)) (lf 3020251149) (lf 7315529805) (lf 68727329415253)) (node (node (lf 117108257235091) (lf 123157785346106) (lf 117108257235091) (lf 117108257235091)) (lf 102816485367955) (lf 6241820693) (lf 3383707)) (node (node (lf 120407194820747) (lf 15705350250) (lf 120407194820747) (lf 120407194820747)) (lf 106115288703129) (lf 120960977617098) (lf 3342661)) (node (lf 1466531) (lf 106115221553312) (lf 6912794663) (lf 95667175669776))) (node (node (node (lf 112161729912970) (lf 14630469667) (lf 112161729912970) (lf 112161729912970)) (lf 1433647) (lf 1704138) (lf 9298276040562678857908)) (node (node (lf 118207768879251) (lf 128655746220096) (lf 118207768879251) (lf 118207768879251)) (lf 3825639445) (lf 1540279456911376406) (lf 3522845)) (node (node (lf 1288047087694594070) (lf 138555109113976) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 103916399648923) (lf 68725987057693) (lf 3440987)) (node (lf 56628540203047) (lf 1745097) (lf 130307900334251) (lf 10200834072)))) (node (node (node (node (lf 873787397950750854) (lf 12214255644) (lf 873787397950750854) (lf 873787397950750854)) (lf 11342766217) (lf 5436416009) (lf 876647)) (node (node (lf 1204243) (lf 119858445107246) (lf 1204243) (lf 1204243)) (lf 11215841098488869093392) (lf 14027399313) (lf 1121530463204868280)) (node (node (lf 84628054252200188107210772) (lf 16913031292) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639127) (lf 119311441764505) (lf 3277107)) (node (lf 53328528777241) (lf 68723839311901) (lf 12986944727638820388896) (lf 3285391))) (node (node (node (lf 22541129293831) (lf 95668115193886) (lf 22541129293831) (lf 22541129293831)) (lf 129204361732267) (lf 15772262603) (lf 1666395641519816754)) (node (node (lf 12013723795) (lf 12214640694) (lf 12013723795) (lf 12013723795)) (lf 7084346957107568115856) (lf 133604958691475) (lf 1139544861982818492)) (node (node (lf 50029725442067) (lf 136354072559706) (lf 50029725442067) (lf 50029725442067)) (lf 66524816023593) (lf 9150562459341049888920) (lf 3350935)) (node (lf 123708011454617) (lf 1441187618913452064) (lf 893029) (lf 3219847))) (node (node (node (lf 2885902347) (lf 11677319203) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 14027432139) (lf 112434676543674628493180980)) (node (node (lf 30238650343447) (lf 128655343566906) (lf 30238650343447) (lf 30238650343447)) (lf 133603213631667) (lf 16443416787) (lf 3178773)) (node (node (lf 837756402512576650) (lf 16644874360) (lf 837756402512576650) (lf 837756402512576650)) (lf 136902151184553) (lf 1810525) (lf 3457357)) (node (lf 1417379) (lf 680003) (lf 13282128667113555558440) (lf 13087408144))) (node (node (node (lf 3154370571) (lf 835619) (lf 3154370571) (lf 3154370571)) (lf 401455) (lf 53331750395921) (lf 1990871)) (node (node (lf 100615582834823) (lf 14362001475) (lf 100615582834823) (lf 100615582834823)) (lf 12685058227) (lf 118211661586583) (lf 3490079)) (node (lf 10738720922) (lf 103366643826842) (lf 139103053766869) (lf 3375457)) (node (lf 96218610196615) (lf 1876181) (lf 129758144512170) (lf 102264782405656)))) (node (node (node (node (lf 188423) (lf 1597468) (lf 188423) (lf 188423)) (lf 15637815465) (lf 14564270279) (lf 15906709713)) (node (node (lf 5570207763) (lf 11677777966) (lf 5570207763) (lf 5570207763)) (lf 106114751783081) (lf 63228026200147) (lf 1711436585663037532)) (node (node (lf 119307280507017) (lf 15369683030) (lf 119307280507017) (lf 119307280507017)) (lf 12282290327) (lf 136903762043081) (lf 3424567)) (node (lf 35736342700049) (lf 139101174472891) (lf 123709622460577) (lf 3424627))) (node (node (node (lf 92919001391241) (lf 10603749406) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 15772246155) (lf 16443662547)) (node (node (lf 14161436819) (lf 133053121708086) (lf 14161436819) (lf 14161436819)) (lf 32439284424723) (lf 8929188018558074372242) (lf 3227907)) (node (node (lf 50029859659795) (lf 15033221216) (lf 50029859659795) (lf 50029859659795)) (lf 94300641436780481642561560) (lf 12765561280206010400794) (lf 3473729)) (node (lf 1008911880453079184) (lf 106115557171377) (lf 1941733) (lf 3441021))) (node (node (node (lf 13624254603) (lf 12482723875) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 14832771277) (lf 134706483601589)) (node (node (lf 47830836371475) (lf 12885450816) (lf 47830836371475) (lf 47830836371475)) (lf 8929061901273753084066) (lf 16443482325) (lf 3277079)) (node (node (lf 51131384569877) (lf 16241279078) (lf 51131384569877) (lf 51131384569877)) (lf 9150418326558640242840) (lf 53332555816989) (lf 3293523)) (node (lf 1876137) (lf 1728707) (lf 1117020815994978472) (lf 15369109520))) (node (node (node (lf 3288473613) (lf 16241279011) (lf 3288473613) (lf 3288473613)) (lf 97318524510375) (lf 1712333) (lf 2039929)) (node (node (lf 100615985488007) (lf 15033172035) (lf 100615985488007) (lf 100615985488007)) (lf 12416622741) (lf 1777753) (lf 3227941)) (node (lf 18144022470681) (lf 35738222026805) (lf 1008927827197329612) (lf 3490145)) (node (lf 783718705347707014) (lf 56630687883271) (lf 1941613) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ba4b8c42507f1 0x1f824b9c473083a 0x1f14378497580ea 0x5bc4bbc7390de3) (w 0x25ee288880692f3 0xee24bec7c50e71 0x5140b7497f92ee 0x214c46d81911303)) (q (w 0x12042374983926e 0x1d0e3668742930b 0x25ec49f49878776 0x1ebc3d6497b92c2) (w 0x1a0c4c5c73d1313 0x514467498d8776 0x264629083f8931f 0x1eb44c9c7af0ef5))) (q (q (w 0x265e3428595132b 0x1dda4ccc1910b29 0x1f143d4499b8de2 0x267e3e28776933b) (w 0x1ddc4d0c7c50e59 0x1c0a4d2c3691347 0x269e0e9874d0eea 0x262c1dd49a987ca)) (q (w 0x25d442649ab8d0a 0x26764ce871a935b 0x153a4d7c5f308e5 0xf842fa49b18876) (w 0xfec23949b387ba 0x26de2038472936b 0x11c44dcc45712e1 0x26f622b84709377)))) (q (q (q (w 0x121e240848707f1 0xa224dfc6cd0df1 0x11d423849c1847a 0x271609683789387) (w 0x6444e3c0e51301 0x272e1fd84709393 0x2d40bb49cd89d2 0x8f441d49cf82f2)) (q (w 0x3c40bc49d1906e 0x26ee4dd847293a7 0x1f724eac43d08e5 0x20824ebc191031a) (w 0x164c28289190abe 0x5a4ecc17d0b2a 0x5e24edc1cf05b6 0x1ed438949dd835e))) (q (q (w 0x74c16386fb13bf 0x278e196830a93c3 0xed24f2c4210bbd 0xa7414249e7870a) (w 0xb724f5c23713d3 0x98435849ed85ea 0x268439c49ef84be 0xedc4f9c36513e3)) (q (w 0x5e24fac191070a 0x181431349f78362 0x27ee30285f493f3 0x169a4fec34f03cd) (w 0x1e5c3a549ff8a5a 0x1ef43bc4a018db2 0x28162c98a038f76 0x5e2503c4890b4d))))) (q (q (q (q (w 0x21b400b4a0981ea 0x1b3c3dc4a0b91f2 0x283e3c0877e941b 0x284e2c98a118e82) (w 0x169a50ac2b1079d 0x1b2438f4a178926 0x28664cd85928e3f 0x286e3dd87bd0e75)) (q (w 0x1f143b54a1d8772 0x1cca510c777143f 0x1ef43974a238d96 0x1dc2512c6f30e5f) (w 0x21c400b4a239446 0x287c3dc487191fa 0x289e50983b891fb 0x28a64448917002d))) (q (q (w 0x21964708865002d 0x21d643a8901002d 0x21864648861002d 0x74c36c87970e01) (w 0x280406447018192 0x120c1fc4a0187ca 0x169c2be857b1457 0x15cc5154a2d8b46)) (q (w 0x15f423e85a49457 0x28b4296852707f2 0x15f42bd83f8945f 0x1ad413383cc9463) (w 0xd544fe4a33874e 0x15e421a855293fb 0x264628b8990946b 0x49a51bca110771)))) (q (q (q (w 0x11f41fc4a398646 0x4400a81569477 0xf741ef854e947b 0x29063e2871a947f) (w 0xee2521c98b0d09 0x290439c4a458e86 0x1c82524c30f148f 0x17043574a4b8d96)) (q (w 0x1ebc3b24a4d8b7e 0x13bc528c6f5149f 0x29563e2876094a7 0x1c7c37a4a578f52) (w 0x22bc42e801694b3 0x22c4196892690bb 0x15e41fc4a5b91c6 0x22c428288c08af3))) (q (q (w 0x29543bb4a5d916a 0x29863de87ba94bf 0x2512365c6cb0ded 0x1bde45a88e7065a) (w 0x74c39387b70df9 0x298e0a681768e4f 0xe7c4ad888913f9 0x21b40f34a65873a)) (q (w 0x1d1c1f2486d923e 0x7340e7837494cf 0x16fc2e086b094d3 0x29a653489fd14d7) (w 0x22264ad888903cd 0x29b61a7835514d2 0x1b1e0e986c70e09 0x1c161f282ef134d)))))) (q (q (q (q (q (w 0x154a4d3c76109dd 0x2e42a84a6f887a 0x29ce075817494e3 0x9741ba4a758292) (w 0x5ea53bc39d0792 0x5340bd4a7982a2 0x5340a4801694f7 0x29fe11e85fa94fb)) (q (w 0xf22540c10302f1 0x1cbc38e4a83854a 0x2a1e1888367150b 0x1d8c544c7bd0ed9) (w 0x11c2546c5411517 0x12842a04a8f8806 0x2a4e15288a69523 0xf3254ac60f0c55))) (q (q (w 0x34a54bc3a70556 0x2a6e1818a9989c2 0xfe254ec3db0811 0x169423583dd08b2) (w 0x2b60568a9a953f 0x11c254dc43d0a9d 0x12844984aa18812 0xe141c188309547)) (q (w 0x23541c18828954b 0x20b41c188d8954f 0x20541cb88a69553 0x2554393833c9557) (w 0x21644498016867b 0x2ab60578a988e4f 0x2abe42885ab109d 0x2ac641281351255)))) (q (q (q (w 0x7fa559c23b0509 0x109c2ef41ff8396 0xa1a55ac62b0c52 0x20a255bc1f5053e) (w 0x2ae646a884d0266 0xe6c55dc2cb06e9 0x1094215862c957b 0x225428288a4957f)) (q (w 0x226430c89409583 0x251c2b2892a9587 0x1cb41b44ac5904a 0x7841af472d8d9e) (w 0xa441dd4ac783b6 0x2b2e14582869593 0x1cc43cfc7af0f3d 0x2b3e3e2879a959b))) (q (q (w 0x18b431484610c29 0x11c2568c1df0446 0x86c15b4ad3880e 0x2b5e203803495ab) (w 0x1a8c56cca1b076d 0x1e6e506879a95b7 0xeaa2cbc9950b2d 0x1b243df4a0d85fa)) (q (w 0x1852364c7ad0d46 0x19dc4af4add8b7e 0xbf41bb4adf9242 0x29843d54ae185ea) (w 0x2822571c6830d3e 0x8cc1424ae58352 0x2ba621889b495cf 0xeda575c15102ed))))) (q (q (q (q (w 0x27c41b34aed8e72 0x2bc63da86b895df 0x2bce0e980030df6 0x1a1257ac5d10d05) (w 0x1444342464d8c9a 0x2be6325885295ef 0x18aa3cec7bd0f39 0x10b40224afb8516)) (q (w 0x2bf63398920885b 0x2be442a4aff92c2 0x19c4339892495f3 0x25ac33b89269603) (w 0x19e44924b039602 0x19dc45f4b059162 0xa582cb050cf6 0x2a7235dc6bb0d72))) (q (q (w 0x2c1e239846f083a 0x2c0a584c005087a 0xc3c18883310582 0x1b3c38d830c9617) (w 0x2c3e0188470961b 0x29c60a58a7102f5 0xc42588c64b0c71 0x1a1a589c365150a)) (q (w 0x9224cec30f133a 0xac1434b1584ba 0xa2458a8286962f 0x2c6626a8586962b) (w 0xa2258dc37d076d 0x2c5458ec1cb039a 0xcac196880c962b 0x2c864f88368963f)))) (q (q (q (w 0x1220fec1cb03f9 0x1260fe8ad70852 0x77415883ab0791 0xcb444741fd83b6) (w 0x5442a84ad79116 0x2c9624283f89647 0x13d4257846308d6 0x1cd2593c5550aa6)) (q (w 0x192c35146cd8d9a 0x2bde1988af68e6b 0x26da594c0fd02f5 0x165c57b4b2b8876) (w 0x3540bd45978a22 0x2cbe07d817a965b 0x2cc60e885bb0b61 0x1a7a599c9a10f71))) (q (q (w 0x10fc2394b358ade 0x18403185fc966f 0xcc40d488029673 0x2cee4a283090dee) (w 0x17d259ec43b08e5 0x19dc598843b164e 0x2cfe19683ba964f 0x17da5a0c9950d0d)) (q (w 0x8a41444b438c0a 0xcc1434b4583d2 0x1ad426f857e968f 0x2d2e11e82849693) (w 0x1aca5a4cb490d61 0xc2a5a6c64906fa 0x18143574b4f950a 0x2d4e05c817a96a3))))))) (q (q (q (q (q (q (w 0x22c25aac32d1079 0x18ea5abc6750ce6 0x1840bb4b598582 0x2d7633885b096b7) (w 0x15e25afc6790b61 0x2d862a785798aee 0xc325b1c4dd0cd5 0x2d9e1db8b65948e)) (q (w 0x544c880ef09f9 0x211c03a87dc96d3 0x2db60a9855096d7 0x153c1ed84030af1) (w 0x2a141b24b6f88e6 0x98c1424a859616 0xa125b8c25f1617 0xbc1004b738426))) (q (q (w 0x2dd614282890426 0x2dde58a80610511 0x1ffa5bcc2c106cd 0xc2452d83310352) (w 0x15dc259854e96f7 0x2dfe26b84be96fb 0x11c25c0c3470791 0x3ac00b4b83890a)) (q (w 0x17fc3134b8581e2 0x2e2626f86b4970f 0x2e2e1ee83df0aa9 0x1d1c3adc7b50eb5) (w 0x2e3e3248684971b 0x5d23a9c7b50ea5 0x15c45154b918362 0x2e4e24485a09457)))) (q (q (q (w 0x1aca5cac5d10d0d 0x10841134b97873e 0xcc44794b998846 0x2e76017817a9737) (w 0xfe25cfc54d02f5 0xe3c40d4ba18ae6 0x2d6e5ad82849747 0x11aa5d2c4db07f1)) (q (w 0x1841424ba78806 0x2eae0a5817a9753 0x189c315821f0bbd 0x2ebe26e83f8975b) (w 0x2ec6289851907f1 0xfe25d9c4890c55 0x107c1fc4bb58a56 0x2ee62ff8afa976f))) (q (q (w 0x2e825ddc4d507f1 0x1ef43b14ba18ae2 0x2efe2858684977b 0x11c25e0c06308dd) (w 0x120c51d4bc3883e 0x28ee244846a8907 0x1fc63fe87f1002d 0x2f161e782fd0799)) (q (w 0x1b3e36787b90d49 0xf940018af10e8d 0x1aac182866e95e3 0x7560ea80168cdf) (w 0xf341e5821b06bd 0x2f260a78176978f 0x2f2e2d3845f0b45 0x2f360bb80b513ed))))) (q (q (q (q (w 0x168a5e7c2d706f5 0x1aba5e8c5a5084a 0x4ec4104bd389ba 0x2e642044bd59232) (w 0x2f5e0d781769733 0x16422d7c5bb0b5d 0xfcc2c14a37946e 0x6ac53a45818b02)) (q (w 0x2f6e21d846a97b3 0xeea5eec5750d65 0x229456b830d148e 0x1f42523c88b111e) (w 0x2f864458bdf80ea 0xc3408b80c50591 0x1ed438d86e30e26 0x1cf437d87c50f5e))) (q (q (w 0x19541db81d30e72 0xa12371c64b072e 0x96c4d447138546 0xccc19b84d108a6) (w 0x5940b386a30d4a 0x1ce437487b9076e 0x2f964cd859097c7 0x2f9e2aa84590aa1)) (q (w 0xda25f4c0d902dd 0x1ef43794beb871e 0x6e424885a497db 0xe419d811897df) (w 0x16c633b85b08073 0x60c1cb813517c5 0x2fc6512836897c7 0xeda5f9c26b0d5d)))) (q (q (q (w 0x290c1db4bf5872e 0x185623186149487 0x1b3e29e86cf0ed5 0x5442aa85f306f5) (w 0x2fde15886288be7 0x13bc5fcca5f0b29 0x1db65f6876c97f7 0x2fb60a285431302)) (q (w 0x1d64001807308f5 0x1d243da87b70d72 0x111402a83e50e8e 0x128c24e8af088f7) (w 0x14b429383f8893b 0xa2c2e8862c8d73 0xce41dd86870e8f 0x1d662928bb48e93))) (q (q (w 0x18b431382670c29 0xbec1828374976b 0x2ffe4cd859497fb 0x294a600c13302dd) (w 0x300e5f480d90a0e 0x30163e381810fd5 0xa22603c55d0a85 0x10c42374b7396e6)) (q (w 0x302e51085909813 0x1e043d04c0d8a82 0x112607c7710c6a 0x1cdc3aa4c118442) (w 0x304e00184330d8a 0x182e21b860b0be9 0xf3a60ac1a702f1 0x292c3b34c17856a)))))) (q (q (q (q (q (w 0x306652c830c9497 0x18144534c1b82de 0x14a406d87f2983b 0x1d944c98590983f) (w 0x30862e783109327 0x3943bf87810e42 0x2ffe5ff816e9847 0x5ba612c48d0f9d)) (q (w 0x309e0728a5394a6 0x5ca614c1971029 0x84c0ff41738352 0x30b62af88149857) (w 0x1ddc61187c5134d 0xf924d3c0e50b22 0x2ef4277474f8e9e 0x4740454bbd8f76))) (q (q (w 0x30be2e4830e9847 0x267c38d4c318d06 0x30ce1868591133f 0x30ca61aca1b0d49) (w 0x222c4478ad70322 0x30de23a85929867 0x11ba61cc1b7145d 0x280c34f4c3b8912)) (q (w 0x229c2ae858d187b 0x269a61fc6490cb6 0x10242394c41831e 0x1d9a621c8930cee) (w 0x159440a4c458f02 0x31260da85a6988f 0x164a625c9fd079d 0x8740f34c4d9346)))) (q (q (q (w 0x5f4304862d0256 0x164419185d10fe6 0x1de4342868115ee 0x1a7c3dd87bd0f56) (w 0x216461f855d08ea 0x197c32485ff113a 0x196c45384e309ba 0x30fe5c9889889c7)) (q (w 0x229433c888b09c6 0x137c26e88970ce2 0x2fd42b28c3489c7 0x223c56b88151556) (w 0x1fcc2d181b702fa 0x138c560850b1132 0x137432d84df114e 0x19dc44a86790bfe))) (q (q (w 0x138e44b8671114a 0x1e0c627c74317e9 0x223c56b881518a3 0x5d40be81a90b22) (w 0x5f44fe8a1498a7 0x20dc07289a71866 0x2dc30481e718a6 0x216400b80bb05a6)) (q (w 0x222c44f8893113a 0x19e421f855d0572 0x19c44528677112a 0x19c433b8539183a) (w 0x160427242d39132 0x1a6421f80170162 0x138c323889310b2 0x5f40bb49a78bda))))) (q (q (q (q (w 0xb4c4d38c1c93fb 0x17b42718647112e 0x1d1439142d39886 0x269e53e81768e47) (w 0xb4c53ec48908e1 0xb4e33b88930812 0xb4c5608a7d1131 0x19c444986770812)) (q (w 0xd9a169cc430876 0x26c42714c1d871e 0xc423944e389be 0x3c46294c3382f6) (w 0x90c1b98c329887 0x191462085fd106e 0x222c00288590572 0x19c456088950cf2))) (q (q (w 0xe3c40a4c338cee 0x191c2f78375111a 0x1f04352837d1866 0x16343e7877f0f02) (w 0x15742378475091a 0x17fc3028609114e 0x225c16984e3113e 0x19dc33888991582)) (q (w 0x314e0d681789867 0xc41e4836f02f5 0xac431684710446 0x301c1be89c498ab) (w 0x1f143e0876b0d4a 0x27163bf87770f02 0x18b462bc223079d 0x274c3f94c598562)))) (q (q (q (w 0x223c0c881a3106e 0x164423a817d18b2 0xb440f389c50b1a 0x2b0444b889d10b2) (w 0x301a4e2c6770ce2 0x1f143b588150276 0xf2c0be85910eee 0x1a1c2e489e298b7)) (q (w 0x1eec3de87ab0e3a 0x223c56b83850d4a 0xb744f682f718b6 0x182445389c5111a) (w 0x191c15c8c2d0c0a 0x30cc21885ed0be2 0x17fc42c88991582 0x19e44458007113e))) (q (q (w 0xb4c2718671114a 0x30ec38ec677112e 0x27160db83ca8f77 0x150c3d687af0edd) (w 0xcc42b281350d0e 0x6dc2e887f3102a 0x30ce1588c590c5a 0x1d9c34385c709dd)) (q (w 0x1c843e287810f52 0x30cc56b830d0e36 0x1b8a38dc88b01ca 0x36c5218a470526) (w 0x1fcc40a8aab0f9e 0x5e40be81ab035e 0x11c44478ad70062 0x81438d883718aa)))))))) (q (q (q (q (q (q (q (w 0x215c1b082d103ce 0x222c44e889b10b2 0x229433b88950cf2 0x229c24482b90ce2) (w 0x5f46238bec8dc7 0x2d944f3471b8796 0x39438d888f15ae 0x6bc15b471b9116)) (q (w 0x11c4018817913ee 0x18b4145871b106e 0x27b40ee82f70bbe 0x229c371888d05ba) (w 0x216430286090912 0x19e4003889f113a 0x225c33888a5112a 0x274a16ec2b90cee))) (q (q (w 0x2c345f146e38356 0x6dc40a888f15ae 0x2e4c45385a70aae 0x20dc07286050912) (w 0x142c28487f30dc6 0x191c15c82dd09fe 0x1c743dd84310bda 0x226c42b8891112e)) (q (w 0x19dc44a86791116 0xb4c2718671114a 0x17f41b9824285bb 0xdd444645098c8a) (w 0x1a9238dc37d071e 0x1c763bf87810f82 0x155c23784750b1a 0x191c2f7871b0a9e)))) (q (q (q (w 0x226456086090a12 0x2df42b888a7102a 0x17fc42c85550a9e 0x138c3388677000a) (w 0xf22169c2dd05a6 0x10ec16944e38562 0x181c1fc42d385ba 0xb4e44e889305a6)) (q (w 0x205216eca210b25 0x3940b7415d82ba 0x1d343ba87a48a13 0x312a32bc3e50cae) (w 0x223c3e787f3056a 0x5f40c8818f0316 0x13b238dc89d10b2 0x1e963bd8767949e))) (q (q (w 0x1fca3ddc4310bf9 0x6440d188371412 0x10fc23749ed82fa 0xcc40db87f2948f) (w 0x5a586c88b15ae 0x3022204c409166e 0x163429e8b3788ea 0x1f143d787770ede)) (q (w 0x30323b2c7610eca 0x274c621817d025a 0x36c07287f3106e 0x2164204876509da) (w 0x157444a888b1126 0x225c61f88a51582 0x12dc25984d309aa 0x181430388a707f2))))) (q (q (q (q (w 0x126c33c86770ce2 0xb4e449889d05a6 0x11ba204c6590d5d 0x2df624184b7886e) (w 0x2f8e446814506d5 0xfe2619c1a902f1 0x4b42a14b7d96fa 0x310e555888e987f)) (q (w 0x1632623c1450a85 0xf92625c4ef14be 0x6c45e5474d8e9a 0x10dc23f846e98ab) (w 0x205262ec3f918b7 0x11fc5d64c5f833a 0x2e365c683e498c3 0x63c44782b50f9d))) (q (q (w 0x1e043b84c638322 0x31960aa85548ee3 0xc324bec97d0ed5 0x12245d64c6781ca) (w 0x31ae2bb86ae98d3 0x5e2628cc510b21 0x5743514c6d81e6 0x1dbc3df8591180e)) (q (w 0xeda0aec55d0ef6 0x31c63438c6f9316 0x196c639c57b0d5d 0x31de35788a698eb) (w 0x310444582d717c5 0x79a5f1c2b90aba 0x31065fb86290556 0x1c6c63181db1569)))) (q (q (q (w 0xdf41e4471b913a 0x169426d85a698f3 0xb4c44e8c6898f7 0xdb41214c698ce2) (w 0x17d4323806513de 0xdea63ec6b10bee 0xfec096888d135e 0x1c6c2778bff1302)) (q (w 0x274c4d3471b81ca 0x30c27249a78352 0x14e419880db022e 0x160c0cd89a70fe6) (w 0x22544498859102a 0x226456083f3114a 0x160e2e886288a73 0x6941dd86870516))) (q (q (w 0x1fca4d3c88f15ae 0x222c06a80db1866 0x12c0358c12935f 0x4ec5c28167180e) (w 0xc0c40a81210336 0xac41be81e7008a 0x274c1e783cb0556 0xc8c19887f30352)) (q (w 0xffc2e384a30d0e 0x22344d784ef09da 0x191438d88370a72 0x224c42c88571122) (w 0x1a6429d888b0bc2 0x1d1437786e70df2 0x1f143b587610f06 0x1d043d889a70eee)))))) (q (q (q (q (q (w 0x15742c6877f0f02 0x225423a848d0f9e 0x2b0444e8bad113e 0x229463488990cee) (w 0x12e16986790ce2 0x5ec06a8c2109dd 0x2f8c6038837025a 0x191c11484310572)) (q (w 0x1dac02585f70bea 0x1f1439087330ec2 0x16343bf87770f02 0x1f3c33c888b0aba) (w 0x22645608475091a 0x227c33b889518d2 0x22741698671175a 0x6a419887f28097))) (q (q (w 0x174411183cf0d0e 0x20dc0f38bf70562 0x269c38d83a7074a 0x1d043d886f90ec2) (w 0x1ddc3c087450f8a 0x19142c6877f0f06 0x1ac43578c7d0aae 0x12343e7804b114e)) (q (w 0x227442c8bad08ea 0x225433c888b05a6 0x31a444c8ac1114a 0x2232025c6770ce2) (w 0x142441b85f317d6 0x1e043a287330df2 0x4b40cd877f0f06 0x163440a82290c8a)))) (q (q (q (w 0x17ec2fa85550f9e 0x26c421d848d0aae 0x2eb423a8c6b114e 0x2264560804b112e) (w 0x19c4169889d18d2 0x19dc44a86791116 0x14e651886ae8097 0x22740258c6107f1)) (q (w 0x12e33882d31126 0x1a142e88c4115ad 0x5743d787ad0d02 0x196c453843b112e) (w 0x2eb422b83f90cbe 0x10c463488991582 0x12c324863d0bea 0xb4c449889d10b2))) (q (q (w 0x19dc33888a50cf2 0x5762e886808097 0xeda2f9cb330d45 0xf8459846f9961a) (w 0x1d861ed8b308e37 0xb8a2d7c1d10b5d 0x72c10142e3839e 0x12f61ef84bc8407)) (q (w 0x19b2335c5c10cd5 0x73c170466d8b82 0x90e0e6824285c3 0x922122c1cd0489) (w 0x7341234249839a 0x12fe1ef84be848f 0x802260c3df0981 0x73c17242018396))))) (q (q (q (q (w 0x1dae2de89e485cb 0xb7a334c5c10cd1 0xf7422142df839e 0x1dfe1ee89b88887) (w 0x2dfa2efc5bd0bbd 0x17045b147ad87be 0x21660e88b5c8f8b 0x19ba4d7c1d116bd)) (q (w 0x7442d8466f89be 0x8c60e282308b63 0x10ca2ebc5b50bad 0x71c164443387aa) (w 0xb1e0e382c68593 0x12b2301c5b70c05 0xf5c25444ad87ae 0x12ae1eb84aa8953))) (q (q (w 0x10020e1c1c303e5 0x7242d641f387a6 0x16b65328a6c8803 0x2dd24dccb7b124d) (w 0x71c4f049e5963a 0xcf6441833c93c3 0x2e62532cb8b164d 0xf546094a6d87b6)) (q (w 0x2a860088aa0963b 0xa24ec3d70939 0x1b1400146c38d86 0x1af635e80028d8b) (w 0xa35fc6bf0005 0x1bec0e940038d82 0x1bee37e81d28d83 0x74a37ec6ff03a5)))) (q (q (q (w 0x1c2c10841d38e06 0x84638482108dff 0x11521f2c74b07c9 0x1e5430e44558eae) (w 0x1bae3de86ea8c3b 0x1bfa108c7af0421 0x1e6422a46ff8f32 0x1b963c086e488ab)) (q (w 0x1b52376c7810dd9 0x1d1437346d58e8a 0x1bbe3a286ee8dcf 0x1c1a381c7b50f09) (w 0x1edc3c347078f6a 0x1c2e3db87148e13 0x1bea35ec7b70d79 0x1e9c35f46fb8f6e))) (q (q (w 0x1bf63d386fc8d7f 0xf92001c7970005 0x1dd43af43e58f2e 0x1b0e3ba86c28e2b) (w 0x1b6a3a2c7750e99 0x1cdc38746db8e6e 0x1cae39b872a8e1f 0x5a362c7370d89)) (q (w 0x76400b41cb8396 0x7460e8801683b3 0x5a0e6c1cd002d 0x75c00b41cf839e) (w 0x1cde433801683af 0x5a3a5c835002d 0x220400b474d90f2 0x1d7e40980168eaf))))))) (q (q (q (q (q (q (w 0x5a3bac885002d 0x1f3400b478190fa 0x2600481e6802f 0x79a007c00f03cd) (w 0x21a40f340138026 0x16cc1ec840083cf 0x1e161f085ae8803 0x21623b5c2190ed5)) (q (w 0xf844d7478787c2 0x19be2e0866e8f2b 0x7422d8c3e10b61 0xf4439b41d187c2) (w 0x79e48181e68e6f 0x1d323a5c8410e95 0x243c3ab474d920e 0x1d7e40f875e8eaf))) (q (q (w 0x1e023bac9130ee9 0x1f5c00b47819216 0x1e5e1cf8a68802f 0x300a3ccc0051541) (w 0xfec23547a78316 0x1ed630b88a08f5f 0x99c0ed85df0c59 0x1ef65d687b795ba)) (q (w 0x227a3e6c13b1839 0x31a4409c8a10c2e 0x216659986a0906b 0x219e0078009039d) (w 0x26a2434c383076d 0x91a43cc5d30baa 0x1b0c38c487d80c2 0x220621a846e8e33)))) (q (q (q (w 0x1422442c9890d0d 0x205441b8903826a 0x26be3078bac9353 0x189c316826715b9) (w 0x2a861ca86c694d3 0x1a94593c8fd0a85 0xe3c2b2813b1663 0x2d7e22c846e96bb)) (q (w 0x5e25b1c0f313ed 0xa2c1dc4b758202 0xeec4c5868696f7 0x18ac313828b0ba2) (w 0x4c004872696ff 0xd3c1558b85801e 0x22741e583cd06aa 0x2f8e003815a9733))) (q (q (w 0x1fcc40a813517d1 0x29125f5c17d036e 0x17fc31587730516 0x1d9a609c5431807) (w 0x1ad23b3c6f50a16 0xc8c63c4c1d873e 0x31062ff869e9867 0x13b2630c8fd0a81)) (q (w 0x142c06c85411516 0x35c6184c698942 0x225433d888b161a 0x20dc3f9813518d2) (w 0x14f2586c1b1036e 0x228c44a84a11812 0x19ec37c4c69906a 0x2c344478aab18d2))))) (q (q (q (q (w 0x1d0c3918a1f1312 0x1a7c3e187b90f7e 0x169c0be8bad0bfe 0x225c40a84db0aae) (w 0x20d4451864b0ae2 0x22741fc857b114e 0x2294244889f1126 0xd441ab8b848df3)) (q (w 0x1db42a04b0d913a 0x1fcc09a8be918d3 0x5f40d881b7106e 0x14f460186ce98f3) (w 0x223c555846f0862 0x122463d817d18f2 0x155c33988950942 0x225c40a857b114e))) (q (q (w 0x224c44e83f90ae2 0x1be641a88a30df2 0xe3c09d8c610d45 0x18d42f4869e9807) (w 0x11c22f4ca610a7a 0x1e642214c61953a 0x150263fc46f18fb 0x320635187cd0c66)) (q (w 0x17d2641c977076d 0xb0460d4c858bfe 0xe5c50e86a2990f 0x1d9a50ec64b0aca) (w 0x12845f5876781b2 0x6dc3f981b1106e 0x322606d84ec97d7 0xe5c364c6c90d09)))) (q (q (q (w 0x2e4a645c64b0aca 0x122463d4c8d8df2 0x323e449889d07f2 0x1ea41db8b4d0d09) (w 0x2d363b48a550e86 0x324630187450f21 0x1e2c2eb4c9384b2 0x172c31a4c958df6)) (q (w 0x227c64cc4e9192f 0x1a143d48a55159e 0x273264dc3390c96 0xce464d88a7169a) (w 0x1fcc2508beb111e 0x144c293859f112a 0x323c0be8c8d09fe 0x1be4449889d07f2))) (q (q (w 0x2fae41a88a3114a 0x13a2647c0ff02f1 0x153423749b5936a 0xc3431986849937) (w 0x327e0228126993b 0x1d22650c18717d1 0x1bd437889890e72 0x134c4d888129947)) (q (w 0xfe45f58897191a 0x1be637c8893113a 0x1c9a5f5c1ab1411 0x315a5b4cb6901f2) (w 0x112458e4c57843e 0x300e2b28c02994b 0x329e155839d0799 0xfe437c85251919)))))) (q (q (q (q (q (w 0x154a37cc893113a 0x19843574c8d825a 0x159409d8c809953 0x4d42b285409903) (w 0x19243258c769957 0x32b618286b498ef 0x1dba657c3050cd5 0x303c29e4cb18f3e)) (q (w 0x1abc65786b4981f 0x2e1644e8b84995f 0x12aa659c19d146d 0xd545c24cb5971a) (w 0x1ad265bc3a5079e 0x136c5e94cb984c6 0x32ee0d183b697a7 0x2e644474cbd8672))) (q (q (w 0x9643014c5f98be 0x180a65fc69f0d46 0x17445c3478f8f1e 0x310a660c6810d3e) (w 0xad41e64c438352 0xd541a78b849987 0x108420e8626998b 0x18ac2138628998f)) (q (w 0x332e15a862c9993 0x13a427780a50959 0xad465b8b98999b 0x6740cd888f0f9e) (w 0x32de61487f302fa 0x224c1fc84b30095 0xabc5c24ccf913a 0x28cc1e583cf074a)))) (q (q (q (w 0x6740cd888f0f9e 0x2ac2544cd182fa 0x17d2254c6370c6a 0x232669c6070872) (w 0x33143f94cd588ba 0x6740cb8cd1111e 0x33463028cc6998b 0x1a8c66bca030b21)) (q (w 0x336e508859099b3 0x1e4465f4cdd876e 0x5f462f4cbf8e8a 0x2e342544cdf8b26) (w 0xdc412f8242971b 0x13f2670c5510d6a 0x33842bc8cc716d2 0x32ba5b4c89d1126))) (q (q (w 0x11045b484af0a8e 0x1c6c2fa85f70872 0x32dc5214b698c0a 0xe7c40a888f15ae) (w 0x1ad463b837d0746 0x338e1cf837899c3 0x32ca3d2c7a50b21 0x17743134ce58706)) (q (w 0xb82674cbad19cf 0x33b61bc8ceb85ee 0x28640b74cef86f6 0x109421589f89433) (w 0x3e4077872699e3 0x154c05e84be81df 0x33d624185a499e7 0xf2c09480ad0255))))) (q (q (q (q (w 0x33d428985a2815b 0x29844c48cc099ef 0x33e620086349983 0x305a67dc56f0b25) (w 0x223c3e787f306b2 0x5f40ce819b032e 0x1bf4386823099fb 0x3406134809099ff)) (q (w 0xe3c681c71d0b25 0x183c3574d058ade 0x674519888e9a0f 0xc8c1dd4cc5998a) (w 0x342e30385f49a13 0x145628f851507f1 0x147e298852907f1 0x25c2298c359079d))) (q (q (w 0x189a4b8c4db08be 0x86c5c24d0d8c0e 0x33ce679854e9a1f 0xeda688c35b1709) (w 0xe141dc4d13870a 0x18341d186b49a2b 0x198c1d086b29a2f 0xde405d82e09a33)) (q (w 0x3645fd4d1b86ea 0xc143364d1d8316 0x347e0be81788cdb 0x1be2690c25d056d) (w 0x1512691c3ef07e6 0x120c4fc4d258862 0x34a61c28a369a4f 0x3432695ca210a85)))) (q (q (q (w 0x1de42c64d0d8906 0x10c450f853c9a5b 0x34c650885949a5f 0xfe2699c0d702dd) (w 0x155c6464d3588be 0x1a7c23a8b86991b 0x15743bb87b90b1a 0x18b43048d0e970f)) (q (w 0x18443584d0f8c4e 0x34e61ce83c89a6f 0x32023d7c4310f5d 0x1ebc29e4c81871e) (w 0x1ebe52a8a1f09d2 0x205269dc43b08dd 0x1ddc2c88cfd99fa 0x13b269ec4ff0f5e))) (q (q (w 0x11fc3b283f9183e 0x224c2508d3d084a 0x1d9644a84ff113a 0xfe460fc4d31361) (w 0x10ec237842512e2 0x185c4508cd31a7b 0x227c4458765112e 0x224c33a86730f0e)) (q (w 0x1d964518899113a 0x7ca450c9710d5d 0x1b1458e875107c6 0x150401280590142) (w 0x28627684e90a7a 0x7ce14b86fb0e21 0x299c14bc7530865 0x1bee38d85f487c7))))))))) (q (q (q (q (q (q (q (q (w 0x1c4626f84d71361 0xfe23a8c5071911 0x26a23a9c5791952 0x2e124d4cb990352) (w 0x90c1cd8627043e 0x17fc2fb862b04be 0x2e664d4837d0d4a 0x32fc145869b0771)) (q (w 0x1a6e2ff844f0c56 0x2a74018802d024d 0x1a6c55586ce9913 0x140c2808b99111e) (w 0x1d442c885930fe6 0x26fc52787790f72 0x1dbc5448a1f0e86 0x10c421f853d0ee6))) (q (q (w 0x1e1c448889b08de 0x128433a888b113a 0x229c33988950bc2 0x90c1d08b848d37) (w 0x176c21f89ef0d62 0x27e42fa85f70d12 0x1e1c67e869b0c0a 0x1a94453469b913a)) (q (w 0x26a42ff860506fa 0x14f43f984310bea 0x295450f8a610ea2 0x1e0c3bb8779137e) (w 0x22743c38cfd0b26 0x19cc44a86751116 0x1a5c1a98d109353 0x187c453869f0c92)))) (q (q (q (w 0x17d42ff86090c0a 0x1d4429e87f30862 0x1de452a8a1f14c2 0x223c0d285930eee) (w 0x11d424687cf1352 0x222c44e87870d36 0x19cc44a84a10cea 0xeda34dc89f0f6a)) (q (w 0x164c3c187431556 0xc8c586888f034a 0x1f3c1fc87110d2e 0x123424286050c3e) (w 0x98469d847508c2 0x224c21d85f50bfa 0x1a6c44b889d0f0e 0x1a6e44c88a30eca))) (q (q (w 0x1d9640a819b0f9d 0x1a6e44f869b0f69 0x2e1a050c4a10141 0x33043bd415d82ba) (w 0x1ea40ae49a98ef2 0x29545678c9882bb 0x2e1e250864b02ba 0x1874567870919f1)) (q (w 0x12843258b8702ba 0x187621886fa82bb 0x26d2384c4db183d 0x2b5a4dac9b10936) (w 0x1dec4c486850cf6 0x10dc6854b878b22 0x26c464d85529733 0x34ec44b4c1f8876))))) (q (q (q (q (w 0x26d621d89b49933 0x302574cae90a79 0x26542c84c9b819e 0xe9c1d28b84932b) (w 0x33061f7857e9953 0x229c3028b51175a 0x227434086490c96 0x192c4d44cf9914a)) (q (w 0x33e42e889f9114e 0x26a6452877b1312 0x33e42e88ccb0ec9 0x192c35187bf1312) (w 0x31641be8ca9114e 0x27b43f9888f18be 0x26a42c8817d1852 0x2e6445288991a76))) (q (q (w 0xdda3b2c89d0b62 0x32fc1be8449187e 0x1ac24d4c6a30d3e 0x18141cf8ce109be) (w 0xb0444689a9114e 0x170c2e986370572 0x224444d8b870d02 0x26a626185e11116)) (q (w 0x27bc21f839f0485 0x17dc2fa89a70d62 0x192432588a70c0a 0x2e1e62088a6934f) (w 0x225c21d8b690bea 0x264440a819b1352 0x26244d38af70fe6 0x1d0c50f8acf14c2)))) (q (q (q (w 0x1e0c3bb87790ef6 0x12142c687cf07f2 0x224c3b28475091a 0x2e6444f867b1116) (w 0x2264451869b114a 0x337a3b2c89d0b62 0x1a7c65f837d089e 0x226c3bb87b90d46)) (q (w 0x11a45d647cf9122 0x126c27e89a78806 0x10fc44b80ef0a7a 0x17fc22485f50876) (w 0x226c44e869f197e 0x229432585e11122 0x301c253847a9353 0x164c23dc1351956))) (q (q (w 0x2b9441b4c29830a 0x226c56b88151852 0x30a633d88571122 0x52441b847b1029) (w 0x291c39380cf0182 0x224444d859308ea 0x309462c447b90ae 0xe7440a8b850336)) (q (w 0x27b462f888f0736 0x101c1fc847b02fa 0xb0427e888d0806 0x18d431b849b0572) (w 0x1a0c61885c301aa 0x19ec44588931852 0x22742d88b99113e 0x1f3c5678a1f1482)))))) (q (q (q (q (q (w 0x337a23dc5e10c96 0x2ce4304824306e2 0x29942fa85fd08ea 0x11ec44b843b1a76) (w 0x1f043df8a0f1312 0x192c3e78a1f1352 0x22742d888a5114e 0xe7c5a4447b8bc2)) (q (w 0xb04341888d15ae 0x222c60786390b86 0x26243cf889f0cf6 0x1f3e44b853d0ede) (w 0x1f3c63b84d50afd 0x3bc4d384fd0936 0x2da42fa8431087e 0x143c27f847b0c0a))) (q (q (w 0x2e6428887f30a1a 0x228c34d88a50eca 0x1ed444e85b11132 0x12843d740ef913e) (w 0x27e45c3862688f7 0x163434084750ba2 0x1d963bb87a90f72 0x225c2ff843b0df5)) (q (w 0x29842f0815d0d3e 0x2d420aec8a30ef2 0x18d237dc5790e22 0x225c25080a10b86) (w 0x11fc24283f90df6 0x17440ae88a713f2 0x224c3bd89890d02 0x178442b8891113a)))) (q (q (q (w 0x1d945678a1f14aa 0x11ec64c415d9146 0x1d940ae858d08ea 0x187429e415d9146) (w 0x15e223dca1f0942 0x11ec44b843b12e6 0x228c44e88930eee 0x32dc40a447b8c0a)) (q (w 0x163423a862b04c6 0x2d44358847b0b22 0x192432588a70c0a 0x225445188a502ba) (w 0x226434d80ef1582 0x108423840ef9026 0x11ee22c8ba482bb 0xf2c1e682a90b59))) (q (q (w 0x14f444b45ad873e 0x1a6e21b89848c3b 0x2c923b2c45b0c4d 0x176453447cf88fe) (w 0x2e9a42bc3f9090a 0x28dc447488d890a 0x33c45e983f89137 0x261c3c149858c0a)) (q (w 0x269e10d862c930f 0x14ce1f683f30a65 0x26a6239806302ed 0x1eda4f6c485151d) (w 0x1d9453447b788b6 0x1ede3db8bac8ecb 0x2b5e238842114d1 0x1872592c48d08e1))))) (q (q (q (q (w 0x2e642fa8ccf0862 0x12c169849b0c86 0x2a2423a8d2c8c3b 0x2274169861d175a) (w 0x1ed433886771582 0x3bc5c1861d913e 0xbfc6874b699132 0x226a5c3c1290246)) (q (w 0x1fcc5c381a91886 0x39406d828b106e 0x107c277862d01aa 0x2da41fd84210846) (w 0x222c2c8877714aa 0x19c4560861d090a 0x3bc33c8677112a 0x273c41b489b9132))) (q (q (w 0x10fc316872718c6 0x11c42378421080a 0x1874242889b02fa 0x121456b889901de) (w 0x3bc44c861d07da 0x1c9e22c8bba8c3b 0x18fc32186af0bea 0x2274449804b05a6)) (q (w 0x12c6638b828097 0x27bc123404b8c0a 0xb4e1bb83790c82 0x187444f804b0f69) (w 0x287c050404b81de 0x2862c8877714aa 0x1652077c323171d 0x29544da461d8a0a)))) (q (q (q (w 0x11d444c85950eee 0x226e0258557183e 0x17d42fe86090485 0x12c2b78814936b) (w 0x12d42a84b699132 0x2da65b488a6970f 0x2d9e1c282c116cd 0x1ed25c7c9c30b29)) (q (w 0x1ddc5c7489b9136 0x17dc21f8242971f 0x30b444b4ba58bea 0x1e825d3c04b1132) (w 0x183c6574bbb988a 0x10ec4fd4c0f87e6 0x1c6c5b48ba7183f 0x2b02612c89f0f6a))) (q (q (w 0x19dc6124ac18ce2 0x30b620284709853 0x2e9c614889b1129 0x30946148ac1113e) (w 0x178c350489b9132 0x2e9e25084ec9583 0x3312612c4a109d1 0x155c44c881502fa)) (q (w 0x12e5b4889b0096 0x5d244cc64b1485 0x2a2c278489b81f6 0x120c5e14b698a7a) (w 0x20d4449889d1a46 0x120c28d8bac9853 0x224c44e804b1a46 0x30fe5af85849863))))))) (q (q (q (q (q (q (w 0x12c69184830b4a 0x1ed2620c893113a 0x2ec4618889f0c0e 0x224c44e804b0a32) (w 0xee45dc86a48f6b 0x1ce43dc8aab113f 0x128463c87af111e 0x120c27f87b5112a)) (q (w 0x224c44e804b1a46 0x205445388970aca 0xda23d7cc4102fa 0x30fc2d047b59446) (w 0x227469184830f5e 0x34ea3d7c04b1126 0x224c44e8d230906 0x1ebe02587af1026))) (q (q (w 0x120c2c28bc30b41 0xfb4449889d1a46 0x12c3d788a3106a 0x1ebc61488a2902b) (w 0x120c23748a78096 0x2aae449889d1a46 0x2aac21d815d1769 0x1ebc4518815106a)) (q (w 0x348c24188a70b42 0x1ebe0258893113a 0x348c2958b7d1025 0x20560258893113a) (w 0x348c24189af0df1 0x12c3d78893113a 0x348c2418bc3102a 0x1be6449889d0096)))) (q (q (q (w 0x1684518815d1a4d 0x1ebc69184830df2 0x204c0258893113a 0x1be665483ca8097) (w 0x169c2d2852b1461 0x204e32e86b28f5f 0x20561fc84630c4d 0x336241ac5751725)) (q (w 0x66c66c48938ade 0x335c34f489d8ade 0x2aae09d8540914f 0x205a5dcc10102f5) (w 0x15746944c298abe 0xce44c385949863 0x30fe11d8378930f 0x132c177809f0e01))) (q (q (w 0x15041058255022a 0xedc1dc816702ca 0x1ddc3a186ef143e 0x1c1204fc3830f06) (w 0x82c12a84510996 0x314208ac16702ca 0x15bc51b44cb8ade 0xce44604701872e)) (q (w 0x310611e837a8e0b 0x3452621c0610399 0x1a92628c55d1426 0x8a41424c59871e) (w 0x30d468a4c5f86d2 0x318e120837a986b 0x3f43fa85071161 0xce466e4c7781d6))))) (q (q (q (q (w 0xe4c1db4c798a22 0xbc43514c998666 0x32a61c983b705e3 0x32de146828f0d81) (w 0x32fe1c28b211a29 0x14fe2c98a210a7d 0x74a662c55f19c9 0x20e2147c28d051e)) (q (w 0x16544cc817d02f2 0xde417b837a999f 0x22f430b88ba99bf 0x33e6311847099c3) (w 0x185c01988bd0bee 0x22e42d888bb0402 0x33f614282890426 0xdf418380d10fe9))) (q (q (w 0xeec1dc83230672 0x1e0c32f86450e86 0x69466783f90bee 0x22ac23a84850c46) (w 0x10dc23887d10012 0x11cc153829d054a 0x19f430b8033117a 0x22bc45d89e50402)) (q (w 0x84c14588c11172 0x297445a82850512 0x3c42e40d199fa 0x18d2667c8b90026) (w 0x22bc4dd4cfd8c96 0x26ee20f83ef1172 0x333a685c2a50501 0x61440b4ccf8012)))) (q (q (q (w 0x344634786269a1f 0x282691c12d06d1 0xa9c1424d298aba 0x34fe11e83789a5b) (w 0x314460388a9025a 0xee41be86b71186 0x1e0c3bb8743143e 0x188c45581a50b2a)) (q (w 0x350623a828b054a 0x18a434782190bbd 0x350414382850be2 0x25c427f84730862) (w 0x12343e88489116a 0xfe438488b309ba 0x22e44dd847108fe 0x186c45d44dd915e))) (q (q (w 0x13746a1c88b1a83 0x3516311828489bb 0xa1a53fc23d14fe 0x13746704d478c4a) (w 0x352615281c089bb 0x352e08080fd10b9 0x35360a580eb02f5 0xa226a7c4d30979)) (q (w 0x8fc6a8cb730402 0x22ec30b88bd1aa7 0xbdc3594d55800a 0x350e6aa8d429aaf) (w 0x22d22c6c55d0b19 0x320440b4d558912 0x2a2453087690d9a 0xfec27f8c250ec6)))))) (q (q (q (q (q (w 0x1e1c5d64d5989ba 0x22e45cc847f0c0e 0x30942508a8c9ab7 0x356e4dd8d5a9abb) (w 0x2c726afc5f10511 0x13cc26e4d6180aa 0x230c6ac88a89ac7 0x222c1448985047a)) (q (w 0x22ec54e861b0066 0xfe438488b309ba 0x22bc45c89bb1ab6 0x35666b188b1117e) (w 0x16426b2c9d91169 0x27826b3c55d1a1e 0xedc10582570156 0x34541b38c0d0d4a))) (q (q (w 0x15746548145070a 0x1a5434388c08157 0x1a941be83c90646 0x18b431585d10bfe) (w 0xa2234ac4ff054a 0x8f41ba89db0066 0x2ac44f88a906fa 0x22bc68786951156)) (q (w 0x157431884dd116e 0x29843c186cd0e86 0x359c3bd89890ef2 0xa94143469589fe) (w 0x2a7445580331a1f 0x22a4279818f0156 0x11a42468a7f0fa2 0x1d0c3668a610d2a)))) (q (q (q (w 0x22dc6b387830ef2 0x18c46a184dd09fe 0x186c44589851186 0x1c244598d591176) (w 0x22bc45c89bb07f2 0xcc6af40ab9ab6 0x12242378bad153a 0x222c26e87591762)) (q (w 0x26ec6ad88bb0c36 0x56a34ac8af1172 0x3440bd8a7f847a 0x2a7433880070062) (w 0x22d405588391ac6 0x22ec30d888b0d2a 0x356c1fc87091ab2 0x13744dd88b9115e))) (q (q (w 0x179c35040ab9a86 0x154c05e854e81a3 0x2ae0558ce089bb 0x136c4b88b5f07f1) (w 0x1c2635a88c28d2b 0x1d62445c44308dd 0xa1a4ddc5251a1a 0x134c2a84b5f854e)) (q (w 0x191c33e4d0d89b6 0x115c2214d438b5e 0x1644510853c9ab3 0x151454584e89443) (w 0x5340a4885c9517 0x357e031817a9ab7 0x1692667c8b9199d 0xd541e74d638916))))) (q (q (q (q (w 0xf2a6b4c2af1acf 0xc45924d6b869e 0x35be16d83769adb 0x11bc2388459176d) (w 0x141c5ab88c0976f 0x13ec0844d718a22 0x8641004d738062 0x35de0d683ce9aeb)) (q (w 0x35e61bc80bb06e9 0x333a6bdc2630c55 0x19aa6bec34f06aa 0xa226bfc63f09ae) (w 0x66c4084d8183d2 0x36162bc85509b07 0x11aa6c3c2c10c6d 0xbec1704d89890a))) (q (q (w 0x363613082849b17 0x363e0ed829d1569 0xeb26c8cb210771 0x36561318d9385ee) (w 0x21d2524ca490775 0x2dc0e74d978202 0x154c26a8d349b33 0x76c1244d358aaa)) (q (w 0x366e58a8d510402 0x11c26cecd5100c2 0x2c526acc4731ab2 0xa941424d9f83f6) (w 0x7340e582889b43 0xf6c1ee84729b47 0xa1c10a82009b4b 0x29261958a489b4f)))) (q (q (q (w 0x5e26d4c48d0fb5 0x6641dc4dab81fa 0x12343ee4dad8706 0x2d3e5a783669b5f) (w 0x11cc237841d1a69 0x36c621d85fc883b 0x18e2566cacd0c71 0x17fc2fd46398582)) (q (w 0xb041854db38862 0x36de17d86b09b6b 0xd9269cc2ab1a71 0x1aac3364db98582) (w 0x2d4e0a58b528cdb 0x36ee07f80fb1415 0x319425f84d50aa5 0x14006810898cb))) (q (q (w 0x36fe26a84be9b7b 0x1f726e0c1ef127d 0x10145c14dc3834e 0x2b5e2428ad69707) (w 0x1b2632585110d91 0x371607580f110e1 0x2eda309c6130d69 0x110a5dbc97109b6)) (q (w 0x108454e4dc788b2 0x372e20f8a9c9b93 0x1a6033806915e5 0x31609b80c502c9) (w 0x189a6e6c5ab0c6d 0x116c2fe4dcf8bb2 0x370445a4dd18bee 0x374e07284ec9b83)))))))) (q (q (q (q (q (q (q (w 0x1f526eac3971049 0x375e473883d031e 0x17da6ecc56f0b21 0x377611c8ddb8c12) (w 0x1d5a6efc5850b41 0x37864a9800f0012 0x234c007800910c1 0x29ce0a58a729bc7)) (q (w 0x240e681cb0501 0x30326f2c1e7001e 0x4c6f14de78a0a 0x155c2b287089bc7) (w 0x37960098de48e13 0x212c004800f0e95 0x19aa6f4c84b0026 0x1ad46f5c6b109be))) (q (q (w 0x3c00988649bdb 0x2b726f7c8eb0012 0x1186314862d08c2 0x1284601c64b1805) (w 0x37ce4ca86849be3 0x21926fac50511c5 0xde26fbc149029a 0x2fc2aa4df996e2)) (q (w 0x17dc13583749bf7 0x37f611c87950626 0xa026ffc2fd06e9 0x345a700c21b042a) (w 0x345e1d1860d1bd6 0x12f26f3c4a11bcd 0x2e243354deb89aa 0x2e263088d8e8cd7)))) (q (q (q (w 0x8dc306c60d0bed 0x37e61198df89c07 0x86c702c215050d 0x37fe17a8dfe9c0f) (w 0x20c2334c66b0cd1 0x21d2335c55d0abe 0x3826467814d0292 0x1682705c1ab02f1)) (q (w 0x14443f54e0d8aae 0x120c3164e0f905e 0x233c2af88189c23 0x385630286289c27) (w 0x30322cbc64b0b2d 0x40c0bd4e178aba 0x208c2b789389c33 0x192c49a466b8cd6))) (q (q (w 0x168c5e585849c37 0x387632c86b09797 0xdd24c9c993174d 0xbe41ba4e1f8742) (w 0x7de0fb82869c43 0x2702711c23d0bf9 0x389e0bc8e25805e 0x38a61f683ef0b09)) (q (w 0x2f42562c66b1589 0xd5c1e74bd19c52 0x191c11e85ae9c57 0x546b780bd1af2) (w 0x35be2a48dea8b5f 0xfe2716c6470cee 0xa1a717c491092a 0xa746f44e31805e))))) (q (q (q (q (w 0x15e42bf4e338542 0x38d626f845f1462 0x213271bc61b106d 0x8dc6ed4e398c2e) (w 0xb34009871b1c77 0x86c31442d985b2 0x38fe1cf83c89c7b 0x32b63028cad16a1)) (q (w 0x38d63588e350d69 0x390633183a10d61 0x181471cce39109d 0x269a722ce411c87) (w 0x185c42749a78bb6 0x392633087ce9c8f 0x21342ed8e151c8d 0x39361ab8e3e9c97))) (q (q (w 0x38da727c4830b41 0x38de4268e4b1c66 0x38fa725c4750c59 0x1f3c3164e518562) (w 0x38de71b8de89ca7 0x38cc1214e459c8a 0x17dc2fa8e1500ca 0x1e1c4268e470c0a)) (q (w 0x39142ed81dd1096 0xbf472186b08487 0x391a72ac6630d2e 0x18143584e4796a2) (w 0x18ec1be8aaf1caf 0x1dbc366879f06ce 0x128409d8aab0ee6 0x155c2bc88451022)))) (q (q (q (w 0x391c428884b1082 0x396630f86ae955f 0x210c42882c1155d 0x19d433986711072) (w 0x198c4268e550bb2 0x391441d82431bd2 0x21045188e468487 0x1a4c7234aaf9096)) (q (w 0x2bec6624e47909a 0x183c35883a5107a 0x136c422881107f2 0x211c723857912e2) (w 0x1a4c6f4884d155e 0x212c42085db0bb2 0x90c27f8e451076 0x25c44fc8e38955f))) (q (q (w 0x2abc12188411096 0x198c5a88e388487 0x2112121c2431c6e 0x155c35a4aaf8aba) (w 0x38de21d8a3a95f7 0x2da2722c48b08dd 0xa641424e478942 0x236c28587f69cab)) (q (w 0x230428587f49cb7 0x141428588029cbb 0x203428389449cbf 0x14443ff4e619cbe) (w 0x39844938e639236 0x250428388089ccb 0x202c28389429ccf 0xa641d383c89cd3)))))) (q (q (q (q (q (w 0x76c1358ab49cd7 0x19ec6fa88f29cdb 0x8dc1424df58cea 0xfb435c8a169cdf) (w 0xac41558de89ce3 0xd5c1a88de89ce7 0x2e9c5dd863a9ceb 0x8641434bbb8942)) (q (w 0x2b5a73cc21f1cef 0x110c4b94ad787da 0x176c2304e7b87da 0x34ce0bf8d329cfb) (w 0x366273fcda50395 0x3a061bb83790476 0x1123aac70f0ea9 0x6944234e838846))) (q (q (w 0x1ba4ebc9d70f96 0xabc6674e8580be 0x2ec42d34e878552 0x3a2e33383f89d13) (w 0x3a361c1819d144d 0x3a3e07580f110b9 0x110c1f683f30a69 0x16ec3c34e919b7a)) (q (w 0x1e562dd87948f0f 0x19b22d8c5bb0b61 0x16fc30a466d89be 0x36ee0818dba8c2b) (w 0x375a6bec3491af9 0x6cc6b44dd793ae 0x3a4e01982009ad3 0x11ea72fce5f1cc5)))) (q (q (q (w 0xf7c393447b87ba 0x398e0798e8e8e4f 0x31da635c65b18d5 0x4c4334c7781f6) (w 0x373e2428dce90cf 0x2e22747c0f11829 0x10945e14b8983c6 0x37f60f18dfc884b)) (q (w 0x32d268bc1e11a2d 0x19cc5d64cb587ae 0x34762838d1c9d2b 0x369a1f1c3d507c5) (w 0x2e2c69a4da7800a 0x1c060ce87009a6b 0x21e273ec1db1cf9 0x1c08548798b6a))) (q (q (w 0x79c4334107820e 0x16be16d85ae8217 0x31e2433c1e31b1d 0x4ec04f4c798346) (w 0x18c2a58442813f 0x378e4698de29b1f 0x3a5e002800702ad 0x2b6a74cc2a71c21)) (q (w 0xbc0bc4e9b872e 0x3a7e2ab85509d3b 0x10725f1c00517c5 0x2b1c1e44ea18876) (w 0x3a960198d749d47 0x37941a083a50791 0x9841244ea7956e 0x2b72754c5f100ca))))) (q (q (q (q (w 0x9241424eab87da 0x16f42df86289d5b 0x3ac60ee81fe9d5f 0x2ad2759c26b10cd) (w 0x3ade1438eb583ea 0x2a72755ceab0bbd 0x2c1a75ccd591cf6 0x65c40d4ebb80ca)) (q (w 0x3afe06a83209d7b 0x3b0642381b90f95 0x1cd2761c47b0b49 0x2272762c54311fa) (w 0xefc3584ec78c96 0xff61fe849c877f 0x127607d80ff1b45 0x1cd2764c43b1629))) (q (q (w 0x10ec4b94ecb871e 0x3c0098da29d9b 0x7ec07f83209d9f 0x3c00987749da3) (w 0x3b564ab8ed38012 0x3b5e002843f160d 0x3b664958ba71235 0x192c4944edb9286)) (q (w 0x32b447a4edd924a 0x3b8631185f49dbf 0x27a2771c2a51695 0x26543434ee58466) (w 0x3b9e05a8158932b 0x23f665588fd0d45 0x6f2774c42f008d 0x1ba775c48d0912)))) (q (q (q (w 0x1dac238446788ce 0xe6c6f24eed850e 0x2d41bb4eef873a 0x3bce43e83769de3) (w 0x3bd61cd81e1157a 0x2e0277bc6051839 0x184435a4b818562 0x3bee25086349df3)) (q (w 0x19a630886691a6d 0x256a77ec39903a5 0x3bfe4ab89530c96 0x1dd4514864b1bc1) (w 0x3bfc004800f0026 0x3c00981d09dff 0x42a780c5bb0012 0x159449b4f038596))) (q (q (w 0x159449a4f05905e 0x2d1c2394f07905a 0x3c2632588c0968f 0x18c0ac4f0b917e) (w 0x22c2786cd7906f2 0x167c2374e5d9cba 0x3c465a38b069e1f 0x37ee0a98dfb06ed)) (q (w 0x1b12789c3c30509 0x59a78ac131025e 0xabc6f44f1780fe 0xf2c1e7839d0736) (w 0x3c6e3b084729e33 0x5f40cd8f190f95 0xdd278cc19d107a 0x7ec14342d785ae))))))) (q (q (q (q (q (q (w 0x8e416b8d169e3b 0x142c5d342d7873a 0x3c7e2a58f0c9a2f 0xa1a790ce330501) (w 0x3aac2304f2383ea 0x3a7e24d8e9e9d57 0x18b23cdc79b0e69 0x280c39a4f259dd6)) (q (w 0x18b2793c5911407 0xd543f64f298912 0x37a440881971e32 0x3c8278cc39d0736) (w 0x185c41b884f047a 0x20de10c884d0c36 0x18b42ff84751a05 0x3c6415888370c52))) (q (q (w 0xe741cd8de906fa 0xe7c42a88470ade 0x87405648379022 0x340e0db83cf0b46) (w 0x3c661aa81b7079d 0x19b6336859b0d2d 0xcc428580db1339 0x3c86160830c933b)) (q (w 0x11b2795c3a106ed 0x286c39a4f2d8a8e 0x3fc3f84f2f8772 0x4c3f84f3181f6) (w 0x20140048805001e 0x2fce5f986b29e67 0x4b424d8acd06d5 0x1e02566c5530a9e)))) (q (q (q (w 0x253c009800f0012 0x3cde1198d789e6b 0x3ce600980090399 0xf741ed862308d5) (w 0x18644ae4f3b8d62 0x3cfe0258f3d8c36 0x3cd27a0c1331045 0x2f0c1fc4f438c32)) (q (w 0x188434b86b309b6 0x1ac42df860f0c46 0x3d0a79dc3c91e76 0x245c281cd1686) (w 0x3c040f38013001e 0x2a0c79d85c10cc6 0x138e1e482ab09c6 0x2d0c79dc6171e69))) (q (q (w 0x79c78081cd0e9a 0x90a7a2c3a5074e 0x14d44e98f4780ea 0xa942cc87df0df2) (w 0x1a5c31382b50786 0x16f42df8eaf149a 0x241f885c107ee 0x138c1d383a50ce6)) (q (w 0x26a408681209e93 0xf0c2cc80450a6a 0x34c34b8627056a 0x16fc7578a4d153a) (w 0xfc42e083f70b7a 0x19d43398f45001e 0x3d2427183a7074a 0x14d45398f4681a7))))) (q (q (q (q (w 0x16643ef86f90afe 0x189c15a83c3054a 0x16fc7578a4d0d2e 0x17041fa83f70b7a) (w 0x19cc069801307e2 0x34e27183a5074e 0x10c1138d9b0405 0x123400680071c2a)) (q (w 0x183c34b8abf0a3e 0x19d4314862d0d52 0x138c2ed81df073e 0x10e00a80d30562) (w 0x2eea101c79f0de9 0x21c42d580e50582 0x282c42e87570e9a 0x2c008890b10c2))) (q (q (w 0x14a43bf851f19e6 0x1a5c339867509fe 0x11fc31486a90d5a 0xe7c12181bd0c5a) (w 0x38ac70a81df074e 0x19c402182b109c6 0x11ca113c0d30bb6 0x16660ad817b1ae6)) (q (w 0x16662cc8005160d 0x110c0318e9102f5 0x36c54345998b32 0x22f440482c103de) (w 0x18644b2895d1246 0x16ac30c88d68b57 0x92409682850096 0x134c2cc8a9b0aa2)))) (q (q (q (w 0x1a5c33a86730a6a 0x121431486a90d5a 0xe7c1be862d08fe 0x19c40218e15074e) (w 0x176c71582270352 0x10e06982b109c6 0x10c0d681b31e49 0x34c15885db1c56)) (q (w 0x89e0a28f408087 0x1a5a29ac61711a9 0x18a431686a90b3e 0xac42ed8e2b0086) (w 0x2c32021c4e301a6 0x72c0e68d0b0c32 0x4c0048f3503ce 0x16fc3028611001e))) (q (q (w 0x34e021835706a2 0x1a3406983bf0c51 0xdd2021c0430d22 0x186c3a640d3873e) (w 0x138e1cf86b0877f 0xa1a2ccceaf1bc9 0x185c491459f8402 0x39406b87fe8b57)) (q (w 0x1dfe30d89208df3 0x24c2543c61b100d 0x186c4af4b0d8c36 0x2e167a18b849777) (w 0x21c2685c61b12c1 0x243af88750abe 0x21d26cdc00f0026 0x3a4600780130012)))))) (q (q (q (q (q (w 0x3c960cd81970f8d 0x2042756c0051d59 0x20627a0c13b028a 0x3644584f45826a) (w 0x1f727a3c6f90fea 0x5a7a4c1870316 0x24f47484f4b801e 0x4c004874c9d23)) (q (w 0xf2a7a6c94b001e 0x4c6f04f4f874a 0x23040f789609bc3 0x1f9c03a88529ea3) (w 0x3d56246862c9ea7 0x19e446580e51151 0x3941874f578cee 0x3d6e0998d329eb3))) (q (q (w 0x2dca7aec1ad0799 0x7ec4e04f5f847a 0x183611c860c9ec3 0x5ea7b1c9770a11) (w 0x6241db4f6581e2 0x186c49f4f678656 0x18e625086389ed3 0x21327b5c0eb02f1)) (q (w 0x23f27b6c8070312 0xf3247ec3970aca 0x6ac4ff4f6f8552 0x1ed63da854293ff) (w 0x321e4588f47190d 0x246c4938e65130d 0x3a344104f718ffe 0x185c4904f738aae)))) (q (q (q (w 0x10ec7bbc9231eeb 0x157c48c85570aa6 0xee43a08a0f0b26 0x1f640d2847506fa) (w 0x2084244891b091a 0x3dee142804a9ef3 0x188c1b48229045a 0xdf45a886af1246)) (q (w 0x3ad41414f7d825a 0xb0402588b10507 0x97c1b48367045a 0xea4491892504c6) (w 0xc14388865b0cc2 0x3de40968f7d0d52 0x247c47c87cf06c2 0x155c39c89a1075e))) (q (q (w 0x15bc494855f1232 0xee43a08a0f0b26 0x1f640d2847506fa 0x2084244891b091a) (w 0x3de65b9804a860b 0xdc40a8884300ea 0x3dfe30c88949efb 0x282c491862303ee)) (q (w 0x12d421e843b0d5e 0x3df46c2855309ae 0x232c1d183a110da 0x15bc48c8929060a) (w 0x283c2c985570abe 0x11d41be83b90e82 0x247c47c87cf090a 0x1f64244891b034a))))) (q (q (q (q (w 0x5da182c821091a 0x1d44214f7d8362 0x10c44b94f818fb2 0x6ec51c83b29f07) (w 0x11c403e807f0846 0x26435f86d300f6 0x5940b3801f0186 0x1dcc06a87430dde)) (q (w 0x23dc7c1854317da 0x24640a2817d10d6 0x248c116822f1086 0xebc2cd859d0aae) (w 0x8b63c8860280ff 0x283c3a284770b25 0x1a8c19987c103a6 0x694287850d15b6))) (q (q (w 0xece2b38744845f 0x2a82369c4751a75 0x159c3a747918726 0x11042fe4a398ad6) (w 0xece2b583b29543 0x311a2a7c54f1231 0x8a41b54f838862 0x249476e8d869f0b)) (q (w 0x3e1e2f6846e9b0f 0x282a7c4c7070385 0x15bc4104f8b83ee 0x15ac5678b8c9f1b) (w 0x1ce4286850f0aba 0x2e361db889915b6 0x32427c7c43d08dd 0x1314222841304ae)))) (q (q (q (w 0x15042c985910d4a 0x26843b88a0f0f72 0x32fc1b487b50e66 0x6441c2855d028a) (w 0x13147508918898b 0x8a448f891d11ee 0x3e46471892311f2 0x2bb27c9c1410d75)) (q (w 0x2bb633889a114b6 0x6447c8812d06d2 0x3e4611488e3070a 0x2b7a7cac43b1875) (w 0x3e663188f978c2e 0x1a5c2fa861f1a75 0x2e6448c851f0876 0x27d452d8787098a))) (q (q (w 0x23e448f891d11ee 0x268439c8f670ffe 0x22c4471838506ca 0x1bf43c74f9b9246) (w 0x3e762f8846e8f1f 0x208439c81330e59 0x1ae42d3817d076e 0x2082396c8f9123e)) (q (w 0x3d9c39c86f11802 0x1cb43ff8f470312 0x238c4588489096e 0x248c471838514b6) (w 0x210c7c8891b0452 0xc8c7cd472d8ce2 0x227a7c8c8e313ea 0x2e4c2d3855702fa)))))))))) (q (q (q (q (w 0x14bc44fc3850912 0x210c7b387ff0cfa 0x3e6e47188b1070a 0x1a2435085ff0c51) (w 0xee452d86490516 0x246c0c889f51f22 0x268439c87b91f36 0x1cb449282c106ca)) (q (w 0x210c47183851162 0xa74436472d8452 0x3e643964f9b8542 0x3b745604f9f9196) (w 0xe1434c89271b0e 0x2bfa560c8b111c6 0x1ee4560867f0c2e 0xd9439889a10f3e))) (q (q (w 0x1cb47cf89250582 0x238c1c288b10452 0x514603472d9196 0x2b06218843b1232) (w 0x361e5d68cc708e1 0x3e7e30384370bf5 0x153a7d0c42117b5 0x17fc35285570aba)) (q (w 0x2b042fe85fb0c86 0x1ce439d8a1f14c2 0x153e1c28191076e 0x191c20585ed1759) (w 0x158c2b0849b196a 0xd9c6238545057e 0x19c431889a1143e 0x1ffa321c1450862)))) (q (q (w 0x1ee47b3889f0d72 0xe1447c891f0e72 0x2e4c2058bae913f 0x155c2b18561196a) (w 0xd9c6238545057e 0x227c4d08a1f0c86 0x10c421d8919028a 0x153c48d84891876)) (w 0x23e448f891d1f3e 0x2a7c631070a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(28,693282995252667918627511648273),(33,16980582593),(36,4361235578734075446195155582976135),(37,1425454),(52,16616688715103144019930474951534026758),(63,175120142996644888868949277477151419366252599008649245),(79,58654213782778251633642296189116481565),(80,156547503123621811077211596800598703620128),(85,14564114486),(86,66801121396443998319747208),(98,703177750965524787600633831443),(104,14020088509751536091179),(105,1139516821147631786),(119,1693488162481840216),(131,963870386419859607),(133,1026919683100868776),(138,212523165492200682788326650029407069528578917757329434),(174,15638069449),(185,869282149592932502),(225,10847144907794660253702),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(243,107214464712872),(249,247603725700719154157431570448),(251,96768768680071),(254,1135013221453201577),(255,95668787273862),(256,100066833784966),(257,3039519),(264,127243279689435022388150280),(275,119850727104539),(278,1819514179955556396),(279,93547158688889452298654913203764119610857323640406033),(280,10994736874783114616842),(289,1139547606466412574),(290,1053944579064430763),(291,1053937981860438154),(292,1053944578930204810),(321,74962108706231131907154090),(327,122105197422654854925770786),(331,1751958534264283146),(355,11289920813158069854226),(356,11289920815357093109778),(361,626471110755867013863351468170),(363,76473708734137883092770989),(364,71032804441914225414439059),(366,1562802403186180128),(367,1089973376620331187),(368,1089971177462849682),(369,1089973376486105234),(370,1089973376620322962),(376,14020088496554242416693),(386,7896147819779429244976),(414,614054529363309102598229131288),(473,122408351372412926619615298),(479,80273610948655),(497,32040223946946570214768650),(498,14794739153262386675778),(510,17115838912022541379696567684838801414),(512,194620672491619),(516,1139547611231781084),(526,1026941125121294490),(530,1777865),(534,977373487780929670),(537,1486246156249423882),(545,1053962173263995018),(554,128452353245149422426865676),(560,1135035764528513196),(563,130303671771274),(573,1026942225639629000),(577,1026944424327389378),(579,1026937277300359313),(590,7158160955549053804682),(596,916177787583101432530488442964),(597,12470512451469814947858),(598,12470512453668838203410),(603,15772287181),(606,981902380739747986),(607,1089988771796639890),(608,1089990970954113170),(610,20771337617174625256993328191460687903),(613,37782510927659966457446429),(622,120960977551507),(625,1139544861982597307),(644,10551929453568162258970),(650,9187505488733838868674),(655,9187505488733100589209),(664,1121502421899804825),(665,1117015867454570701),(666,12483125306),(668,76473561164708137047490754),(671,240188176272891670371462545434),(679,2709860442606835970945590401795060978908848159),(700,9335079443522806939842),(704,138553499295962),(705,15839133801),(710,12987070831177367224400),(715,2535600816706162261665970299076633),(716,810744701695393960),(719,819751900950102150),(725,128657222590550),(726,76471679376098848704438396),(727,9003105586046356021395),(728,1859799),(747,1621353597059530792),(751,136355079848104),(756,69293514628534381390676508779802746962),(761,1418702609883824188),(769,1639370194860736556),(773,139103993348301),(774,1139539913509134509),(777,1139531665762648237),(778,1135037413930541228),(782,12987052816778589241376),(796,111829918476942290041921591),(806,13872496542212319518776),(811,2515308503280075497729613917339700),(820,9335169527058145902765),(821,138553095626845),(822,616567288136508743590943850657),(823,136355885326525),(842,1026942225639604418),(845,15772262545),(860,8412728726838417309849),(861,14351864145614343323654),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,309521584070576447955929595929),(869,3514655),(870,3547451),(871,37782916774058281973399612),(873,15772377169),(874,3547409),(877,3350805),(881,123705729687687),(882,3514649),(883,3547417),(885,3416349),(886,3514653),(887,3547421),(888,3383583),(891,9150593972441799458873),(892,963853886832238615),(893,76473229087281064648966338),(894,14647165183078376472610),(895,128452205509049651562856456),(896,4612122915974116933661),(897,3187043),(898,9150404751430072582169),(899,3186983),(900,71333560152741101678542877),(901,3219763),(903,3350827),(904,134705946779861),(905,106114617524369),(906,3318099),(908,11326598117525976858630),(909,1982691),(910,1589839395187032124),(911,3449143),(913,3547447),(915,1026942225236975816),(917,3350841),(918,529896372116492804428194095190),(919,3416379),(922,14020088512500852293692),(923,80273610948675),(929,3547457),(930,14942313105852063088706),(931,13959503921),(932,931027631282565655659077173273),(933,711649014735487006),(934,80273610948710),(935,15052993570294320398402),(936,12618009843415447429145),(937,626472924218563573681246240962),(938,2711851),(939,1089951383434608754),(940,9187505493132019597506),(941,3187027),(943,80273610948636),(944,16242204871),(946,1135035764528775371),(947,10588976081698453446681),(949,136355079839911),(950,2842911),(952,3514715),(954,1116972981198831736),(959,14362001455),(960,1053922586415644778),(962,1917155),(963,2040035),(967,269902968788123804504984715298),(968,123617277192009961460531234),(970,1859767),(971,9334921798841869369497),(972,117661704454283),(973,13688047119174080364604),(974,3416435),(975,3449203),(978,29319845722928921511723030),(979,3579060201952221806617),(982,1103514963975757970),(983,76473745596118426715701408),(986,27808651491857247890653210),(987,76171477274749869034660040),(989,129207784259659),(990,76171477274749869034668232),(994,1117027414004408500),(998,11585118278274758623261),(999,125358554357954),(1016,684627416971264024),(1033,1139544311153000629),(1034,70126110248358183530201282),(1050,139103322202328),(1051,8265010643666361106462),(1067,76171514168238016722206914),(1068,1418702609883955260),(1070,819735405792378934),(1072,837749804301860922),(1074,864771402066083904),(1075,136355280969901),(1076,11806208973589243494429),(1078,963869287847886934),(1080,981864992377716826),(1082,1008886590141939808),(1084,2454431560583041301546289728946210),(1086,1053937981860438171),(1088,14698545357),(1090,1896081970556502072),(1092,1135006073687965820),(1093,1053962173532438666),(1094,14430060745),(1097,37783211944479808718897181),(1100,309521584070535900715876286496),(1101,824246703410593939),(1102,37783211944479808718872593),(1103,68459805854983985723407919214141825055),(1104,76473561164708136510693570),(1107,37783211994024354570240032),(1150,37783211917454912755327005),(1153,86441553801710807428620317),(1208,1026942225639678146),(1209,1654985),(1210,79171682689055),(1211,2629919),(1212,1445673074652561430),(1213,1117015863091576921),(1214,2842945),(1215,1292568831210160160),(1216,10551947470165694996502),(1217,5801383230797183359292692140400662),(1218,9335110972568355045570),(1219,299610809205174961963494801433),(1220,3449209),(1221,3088705),(1222,36574286156377732283760672),(1223,8264979067335235330075),(1224,8412692696941886718105),(1225,284755528881373903497283764246),(1226,36573843403009611417452576),(1227,36574286124865180886564896),(1228,12986944725439260139551),(1229,2892063),(1230,4464580488031405129753),(1231,2892087),(1232,3383611),(1233,2892091),(1234,1589803657770385434),(1235,136903157817513),(1236,108862389870731),(1237,36574286084320138245832736),(1238,86871083106351),(1239,9335169519362906890440),(1240,129207382008018),(1241,15839617219),(1242,8670987639222433071242),(1243,14430060679),(1244,74961296747737513472761911),(1245,75264303285685782591512770),(1246,13758980294),(1247,3547423),(1248,129205167055014),(1249,1622097),(1250,1013416031648415897),(1251,86441553801713007995387935),(1252,708131022280062442320593084447),(1253,1704007),(1254,1540345427676291154),(1255,10738720915),(1256,8670739917045080899614),(1257,87971601784967),(1258,14698463371),(1259,1008893187613794337),(1260,106393515870362343802937424),(1261,8965991420966902775942),(1262,123705729663121),(1263,3186995),(1264,282280554095039643588122443794),(1265,11437526296992653131814),(1266,100067303571607),(1267,11806479192865622130736),(1268,11745468586),(1269,15772016813),(1270,1761481),(1271,139104596893867),(1272,2629947),(1273,1445688469694595114),(1274,309514328670813196232205615135),(1275,123708011438230),(1276,139103993397456),(1277,139103993348298),(1278,10671570977),(1279,1013424278857834649),(1280,2028448957264014187371640995880978),(1281,13023964332520536506428),(1282,1715924790516776992),(1283,15101264032),(1284,118208238706841),(1285,963850593868234838),(1286,1135011022429954220),(1287,3514721),(1288,2892097),(1289,1445708812874547232),(1290,106115221495968),(1291,123709555286176),(1292,29319845686869884500394006),(1293,3121473),(1294,309521584070549411513952895005),(1295,3383643),(1296,29319845736440270149992480),(1297,2842939),(1298,2580767),(1299,29319845686888028388589600),(1300,1134987379708313724),(1301,8412728729038447321282),(1302,9335079445721628819616),(1303,9335079445720152146073),(1304,9335079445721964413122),(1305,1139531664957218976),(1306,139102919434394),(1307,29319845722916825407553568),(1308,123315045737123898500644930),(1309,15101149382),(1310,107214867251355),(1311,14765744323),(1312,3383607),(1313,36574286084320138514333728),(1314,1950094376806252576),(1315,15772287115),(1316,19647073926779507122053142),(1317,2810167),(1318,16980418780),(1319,3449175),(1320,2810143),(1321,26599578080260235488083990),(1322,3383639),(1323,3088727),(1324,2547999),(1325,9150548936445525671993),(1326,9150593984536427307062),(1327,2892119),(1328,3416445),(1329,102815075917963),(1330,1058471271456235674),(1331,14315123807345938333762),(1332,1135035764528775372),(1333,16980418748),(1334,64684873982283097050497158),(1335,120960977158283),(1336,120960977199251),(1337,986376289995923603),(1338,842261101920067731),(1339,869297544769192109),(1340,120409073901718),(1341,102815008735371),(1342,1843398),(1343,71032435470999554815574154),(1344,118209782218911),(1345,106115490054319),(1346,1744435796552443108459413546147862),(1347,10200932376),(1348,3416411),(1349,27506309415048039130251290),(1350,1544785255830536218),(1351,14430109897),(1352,12765664863547799822362),(1353,1135013220848730158),(1354,139102181236912),(1355,139101174341792),(1356,121508115685522),(1357,120960977617035),(1358,117661167575174),(1359,68917073707744515891708064),(1360,1058470171944239243),(1361,981847947531182163),(1362,138542827675707),(1363,102261427019837),(1364,1089973372055986237),(1365,12765561280206010277917),(1366,121508115734677),(1367,8043492053604476100638),(1368,1008926169741123611),(1369,102816149790859),(1370,1117022465262223528),(1371,106115154436265),(1372,102265185419291),(1373,846779546565255338),(1374,869297544702107818),(1375,14564270256),(1376,7018295619366963385894823965188127),(1377,128657894260832),(1378,138553499271261),(1379,1116994424628682904),(1380,11806208971939372072977),(1381,11745411121),(1382,544759813427198308464242081834),(1383,3383667),(1384,9298212957179056849065),(1385,14430109831),(1386,7084382987553988771984),(1387,16913350857),(1388,1715907196183052320),(1389,37783211921949166198521888),(1390,1135037413930401964),(1391,7651246166),(1392,102816753819802),(1393,37783396497499936804012088),(1394,118210453299353),(1395,102816149790893),(1396,1558296054712647751),(1397,120409073909919),(1398,6389560728693984597166365988061216),(1399,1445688469694595098),(1400,2028448957264014187361744988487686),(1401,2028404384168011861222355525255174),(1402,1693481561117065272),(1403,13872496542762679066649),(1404,9298275992726473170974),(1405,139104060145757),(1406,16710942806),(1407,8053899350),(1408,16711041110),(1409,8053997654),(1410,7651115062),(1411,14362951814),(1412,14698594443),(1413,103915594293418),(1414,14630469679),(1415,13959880839),(1416,13651153631026661179442),(1417,18136064257745605462638614),(1418,1053944579131490442),(1419,96768768417927),(1420,1135030266232463564),(1421,1441255788969918496),(1422,32039338462675541940060166),(1423,1116976274834137143),(1424,1445688469694529562),(1425,990912328639144095),(1426,1622161),(1427,1715922041670549530),(1428,118208171557011),(1429,129207314866311),(1430,10671570967),(1431,100615985512595),(1432,37782916774058281436413978),(1433,3121467),(1434,14020088509751603503133),(1435,663627),(1436,129207784136843),(1437,74961665682618988334882871),(1438,15772377286),(1439,11806461178466844147744),(1440,1589837195895308344),(1441,139103993348266),(1442,11744403495),(1443,111062486999175),(1444,9335115473969026269372),(1445,129205167063215),(1446,849303339624973870246088081440),(1447,18136064262251954405949466),(1448,139104597401820),(1449,120410684514451),(1450,7084261359569871495198),(1451,16710811702),(1452,13651108582383788974135),(1453,792729752423358603),(1454,4612172457219889520669),(1455,11745411217),(1456,76472970792326687528386754),(1457,1013416031312666777),(1458,1445686270402904086),(1459,309519768837001462063827255318),(1460,27808651550416138681237526),(1461,1008893187614048303),(1462,990912328639144083),(1463,9335079442423026958538),(1464,12685009069),(1465,11745444009),(1466,118208238706823),(1467,1053944579131490459),(1468,11585073225236054728730),(1469,1441249191900184608),(1470,8670996659067816575170),(1471,71334297747781722267123744),(1472,106115490046121),(1473,1646727),(1474,1053941280529547432),(1475,990912328840200339),(1476,139104865345709),(1477,14698438810),(1478,11419330894642318083404831811721506229119512674336),(1479,1855591904638074912),(1480,1013416029702013078),(1481,15101296856),(1482,1693481561116835896),(1483,1139544860908855483),(1484,15772434637),(1485,9150449786876590481433),(1486,91819892490375),(1487,986404330495271062),(1488,8412728729038447247554),(1489,864759852227338299),(1490,8707921672960638042284),(1491,12618090910408166268950),(1492,96768768565387),(1493,120407194779795),(1494,1117022465262485704),(1496,8412728726839155589314),(1497,15839535280),(1498,9298212983021070164176),(1499,125359158403266),(1500,118208171556999),(1501,16241279023),(1502,1715919842378825750),(1503,13872496542762007986201),(1504,13959913611),(1505,14564327625),(1506,106115020226720),(1507,74960522106096258303393944),(1508,120407261962379),(1509,9298172442927037055136),(1510,1013416029769162899),(1511,1094477526070542490),(1512,1135030815786868896),(1513,139104060383445),(1514,981902372282785819),(1515,123705729695889),(1516,1013412731167121555),(1517,129207314809030),(1518,1139544861244612796),(1519,819734300642893855),(1520,819750799357165599),(1521,119859250946183),(1522,1292586425544015904),(1523,120410617782426),(1524,10551929440923711389721),(1525,123709487833241),(1526,27808651491856696322809878),(1527,1013430876196315281),(1528,1292566082363932698),(1529,139104597278893),(1530,11806479192865420607517),(1531,129757942915241),(1532,1544788004408262688),(1533,29319698144468883111936022),(1534,134702725243050),(1535,29319698112917294823981078),(1536,10551803340134145040406),(1537,37783396492986989851140125),(1538,684626310412361752),(1539,12765709902292852490266),(1540,1704011),(1541,1562802403186245664),(1542,29319845736440270149648410),(1543,1139547061408727245),(1544,900821639964467334),(1545,4219011096296763152940953013321754),(1546,87421443293329),(1547,106115221422225),(1548,1292563883072307222),(1549,16926990841650492131721238),(1550,1139540462862344379),(1551,139103993348315),(1552,11437445235497895346198),(1553,55919313131750608245760140),(1554,12618090910408166268998),(1555,26599578080272879938953242),(1556,819708464737247286),(1557,97318457368710),(1558,13960290439),(1559,11437454260289403281430),(1560,309514329630174497402702397472),(1561,106114683740217),(1562,309517654212968340240143351840),(1563,1585381974309830688),(1564,9335079445720152416409),(1565,1843402),(1566,1589839395724034140),(1567,846779546028163211),(1568,1058448728716075162),(1569,873792346357121158),(1570,3514711),(1571,12765561280205473407007),(1572,1013428677374058641),(1573,29319845722928921377816598),(1574,1418687215110324256),(1575,15975443353523779272733),(1576,309514329630138468605683433504),(1577,106113543618705),(1578,1013428677173059743),(1579,128106058031264),(1580,14020088505352482938909),(1581,1925325),(1582,1058471270986350786),(1583,11585348008035310067738),(1584,117661704454278),(1585,1058448728715903115),(1586,599229175598864247485581377675),(1587,11437373169657520209951),(1588,1292583676697788442),(1589,1139544312226996437),(1590,100616052662425),(1591,1697892797673570336),(1592,36573843362462369485094944),(1593,1139544861982859477),(1594,1139544312227045589),(1595,5866744739803985289270),(1596,4464548965583463874585),(1597,123709354016928),(1598,70730204191756627243262152),(1599,8634058128876541411528),(1600,940939013525403965817992208413),(1601,1292568831210225696),(1602,129207784521837),(1603,35560540662162895937369245264870891546),(1604,65289890366482862352572564),(1605,309521584070549424159477661725),(1606,120410079993883),(1607,100616052662407),(1608,269902968788159846498022473772),(1609,269902968788159846498022473789),(1610,259998239548003133278107533346),(1611,13651113095330674655303),(1612,11806479223652350337056),(1613,64383048328715367900954771),(1614,7626953570371634206016490371997718),(1615,4381495706021261461097490666356870),(1616,10551929440373620023313),(1617,86748101947868244244430873),(1618,32947139632030936394186758),(1619,106115422855328),(1620,114859759342597481028821024),(1621,12765709898993713274909),(1622,139103993299125),(1623,9335169527061367455956),(1624,3039579),(1625,29319845722916825407553565),(1626,282280555275775397087943393298),(1627,117269494144196338226946082),(1628,1139540462862213293),(1629,11806353092076122865689),(1630,11806461196059701379097),(1631,37781330205425513064038426),(1632,1008927827197264073),(1633,106115489857681),(1634,29319808829428677921341469),(1635,15839338695),(1636,15839338672),(1637,127557309046929),(1638,846853145309220565352855535686),(1639,819754099772031030),(1640,139103993143495),(1641,129207784661197),(1642,7674768884197953249416),(1643,1715924790516842528),(1644,37783211944482009621430304),(1645,1445708812874612768),(1646,29319845722916825407619104),(1647,102816485294234),(1648,15704965174),(1649,1139516821147566234),(1650,29319845722916825340444701),(1651,129756332368041),(1652,1117022465262485673),(1653,1089975025887764626),(1654,73146911988722182323912850),(1655,8929066404872709161106),(1656,139103993274569),(1657,8929215044004330766538),(1658,8412728728488221622432),(1659,8412728728488422949024),(1660,15906422961),(1661,12987070831176628568093),(1662,13651153631026661310546),(1663,2150183021712667094620374800023562),(1664,7674696811761380884625),(1665,8302007716804031750297),(1666,37782916796570231252451357),(1667,139104597278925),(1668,1441253589946597408),(1669,16643981359),(1670,120411087610010),(1671,12953444518),(1672,136905037127888),(1673,11806479192865622130720),(1674,11806479192865622065184),(1675,103367622207080622914215958),(1676,1139547609687875765),(1677,8929070911221921120426),(1678,3579060207452397232153),(1679,10671538209),(1680,7084346957107501006992),(1681,1414215499172503594),(1682,1558357077607989274),(1683,76473229105300411766177986),(1684,170160293263096626972260407897636712235040),(1685,1589821252104175642),(1686,11745443985),(1687,1860098252708995154),(1688,1445708812606111776),(1689,10551785325185745502233),(1690,8412701700842472407194),(1691,139104597016749),(1692,106115422945453),(1693,15772377296),(1694,8670996655769617268930),(1695,1058449279075868826),(1696,12214255663),(1697,614092012594585221007691661490),(1698,130306155077802),(1699,128107131822246),(1700,8264938578373996904592),(1701,7932919694248597602358),(1702,120407194804371),(1703,981904030141407378),(1704,100067303571590),(1705,1058445979735384198),(1706,114911179702326),(1707,1139544860908757171),(1708,128657491804298),(1709,6899902026121131114550),(1710,34760011924706101771681818),(1711,111611101757579),(1712,3911052058432072990726),(1713,123709823385745),(1714,7139962843517341034797075958202422),(1715,869291496448458905),(1716,106114214731921),(1717,869298094323531929),(1718,10134626439),(1719,995413179554291858),(1720,819708464468508697),(1721,896316391606640786),(1722,128105319817350),(1723,869295894964723857),(1724,103366643761299),(1725,129756332269741),(1726,869296444452053046),(1727,136355885244596),(1728,11745443879),(1729,711622069653323793),(1730,76472970792326687394119834),(1731,136355281404112),(1732,13557637318),(1733,1103514961828012178),(1734,130303940485293),(1735,1053963822531436699),(1736,19647258443765338347929626),(1737,1135012671898673324),(1738,1135012671898673329),(1739,67707778714526292569571424),(1740,873796744135131270),(1741,68917036841262571194744925),(1742,8633913996094064517254),(1743,8633913996643820191879),(1744,12953444522),(1745,873794544776331398),(1746,195),(1747,833265998434263179),(1748,119860793917456),(1749,118208238706835),(1750,11806208973588706598929),(1751,123159328849936),(1752,129207784661162),(1753,129204025663563),(1754,11437499272096421175334),(1755,1139540460714762419),(1756,11585073225236054728746),(1757,824246153117778006),(1758,963870386017198219),(1759,1089992620221554834),(1760,1008906378531954727),(1761,8264866511983328624656),(1762,8043496572600890507354),(1763,1053963823470960778),(1764,128107467563142),(1765,119311374540934),(1766,13651113095330943262770),(1767,16712040649),(1768,129207784546474),(1769,12617969311018801094687),(1770,1008875042450710589),(1771,1008911880251637793),(1772,12987070831177165439005),(1773,129207784284330),(1774,129207784399021),(1775,76170628652458287556067532),(1776,8929251051358054056050),(1777,837768498281513018),(1778,8412526042313250930856),(1779,299616249703458678613349761050),(1780,810742502202261534),(1781,995415378779332754),(1782,9335169527061367193780),(1783,864790096045736000),(1784,37783396492986990186684445),(1785,36574286124867380446691360),(1786,864791740279365696),(1787,7084391984856363483200),(1788,102816082665626),(1789,986399381686542483),(1790,1058448729185902765),(1791,102816753819818),(1792,101716571013289),(1793,1139539913509036205),(1794,101716638163113),(1795,12416573609),(1796,8264857502583775559738),(1797,123705729687702),(1798,123709555343453),(1799,1116976276981882908),(1800,8560316194625559216304),(1801,1008908577354244154),(1802,139103993397424),(1803,37782510941183411468107802),(1804,118209782210714),(1805,8929205985121787617370),(1806,1139547611231781052),(1807,1139513522210095274),(1808,846779546430947477),(1809,1058470170803527855),(1810,1058448728514551943),(1811,8670811983991813693575),(1812,138553297944777),(1813,1121502421899878560),(1814,73753441132047226266411154),(1815,8412728724089973784721),(1816,96768768532615),(1817,810745251451093022),(1818,76473265980763713637466300),(1819,129207717552326),(1820,15704768542),(1821,129207784300717),(1822,129757942849705),(1823,1139516821147680944),(1824,1139547610761617589),(1825,139104127008798),(1826,15101149329),(1827,34760011924705551143452694),(1828,9335174032309725307074),(1829,15570698321),(1830,9335174003719671251113),(1831,8412728728488490205378),(1832,1139516821147680937),(1833,1044960472104190128),(1834,106114617548970),(1835,139104597401788),(1836,1139544861781491921),(1837,9150422813659485626426),(1838,9150548930945954291766),(1839,1008923974476701785),(1840,1117015863091470423),(1841,716156463526002742),(1842,1117015867252736089),(1843,8634085116382599127127),(1844,8929233021562488823895),(1845,1139516820946280621),(1846,1117018064598466733),(1847,129204428857517),(1848,8412728718041652920473),(1849,869293696008568862),(1850,9187347845151808798750),(1851,128104917229737),(1852,15637799081),(1853,128657491828874),(1854,1135044010999939241),(1855,91819019944070),(1856,58639839069350577686372486),(1857,896308694488260742),(1858,112163810541709),(1859,7121262966551994310710),(1860,68917073721255315042222240),(1861,76473598022154291630325941),(1862,29319845686888028321480733),(1863,87421443252359),(1864,1008905284121591904),(1865,109413622153383),(1866,1062974870815113416),(1867,102265185853575),(1868,70126110266372581099954321),(1869,37783211921949165929889821),(1870,91819959640199),(1871,120406858768467),(1872,1058471271456063642),(1873,74960522106096258035064984),(1874,128106460790951),(1875,76472970675218252064743596),(1876,130305752514731),(1877,76171477288263964303917224),(1878,8633913992795529773191),(1879,1876144),(1880,99517480624262),(1881,136352126853293),(1882,74962108706231131907154087),(1883,9150648035428604969135),(1884,1053962173934551174),(1885,117659220926598),(1886,864744459064320025),(1887,828762948696850455),(1888,7121168378859754864656),(1889,68917073730262514229903520),(1890,309521584070553929408976486426),(1891,309521584070576445756906119185),(1892,8080588237275466612874),(1893,114852565094406981989916701),(1894,15772377289),(1895,68915929865478614002499718),(1896,6789226075725204021383),(1897,9150611980242568675448),(1898,1116991675178483832),(1899,15772336267),(1900,846818694760842776950768074774),(1901,846824135148410040490903928854),(1902,9298249001915302977622),(1903,8670960612126774755392),(1904,1058470171273412785),(1905,129205569806511),(1906,12550791341),(1907,981871590588473482),(1908,1049431082355728518),(1909,114909770924184),(1910,1117020814652604591),(1911,68915893012529460567990440),(1912,846779546229465235),(1913,70729097265498520043225259),(1914,70729281732942006387622062),(1915,1139539913106530491),(1916,139102986404013),(1917,13651113095330339184727),(1918,1000293334364073782189368819741),(1919,76171477310752275358351477),(1920,124806650757288),(1921,8412557571359201657000),(1922,1117012562744901725),(1923,1089990964980629597),(1924,9150404784419448447030),(1925,9150675031733708955702),(1926,8043694750228364476574),(1927,123709622403233),(1928,117661301604527),(1929,869298643676774561),(1930,123615100178952994481725446),(1931,703177749821777115434740563985),(1932,1013416030842986649),(1933,16242204874),(1934,100617126535303),(1935,66800641758581733673123995),(1936,11437499272096421175318),(1937,100617126535337),(1938,684626314707345437),(1939,309521584070576447957808676896),(1940,15571099824),(1941,1139513522210095258),(1942,995415928333795526),(1943,309521584070553915114385702944),(1944,6752224486891466080280),(1945,810742502202212376),(1946,1053941280395296874),(1947,846779546028318867),(1948,68915929865476964667949194),(1949,1053941280395296871),(1950,1916975),(1951,1917102),(1952,86867525984283),(1953,1053941280395296815),(1954,837719562362544155),(1955,963870386016215063),(1956,1008885483583037465),(1957,564555065922452710034360025104),(1958,98967590600806),(1959,1139516820946329760),(1960,1116992771199459367),(1961,1116979578671136815),(1962,15570698385),(1963,1094476967924981783),(1964,11437373169657520111647),(1965,10551803352778528759833),(1966,869298093987979409),(1967,129205167055017),(1968,1058448729051619463),(1969,11843201538727830872090),(1970,87421510426759),(1971,11806208974138932191257),(1972,15033172015),(1973,87971601784979),(1974,711652310853885985),(1975,869298093786661009),(1976,5030592243526353662436694458499104),(1977,547234178474543168018694234160),(1978,14362173526),(1979,15705227350),(1980,11409891374),(1981,11812552750),(1982,123708011438234),(1983,117659421990998),(1984,963857191340261423),(1985,12766061180315008196639),(1986,1414224295198343194),(1987,130307900334288),(1988,14352026281799475060742),(1989,64684025391519459930357846),(1990,963839046244343894),(1991,14698545291),(1992,2720982227831983953494977766256138248247394335),(1993,963137300016918435382201303046),(1994,15772426459),(1995,7651287126),(1996,16308330582),(1997,963869288183488598),(1998,130307900178603),(1999,15772262570),(2000,1058474020235247817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577098,get4 s2577098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153a321c28b0509 0x238c458867114b6 0x246a2a7c9231086 0x26843b88ac1113e) (w 0x24640a283670e66 0x1c6c6e885fd0876 0x227e49282c1070a 0x17ea560c7231b69)) (q (w 0x169a21cc6070872 0x227c4584baf8916 0x153c44fc92311c6 0x3b0c722454f9086) (w 0x2e4a761c489175e 0x3e8e56d84ff0aae 0x232c3968f750a9d 0x1cb60c188208a9f))) (q (q (w 0x361a7d2c03308e5 0x164c35284750bfe 0x2dcc7494fa78aba 0x8a47d5c2891f53) (w 0x12242388bd506d2 0x247c48c8fa71236 0xa2c7b989b09f5b 0x1f3c5a3891b0966)) (q (w 0x34ec58384750912 0x29845078fad0876 0x1ce439d87411342 0xe1447c891f076e) (w 0x68c48d4f738ce2 0x2c3c4e984890ffe 0x5e40bb80b51416 0x3dce76b8f7302fa)))) (q (q (q (w 0x3dcc7d6c67114b5 0x4b40bd4f7391c6 0xd9c7d8c0d51f5f 0xb0452089a11e42) (w 0x38c405a8e7e9f67 0xa2c0bc8177050e 0x1ce41db89e702fa 0x11ba4f3c3851f66)) (q (w 0x2cdc2c94fb588ea 0x1ccc3b88a0f180e 0x24642ae8bd506ce 0x17d43118b46966f) (w 0x3ede21d8d3b160e 0x3ee624481ab0b4d 0x5f421889d3160d 0x3ee448d8b37180e))) (q (q (w 0x2f541b387330ee2 0x1ffc28f8fb71232 0x2e6433e89e70656 0x23e448f871b1dae) (w 0x22c449282c1070a 0x3dd447189231ee6 0x2cde0198d5893cf 0x3dce1448d51000a)) (q (w 0x232a7dbc2130401 0x153e2a789e793ce 0x17ae35285eb0a85 0x1ce27ddc1991041) (w 0x3ece1c283b71f66 0x6dc78c8bc510d9 0x26047d38f471236 0x26843658a0f0f72))))) (q (q (q (q (w 0x8a411b83690e66 0x232c48f8145050a 0x10ec7884fa7854a 0x248c1528fa71232) (w 0x18c43388adf0c2e 0x2082788c8430a9e 0x232c7888fa7871e 0x3ef609988209e23)) (q (w 0x22027dfc21510d9 0x3bb4316447d88fa 0x3f063668c5e9ddb 0xf341e78b711419) (w 0x8a40f48a849f87 0x1ffc7a38285050e 0x2645004a859162 0x104c3278651089e))) (q (q (w 0x1a8c352816502de 0x1bb436585930b22 0x3f0439987830f86 0x2084099856f06ce) (w 0x2a1448e88f7021e 0x3f0a327c8b10582 0x1b2c0b78f47036e 0x246c7de83670e66)) (q (w 0xb0434c82a50c9e 0x3e9c49288cb1162 0x2c4a327c8431196 0xa14143822903d2) (w 0x153c788864e8ca3 0x28060c288208c9f 0x1a64152817d1f85 0x153a327c54f0c9e)))) (q (q (q (w 0x17c47564a85854a 0x80455a8b1388e6 0xa1414386711d26 0x3c4648f81dd03c2) (w 0x3e9e43682371eed 0x76c10a83ab1505 0x3e9e14282871f4e 0x3c462a786991e22)) (q (w 0x1c7c2c881111b69 0xd943998731141e 0xa1c328822903d2 0x1ffc2b7838f050a) (w 0x6c40d4891b1042 0x2dc47df46518582 0xf341e78bc5050e 0x3c4449286511f7b))) (q (q (w 0x193c2a788b11196 0xa947de464f950a 0x153e327817d0a9e 0x20840998aed06cd) (w 0x153c15c88e3070a 0x2d947b3464f9196 0x22c43ff8f470656 0x2a160f489e28ca3)) (q (w 0x2bca576c72d11c5 0x37419483250526 0x1ce40b783b70772 0x268403980710d96) (w 0x2bce1c283670e66 0x193e4218aed0c9d 0x246c0da852f0249 0x2bcc52d87d91f22)))))) (q (q (q (q (q (w 0x1ce40998183076e 0x8a41b289a11042 0x2c417d82f5113e 0xb9416f8f75016e) (w 0x247447b86510c9e 0x153c15c88b110d6 0x210c46588e3070a 0xb7e07086ba8163)) (q (w 0x2bc2058c9e70161 0x134404c801f0826 0x164c3518451009a 0x59c0b2816f0b22) (w 0x1bb43658a0f0f72 0x15bc1b387331342 0x2a0a04cc38f0266 0x3e9c172c2f705ea))) (q (q (w 0x2c42a78699054a 0x11464d08c5e8163 0x248a2a7c6051eed 0x10a4316464f9f2e) (w 0x3a4c2384651885e 0xc1614588e3060a 0x1fa03dc07d00f5 0x1ac45ee8a310c0a)) (q (w 0x6fc436865d0d66 0x23e448f82a7053a 0xc1447188210706 0x26841b482290512) (w 0xe0c15083b90e72 0x210c410813311c6 0x232c05889290516 0x1ee137807a80ff)))) (q (q (q (w 0x494090802b0859 0x3a32090c2fd0606 0x1cec37581670102 0x2c0a040c3830772) (w 0x1d3c23c89990a1e 0x246c040856d0ad2 0x1b4403d87d9145e 0x38402986c50d7a)) (q (w 0x283c600836901ba 0x1ce43a086f11342 0x247c48e88f70772 0xe0c31888f910d6) (w 0x22c403f828b0266 0x208447180b11252 0x1e0a03dc8cb1086 0x114439c407f9f82))) (q (q (w 0xc1666485788103 0x3eb4040c081076d 0x232c41081330706 0x1ee421807b11c6) (w 0x34cc37887391ecd 0x1ffc41083830266 0x238c45888cb00f6 0x38542d5407b9086)) (q (w 0x2aaa216c2191242 0x31c65a44518abe 0x5940628aab0896 0x3163758a8902ce) (w 0x24a2225c42d050d 0x24a435a80b10a9e 0x176c34b454f8162 0x2dec47146d186b6))))) (q (q (q (q (w 0x3a4c5898200913f 0x24a4143842d050a 0x24a435789ef0162 0x1ad24ccc2850162) (w 0x198c436825f04c2 0xa1c21682851332 0xedc52d80b11252 0xd9c4d08739113e)) (q (w 0x4cc45889250582 0x232c47188210706 0x2082216c07b1086 0x1ec492489f8706) (w 0x1ee45888cb0582 0x1aea4ccc13315dd 0x300406e80e1009a 0x1b2c0b382550d82))) (q (q (w 0xc941b387330dda 0x23dc1dc83b70652 0x238c458886b123a 0x20844cc81330aae) (w 0x10b4471889f1086 0x210c39688cb00f6 0x14942d1404d91c6 0x4b47c2407b99ea)) (q (w 0x10b65a88f7684ab 0x168c2d285271c5d 0x248c65683a88e5b 0x24a4490861716e2) (w 0x1aca44fc54f0162 0x11d46c349998cb2 0x279e48f891b1d1a 0x2d44ff8dbd02b5)))) (q (q (q (w 0x6bc4ee849502ee 0x23e448f8a310aea 0x13444f80b11252 0x2de41968b02809b) (w 0x1e0c3a186cd076e 0x246c5ea819d0b26 0x332423a8a310af2 0x155c47c891f0c56)) (q (w 0x2b0456f49dd9042 0x27be2c886170f06 0x181414480651629 0x2c449489e71d26) (w 0x227c2ab88cb11c6 0x2c041148db893cf 0x11bc74989e70512 0x11d445882a108e2))) (q (q (w 0x268444f85571d1a 0x246c0ce83b90e72 0x238c46588210706 0x175410849e78516) (w 0x1bf435f803703da 0x1c3430b8230806f 0x24844938a5b006e 0xafc027824f0ce2)) (q (w 0xd9c0b389250576 0x26843758b7906d2 0x36b439c873b0e7a 0x1345ea87d90332) (w 0x23dc14589e70aea 0x9bc458886b123a 0x227c2ab80b11252 0x238c46588210706))))))) (q (q (q (q (q (q (w 0x18b47568d74806f 0x11d43028611050e 0x1d04507859313ba 0x22c448d819d076e) (w 0x227c2ab80b11252 0x238c46588210706 0x202108ca5b006e 0x1345ea87d90332)) (q (w 0x24a452d82110aea 0x20841c1889f0162 0x13601b88e31196 0x2bfc4ee86050b55) (w 0x227c05889291162 0x19fc01b88cb0706 0xde41088e3009a 0x13639c89a116f1))) (q (q (w 0xcc41e581b70ffd 0xd3c4e240818646 0xaee15280368423 0xe941e483010d65) (w 0x227e61b862a8dfb 0x112e1d3844b10d9 0x24a401b82bb0dfa 0x359a2a7c54f0162)) (q (w 0xe9422546fd8352 0xdc15d80b11252 0x26fc7ad88208897 0x1ffc73285910f06) (w 0x271648d85571162 0x27766648e350c55 0x21b447c891f0c22 0xf244e2834f06aa)))) (q (q (q (w 0x24a44658a010896 0x153c15d80370162 0x17445fb49c59236 0x16443bd89890d0e) (w 0x1ffc7328331032e 0x1ab443688210dfa 0x246c2ab83a5074e 0x7a44f746fd924e)) (q (w 0x232c70a8923050e 0x1dec4c486870ba2 0x6a44dc8e650b22 0x210c37e83cd02fa) (w 0x24a4458891b138a 0xaec49380370162 0x31237ec54f0aae 0x5fc3798bed190e))) (q (q (w 0x24744218d331e8e 0x3163ff85571162 0x58c38a80c70955 0x7c40f6806903a6) (w 0xc341878921057e 0x1bac544871f1556 0xe1c1c586f30dea 0x1f646998f47190e)) (q (w 0x6e442180c50ffe 0x2040be81b1036e 0x24645ea844b079a 0x28c42ba88210816) (w 0xaec2a785570dfa 0x21ac48f891d11ee 0x24a445888cb11f2 0x10c49380370162))))) (q (q (q (q (w 0xde0588929006e 0x2082040c3a710d9 0x1dfc44a40b1833a 0xfe201bc037018b) (w 0x31e3158abf08c6 0x2bd20f8c4650121 0xad47aa42bb9312 0xe1e09e8f92857f)) (q (w 0x285a16fc0dd05bd 0x1d642d3438b8eb2 0x4b406a8b908897 0x12ae30d889488cb) (w 0x2022a7c6191245 0x1dc3614081874a 0x1814315407780f2 0x1c560d78d628dfb))) (q (q (w 0x358a4dccf471085 0x136c06349c58372 0x279e27f85a0818f 0x27be32380bd1c59) (w 0xda500ca310b45 0x5f46364a178cf2 0x1002576c7ff1583 0x1a0c3c485e30b86)) (q (w 0x29844c483b30d42 0x2e3439d873d0a1e 0x6441db8adb1132 0x31e45768ada8767) (w 0xdc46583851236 0xecc421891b1f1a 0x232c48d8385124a 0x285c76e88f7123a)))) (q (q (q (w 0x10721d9c9271252 0x1eda2f1c5fd00c2 0x2f6a3c4c46f1a76 0x11d47764aed9b92) (w 0x1f041458a0f0b26 0xe1448d87351e5e 0x24947c689271196 0x3cba577c91b0322)) (q (w 0xe142ae84c504e2 0x12a2262c6190322 0x1d6c2c884010a1a 0x32dc5678a0f0e06) (w 0x1cd479787b90f82 0x186430d84c51f1a 0x23dc0c88aef112a 0xe1448d886b123a))) (q (q (w 0x100649289271196 0x1f6444e8293045d 0x20847c681a71e5e 0x247447b80b102f2) (w 0x232c1c2891b10d6 0x1004421803701e6 0x1ffc50b89251dba 0xecc19c83370666)) (q (w 0xda2117c929124e 0x99c2fd43b38bd6 0x17fc44f440184ba 0x123469d44a98d4a) (w 0xdc33a822e898b 0x3acc334422f91c6 0x17ae1a1834d10da 0x2dfc23a8acb1ee1)))))) (q (q (q (q (q (w 0xc8c18a85eb1cca 0xc5601b8679124e 0x3541be8db70641 0x32b42ab8bed0f6a) (w 0xdc150827f10da 0x232c0a282290c0a 0x10ec48c83151d6e 0x18145a185f50862)) (q (w 0x24845c486171246 0x210c01b891f0f2a 0x17ae17e86b0862b 0xa0e14e82370505) (w 0x21b42f5c3010bd5 0xa0e48f86050506 0x1c0e70a8e791569 0xdc70382831eed))) (q (q (w 0xb642a5815a8507 0x9fc656832102f6 0x36ec48f82a11f36 0x17d43818037047e) (w 0x1e5448f86051686 0xa0c49085ab006e 0x19d411788e3062a 0x2c43bf8895006e)) (q (w 0x3b12058c8e31236 0x10ec48c8bd50aca 0x20844928c3b0862 0xe1405880370cf2) (w 0x16ac49488e31196 0x18a2117c9271242 0x19d411742838446 0x19d401b422f806e)))) (q (q (q (w 0x18142448d8685b3 0x3ddc11780b1123e 0x8be2ee83f88163 0x1cb2058c2d90161) (w 0x47c04642d9836a 0x7740908320823f 0x2047b7431585ee 0x2c41a0834710da)) (q (w 0xabc04045ab806e 0x2c42d583cb079e 0x20b432588308103 0x1c0e19683b68b57) (w 0xb22396c23d0c85 0x20c1dd47198e32 0x290450787390b2a 0x157449b489f8e42))) (q (q (w 0x1a743424a1792de 0x49a34ec7a9076e 0x8cc2304acb8056 0x2bce1488b3e95df) (w 0x215257ac55d19b6 0x185c3c04b0180ea 0x1641f14b138e9a 0xdec12f83ac80b3)) (q (w 0x113c3524b6586ee 0x2dee192828f0e8a 0x13c25c6c61712cd 0x12a5eac3d307ae) (w 0x7a41398bdd850e 0x29c38c42738516 0x176c31640a7838e 0x317e14a83ba8e33))))) (q (q (q (q (w 0x12a643c61b0095 0x8940934cb58c32 0x39460c8508996f 0x336e2ae86a29833) (w 0xa126b3c61b12c5 0x37e4025429b8536 0x36de16583ac9b0f 0x23ba6dcc2a103ed)) (q (w 0xac40854e2d996a 0x3ace541804a9c5f 0x112762c5050b21 0x1d43f34edd885e) (w 0x3c4630c88ee9ddb 0x18b2797c55d1325 0x3dc624685db0566 0x1c1658f87050fe9))) (q (q (w 0x2e6e58f8b9b0ff1 0x1fb24cac55d1329 0x3dd62738f4701b6 0x3ce60f3800f1e71) (w 0x3e16481855f17c9 0x3e36009800f02b1 0x3e461d183a11d21 0xdd27c9c60512cd)) (q (w 0x254c6f04ef39de6 0x3be61d18ef89bc3 0xa443f3832d0fa1 0x18b27cbc3b9076e) (w 0x15743ed4fa78bba 0x2abc42a4fbd8fd2 0x3ce47c6837a955f 0x15b42b4874e9f1b)))) (q (q (q (w 0xda413883b88ad3 0x1bcc378872f0e72 0x15b603a87d284e3 0x33727dfc47516fd) (w 0x32fa7e0c505065a 0x9ee0a2827704f6 0x3f162dc85b50d01 0x3f1e48c80e51165)) (q (w 0x1a7c351844f1925 0x1400381589927 0x3e360858f8c9f93 0x3d2e00480131e95) (w 0x32b27e5c0410119 0x111402c4fcd8aae 0x3f3e3028e4080b3 0x1f227e8c61b1099))) (q (q (w 0x1d2a7e9c19d034a 0x1414343474b81da 0x13840914fd5865a 0x42c1ba4fd789b6) (w 0xcb476a4fd99e72 0x141466e4fdb999e 0x24009875e99bb 0x12340494fdd801e)) (q (w 0x9ac2304fdf807e 0x15744994fe18c52 0x12343154fe392d2 0x3f9e4d285909fcb) (w 0x23b4447c61b111d 0x3fae30d88ec9fd3 0xff627683fd09dd 0x3ce27f6c1851035)))))))) (q (q (q (q (q (q (q (w 0x61440c4fef84ba 0xe7c5358e2e9fe3 0x3fce1d386689c5f 0x3c027fac7971c7d) (w 0xac47fbc3a7074a 0x6140c787c89ff3 0x3ff60d98c169ff7 0x360e7fd8d830f95)) (q (w 0x20927fdc1851801 0x2c043f44fff8302 0x400623f862a9603 0x14147c2c1851f09) (w 0x40161ce8f6ea007 0x26b2803c55f1021 0xaac1e450098c36 0x6440c587f8a017))) (q (q (w 0x6440d187eca01b 0x3c0048870a01f 0x6143f550118026 0x65c40850138316) (w 0x6f280ad0130fda 0x405e1e583c9056a 0x236a808c92f2021 0xaa47ae50198a22)) (q (w 0x407679c80d2a037 0x3d2a80fca6b1e06 0x6843e44f4b8fbe 0x3f72792cf250fd6) (w 0x406a810cf33032e 0x14444b7501b874e 0x40643fb5023901e 0x40962b7882ea033)))) (q (q (q (w 0x51403a8be90f8d 0x141c494456d8ada 0x40944b75027901e 0x40a6775862aa04b) (w 0x40ae0c781a10fd9 0x40ac3e5818b0f8d 0x40b61a38a14a057 0x209a817c507100d)) (q (w 0x40868108f33032e 0x291c818c43b1369 0x11d413787951e7a 0x40d624687e2a067) (w 0x126c4d884710c32 0x347427683fb00ea 0x16543bb8a5501b2 0x40542ab90331fa2))) (q (q (w 0x40d42384d1d821e 0x186427783fb167a 0x1d42c8877714aa 0x40547e88d1d01b2) (w 0x15b43ed4d1d821e 0x1d41fd8471091a 0x1ddc4df8a5509de 0x2b142c8456d8f06)) (q (w 0x62c08785890ada 0x15b62838d1d01b2 0x2e9268ec1e11fe5 0x347438d8ba58c0a) (w 0x2e9c52889809fe7 0x9bc7f98f3ca067 0x15b633a86790ada 0x3ce41a0839b202d))))) (q (q (q (q (w 0x17d42fe85bf0c12 0x16243ca8f3d0876 0x257a81ac56d021e 0x258c43b89051a52) (w 0x186c30c8d299262 0x62c33c9035206f 0xd0480b50358a0e 0x347478183751e72)) (q (w 0x19e41cf8a6b0086 0x43c2c4856d206a 0x332c2ee8788a02f 0xf3c33a8eeb037a) (w 0x16241a381df0562 0x62c33c9037021e 0x15b472890170a0e 0x2fb22b6d017068e))) (q (q (w 0x51449c47898862 0x5143e94ccb91ba 0x405e0b780750fb6 0x15b62b6867b0efd) (w 0x40d633d8675124d 0x17f277ac2cb1de9 0xe9c80550378482 0x2a6c51f81caa017)) (q (w 0x40e670988cc9537 0x1f8a2b6c56d1fa1 0x1864404503b9ffa 0x40fe30d8974a07b) (w 0x2a1a820c03303fd 0x410e2b6903f1ffa 0x281439a50459fa2 0x19e4315880b08ea)))) (q (q (q (w 0x186440482ab0c12 0x404c3f5856f071e 0x1fb43fb880f101a 0xd241a583471e66) (w 0x28162b690450682 0x10c33c8ff32079 0x404e2b68a0504de 0x3bb2822c2af1fb9)) (q (w 0x411e1a480431ffa 0x412660089811045 0x404e80990471409 0x19e4809867f1fe5) (w 0x3f4479e8a0504de 0x404e2b68a86940b 0xf2c1cd839d1da5 0x1d43f381b31ad2))) (q (q (w 0xd24502867512ae 0x7342fe4ed3a026 0x29846428b34a08f 0x164469487790876) (w 0x24842b7864b0a0a 0x186c4b1895f1052 0x19e438d8ed30bc2 0x209c7ee4c858cf6)) (q (w 0x32166428f3c9da7 0x248432585051139 0x258c4af88290fc2 0x37344a5489d8c36) (w 0x412e6c18c849fbb 0xf3c1cd839d2089 0x412c0c288270796 0x404c1a48c8502fa)))))) (q (q (q (q (q (w 0xb5c81e4c85940a 0xd241a583471e66 0x15b464290430682 0x24622b6cfd1140a) (w 0x249441089291902 0x186c6944a059196 0x1e0c3668a05190b 0x1de45308777143e)) (q (w 0x39942c48ac50b22 0x2c248184a058b12 0x1c6c1378a051a53 0x19d4502cf250bc2) (w 0x404e79e86790cf6 0x232a81ece671245 0x2082821c7f70a0e 0x305a822c7eb0a0e))) (q (q (w 0x305e2b69013035a 0x15b460b81a918d9 0x31b60318b06982f 0x11a44dc14b1135) (w 0x404e04580910852 0xd2c33c8a051e79 0x281633d8c170692 0xad450682692025)) (q (w 0x305c1a383491986 0x15b450281ad191e 0x283622c8d8e940b 0x119a60bc2251dd1) (w 0x3cc798426d84da 0x363e1848f7488cf 0x3bc268ec0431a39 0xf9c7384ee9816e)))) (q (q (q (w 0x340e1aa8d029ce3 0x2ad2090c1dd0241 0x7843344ab59d5e 0x3bc60a48b2e8cd3) (w 0x1e3a648c5b71921 0xbf418a478f8b6e 0x2660c28098862b 0x2f3278fcf1f06f1)) (q (w 0xfc47384bcd8362 0x31e75780c687e3 0x28a2265c19d0995 0x1d7c00b87751d8e) (w 0x1942394e718eae 0x3ce45368e711d8f 0xdf41e1839b1d5e 0xc7c18e837b06ee))) (q (q (w 0x19e433a8e65035a 0x3fc0b881a90b12 0x281469c856d01f6 0x29e42b64171862e) (w 0x5ea18bca0502e2 0x42a536c56d02e2 0x2af42fb83750b7e 0x21c089816294f3)) (q (w 0xe6419d878f00d6 0x192c39a8bbf0d3e 0x24e449b882305ce 0x1f6c40089192022) (w 0x11d42a1886f126a 0xcc23984710862 0x29e41b9832103fe 0x1c6c1e4828b0562))))) (q (q (q (q (w 0x1b5469c8171035a 0x1ddc50f87830dde 0x1dec4c4877914c2 0x5f418b8ac50b22) (w 0x9bc33c86751cca 0x29b409681a90b12 0x21e50285e10ada 0xc8475781f90011)) (q (w 0xf0c1cd81139ce2 0x6b4043837d06de 0x162433c86751cca 0x53469c81710352) (w 0x28142b68a6d0292 0x378477f8fdc810f 0xac415c810b1e6a 0xcee69c83c906ea))) (q (q (w 0xdf41b783c30225 0x21c77a82470676 0x2b3c536814d0292 0xc5c56285910eee) (w 0x39940d6817d1a72 0x9bc50286790cea 0x5c42b681a90b12 0x37f479c8374810f)) (q (w 0xf0479e8eaf0626 0x21c1a38341078a 0x3b52043c67b140a 0xe6c15882b5113a) (w 0x329c1e583cf06fa 0x3b4c8108dd88227 0x399434287b1141e 0x35f44448ed51dfe)))) (q (q (q (w 0x44c19183470682 0x162433c86750612 0x2a045028087194e 0x23da043c56d010e) (w 0x44e1e9890d184a 0x5c63af81970fe1 0xe7c1bb831d02f5 0xdd218bc56d010e)) (q (w 0x37b413382471c5e 0x15fa18ec39f1dea 0x17d435884590cce 0xac43028ef71e72) (w 0xc7416b871b1686 0x9bc18b8151029a 0x15b41cf8a6b0b12 0xb5e33a80871c7e))) (q (q (w 0xdd218bc2611e71 0xd2c6f683170626 0x29ac16b83470682 0x407216bc087073e) (w 0x117c5d643138216 0x1ac426f857f07da 0x3fca18ec1e50d6a 0xb5c79e808704de)) (q (w 0x1acc6078e8a85af 0xb5a19dc1e50af2 0x3d3a043c0870086 0x19e404342d78682) (w 0x21c0d88f68810f 0x2a243ce85e8868f 0xe660438f6886df 0xd1c1cc81b92011))))))) (q (q (q (q (q (q (w 0x1f9c28587c6868f 0x15b61fd8b3c878b 0x14da2f4c0d91801 0x27da36ac5a718f6) (w 0x396c46547db81fe 0x27de09d8830913b 0x281646685651031 0x4b42a085651da5)) (q (w 0x287c68b80d51722 0x2efc25087a914aa 0x3bfc76a901110da 0xd046f088891e66) (w 0x11942a04a6d8646 0x1ee452a8a1f1a2e 0x21b42b284a10e6a 0x22247998ed52022))) (q (q (w 0xdf41cd8ed31bc2 0x329c5758a6d0796 0xc82232cb63205a 0x1b52536c2f71d62) (w 0x2d8c5e88a798912 0x762540c399068e 0x122436a8b0907ce 0x1f6c13183ab1136)) (q (w 0xf9e5b183cb079e 0x3c0430c8d291e69 0x10ac36a47db84de 0x9ac24485a70c5e) (w 0xd043ed82ab079a 0x2d8c2328a8107ce 0xe661a38399205a 0x1fb21f3c1870f91)))) (q (q (q (w 0xe6c76a4465980a 0x1ae42d347db873a 0x11940bf83e69137 0x168c2938cf487cf) (w 0x12245e186d49503 0xd1c0438f69140e 0x12dc4a586b88dab 0x79c79a8a070912)) (q (w 0xf3c131902d0736 0x1a8a55ec3490796 0x2a7c2ab83fb177a 0x2c0432584890b4a) (w 0x13fc06a81e506fa 0x3dc022812b0a4e 0xeac18183f1062a 0xf3c131893f157a))) (q (q (w 0x18641e58f81010e 0x3ff41a3902d0c36 0x257c1cc86d50692 0x3ff44268eed0c36) (w 0xe6430d86d50692 0x3fcc7a140878cea 0x2a5c137901f062b 0xc521a4c2d7205a)) (q (w 0x2a5c8168349073e 0xd1c04382d704de 0x23da043c6790cea 0x4ec49842d797aa) (w 0xb540e743159052 0x232c28288ce868f 0xe666f888248693 0x149e490850b100d))))) (q (q (q (q (w 0x2ad47578d8d1bc9 0x2e0454182a50682 0x258a1a0c0870096 0x257a36ac9690c2e) (w 0x3bba465c9650c2e 0x21c0258eaf156e 0x2ad24b2c3410786 0x15bc2d54a9f9d56)) (q (w 0x2c1a55bc6a50d42 0x7ec55ec2850be2 0x2ad41358a9f050e 0x7f4043804b0786) (w 0xd061a083c112ca 0x16aa1e0c6510089 0x386c35286a10aca 0x13743ab46518d42))) (q (q (w 0x1a9435085570c96 0x1f747ff884692cb 0x5fc4264b019b06 0x2f142cc4b099052) (w 0x2e06816804b054a 0x78c1558e6d0799 0xd0604383411702 0x201c41485e91099)) (q (w 0x24a25c0c92111aa 0x235a5c8c9470a0a 0x185c41545358a6a 0x185c4994bbd9052) (w 0x5fc4124bc39262 0xd0633d8340980b 0xd9a14cc2991cdd 0x345e1c78cf58266)))) (q (q (q (w 0x3636405817f1059 0x22964b0861b1149 0x1f2a6f8c5651d95 0xf9c23288110326) (w 0x1196114836487cf 0x21b476a85051d21 0x386e2ab89b09bfb 0xf3a717c34911b5)) (q (w 0x157c49b4e5b853e 0x3d0411388449cdb 0x12c33d80869cdf 0x2e247578ea6810f) (w 0x21e1a08087054a 0x2212738c2331e71 0x20f2442c6f50b8e 0x1f52753d00d201e))) (q (q (w 0x1942374eab8342 0x3b2e21d84dc9d63 0x3bb62ae8cd719b5 0x141477ac67b0161) (w 0x3bfe2af89929def 0x20f2798cda51b45 0x37de6fb8f339fda 0xde41bb82d50399)) (q (w 0x1d2e079874a9e87 0x1e927a7c1490ebd 0x15542a9849b0aae 0x3aae75587f88f4b) (w 0x206c07981970ff1 0xf8a7bac17d02f2 0x13262a185410992 0x2a8218cc3190511)))))) (q (q (q (q (q (w 0xb541bd4fdd847e 0x287c5c74fed847a 0x10c4545854507f6 0x6444084a8b960e) (w 0x3cce7998b8f833a 0x3fce47681911099 0x3dd40ce81a30fd5 0xa2c03f4ac19582)) (q (w 0x2fa444287a69eeb 0x5240a687748f4f 0x23c45968efe910b 0x185c4774b2d91ca) (w 0x1414596881a9dff 0x1d243ff4b2d91c6 0x29544c483fb09de 0x1ddc3bd84710e86))) (q (q (w 0x7042c8848d0f06 0x5ec06a80f31cca 0x3ffe2c4808702ee 0x2f0c807c55f1779) (w 0x376c6c94fff9ffe 0x9045a1837b06f2 0x19e438d80871ffe 0x225e30d88969fff)) (q (w 0x19e40438fff1659 0x185c76b884e965b 0x19ec5968fff909a 0xde46ed8db6965b) (w 0x36de1208b4306f6 0x3dda6edceff11d9 0x2ef42af81351bce 0x1c6c0438db71196)))) (q (q (q (w 0x72431d4db78cf2 0x2ba461241c7838e 0x16443bb8a55143e 0x36dc59641c98942) (w 0x2cb476b8bc2965b 0xfe01f808e965b 0x29b2596c67b1659 0x157c4144a6d95c2)) (q (w 0x379e28280a11b6f 0x21dc482892112be 0x12c33d861b0c32 0x407613f8a9e9dff) (w 0xdec2fe83dd039d 0x257280fcfed047a 0xdbc61286350b96 0x1ddc3bc8a55159e))) (q (q (w 0x157432584a10b22 0xdbe7bb86d51196 0xdbc810c5051eed 0x3bc4419800286df) (w 0xdf465e80e70dbe 0x9458980151e86 0x309409c8135026e 0x1d0c52a8c0d0226)) (q (w 0x1e0c3bb89930942 0x16447bb88cb177a 0x407c6ed900f0612 0x21c77f8b2d0e36) (w 0x1c6c77f901f2042 0x9633c867b165a 0x39e01288971261 0x2f0a076c0ed0641))))) (q (q (q (q (w 0x2cb438d80e7203e 0x3b5a012c679004a 0x2a2a073cf3f0cf6 0x4de4268113828a) (w 0x1414465900f0391 0xcdc62f41c98162 0x21c33d81c88dbf 0x35142fc41c9804a)) (q (w 0x17e611f843f08de 0x39e38d80e70392 0x20220e4c9af07f1 0x19e407348978c2e) (w 0x26be30d88d481cf 0x3212596c2a11e45 0x97c3344c5f8a0a 0x3bb2642cba51686))) (q (q (w 0x258c65ec64b070a 0x321462f8ef49a8b 0x21c012804b0e36 0x3bc633c8f3f0bc2) (w 0x185c5978113109d 0x39c58985350a0a 0x9404380b10942 0x3bd459781369deb)) (q (w 0x14d44658b130942 0x21c058850501ce 0x32f45144137804a 0x32f643288610eae) (w 0x262461285c70d01 0x16443bb877b14aa 0x236446e864b0aba 0x18d277ac50511aa)))) (q (q (q (w 0x1ddc0a28acf15f2 0x2aba31ac591181a 0x172c31a81138226 0x44c2c846358942) (w 0x18d46128a550eee 0x3bd42828cbd165e 0x21c05884a101ce 0x35144764113804a)) (q (w 0x2c477a85050226 0x3582089c025010e 0x38c62386a50892 0x26fc50f8a611302) (w 0x1e0c3bb877910a2 0x15741c28591165e 0x44c478887f12da 0x141465e80971dea))) (q (q (w 0x39c05881370bc2 0x378a089c087004a 0x28842ab8cad165a 0x17d421888d90942) (w 0x4a31ac71b0c0a 0x35166568a4d165a 0x2cbc50f8c4710a1 0x164451087770942)) (q (w 0x73431a8d450aae 0x2d0c2fa843107ba 0x4dc0898b890c0a 0x9404380b10a0a) (w 0x39e38d8ef101ce 0x44e1f9847f0391 0x3d32073c67b01cd 0xce43d341379e76))))))))) (q (q (q (q (q (q (q (q (w 0x39e33c80e68c6b 0x1c6c43885f91785 0xa023d3cb0d0096 0x219a6b0c2a103ea) (w 0x2b1466c4ef18c12 0x162449c864b070a 0x141449a88cd11ca 0xdf46f64eff8162)) (q (w 0xb3615c82cd06ca 0xce4400834301d9 0x2ad4145827f0776 0x1b341668b2d0026) (w 0x8a42c887830e86 0x35143028b430aae 0x1e9c5e18ef11dfe 0x2c42828b0d0096))) (q (q (w 0x2334497808711ca 0x19ec38d802501ce 0x97c5d240258cf2 0x3463240e79686) (w 0x30fc7a140ed80ca 0x30fe5968dee8f4f 0x319277fc0871bb5 0x3fb480f8f238882)) (q (w 0x3bfc33d888f1e77 0x21c476871b004a 0x3421e8c64911f 0xc840fa901c9dff) (w 0x22641bd83230466 0x2c4c46582d50172 0x1e9c1be888f0aa2 0x232a7f6c0251716)))) (q (q (q (w 0x3fb42ab8cd90c96 0x945c587a706fa 0x9479f8eff0daa 0x3d0c07683789fdb) (w 0x3479140ed9716 0x86461586289e47 0x2e42f8832103fe 0xc8c2ab85510aa6)) (q (w 0xdec325889919b2 0x12c1df8bbb05aa 0x3b41be8f231ace 0x1c6c7f68f3b0096) (w 0x3d32076c88f004a 0x3c9c36a41ff8c2e 0x19ec07642d59196 0x141433d8f7681db))) (q (q (w 0x1dfa615c0ed111f 0x3b4025867b0a0a 0x407c11e8aa081db 0x9438d8c2b01da) (w 0x1f9401f880a81db 0x9460f8f3e807f 0xc12550c0ed0e36 0xa2c182ceaf0d5a)) (q (w 0x30ae1be8557146e 0xfe43e782a11f4d 0x293458984b50026 0x3bfc6158551181e) (w 0x1c6c33d8f3b187e 0x2e245c587a70742 0x9404380ed1542 0x2a8433d8f3b2042))))) (q (q (q (q (w 0x34a2076c71b004a 0x11041df4aa18e36 0x11062a885530972 0x257c4b183851e4d) (w 0x11042ab861b11aa 0x3fa40258f3f1542 0x3bdc043802501da 0x229a220c08701da)) (q (w 0x17d42a985ff0aae 0x192c6ed88a78876 0x1c6c4788df511ea 0x10bc21581269543) (w 0x2cc1fc87cf14d2 0x1e04217c0b9096a 0x253c4048435087a 0x10bc5894c3f8c2e))) (q (q (w 0x252c4038435087a 0xce42a88553187e 0xb5444c85570646 0x232c5c58535070a) (w 0x192c45342d58daa 0x155c66b8964885f 0x17e42fa85530bfe 0x10bc46c83850876)) (q (w 0x10be55082d50e36 0xb54217895b1d41 0x3b42208aa11716 0x21c77b8087004a) (w 0xbec6ab42d581da 0x1c6c6428f3c85f7 0x10be076804b05aa 0x11065a88cad1afd)))) (q (q (q (w 0x11c2453c49b1399 0x2c4c25a895b8f9e 0xfec5268965887a 0x13a41fd8964939b) (w 0x2c45c5877714aa 0x126c52685530cf6 0x273427449658aa2 0x273624d867b0162)) (q (w 0x108e20f8423024d 0xce44048aa188e2 0x2d344e64c3f8646 0x12d405983f9187e) (w 0x185c21e8b130172 0x154452685531716 0x2a8440349cd9bb6 0x229c5a683230672))) (q (q (w 0x2e425a80b307f2 0x11d44e6843d1626 0x2e2c6ed89650b2a 0x154433d80b10a0a) (w 0x303c2208a4d0aa6 0xb5407680870aa2 0x5ec71c40b3804a 0xc1c06181650266)) (q (w 0x7d418d831f1bca 0x15e466486a7050e 0xedc14583231d5e 0x2ef4615838319ca) (w 0x1d0c5c58ddb0a6a 0x155c2c887830dde 0x2c428280b3183e 0xb542178b890cf6)))))) (q (q (q (q (q (w 0x94043871b01da 0x1f3c23540258cf2 0x1b541cb8bbc8167 0x19ec1b78bc281db) (w 0xc1e65e887085ab 0xc6e0a981551625 0xdbe47a856f1035 0x2ef43258aa51125)) (q (w 0x232c36a85351bb6 0x21c77b442f8636 0x21c16a831b085e 0x128470b42d5804a) (w 0x1d5c5148a0b0637 0x284490442f90e2 0x21dc482893112be 0x2adc49c44418c36))) (q (q (w 0x10c42ff837d0a86 0x8f42fe85f71af2 0x287c53084410096 0x19ac2c887770ef2) (w 0x2ce42f0812d085e 0x1cb4025442f8e36 0x2494410861b143a 0x141448c88e31242)) (q (w 0x21c33d842f1722 0x10be01282d50b12 0xe5c2b785051e4d 0x1d5c51488651416) (w 0x10bc0a9875f0cf6 0x1c6c01280871672 0x3b5c16a442f85aa 0x317c05844418cf6)))) (q (q (q (w 0x23c418d88f48e5b 0xcdc12589e08637 0x1b341db836706d2 0x16e432a87830e86) (w 0x157477685911e4e 0x2a2a438cc31070a 0x21c44b688a78942 0x25c0968ef50636)) (q (w 0x2af475a431b8162 0x92c43c487184fe 0x262468a83690d02 0x1f0c3df87430d9a) (w 0x21c42fb85ff0d42 0xccc2b585670642 0xe145218cd90646 0x24d449c88cd0c96))) (q (q (w 0x23ec437892f1262 0x1cb4025831b11ca 0x178438d812d0612 0xc1c05a80bb05aa) (w 0x94043842f0882 0x10bc0438ef70cf6 0xc6e51f9046860f 0x192c66c85570876)) (q (w 0x1d5c5148865070a 0x3c9a220c71b10c2 0x206c1b7872d871e 0xdbe46288f111ea) (w 0x3362449c3971125 0x224c40c8aa51c36 0x278412583689127 0x1e0c19b80990d9a))))) (q (q (q (q (w 0x243443f885111b2 0xe5c6ec87010996 0x16e42d586550c96 0x8a47f345ab9126) (w 0x10ec4d885fd0aae 0xdbc2d588dd154a 0x110404b80bd0296 0x3bdc38d8b39025a)) (q (w 0xc2416a842f060e 0x73216ac025010e 0x2d0c59c85f507ba 0x12847bb43078c0a) (w 0x2ef42af867b181a 0x37b21b7cbc31196 0x18145a18371063a 0x16241b7831d8e36))) (q (q (w 0x223c16a8025025a 0xb540128589063a 0xdbe1918320863b 0x54c0aa83071625) (w 0xb5438d8025063a 0xc7633d8b06860f 0x2c45e188a71195 0x21c1838ef7025a)) (q (w 0xc82217c67b004a 0x150c13f90110bd6 0x1ddc5968a1f156a 0x351428285570b22) (w 0x73405880bb016a 0x219c21883dd0cf6 0x2d0c6428b390bea 0x4b4043842f0c0a)))) (q (q (q (w 0xc1c16a871b004a 0x10be3218ce48177 0xd0c23884231539 0x185c31a88088847) (w 0x201c6518b808883 0x2d405884230882 0x155c5268013015e 0x21c6ed8bbd085e)) (q (w 0x9246b0812d0a6a 0x3cf402582d51712 0x2c4c0a58e39060e 0x108e05d802518da) (w 0xa1433386230d5d 0x293400984230f9e 0x35845de842f0aae 0x31b45898249002a))) (q (q (w 0x14d46ed804b1712 0xc1c01280871e7a 0x21c77b867b05aa 0xea435a4423860e) (w 0x17d4433854b195a 0x2ec2118605190a 0x21c38d82d5060e 0x1f1a012c679004a)) (q (w 0x3fca05dc1a50346 0x6747a742d58c36 0x92183cdf7029a 0x12a211c0871582) (w 0x94043842305aa 0x108e2468a4685ab 0x10be40d819b0fa9 0x10454e44419fa6))))))) (q (q (q (q (q (q (w 0x123423880930083 0x375c1538ea702fa 0x21c560867b0b12 0x2294012c2d5004a) (w 0x185c76b896685ab 0x944b087751c32 0x17e45c645ab965e 0x2c1c2508d248c6b)) (q (w 0x18d44b04667924e 0x9416a871b0eea 0x407c5c646358cf2 0x5143b88666911f) (w 0x82c283833c8ccf 0x1a941db8c0d04ae 0xe142ae8d151952 0xcf642981450322))) (q (q (w 0xb345f685eb1d7d 0x8a443884311daa 0x2d0c2fa8b2d0aae 0xcf44b78f931a8a) (w 0x1f0430b89671de2 0x236c33387410e66 0xc2449384a1111e 0x214c0c8896112ae)) (q (w 0x3404388f30b56 0x25ac38d82d50c6a 0x19e433d8025126e 0xb5607f817a859b) (w 0x36b219ec4350eb1 0x86c73845ab9642 0xdea31ac2870512 0x55463246678476)))) (q (q (q (w 0xf742354871801a 0x52c5c3446b87b6 0x224e0a78a6e911f 0x22961f9845b19e5) (w 0x229e28985190391 0x1ede3db85bd0ec9 0x1ef653485bd0f79 0x229e244851b114d)) (q (w 0x1d924b2c7b708dd 0x11bc21d87b70856 0x28a611e82b6939b 0x291e2de85bf0c4d) (w 0x29a621e8bc10aa5 0x2db219ec3dd0679 0x2b643504a6f8972 0xf7421a8bb09517))) (q (q (w 0x2ade21e88709543 0x2af61ee84371761 0x2eb41ed86071761 0x2e4c28c8abd1476) (w 0x26e66c789b8957b 0x1f1a560cf0d0bf9 0x3d460a4ad98332 0x6540cf87c89643)) (q (w 0x2b6656c87ea969b 0x2e0623780050885 0x2b6a5c3cdbd02f5 0x1ba5c4c3970c96) (w 0x996046809304ca 0x28a260fcf2d0b41 0x17dc313821f04ba 0x76c7494a298c56))))) (q (q (q (q (w 0x168a615cb150492 0x8ec6a84c3f8356 0x31963388d1a98bf 0x2b6265ec14d17ad) (w 0x2e6c4554ad9969a 0x27de4fb8938969b 0x1f225cdcb150095 0x15023e4c18d0306)) (q (w 0x26043b68cd7828a 0x200c7a4884699b3 0x34b40254ce5a056 0x1fe40bf883c99e7) (w 0x6243f54d259036 0x4ec1c787b49a53 0x355e0808d989a8b 0x25e67b380d712f1))) (q (q (w 0x2ec401819f0fb9 0x35fe1588e2a8177 0x18ac2ed86091bd1 0x118c5d646098c5a) (w 0x12542d34d8f88be 0x7c622f81f09beb 0x396a694c1831a51 0x302c6234df786aa)) (q (w 0x12546244c0b8322 0x4ec1c187b49893 0x20940c188469c2f 0x332270dcf3311ce) (w 0xfb46604e2b8c0a 0x396e19986c09983 0x3afe1c18c831801 0x3aae05d8eab11cd)))) (q (q (q (w 0x2eb26fac1b91be9 0x14645184ef59c6a 0x3bfe38283ba9def 0x34a43f681951021) (w 0x4d46994d259a4a 0xb44119810a9a53 0x3b3a699c37906ee 0x8ec0e64ecf8012)) (q (w 0x12540d785a69e1b 0x20440cc87ca892b 0x3cb632183ba9e47 0x3bd653586051de9) (w 0x12643e4c7c91e45 0x1f32791c17d0b4e 0x1cd26f8cdf11666 0x31f2599c3671666))) (q (q (w 0x1224315846f08b6 0x3d0e62284ee9e77 0x26e67a389b91071 0x12242378a470679) (w 0x3d1e152804a867b 0x15946a24f499d5e 0x1ed609d87b49a8b 0x2352528ca5109e1)) (q (w 0x2e2a7a7c829071e 0x2e842d04a3d947a 0x3e9e5118aaa9f27 0x37924ddc9bb0d2d) (w 0x3d121abc35706a2 0x1e227a2c16f1302 0xd4468d4fe78aca 0x39c268dce3f073e)))))) (q (q (q (q (q (w 0x393468d835114d6 0x2b0268dce3f073e 0x340824e4d847a 0x2a45784e71800a) (w 0x26c57844c7898e 0x18446bd409b899e 0x2bc66988ac8899f 0x1d5a698c19d1059)) (q (w 0x3ff26bdc0f101d6 0x308e02e82b51846 0x202c3f28d7b02ee 0x5f441681970336) (w 0x20b2698cd3111e2 0x34c44288fed830a 0x3fb40bc88509a63 0x1692698cd3102fa))) (q (q (w 0xac40634fed818e 0x40446808de0a023 0x1c546618bc50b4e 0x21443f282b50932) (w 0x202c4168d8d0326 0x34c44a1817d121e 0x169423d846e9b1b 0x5f41f889530b4e)) (q (w 0x12246c68d311286 0x48a1f8cd311286 0x318a556c5a3155a 0x6644164c63829a) (w 0x36363f283f111e2 0x35ec02e811f175d 0x5f4245817702f2 0x47e6c68d311286)))) (q (q (q (w 0x47c42881831059 0x20b208fc3f111e2 0x23c408f880b032a 0xd0c6f0411f87e2) (w 0xc6611d831887e3 0xdea698c02511e5 0x3f44324d7b9e06 0x123c0e44d8d8202)) (q (w 0x349a247c3ed07e6 0x12842a2501d845e 0x40ae17e86b2a043 0x25613182690129) (w 0x12a134c24310a5 0x1db42a2502d8542 0x411e4f58ece8edb 0x9b2825cb5f0095))) (q (q (w 0x17e237808f00be 0x3ce2047ceb11115 0x198434b821b0bd6 0x97431286230f9e) (w 0x222e0028eba84db 0x222c1234ebb8492 0xd6c1a98f389117 0x31766e78c5ca09b)) (q (w 0x413e34b861f1c69 0x18b430785d918fd 0x33aa63fc6fd0c56 0x269c34b5051816e) (w 0xd4c34b49a78bb6 0x4156144804aa0a7 0x11c428a8b811b95 0x26fc7a24b8188d6))))) (q (q (q (q (w 0x1944385057919a 0x1e546a14871848e 0x9441b44d438c8e 0x1c145a6425984b2) (w 0x2d362be8c0e8e0b 0xc425a7c2c1169d 0x12545004c0f8582 0x9cc1874a01835e)) (q (w 0x31ce3308c72a0b3 0x1b1a82dc9b31215 0x5400b505d8526 0x38146f2505f8022) (w 0x418e2ec862ca0c3 0x1a5a122c8710489 0x187c79a86632056 0x396434b48718c0a))) (q (q (w 0x3ce45a18b129cb3 0x3c04009800f0012 0x419e1438f3ea0cb 0x1aca834c2851e7d) (w 0x391c466506b8af2 0x2fc4824506d91b2 0x26e4692906d044e 0x32245f1817b0486)) (q (w 0x11c41fd8dc90062 0x8a479c8e410162 0x110c1fc8b4309c2 0x11642ab837d099e) (w 0x1abc35884310f32 0x1a24348862108de 0x19c452385d90bb6 0x19cc63f87870cea)))) (q (q (q (w 0x31fe6a88f3e8d13 0x19d42378443000a 0x27e4313860f011e 0x1a9c4d346898d12) (w 0x29c6523801314e2 0x241fc8661134d 0x29c45898a471706 0x1814440846f087a)) (q (w 0x15e44474a718d12 0x92463f488f87f2 0x223c2ec869715c2 0x19d452381d90296) (w 0x198c30286891102 0x2e7c272488f94e2 0x41ac23883030062 0x2e0c23783f90af2))) (q (q (w 0x291c5388663111e 0x13963448f8f1102 0x41a2447cdcf0ea5 0xbf412486970c42) (w 0x181452380091a32 0x184433089a70d66 0xfe42bc843d18c2 0x19cc440888f08de)) (q (w 0x4c5894a71948e 0x4c1508f3e98c3 0x18145238a691626 0x3182534c62d0c22) (w 0x29a435389a7001e 0x269e3028611148e 0x11bc2a38a0d0181 0x2f0421e85548a8f)))))))) (q (q (q (q (q (q (q (w 0x41c2a381d9097e 0xbfc17e83530d66 0x269c331869705ea 0x29c41f785d91706) (w 0x223c308860509ca 0x19d433986891102 0x13962358a470ce2 0x2c4a2a3c61720b5)) (q (w 0x5448385470c0a 0x2502344c00b0022 0x29a649f89a78c2e 0x21c2538c3b71bb5) (w 0x21c630886ad03fe 0xa2c75787531f19 0x12146f783a90772 0x12342448dd708fe))) (q (q (w 0x2d0c8344c6186fa 0x318412f826318ff 0x11d42c987830e86 0x12346eb88710d12) (w 0x21c6338871b0912 0x24fc12f8b43134d 0x19c438d88711d22 0x2092438c4e50912)) (q (w 0x269e47388cf10d2 0x12140f186111c69 0x8a45a14c618d12 0x4cc30b83691e6a) (w 0x378e7808de30706 0x1b346f18a6b1fb1 0x3a4476985930f06 0x31841218def1e9a)))) (q (q (q (w 0x12342448dd708ea 0x3cfa438c4e510e2 0x86c70a8c619c0e 0x1f3c33085db0d2e) (w 0x1394438868903be 0x189475d906890e3 0x233c5f6892a9bc7 0x3d167a288cc9fb3)) (q (w 0x28643c1822720ad 0x4844dc8fd90b26 0x10c41438d75005e 0x1d4c6f185f501ce) (w 0x19d433986250c3e 0x19c434b81bf0e36 0x121423a82fd0742 0x12342448dd708fe))) (q (q (w 0x90c33181e50d12 0x41247a2475383c2 0x28640968ae11e8b 0x11d42c98783137e) (w 0x412633989b89fb3 0xe0c4a08fcf119d 0x200c55889790c2e 0x239c49f8825116a)) (q (w 0xd4c1a290491fb2 0x90c3a9906b209e 0x21c40f081e50cc6 0x12342448dd7090a) (w 0x39223a9c4e50d12 0x85483345c18b82 0x2d44630835c90e3 0x29c21aec2fd0aae))))) (q (q (q (q (w 0xe8c7a286f10e72 0x2d441ae835b1b36 0xbf4191837d0aae 0x97c131906886bb) (w 0x25e62ab8b511b36 0xd744bc835b2091 0x21121adc2fd1bae 0xd6e1ad8847200e)) (q (w 0x3cf402588711bc9 0xd6c4478bf30c46 0x2d44246848908fe 0x17043598e5905fa) (w 0x293433a85570d12 0xd6e27287530aae 0xdf40d2828b144d 0x29ac3ef8eaf0aae))) (q (q (w 0xd764758a4d127a 0x176e2ed8e3d0d2d 0xa1c6ba8be31739 0x189438d8de301ce) (w 0x15e42a389068ea7 0x12241ae84850ea6 0x19cc3568475091a 0xbf41d086710d2e)) (q (w 0x122433a835d20ca 0x1aac2ed8475091a 0x1c6c63f45478d5a 0x151c12f82630ce2) (w 0x5dc08d8dbc8a8f 0x46e0028c6d02f6 0x369414286231c69 0xd745a18f3f090a)))) (q (q (q (w 0x1c6c23a848d0912 0x38d22edc5470ce2 0x3562355c6051366 0xa1c08d82151d26) (w 0x17042bc826d209e 0x1aac33a8da50ce6 0x19cc445411b890a 0x46c6d285c11a6e)) (q (w 0x12142a385db0d56 0x11d4246848906ba 0x1acc6d285c08237 0x1844311906084db) (w 0x396417e868d0d5e 0x2d422a3cda50b82 0x3cf430289b30b82 0x46c13685470096))) (q (q (w 0x11d4246848906ba 0x292208dc4e506b6 0x3cb2136c0d70312 0x2d141b5435d847a) (w 0x10cc3aa82308a8f 0x93402d84470867 0xdac1b38cd70a8a 0x1e8c3d086cd0ee2)) (q (w 0xa6a126c1450c76 0x6245f4429b846e 0x17061d18612888f 0x12a2edc6791f59) (w 0x2e4c48d461386ba 0x290c2ab856f09fe 0x27345c9468d9d36 0x159448d89190912)))))) (q (q (q (q (q (w 0x1abe49485570ade 0x21e40f6803b0dfd 0x1ac12d878f1922 0x194c35786a502ce) (w 0x1bac53089210d1a 0x24a439d873f0332 0xdf41d083b51042 0x8f46208375025a)) (q (w 0xa2c47b886b0bc2 0xa9c3ec82a511c6 0xee4938f9b05ce 0x15521dac5931235) (w 0xf404946538876 0xf3c1a583408d1b 0x2c401b8081056a 0x40442d3408182fa))) (q (q (w 0x246c42184990e2a 0xd543ff819702fe 0x2f141e7886d1042 0x5f447c82b5200a) (w 0x32f450543418102 0x246c4218bd91d1e 0x238c040819d0306 0x20840ca87ff0682)) (q (w 0x2082040c34111c6 0x20448d87d90336 0x6044e988428683 0x2043ec817d1042) (w 0x1ffc0c988208697 0xd2e04087d90696 0x64c4218b630ffd 0x2043ec88210302)))) (q (q (q (w 0x298c50543418682 0x64c42187ff14ea 0xd0401b88210302 0xd2c04087d902fa) (w 0xd047dd88e28683 0x1642040c0810fb2 0x7dc02543418aba 0x1abe11e8f768697)) (q (w 0x91a37fc2a71fc9 0x8cc72a4715970e 0x1d4e61e83408e7f 0xe761cd839d10d9) (w 0x28ba1a8c3510791 0x14b462447558356 0x1ffe16c8a310fbf 0x1ac2435c55f0a85))) (q (q (w 0x2d0a438c3a117fa 0x83464a488b847a 0xdc4458f76841b 0x246628f8696911f) (w 0x2d2a4bcc6210509 0x273611e85f70c46 0x1dae6ac876b050d 0x2082505c67f0cf9)) (q (w 0x1a5c48d84ff0e02 0x37fc5fe86211376 0xa2c48f88f90bee 0x249c7bb823d1f36) (w 0x208435782849043 0x223c494803711c6 0xe741e446af9416 0x8f41198e7d06ae))))) (q (q (q (q (w 0xa9414282a5123e 0xdc50589270d5e 0x38aa357c71b111e 0x208671a8487056e) (w 0x189c14585d11319 0x296c410888f8c56 0x23e44368663124e 0x1924471891f0102)) (q (w 0x181435886b509be 0x208601b886d0742 0x1cf2494c3311be5 0x188448c42bb8576) (w 0x34643318e4108c6 0x2466302854e8cc7 0x1abc062498d912a 0x2b84302887c818b))) (q (q (w 0xf222f5c5eb1bfe 0x3dfc1cf82b11c0a 0xf241118e151246 0xdc1cf886d0562) (w 0x18441558ab48d5f 0x35ba505c04303b6 0x18141238d430b5e 0x3cac2718b9700c2)) (q (w 0x1abc168865d01a6 0x23e4021839f1416 0x350a123c037018a 0x7741688d331ade) (w 0x8ec7c546af8b5e 0x1abc4368f9b050a 0x1acc35885af0c0a 0x394a357c91f11f2)))) (q (q (q (w 0x247c30783f90bba 0x23e432e8f9b0cb6 0x19744368f9b13ba 0x31448f88f90d5e) (w 0x1abe0628671006e 0x332423a85390769 0x10b42ab86ad0c56 0x296c1db8741141e)) (q (w 0x247c04088f90ce2 0xdf412388e3018a 0xed601b83a11f36 0x296c31482bb076d) (w 0x192432c86a9124e 0xdf41d08f9b076a 0x31404080370d5e 0x223a15dc24711c6))) (q (q (w 0x20447c86a90f9e 0x2bca1dac649123e 0x120c3ec891b1426 0x223c2ab8475090e) (w 0x247c04088f90d6a 0x296c1da898d085b 0x192432c865b124e 0x91c47180c51162)) (q (w 0x1ac21dac2bb112a 0x339a32cc8951232 0x33a229cc5390926 0x14e448d859308ea) (w 0x20447c85570d5a 0x153a29cc67f123e 0x283c44a853916a2 0x19641be83b70e82))))))) (q (w 0x2c0c12388e30102 0xed47d680c50c62 0xaec12380c510da 0x3cac43e8374876b) (w 0x77416883a11042 0x91c01b80c5076a 0x2bb8576 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(18,1116993321895403617),(27,117660227911766),(28,693282995252667918627511648273),(29,41210834765484110866615511631169781815),(31,599225849650759113024513179664),(32,7896102763995906252934),(33,16980582593),(36,4361235578734075446195155582976135),(37,1425454),(38,11843327642267988451354),(44,32040223946949318993838107),(47,1067467472708444296),(52,16616688715103144019930474951534026758),(59,14942159963120948469778),(61,9187505493132220842144),(63,13024194045784655093786),(64,14362001441),(67,16644579511),(71,1053962173532438699),(74,7674696810111240904840),(76,2535548817783202240660741470543901),(77,16617236399593237087901235419493253126),(79,58654213782778251633642296189116481565),(80,156547503123621811077211596800598703620128),(83,282270278373146871828672757766),(85,14564114486),(86,66801121396443998319747208),(88,117660630597718),(89,1026937276830630082),(93,1008889889078911009),(98,133055269748822),(99,995414828620726448),(104,14020088509751536091179),(105,1139516821147631786),(115,9335110971466964222126),(118,138554169106493),(119,1693488162481840216),(131,963870386419859607),(133,1026919683100868776),(137,9335169519362705522882),(138,212523165492200682788326650029407069528578917757329434),(141,139104932790464),(143,16241279009),(144,57128423450335020332531856),(155,128654941454504),(174,15638069449),(184,5608467799828595482657),(185,869282149592932502),(225,10847144907794660253702),(227,203417369329699),(228,76473708702623132471066818),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(243,107214464712872),(248,995408229403197585),(249,247603725700719154157431570448),(251,96768768680071),(254,1135013221453201577),(255,98967590600811),(256,100066833784966),(257,3039519),(262,259998239548003133278443110434),(264,1013416031648391321),(275,119850727104539),(278,1819514179955556396),(279,8597209675625615868073),(280,10994736874783114616842),(289,1139547606466412574),(290,73148646149317538956542123),(291,1139528366422409302),(292,1053944578930204810),(294,2332739577330310856679650824142879),(298,1414224301640867890),(300,1414190210337841178),(306,7674764356957819191432),(308,1139505274328907806),(310,2398324453952576544793),(312,86742825904327641916506138),(313,401447),(317,37782289463144991374442527),(321,129754788659369),(327,122105197422654854925770786),(331,1751958534264283146),(332,129205569708205),(333,129204361732241),(349,1139528365684129878),(351,15570837649),(355,11289920813158069854226),(356,11289920815357093109778),(358,9150566945894354174049),(361,626471110755867013863351468170),(362,100615985512583),(363,188030850195478),(364,8412728728487013326993),(366,1562802403186180128),(367,117570471175457090184601610),(368,1089971177462849682),(369,1089973376486105234),(370,106115020251311),(376,14020088496554242416693),(381,139102986346675),(386,9335047917224225906864),(387,58035339139943329654644769),(393,76472970675220451356410024),(394,119853613015067),(395,1067478468093370536),(396,6899906540717217079435),(397,581900130890490747562029564038),(398,13557489798),(413,626472622208429056065789198517),(414,136904298946777),(416,12987070831177367224352),(419,7158178974346951868550),(420,8265105217604838694970),(421,96768365748270),(424,1121502422705283248),(427,75264044855604722401665196),(429,1139547609419481246),(430,96722736381154319414001696),(439,824256599484973113),(451,117570471193471488694116358),(453,75264044999730357515862176),(460,554634920996343352894042071099),(462,7896075762192170156118),(473,63145348290970494991996903881989120026),(479,80273610948655),(480,792725903058739334),(482,9150269686874108518416),(497,32040223946946570214768650),(498,14794739153262386675778),(499,86871620321313),(504,73146838206245638688153714),(510,465523393786755840861655188370248951742470),(512,129206173704365),(516,1139547611231781084),(526,1026941125121294490),(529,15771771019),(530,1777865),(534,2821365529729646416898280598804445300531847215),(535,864770299802419233),(537,32039338462682140754927626),(540,129207314784426),(544,105562780737569),(545,1053962173263995018),(547,10551929459065653248025),(549,75264044999732556740444320),(552,12765583798204147130397),(554,128452353245149422426865676),(560,1135035764528513196),(562,1414224295265525810),(563,824246153117777944),(565,1704131),(573,1026942225639629000),(574,15101288653),(577,1026944424327389378),(579,1026937277300359313),(583,9335169519364047741122),(586,1013428676904345745),(590,7158160955549053804682),(596,940940821822832013522380488736),(597,117659421958230),(598,12470512453668838203410),(603,15772287181),(606,981902380739747986),(607,1089988771796639890),(608,1089990970954113170),(610,15772377233),(611,16617236416925606785221221818539524102),(612,57491484122094753617131020108429475850),(613,4612122915974116999197),(615,139102181105837),(622,120960977551507),(625,1139544861982597307),(626,1139547609419612352),(644,10551929453568162258970),(650,9187505488733838868674),(655,9187505488733100589209),(659,963853891262005337),(664,1121502421899804825),(665,1117015867454570701),(666,15704997946),(671,240188176272891670371462545434),(675,11585343440663337033754),(692,123314123386407213708361757),(694,15772377159),(700,9335079443522806939842),(704,138553499295962),(705,15839133801),(710,12987070831177367224400),(715,2535600816706162261665970299076633),(716,810744701695393960),(719,819751900950102150),(725,160950341171325651746038169617),(726,76471679376098848704438396),(727,9003105586046356021395),(728,1859799),(736,1139531665762640045),(747,1621353597059530792),(749,1094492370080809017),(751,136355079848104),(753,71032804635591001436078219),(756,86441406101644783734988825),(757,9334894776144325099692),(761,1418702609883824188),(764,129207784300683),(769,1639370194860736556),(772,75264303177572999966736414),(773,139103993348301),(774,1139539913509134509),(777,96722736381093845670412320),(778,1135037413930541228),(782,12987052816778589241376),(794,8412557572458780418214),(796,111829918476942290041921591),(801,11745443889),(806,13872496542212319518776),(807,128657222680662),(808,940910601112730715683128442940),(809,129207314825370),(811,2515308503280075497729613917339700),(817,5132066192779366633644314139697305),(819,842270998598467723),(820,1139547061408465069),(821,138553095626845),(822,616567288136508743590943850657),(823,136355885326525),(836,2072771),(838,7674638256168789745799),(842,1026942225639604418),(845,15772262545),(846,8357145076113027251948350610014240),(853,9335110972567818141884),(860,8412728726838417309849),(861,14351864145614343323654),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,309521584070576447955929595929),(869,3514655),(870,3547451),(871,37782916774058281973399612),(872,1121530462130741401),(873,15772377169),(874,16913350780),(877,3350805),(879,11806461178465904492561),(881,123705729687687),(882,3514649),(883,3547417),(885,3416349),(886,3514653),(887,3547421),(888,3383583),(891,9150593972441799458873),(892,963853886832238615),(893,76473229087281064648966338),(894,139103993200816),(895,15839125649),(896,4612122915974116933661),(897,11806461178467179749408),(898,1116998272919207993),(899,3186983),(900,71333560152741101678542877),(901,3219763),(903,3350827),(904,134705946779861),(905,106114617524369),(906,4746613740603850056077746822660248),(908,136903157743785),(909,1982691),(910,1589839395187032124),(911,3449143),(913,3547447),(915,1026942225236975816),(917,3350841),(918,2535600816706162261670368614023197),(919,3416379),(922,14020088512500852293692),(923,80273610948675),(927,106115422871725),(929,3547457),(930,14942313105852063088706),(931,13959503921),(932,931027631282565655659077173273),(933,6752197464743073595422),(934,80273610948710),(935,15052993570294320398402),(936,12618009843415447429145),(937,309520072655047512639608127520),(938,9335079445720152137881),(939,1089951383434608754),(940,9187505493132019597506),(941,3187027),(943,80273610948636),(944,16242204871),(946,1135035764528775371),(947,10588976081698453446681),(949,74962034941792076659286154),(950,1292583126337929242),(952,3514715),(954,1116972981198831736),(959,14362001455),(960,1053922586415644778),(962,1917155),(963,2040035),(964,61356379956211997005307926),(967,32947139636544433371283490),(968,123617277192009961460531234),(970,1859767),(971,9334921798841869369497),(972,117661704454283),(973,13688047119174080364604),(974,3416435),(975,3449203),(978,542278793642921171429886263318),(979,58639839069354977142194310),(982,1103514963975757970),(983,76473745596118426715701408),(986,27808651491857247890653213),(987,9298276034514022654152),(989,129207784259659),(990,9298276034514022662344),(994,1117027414004408500),(996,86871082803233),(998,11585118278274758623261),(999,125358554357954),(1005,9150454359204419666040),(1007,123708548259985),(1016,684627416971264024),(1023,9335079445720152088721),(1033,1139544311153000629),(1034,70126110248358183530201282),(1050,139103322202328),(1051,8265010643666361106462),(1067,76171514168238016722206914),(1068,1418702609883955260),(1070,819735405792378934),(1072,837749804301860922),(1074,864771402066083904),(1075,136355280969901),(1076,11806208973589243494429),(1077,12765583798203610013722),(1080,1139540460647653546),(1082,1008886590141939808),(1084,2454431560583041301546289728946210),(1088,14698545357),(1090,9150427321111833264248),(1092,1135006073687965820),(1093,1139539913509134511),(1094,14430060745),(1095,71334297747797115429912608),(1097,120960977199243),(1099,128653061840920),(1100,309521584070535900715876286496),(1101,68917073689727917956006041),(1102,9150548933144977547322),(1103,93997561539740223081283601),(1104,76473561164708136510693570),(1106,8929291605748087439565),(1107,9335079445721696100546),(1125,16242262130),(1150,37783211917454912755327005),(1153,86441553801710807428620317),(1172,299616551934913580619228512281),(1197,125358554267842),(1202,1135043461244387528),(1208,1026942225639678146),(1209,1654985),(1210,79171682689055),(1211,2629919),(1212,130307765690538),(1213,1117015863091576921),(1214,2842945),(1215,1292568831210160160),(1216,10551947470165694996502),(1217,5801383230797183359292692140400662),(1218,9335110972568355045570),(1219,299610809205174961963494801433),(1220,3449209),(1221,3088705),(1223,8264979067335235330075),(1224,8412692696941886718105),(1225,284755528881373903497283764246),(1226,309521583664748077786442694688),(1227,36574286124865180886564896),(1228,1139547611231649980),(1229,2892063),(1230,4464580488031405129753),(1231,2892087),(1232,3383611),(1233,2892091),(1234,1589803657770385434),(1235,96722330575308745335046176),(1236,108862389870731),(1237,36574286084320138245832736),(1238,86871083106351),(1239,12482723887),(1240,129207382008018),(1241,15839617219),(1242,8670987639222433071242),(1243,14430060679),(1244,963870386419859479),(1245,616567892710130544395886805176),(1246,13758980294),(1247,3547423),(1248,129205167055014),(1249,1622097),(1250,123709823656081),(1251,86441553801713007995387935),(1252,708131022280062442320593084447),(1253,1704007),(1254,1058470171273289903),(1255,10738720915),(1256,8670739917045080899614),(1257,87971601784967),(1258,14698463371),(1259,1008893187613794337),(1260,106393515870362343802937424),(1261,8965991420966902775942),(1263,3186995),(1264,282280554095039643588122443794),(1265,11437526296992653131814),(1266,100067303571607),(1267,123709823778905),(1268,11745468586),(1269,15772016813),(1270,1761481),(1271,9003105606939358675099),(1272,2629947),(1273,1445688469694595114),(1274,309514328670813196232205615135),(1275,1135026961186775067),(1276,139103993397456),(1277,139103993348298),(1278,10671570977),(1279,1013424278857834649),(1280,76472970819351583290286225),(1281,13023964332520536506428),(1282,981886981737521210),(1283,15101264032),(1284,118208238706841),(1286,128657693171867),(1287,3514721),(1288,2892097),(1289,1445708812874547232),(1290,106115221495968),(1291,9298276025712023183453),(1292,29319845686869884500394006),(1293,3121473),(1294,309521584070549411513952895005),(1295,3383643),(1296,29319845736440270149992480),(1297,2842939),(1298,2580767),(1300,71335294344905642678378640),(1301,8412728729038447321282),(1302,9335079445721628819616),(1303,9335079445720152146073),(1304,9335079445721964413122),(1305,1139531664957218976),(1306,139102919434394),(1307,29319845722916825407553568),(1308,123315045737123898500644930),(1309,15101149382),(1310,120409610993822),(1311,14765744323),(1312,3383607),(1313,36574286084320138514333728),(1314,1950094376806252576),(1315,1876176),(1316,19647073926779507122053142),(1317,2810167),(1318,16980418780),(1319,3449175),(1320,1292580927314640918),(1321,26599578080260235488083990),(1322,3383639),(1323,3088727),(1324,2547999),(1325,9150548936445525671993),(1326,9150593984536427307062),(1327,2892119),(1328,3416445),(1329,102815075917963),(1330,1058471271456235674),(1331,14315123807345938333762),(1332,15705309280),(1333,16980418748),(1334,467997858884264306003884032134),(1335,990912328974688403),(1337,986376289995923603),(1339,869297544769192109),(1340,9150598488137263218840),(1341,102815008735371),(1342,1843398),(1343,71032435470999554815574154),(1344,8412728728487013384345),(1345,106115490054319),(1346,11437733493362508881970),(1347,10200932376),(1348,3416411),(1349,37783211994006760236449824),(1350,1544785255830536218),(1351,14430109897),(1352,12765664863547799822362),(1353,1135013220848730158),(1354,139102181236912),(1355,139101174341792),(1356,121508115685522),(1357,8117553796210526142598),(1358,117661167575174),(1359,9298276034511874916520),(1360,8412728727938801524939),(1361,981847947531182163),(1362,138542827675707),(1363,102261427019837),(1364,1089973372055986237),(1365,12765561280206010277917),(1366,557138306314228841378277933192),(1367,9298140884736309698590),(1369,102816149790859),(1370,136355280978088),(1371,1089991520709730443),(1372,102265185419291),(1373,846779546565255338),(1374,74962071812766077185351888),(1375,14564270256),(1376,71032730812568866141847710),(1377,128657894260832),(1378,138553499271261),(1379,1116994424628682904),(1380,11806208971939372072977),(1381,65288783413194361027068039),(1382,544759813427198308464242081834),(1383,3383667),(1384,9298212957179056849065),(1385,14430109831),(1386,7084382987553988771984),(1387,16913350857),(1388,83572547919905),(1389,37783211921949166198521888),(1390,1135037413930401964),(1391,7651246166),(1392,102816753819802),(1393,37783396497499936804012088),(1394,118210453299353),(1395,102816149790893),(1396,1558296054712647751),(1397,120409073909919),(1398,8671019173767552827526),(1399,76170960756886063776391339),(1400,240186966941167111731060932625),(1402,20771641845889226296923010266824966161),(1403,13872496542762679066649),(1404,9298275992726473170974),(1405,139104060145757),(1406,16710942806),(1407,8053899350),(1408,123155906691105),(1409,8053997654),(1410,7651115062),(1411,14362951814),(1412,86868263968793),(1413,103915594293418),(1414,14630469679),(1415,13959880839),(1416,13651153631026661179442),(1417,128652659474566),(1418,1053944579131490442),(1419,96768768417927),(1420,1135030266232463564),(1421,1441255788969918496),(1422,32039338462675541940060166),(1423,1116976274834137143),(1424,118208171548817),(1425,990912328639144095),(1426,1622161),(1427,1715922041670549530),(1428,118208171557011),(1429,129207314866311),(1430,12282355881),(1431,100615985512595),(1432,37782916774058281436413978),(1433,309521584070553912365539541018),(1434,14020088509751603503133),(1435,1053962170780434567),(1436,129207784136843),(1437,74961665682618988334882871),(1438,15772377286),(1439,11806461178466844147744),(1440,1589837195895308344),(1441,139103993348266),(1443,111062486999175),(1444,9335115473969026269372),(1445,129205167063215),(1446,1139547061408768205),(1447,34758831188952601950732314),(1448,139104597401820),(1449,120410684514451),(1450,7084261359569871495198),(1451,16710811702),(1452,13651108582383788974135),(1453,792729752423358603),(1454,4612172457219889520669),(1455,11745411217),(1456,76472970792326687528386754),(1458,9298023807094487400602),(1459,309519768837001462063827255318),(1460,27808651550416138681237526),(1461,1008893187614048303),(1462,990912328639144083),(1463,9335079442423026958538),(1464,12685009069),(1465,11745444009),(1466,118208238706823),(1467,1053944579131490459),(1468,11585073225236054728730),(1469,2329486767356351424437063343924869841002446768916767563810),(1470,8670996659067816575170),(1471,71334297747781722267123744),(1472,75264266374177738567844044),(1473,1646727),(1474,1053941280529547432),(1476,309521584070553915114117136413),(1477,14698438810),(1478,136355146301543),(1479,86867928686625),(1480,9298167937122211668057),(1481,15101296856),(1482,1693481561116835896),(1483,1139544860908855483),(1484,15772434637),(1485,1053944578527281198),(1486,91819892490375),(1487,986404330495271062),(1488,8412728729038447247554),(1489,864759852227338299),(1490,9335110971466762797228),(1491,12618090910408166268950),(1492,96768768565387),(1493,120407194779795),(1494,1117022465262485704),(1495,123709554950289),(1496,8412728726839155589314),(1497,15839535280),(1498,9298212983021070164176),(1499,125359158403266),(1500,118208171556999),(1501,16241279023),(1502,1916956),(1503,13872496542762007986201),(1504,13959913611),(1505,15705260122),(1506,106115020226720),(1507,74960522106096258303393944),(1508,120407261962379),(1509,9298172442927037055136),(1510,123708011438227),(1511,1094477526070542490),(1512,1135030815786868896),(1513,139104060383445),(1514,188022327369750),(1515,123705729695889),(1517,129207314809030),(1518,11812519982),(1519,819734300642893855),(1520,819750799357165599),(1521,119859250946183),(1522,1292586425544015904),(1523,120410617782426),(1524,10551929440923711389721),(1525,123709487833241),(1526,27808651491856696322809878),(1527,1013430876196315281),(1528,1292566082363932698),(1529,139104597278893),(1530,11806479192865420607517),(1531,129757942915241),(1532,1544788004408262688),(1533,29319698144468883111936022),(1534,134702725243050),(1535,29319698112917294823981078),(1536,10551803340134145040406),(1537,37783396492986989851140125),(1538,1008859095303970841),(1539,12765709902292852490266),(1540,1704011),(1541,240188176272918688670088126495),(1542,29319845736440270149648410),(1543,11437499272096353927190),(1544,900821639964467334),(1545,4219011096296763152940953013321754),(1546,87421443293329),(1547,128103306305670),(1548,26296202859679909463449626),(1549,16926990841650492131721238),(1550,1139540462862344379),(1551,8302021240249109840070),(1552,11437445235497895346198),(1553,58336574452651509752668299),(1554,12618090910408166268998),(1555,26599578080272879938953242),(1556,819708464737247286),(1557,70729503089366741116346506),(1558,13960290439),(1559,11437454260289403281430),(1560,309514329630174497402702397472),(1561,106114683740217),(1562,309517654212968340240143351840),(1563,1585381974309830688),(1564,9335079445720152416409),(1565,1843402),(1567,1013430876934234265),(1568,1058448728716075162),(1569,873792346357121158),(1570,3514711),(1571,12765561280205473407007),(1573,29319845722928921377816598),(1574,1418687215110324256),(1575,15975443353523779272733),(1576,309514329630138468605683433504),(1577,106113543618705),(1578,1013428677173059743),(1579,128106058031264),(1580,14020088505352482938909),(1581,1925325),(1582,9187541527427334963394),(1583,842273197621600390),(1585,1058448728715944075),(1586,9187325328253854843050),(1587,11437373169657520209951),(1588,1292583676697788442),(1589,1139544312226996437),(1590,117658147184774),(1591,1697892797673570336),(1592,36573843362462369485094944),(1593,1139547610761928917),(1594,1139544312227045589),(1595,5866744739803985289270),(1596,4464548965583463874585),(1597,123709354016928),(1598,70730204191756627243262152),(1600,940939013525403965817992208413),(1601,1292568831210225696),(1602,76473708765686172845818030),(1603,1425511),(1604,65289890366482862352572564),(1605,309521584070549424159477661725),(1606,120410079993883),(1607,100616052662407),(1608,32947139672586426409041964),(1609,63140865388218089759925032312006836290),(1611,13651113095330674655303),(1612,11806479223652350337056),(1613,64383048328715367900954771),(1614,7626953570371634206016490371997718),(1615,4381495706021261461097490666356870),(1616,10551929440373620023313),(1617,86748101947868244244430873),(1618,32947139632030936394186758),(1619,106115422855328),(1620,114859759342597481028821024),(1621,12765709898993713274909),(1622,139103993299125),(1623,9335169527061367455956),(1624,3039579),(1625,29319845722916825407553565),(1626,1425515),(1627,70427898814747242390536340),(1628,1139540462862213293),(1629,11806353092076122865689),(1631,37781330205425513064038426),(1632,123160135155913),(1633,106115489857681),(1634,29319808829428677921341469),(1635,15839338695),(1636,15839338672),(1637,9298140900131283918875),(1638,846853145309220565352855535686),(1639,819754099772031030),(1640,139103993143495),(1641,129207784661197),(1642,7674768884197953249416),(1643,12765561280206010277919),(1644,27808651527885493341773846),(1645,14020088509750865256508),(1646,299610809352780439751368310816),(1647,102816485294234),(1648,15704965174),(1649,1139516821147566234),(1650,1008893188151312417),(1653,1089975025887764626),(1654,73146911988722182323912850),(1655,8929066404872709161106),(1656,139103993274569),(1657,11409694766),(1658,11584825526706189361181),(1659,8412728728488422949024),(1660,15906422961),(1661,12987070831176628568093),(1662,13651153631026661310546),(1663,2150183021712667094620374800023562),(1664,7674696811761380884625),(1665,1013428676367556761),(1666,37782916796570231252451357),(1667,139104597278925),(1668,1441253589946597408),(1669,16643981359),(1670,120411087610010),(1671,12953444518),(1672,136905037127888),(1673,11806479192865622130720),(1674,11806479192865622065184),(1675,11585118260681968443421),(1676,1139547609687875765),(1677,626472924439766858985140256943),(1678,139104462839981),(1679,10671538209),(1680,7084346957107501006992),(1681,1414215499172503594),(1682,105563720712225),(1683,76473229105300411766177986),(1684,10551947467966604615705),(1685,1589821252104175642),(1686,11745443985),(1687,1860098252708995154),(1688,9150449852302700060736),(1689,73450656103665879947215002),(1690,8412701700842472407194),(1691,139104597016749),(1692,106115422945453),(1693,15772377296),(1694,8670996655769617268930),(1695,1058449279075868826),(1696,12214255663),(1697,614092012926716688527108096178),(1698,4612095886679368613917),(1699,128107131822246),(1700,8264938578373996904592),(1701,7932919694248597602358),(1702,120407194804371),(1703,981904030141407378),(1704,100067303571590),(1705,1058445979735384198),(1706,114911179702326),(1707,7932973748439779303562),(1708,128657491804298),(1709,6899902026121131114550),(1710,34760011924706101771681818),(1711,111611101757579),(1712,100617059385513),(1713,123709823385745),(1714,7139962843517341034797075958202422),(1715,16912449583),(1716,106114214731921),(1717,869298094323531929),(1718,10134626439),(1720,819708464468508697),(1721,896316391606640786),(1722,128105319817350),(1723,869295894964723857),(1724,103366643761299),(1725,68915671624570731549229210),(1726,869296444452053046),(1727,136902151053472),(1728,11745443879),(1729,86871083065377),(1730,76472970792326687394119834),(1731,102815948292142),(1732,13557637318),(1733,1103514961828012178),(1734,7932964730244871307328),(1735,1117018066746187976),(1736,19647258443765338347929626),(1737,1135012671898673324),(1738,1135012671898673329),(1739,67707778714526292569571424),(1740,873796744135131270),(1742,8633913996094064517254),(1743,8633913996643820191879),(1744,12953444522),(1745,873794544776331398),(1746,195),(1747,833265998434263179),(1748,119860793917456),(1749,118208238706835),(1750,11806208973588706598929),(1751,123159328849936),(1752,129207784661162),(1753,129204025663563),(1754,11437499272096421175334),(1755,56081603338331),(1756,11745435783),(1757,824246153117778006),(1758,963870386017198219),(1759,1089992620221554834),(1760,1008906378531954727),(1761,8264866511983328624656),(1762,8043496572600890507354),(1763,1053963823470960778),(1764,128107467563142),(1765,119311374540934),(1766,13651113095330943262770),(1767,16712040649),(1768,129207784546474),(1769,12617969311018801094687),(1770,1008875042450710589),(1771,1008911880251637793),(1772,12987070831177165439005),(1773,15705047104),(1774,129207784399021),(1775,76170628652458287556067532),(1776,1089970077414260850),(1778,8412526042313250930856),(1779,20106906175825392035747852742136447008),(1780,810742502202261534),(1781,995415378779332754),(1782,9335169527061367193780),(1783,864790096045736000),(1784,37783396492986988307562525),(1785,36574286124867380446691360),(1786,1013428676904624273),(1787,869290946692645017),(1788,102816082665626),(1789,986399381686542483),(1790,74961665921321318558793817),(1791,102816753819818),(1792,101716571013289),(1793,1139539913509036205),(1795,12416573609),(1796,8264857502583775559738),(1797,123705729687702),(1798,123709555343453),(1799,1116976276981882908),(1800,8560316194625559216304),(1801,1008908577354244154),(1802,139103993397424),(1803,27808651491859996669722653),(1804,118209782210714),(1805,123158188507169),(1806,1139547611231781052),(1807,1139513522210095274),(1808,846779546430947477),(1809,1058470170803527855),(1810,1058448728514551943),(1811,8670811983991813693575),(1812,138553297944777),(1813,139103993143472),(1814,128655746777152),(1815,9150593984536695742522),(1816,96768768532615),(1817,810745251451093022),(1818,76473265980763713637466300),(1819,129207717552326),(1820,15704768542),(1821,129207784300717),(1823,1139516821147680944),(1824,1139547610761617589),(1825,139104127008798),(1826,15101149329),(1827,34760011924705551143452694),(1829,15570698321),(1830,71032730812568866141888670),(1831,8412728728488490205378),(1832,1139516821147680937),(1835,139104597401788),(1837,960678044181140015910979174434),(1838,9150548930945954291766),(1839,1008923974476701785),(1840,1117015863091470423),(1841,716156463526002742),(1842,1117015867252736089),(1843,8634085116382599127127),(1844,8929233021562488823895),(1845,1139516820946280621),(1846,9150566911255912357917),(1847,119857371111451),(1848,963857191877664907),(1849,869293696008568862),(1850,9187347845151808798750),(1851,128104917229737),(1852,15637799081),(1853,128657491828874),(1854,1135044010999939241),(1855,91819019944070),(1856,58639839069350577686372486),(1857,896308694488260742),(1858,112163810541709),(1859,7121262966551994310710),(1860,68917073721255315042222240),(1861,76473598022154291630325941),(1862,29319845686888028321480733),(1863,87421443252359),(1864,1008905284121591904),(1865,109413622153383),(1866,1062974870815113416),(1867,102265185853575),(1868,70126110266372581099954321),(1869,37783211921949165929889821),(1870,91819959640199),(1871,120406858768467),(1872,1058471271456063642),(1873,74960522106096258035064984),(1874,128106460790951),(1875,864778000075071521),(1876,130305752514731),(1877,1008911879848984609),(1878,8633913992795529773191),(1879,1876144),(1880,13960044683),(1881,106115490054190),(1882,74962108706231131907154087),(1883,9150648035428604969135),(1884,1053962173934551174),(1885,1053959973032525995),(1886,864744459064320025),(1887,19647221536757595215470614),(1888,7121168378859754864656),(1889,1026944423521681553),(1890,12987052816778924843040),(1891,13288956043),(1892,8080588237275466612874),(1893,129207382007955),(1894,15772377289),(1895,8412589094907057373352),(1896,6789226075725204021383),(1897,98967590600732),(1898,1116991675178483832),(1899,15772336267),(1900,846818694760842776950768074774),(1901,846824135148410040490903928854),(1902,1049431081818857606),(1903,8670960612126774755392),(1904,1058470171273412785),(1905,129205569806511),(1906,12550791341),(1907,981871590588473482),(1908,103366643605651),(1909,114909770924184),(1910,37783211944481459865616416),(1911,68915893012529460567990440),(1912,136355213861037),(1913,8633923006042299809964),(1914,9335169523210660626620),(1915,76472970819354333613318338),(1916,139102986395821),(1917,13651113095330339184727),(1918,1000293334364073782189368819741),(1919,96723215973969593341706272),(1920,124806650757288),(1921,8412557571359201657000),(1922,1117012562744901725),(1923,1089990964980629597),(1924,9150404784419448447030),(1925,9150675031733708955702),(1926,7158178969948368552070),(1927,123709622403233),(1928,128655745876015),(1929,869298643676774561),(1930,123615100178952994481725446),(1931,703177749821777115434740563985),(1932,1013416030842986649),(1933,16242204874),(1934,100617126535303),(1935,8154375214670621786270),(1936,11437499272096421175318),(1937,1013428674017894433),(1938,83572548182049),(1939,309521584070576447957808676896),(1940,15571099824),(1941,1139513522210095258),(1942,11806704430571753766944),(1943,309519770017737215563647942678),(1944,96217066455174),(1945,105563720261665),(1946,1053941280395296874),(1947,846779546028318867),(1948,1026919682631098536),(1949,8634089656273358880944),(1950,1916975),(1951,1917102),(1952,86867525984283),(1953,1932092624492609558),(1954,10552519497137359413270),(1955,12953460782),(1956,15369510958),(1957,810742502202146832),(1958,98967590600806),(1959,102262970826813),(1960,1116992771199459367),(1961,1116979578671136815),(1962,15570698385),(1963,1094476967924981783),(1964,11437373169657520111647),(1965,10551803352778528759833),(1966,869298093987979409),(1967,129205167055017),(1968,1058448729051619463),(1969,11843201538727830872090),(1970,87421510426759),(1971,11806208974138932191257),(1972,15033172015),(1973,87971601784979),(1974,711652310853885985),(1975,869298093786661009),(1976,16711491729),(1977,1053962171787370666),(1978,13024189478963041935386),(1979,15705227350),(1980,11409891374),(1981,11812552750),(1982,123708011438234),(1984,963857191340261423),(1985,12766061180315008196639),(1986,29319808829440772280672285),(1987,130307900334288),(1988,14352026281799475060742),(1990,68916815340722098231640222),(1991,14698545291),(1992,9335061411529963667552),(1993,68917073739274111866699970),(1994,15772426459),(1995,792356585258722879859044245536),(1996,16308330582),(1997,963869288183488598),(1998,130307900178603),(1999,15772262570),(2000,1058474020235247817),(2001,557110800890329562071922311200),(2002,13557358727),(2003,11621863147636018077725),(2004,896316393150300327),(2005,109413622210730),(2007,10671538203),(2008,10670530583),(2009,393702715667657787947958591520),(2010,1654865),(2011,100067437764742),(2012,123709554942105),(2014,9298140877039728304144),(2015,71331087865690260811218976),(2016,299610809352780439751368302624),(2017,9298028310144090497184),(2018,206716307021912),(2019,8043744286519219970071),(2020,119857371897991),(2021,7674750846159474008204),(2022,139103992979549),(2024,10603585566),(2025,79171347292193),(2026,113643491624268673533354039),(2027,8154420235271450837128),(2029,74960116241692341310070841),(2030,1058470171944280203),(2031,792726453888426129),(2032,1135035764528619696),(2033,9298212975316300472413),(2034,15839133841),(2035,502641438239300500158173913110),(2036,12886327360),(2037,12885426223),(2038,8302012228650667475104),(2039,1026919682966642856),(2040,837722860897443871),(2041,864777996719628321),(2042,9334921798841265389721),(2043,1139535513248047272),(2044,1139535513248047281),(2045,10551974491763392094230),(2046,106115221364881),(2047,117658348511262),(2048,15839371440),(2049,36573585121568230725640221),(2050,869297544030847121),(2052,10604380207),(2053,139101174431917),(2054,864774697848676383),(2055,128649370771547),(2057,53198934889711963091337350),(2058,86871619936289),(2059,708167595791243854139286085654),(2060,9150422813660022513722),(2061,1139516820207952017),(2062,626468692683033502652609085609),(2063,581900129672843494267743715462),(2064,12765664862997775466522),(2065,9298275989428407902297),(2066,1135043453593067613),(2067,9298122867041077305433),(2068,1062946279888502936),(2069,1139544860908789941),(2070,11879653422),(2071,684603224963620951),(2072,8670987648568281907338),(2073,284753715345052498618726211606),(2074,12281905238),(2075,1058470170803527819),(2076,1008926175781429306),(2077,8633945522389490941968),(2078,8634085150470546735193),(2079,9664061471),(2080,109413085282471),(2081,7896044216647773003834),(2082,963853889651286044),(2083,8670996642023238656168),(2085,11141259310),(2086,9187505471138766872729),(2088,1089975025887764631),(2089,9187577554574280925337),(2090,11409866798),(2092,1396146674501820438),(2093,15839289450),(2094,1012665177679242374300435759121),(2095,107212048482320),(2097,136903157948592),(2101,76473561128674390548431036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22544938a5b0859 0x3b9470e86490cb6 0xaec1d186111a6e 0x238c01b80c51162) (w 0x186c56f4247848e 0xe7215dc0c50c62 0xdc15d804b1cf2 0x1a942f28542873b)) (q (w 0x10b67cc80c4876b 0xea29cc5db0189 0x365401dc5390ce2 0x91c06288b1050a) (w 0x10b4491823d073a 0xe7601b82bb0096 0x2a7a216cb411bb1 0x12c7728285047a))) (q (q (w 0x39e401b82470576 0x31433889210956 0xdd411e864e8957 0xaec0258f9b05a2) (w 0x314318839d0956 0xec491439d806e 0x3e6c16888b11f32 0xee15280c5006e)) (q (w 0xee01d82bb1129 0x2d2c062caef0509 0x225401d8247073a 0x2a0a01bc0370576) (w 0x116463e403b869e 0x3e1c5d6424788de 0xaee3c385bb0f0a 0xe7628085030e9d)))) (q (q (q (w 0x12ae39c87a90e91 0x366229cc1db0401 0x153e4e08c41005e 0xf341e5821b1fdd) (w 0xb4c3118e308bb7 0x1ac423884730be2 0x36640188ce30c82 0xb4e457839f06ee)) (q (w 0x193e0f082e50e29 0xb846c586b10c0a 0x338c45782d31aae 0x3b1c1cf8377016e) (w 0x338c1bb80b71ae6 0x22f2169c1a9073e 0xddc12082b91b9a 0x3c2c39a837d06f2))) (q (q (w 0x19cc58288bb1182 0x19666de84e70cee 0x126c2aa843b0c9d 0xdc4c984ed1166) (w 0x22bc05b82e11aae 0x298432c8a5501aa 0x37643bb8acf0ef2 0x15bc0be87f51ae2)) (q (w 0x230c40b81b1116a 0x2de45f81a905a6 0x22cc1fd8b3d19c1 0x23045ab899309de) (w 0x2dc1bb837d1e4e 0x1ddc52a856f01aa 0x6a43fa8d711bb2 0x205c0d888b502fa))))) (q (q (q (q (w 0x2de16988c3117e 0x2dc1bd905106f1 0x193e30b88bc816f 0x74c19a8655177d) (w 0xff403584550c02 0x301c25181390d86 0x10c4327843b1166 0xfec238847308ea)) (q (w 0x13b427783ff0072 0x19c458288bb1182 0x287c4c480b70c62 0x1df43bd86e714aa) (w 0x15bc6ec87830eee 0x22b445b82d31186 0x1f440be80d510b6 0x22d46b88817035a))) (q (q (w 0xe60d487f50362 0x10c4459813b0a85 0x13bc1fd8473167a 0x2de4548a55143e) (w 0x217209ccd710b21 0x40407e84fb1d8e 0xb4e06a80b7006e 0x3f42fe843f10b9)) (q (w 0x2dc01b85b10202 0x35c440b80d505a6 0x1fd409c87770072 0x5f40d888b50352) (w 0x2de09988168073 0xe14785885906d1 0x8a42ff86051186 0x16c433b85fd0bea)))) (q (q (q (w 0x3bd209ccb57006e 0xa0c55a42d393da 0xe1445582a51506 0xda41be82d31186) (w 0x2d5c45782290be2 0x36844554283806e 0x2e4c45a42d3870a 0x150c60380ab0aae)) (q (w 0xb4c35087b9143e 0x2d0c2ff88c31e16 0xdc2d886770bee 0x10ec459843116ae) (w 0xcd65d88b9285a7 0xa1c749821503f9 0x181445582a508e6 0xdc2d885f50272))) (q (q (w 0x30a445a413986c2 0x150c05585571726 0x22cc14187330ee2 0x4e4218843b05a6) (w 0x20e46a5817a8273 0x17e409c812d016e 0x279209cc0370b62 0x153c67042838476)) (q (w 0x356c0bd828305a7 0x22bc16943fd915e 0x12246b242d382f6 0x230477f8741141e) (w 0x1156455847502fa 0x141c2ca8a5f174d 0x31cc6a288c28a9f 0x153c45a8483102e)))))) (q (q (q (q (q (w 0x22e422a8671117e 0x1fd401b817d115e 0x115645984750516 0xf0c01c8709102d) (w 0x2cf42f888b308aa 0x10c416988a9162a 0x2c3c14484730452 0x40407880311c62)) (q (w 0x5ec0bb8b9d01aa 0x29fc6ac42d3800a 0xa241698007000a 0x3b2222ac031005e) (w 0xc4239845502a2 0x11561698005005e 0x18064e08be305a5 0x22ac2d5c3830b55))) (q (q (w 0x205c04487d1054a 0xa2c45486011a76 0xa2414389c10452 0x11540bc82d3025a) (w 0x196650f85428c03 0x1aa62af8d2b0b25 0x10c40be812d116a 0x2cf423988b308ea)) (q (w 0xcc23882d3102e 0x122422a81790c02 0x3384300803308e2 0x8d427d8eba85a7) (w 0x3544615806102f6 0x2c5222ac2d307fa 0x19427dc2490a72 0xb4c1fe845508e6)))) (q (q (q (w 0x17da22ac2d31aa2 0xb4c6a845398c46 0x157c0be82dc8c03 0x10c458342dd9166) (w 0x157c27382dd0a86 0x4b445481391166 0x5e440b83fd0296 0x180411f885d016a)) (q (w 0x11d46aa82d308aa 0x1c142e386868273 0x19c44c488bb1182 0x16545fd88bf0ef6) (w 0xe216ec7f50a9e 0x35445982dd1852 0x22d463b8ea102fa 0x398c07e80370912))) (q (q (w 0x11d409c817b02ee 0x8fc42e88af1172 0xe616984550c02 0x2d2209cc13b10d5) (w 0x35143da88c306fa 0x22d445988170abe 0xb4c11483fd1152 0x17c421b84311a76)) (q (w 0x1154300803908de 0x1ed40558e0c85bb 0x2f3445588170706 0x11bc459843105ba) (w 0x8fc42e80391a76 0x22a422a86010452 0x168a01cc2d307fa 0xa5472d42d38156))))) (q (q (q (q (w 0xb761dc83b70526 0xff623b847914cd 0x11bc238841f08f5 0x11562508766883f) (w 0x11e646d832d1189 0x358a300c41f0b49 0x39145d7852d08f6 0x1c2680688e68d5f)) (q (w 0x33b238acc410095 0x1542120cc630482 0x190431f83770cde 0x1ab430a463f8ce2) (w 0x19d4043461584d6 0x29840688364810f 0x184455a40d18e5e 0xf2437b474983b6))) (q (q (w 0xcc43f3474f8646 0x289468b47678f8e 0x1ed65258f208efb 0x31046a147d989de) (w 0x540a984bb0c7e 0x138c2f780d29043 0x138e31e86450f0a 0x31722f7c9850235)) (q (w 0x29440b746458c0e 0x21b61bf81d290d7 0x1f3a300c601140d 0x178a37dc4850df6) (w 0x2d0c46545e38876 0x115c66a487d8e36 0x1bf410f89f888af 0x22563c385f6843f)))) (q (q (q (w 0x22c62a98b190aa9 0x42a063c971018d 0x3584140810b853a 0x62c40348f98596) (w 0x1c2248cc84d127e 0x3a9c40188470312 0xee450d8cda8e13 0x263628387c6923f)) (q (w 0x17024eec45d1d09 0x2abc42345c18afa 0x27b66ea88e693cb 0x17da505ceaf1ddd) (w 0xa945d44a1b847a 0x292e0b78852944f 0x201a52dc1a9079d 0x157466c4a5f8366))) (q (q (w 0x14146ec4a718942 0x8545708f3894eb 0x2ac615183ce94ff 0x141c577c0db09dd) (w 0x8cc1ab83c895e7 0x2d061428eef1633 0x12725a2cea50c59 0x2d266d281031dae)) (q (w 0x2d6a5b1c00518d9 0x11ca5adc1ad0546 0x1df460049bd937a 0x2e1e2508cd88efb) (w 0x12245d4ca470c01 0x2f668208470979b 0xf1603a83c51f01 0x28b42d284251461))))))) (q (q (q (q (q (q (w 0x336a614c489148e 0x3bac2384c2b8c66 0x31262448a46987b 0x384262ec49b09d1) (w 0x54416a422f845e 0x318e1d18de098c3 0x31b61f7866120d5 0x31ce1f784af1b09)) (q (w 0x3dc0fc834d0641 0xc5e2df831698ef 0xf1a0fcc1f917b1 0x1f52157c2af06aa) (w 0x1f2440d883d0302 0x1d2e07b874a878f 0xaba08dc0430235 0x5fc2f442af8366))) (q (q (w 0x8d611a89e88bd3 0x31b2213c42702b9 0x118c45249e987ee 0x1abe0da86ae914b) (w 0x31a5ecc67518c9 0xfdc63940c79d5e 0x2ed65238bb498cb 0x38d2636ca471759)) (q (w 0x122455e4c7394d6 0x31f61f68d8e957b 0x123a63fc1df2039 0x79c767448f87ea) (w 0x7160e28cfe83cf 0x2082106c5b50419 0x7842f545b58cee 0x17be02185ee8bd7)))) (q (q (q (w 0x131a1e2c16b0789 0x3412044c787ae 0x13262dc84c88483 0x27a2410c3b116f5) (w 0x19fc01249e987d6 0x139602184e4804b 0x123a5bdc3f518f9 0xb6c2da448f87d2)) (q (w 0x16d600885e285b7 0x198a089c3e90225 0xd3c00445e386a6 0x18fc323466386aa) (w 0x31f61458f7a8c7f 0x32566a183e10c8d 0xddc5cb84e313dd 0x14146f944e3873e))) (q (q (w 0xe8c1d08f00997b 0x199e0aa866699ab 0x8325aacb551071 0x3374423420d851a) (w 0x4ec412428d907a 0x339e1308ab499bb 0xc4a409c3a51025 0x1eea189c39f14d6)) (q (w 0x15bc40c47bb8452 0x4054602880299d3 0x33b673c8e14980b 0x214a174c2e9014d) (w 0x11e44544b5596aa 0x2664135840888f3 0x26661968d128813 0x2a9440c839711b9))))) (q (q (q (q (w 0x42e150810a99ff 0x15562a98dbf0aa9 0x239261ac3851869 0xbb477e4d179a76) (w 0x17d418b85fc9a57 0x350e5e88ec2862f 0x21926a5c4891d61 0x21926aac14f0296)) (q (w 0x2e7a6abcf651a9a 0x7025cfc46f161e 0x2e7c0bd8e310112 0x2c526adcb5310ca) (w 0x356c0a8854d1f4a 0x7026adcb5310ca 0x2c540448b231456 0x194c5ce8b0f1c62))) (q (q (w 0x23840bd81771aae 0x26942c9408991d6 0x239c1c78229134b 0x155c51588f50512) (w 0x25cc5b084750066 0x10ec69d8b3d1362 0x23ac470817d1bb6 0x206c0a888c5025a)) (q (w 0x2cf458a4d658112 0x5e46b7c02f0062 0x22604481511aca 0x2246aa86531bb5) (w 0x1c841fd8f428113 0x2cf42448d5a9acb 0x2e7c0bd8d570062 0x2d4e0448b5310ca)))) (q (q (q (w 0x1f3c2fa84b30e35 0xcc1438b150c46 0x2242a68b9f08e6 0x23840a88d55029e) (w 0x10f420e408991d6 0x23ac470808916a6 0x35540a78d6e8113 0x2240bb817902a2)) (q (w 0x1514511836a8113 0x26725a9c4a10582 0x6845fd85c70b9e 0x123424487d511ce) (w 0x23b433888f30a16 0x8a44628b5311e2 0x1fe414489c111c6 0x2194078802f0202))) (q (q (w 0x11c44d4843108ea 0x273c04488e508e6 0x22ac06a8177025a 0x35425cfc1791692) (w 0xc44328d5580c2 0x5dc4e78b49173e 0x2d4447a4b9f82f2 0x239a6abc5570aba)) (q (w 0xcc73f442f885e 0x25b26adc9c10292 0xda41b583850582 0x35c62348ee09adf) (w 0x21326c2cf0712d9 0x41526c5c8bb01ca 0x20526c7c1e903de 0xda40ac4db12e2)))))) (q (q (q (q (q (w 0x1f72058c0b1010e 0x110441288e70332 0x5f46fb8dd68883 0x1c6615087189b2b) (w 0x1a9465482570d81 0x366e1dc83b70416 0xd9402b824b0389 0xce4429405786ce)) (q (w 0x104c08a4dbf8fda 0x3736201895a822b 0x11ea6cacd9519c9 0x39145d782d90fbe) (w 0xece1c783b29bab 0x3e4a6f1ce330c11 0x34945fa4e05867a 0x1fb419c883d1022))) (q (q (w 0xa4450e4e0d907a 0xa1c75284709c23 0x38f65118b789c6b 0x2aae1c78f411556) (w 0x39ca6f8c2c11be1 0x6dc1e783cb0736 0xc8c5aa83310fda 0x2b8a724c8531072)) (q (w 0x18b431585d10bfe 0x394e1528c8695c7 0x21542ab859d15c6 0x28c457c8853109a) (w 0x2b8e428884b1082 0x2f141af82231e51 0x21345718e53079e 0x20e442987ed0662)))) (q (q (q (w 0x20f46928e9a95c7 0x1fb41988ae31022 0x2be442988550aae 0x214442588411462) (w 0x39cc1e64ae39072 0x37a2729c1b70422 0x394c1cd8e731e32 0x281a729c1b7194e)) (q (w 0x322c74d84ff02fa 0x2b8c7248e53107a 0x155c41c8df11076 0x204442a8ba1108a) (w 0x21045188af910a6 0x177a571c8511096 0x28741458f29165a 0x38345bd86b91e46))) (q (q (w 0x186c3e1804b0e86 0x21c41e83970e6a 0x21142ab885315c6 0x204451888551742) (w 0x2134428884b1082 0x212c420869495c7 0x322e33a8ae28d2b 0x1284706c673006d)) (q (w 0x281a555c83b1556 0x188433646958d2a 0x286c6f18dff050a 0x186c02589d11c9a) (w 0x1c6c42588411742 0x1a542ce8ae3109a 0x20e471c8aab06c2 0x155c4288ae31916))))) (q (q (q (q (w 0x28c442a8ba1108a 0x188642588411022 0x3e7456049d18ce2 0x1a9441d837d0576) (w 0x21545d0855718b2 0x118c3de85ff1022 0x210451889d118da 0x20f2555c59d1096)) (q (w 0x2fd415d8ac11e26 0x21545d08e49047a 0x1f0c3a1817d1022 0x2aac30d804b0cf2) (w 0x31b423187bd109a 0x212c4208a3113a2 0x1eea310c6210b3a 0x3d045ae83690576))) (q (q (w 0x1b34310883b071e 0x118c3de8aab0f86 0x2e844228c6d0bfe 0x2104518881110aa) (w 0x1a542ce89d11096 0x309408884f08577 0x3bfc6ed44638942 0x3ca44fc828b054a)) (q (w 0x166c51884e50842 0x12246148a4702fa 0x118c1dd44e587b6 0x21c33c8ddb1196) (w 0x1dcc3a183fb09ca 0x30a40be876f149e 0x27e45e18f290516 0xf6c5238a310842)))) (q (q (q (w 0x2022231c5750912 0x201430b8a3119a2 0x14d2272c3db100e 0x6ec09d817b1d02) (w 0x118c74c82a50a86 0x2f0c5de8a0d0096 0x3ca44fc86ad1e7a 0x28c42028421198e)) (q (w 0x155c2448c29148e 0x10c41ed85750af6 0xde429a4463821e 0x1dcc3a183b90706) (w 0x28346ed81350a86 0xa2c0478bc3177a 0x3ca44fc86ad1c86 0x6ac5188421198e))) (q (q (w 0x30a4523817d036e 0x155c23184e50912 0x10c41ed85750afa 0x10844fc8f7688c7) (w 0x12245238a310806 0x29f461d846307b6 0x22f459f89668807 0xbfc091446391de)) (q (w 0x3d0440c42ff8252 0x23ac51844e5826a 0x207c518462191c2 0x13944664695904e) (w 0x31a40b74227844e 0x1ab628584aa89cb 0x1cbc7908c3316f1 0x1dbe37a871f0de6)))))))) (q (q (q (q (q (q (q (w 0x1eee3028c7518fd 0x1ef6400832b11c9 0x3be24e8ce790095 0x142c3f64a0d8806) (w 0x36040254aab90a6 0xc048154ac18452 0x164c08a859095c7 0x1ce43bb83b9076e)) (q (w 0xe0c37986f10dd6 0xde416885da967f 0x14ac5be4bf586ee 0xfcc32245258a4a) (w 0xfe43e790628a57 0x200c0ce87f88c8b 0x6544124b7d8fd6 0x22d460c88469867))) (q (q (w 0x31fe20b809a98d3 0xda2645c5b10bf9 0x2f040bd45f38be6 0x274c0758c4299a3) (w 0x310e60a81771a5a 0x360637e821f056d 0x3b723efc7df1741 0x3a844724de3844a)) (q (w 0x18e632586389c87 0x412a726c1fb16bd 0x2c9401988ed0c36 0x1c22729c08710ca) (w 0x3956043817d191e 0x3a820fcc1fb03f1 0x5142a24e599d2e 0x3c42731c4a11cb7)))) (q (q (q (w 0x367c0254e73810e 0x39ce04388651ce6 0x4b40a282d51079 0x56c0bd4e85810e) (w 0x219421d8e9781fe 0xd0c7f74e99810e 0xae407b8c770642 0x1b34650836b0ff2)) (q (w 0x8a404388eb137e 0x128433c88f098ef 0x20f463b87730a8a 0x10ec4728e851d32) (w 0xa1c46287d50862 0x21c43281fb0512 0x157476f4ca19ce6 0x19c44784e998aae))) (q (q (w 0x335c76284a111e6 0x30ec473842f1d32 0xa8404388eb1fde 0x23143ea8c770f06) (w 0x21940fd8289050e 0x10be6508e73010e 0x32860438e9710c9 0x20f463b8773085d)) (q (w 0x23143ea88e51942 0x21940fd82870512 0x1e546b8442f810e 0xa1c2178d3b167a) (w 0x39cc043886503f6 0x4b47428e42885f 0x10bc04388e111d6 0x39cc04388c510ca))))) (q (q (q (q (w 0x1e560438fe8885f 0x3d843ca442f885e 0x238c729842f10ca 0x21c6ed442f810e) (w 0x185c403442f885e 0x1bc422387959012 0x1f241dd8e390e72 0x18d45708343025a)) (q (w 0x111e143828b0646 0x201c4b08987127d 0x20244c389408f93 0x39843e4861712ce) (w 0x2c3c23a848913ae 0xa2c165832101ee 0x7ec33a8f61050e 0x1f2415081e68f93))) (q (q (w 0x7ec14382890466 0x3d840fd8c61088e 0x252c30b894e888f 0x111c7bb48659ec2) (w 0x12a223cf6110ca 0x111c0258fd1207e 0x30ea223cc61085e 0xe5c41448658f6e)) (q (w 0x2d7c79f48e392c6 0x111c24681f9098a 0x281a0fcc007000a 0x37fa223c5df0856) (w 0x377451480090be2 0x10142428d890886 0x12a202c00507da 0x19d42ef49879e3a)))) (q (q (q (w 0x1c6c0fc8087080a 0x101611185bd0cf2 0x24b44a88efb1239 0x13a248ec5b90b66) (w 0x39e479f4a298a0a 0x1433a8e7b0bbe 0x379c49f4c6183f2 0x241443b895f12c2)) (q (w 0x186c63bc5e11262 0x12c33c81f90cea 0x10bc4eb8c611ec2 0x3e0453e8005000e) (w 0x275e6308f610096 0x177c10c82250069 0x19d44eb80ff1706 0x20a47088962806b))) (q (q (w 0x1f84498895f12c2 0x5f41b98b430c36 0x1c2178c8f05aa 0x19e438d81f9000a) (w 0xc848048f610096 0xd4019803113af 0x19d46308f610096 0x323c6eb4035880a)) (q (w 0x2482202c08702fa 0x19d430d8c6198ee 0x11cc2448443080a 0x1401889bd08e2) (w 0x3cf263bc67903f2 0x318633c861b18c2 0x24844b0861d127d 0x10140fc8c609943)))))) (q (q (q (q (q (w 0x275a6c4c6750912 0xadc22186750426 0x189c133845b15aa 0x31dc6c4846f0c5a) (w 0x7e400280870096 0x30a43b24213806a 0x5f42028c3b0912 0x1f246fe42b78016)) (q (w 0x29541dd8c250646 0xfec3c187770e86 0xadc2448bc31196 0xa2c1508d59006a) (w 0x7ec1448233050e 0x14003842f0cf2 0x10160fc82131ec2 0x259c4a08fe31d89))) (q (q (w 0x12242028ca10c2e 0xadc5c1896508ea 0x7e41098f61006a 0x3b441a18dfc806b) (w 0xdcc0e08ac51aba 0xd464782d5025a 0x12244658bc31eee 0x2e0c33c808712ca)) (q (w 0xa1c15082890466 0x146ac83fb03f6 0xd61098f6103f2 0x188c63983a1026d) (w 0x44c04741378016 0x2e0c01a8137148e 0xa1c15082890466 0x84c7b081f903f6)))) (q (q (q (w 0x23e24680358cea 0x309209bc1af191d 0x295425542139396 0x2c343bf8bbb0426) (w 0x2a1c0fc8e551cca 0x84e0028007085e 0x37742f882b31af5 0x116c2218fc900be)) (q (w 0x11c45238c6d005a 0x1461d81371706 0x342a09bc03503f2 0x12c04781370426) (w 0x3182047c6790e36 0x21c30d893f1fe6 0x12c0fc80351d1e 0x115c1324137811e))) (q (q (w 0x123409b81b51876 0xd4047803d000a 0xd633a80351c9a 0x23e68989771301) (w 0x24c209bc4311875 0x359c0dac84d04f6 0x84e59e8be283f3 0x386a132c67905c5)) (q (w 0xace043817d191e 0x367a132c2650641 0x2d432942b7800a 0x1462f42d58172) (w 0x212c0c1882685c7 0x1abc1e3440591d6 0x10162028d251c36 0x115e6208d931a7d))))) (q (q (q (q (w 0xac10b80250401 0x29543a1869c842f 0x3fc3af469d8ed2 0x3f43ba475f81f6) (w 0x2844689477f8202 0x209e817893e8f93 0x3bba425c6750ee9 0x2f8c0bd49658786)) (q (w 0x312523c10113af 0xec6f24ad5854a 0x265201dceaf12ca 0x2acc3b549958a22) (w 0x1dae34c853b018a 0x39f44b28b190509 0x1dae34c8eaf0ed6 0x2f1465382231bc9))) (q (q (w 0x1dac4b2ceaf079e 0x2512062c699018a 0x1dae45a8803133a 0xa1203fc07f0b25) (w 0x1cc1c34ab399ce 0x32b450b438782de 0x39e455a4b0d8aae 0x12243004b199c2a)) (q (w 0x2eec451460192a6 0x2eee20f85a69147 0x2e8262fc52f1a05 0xe2e03d85730716) (w 0x2bc22b9c5b52061 0x16d60d183390a22 0x2bc621d888d1741 0x281a630c3971059)))) (q (q (q (w 0x34ec49a4c779fda 0x1bf465c8d8099cf 0x133c3344cb98c0a 0x10c46034d039b02) (w 0x35ee63088f09abb 0x34fc0a48e270ead 0x2d7c6a44d819146 0xc646774d49850e)) (q (w 0x228c11d800d1882 0x2ce40318f1a8633 0x23c218cc8cb0632 0xa940624d898772) (w 0x366405a8c40818b 0xc644658e250eae 0xc3a18cc8a3121e 0xfc1004d938662))) (q (q (w 0x1a6c246806f15a6 0x8dc11f828700fa 0x2ad201fc8a3050a 0x8043398b471d52) (w 0x7f479481be9b3f 0xfc6cf8e79042a 0xc247ad8509124a 0x1ccc36588cb050e)) (q (w 0x228c142822906d2 0x23644b6838f0266 0xfe428882d02fa 0x19d45838ea91d69) (w 0xfc45f81fb0cf6 0x228c4a98285050e 0x24d46c28f82807f 0x1ce469d846f143e))))))) (q (q (q (q (q (q (w 0x23c40df83b90912 0x228c46582a5054e 0x21440be828b071e 0x23c26cfc96d105a) (w 0x367c01f4de5854a 0x1c3c3c9403f91b2 0x179c301c2310c06 0x1a94127804f00d6)) (q (w 0x3e5446545e782ce 0x25b46c2856f1286 0x29842f3470f905a 0xa2c1dc873b0dd6) (w 0x1e4e1378229050a 0x17fc2c98bb31285 0x1ee40b386a5010a 0x268414586ed141e))) (q (q (w 0x1e4c1b485ab0e66 0x3f92042c8a3071e 0xa9c246846f1d52 0x232a2d5c8a31a5a) (w 0x4b409d89351d42 0x1c3c2d587e5010a 0x20b40be890f12a6 0x2e72042c96d11b2)) (q (w 0x18a41b48d75025a 0x34143c185ff0d9a 0x11c22d5c38f0b26 0x1c3c2d58475168a) (w 0xa1414389430452 0x23c404382a50362 0x25b40be88d9010a 0xfe01f88a3105a)))) (q (q (q (w 0x21614582a51b11 0x4ec2d5cea11269 0x1c3e4878953025a 0x93c027806b0865) (w 0x2a240b383690a86 0x2bba027c6eb0e5e 0x8f45fe406b8a16 0x76c7af83a8849f)) (q (w 0x318a1d4c8a303ba 0x361459844338742 0x17fc4b6843b126a 0x1c6c71184311436) (w 0x10cc1be812d1146 0x33e450d43a98752 0x2bbe0db8a808f27 0x1a641b0803f0c01))) (q (q (w 0x2cc615288a28c03 0x1a641b0803f1f85 0x232a598cb311146 0x1e3a11bc8a3046e) (w 0x1a9422282570bca 0x301c2ae8ca90b26 0x33ea2f2c3b70416 0x232c69d882d08ea)) (q (w 0x1ce43dc85e5126a 0x1ccc4d08771141e 0x23c465f838506d2 0x21fc30089431662) (w 0x180637e88ca8bcb 0x11d46f08fcd0b25 0x232c70a86fd0432 0x228c1438285046e))))) (q (q (q (q (w 0x2144514219941e 0x8de754846e810b 0x1224598c2850c56 0x1ce404282191286) (w 0xd841b487331342 0x86645185e512da 0x232c355ce2b0d55 0x18061be860112a6)) (q (w 0x18041528aa911e1 0x25b41b088a30432 0xd341f842198bca 0xfc66f288a2869b) (w 0x296a2f2cf5f1bc1 0xe144b64601854a 0xd7468988d894b7 0xcb45a2c11f1146))) (q (q (w 0x318e0fd80249767 0x1bf2654ce350c59 0x1d842fe46ab8d56 0x2aa41dc476188e6) (w 0x4e43b9874307e2 0x1d84218843b126a 0x232c1b0828b023e 0x47c10c8229105a)) (q (w 0x270427f8aca87e3 0x25b43ab81c10e02 0x395c6bc8d8105f2 0xc6453d858906ea) (w 0x8f46ff824f11e2 0x115a18cc8a3105a 0x378418c84330752 0xa94150829d054e)))) (q (q (q (w 0xc66465828b1146 0x23641f8870f1059 0x86218cc8cb0632 0x2364114811f025a) (w 0xea64518285047a 0xfc6416870f0431 0x8a408f823d11b2 0x232c18c88a3050a)) (q (w 0x24d40a282188633 0x2d2c11488d91d42 0x228c4878953050a 0x232c18c8851023e) (w 0x2aa21d4c8cb0752 0x23c430286b1049e 0xa741508de1054a 0x10ce1be83a91146))) (q (q (w 0x2142198c6112d9 0x228c15288f1023e 0x30c09244578752 0x6fc2b7870f82ca) (w 0xc642c4811f105a 0xea445182a7054a 0xa944788c610eaf 0x1cec375832309fe)) (q (w 0x5bc088880b01aa 0x228c22b87390de2 0xc64428811f0752 0x6fc2ab870e8ec3) (w 0x25b46568433105a 0x354088880b0ec2 0x1cec37886eb02de 0x162408f84570e72)))))) (q (q (q (q (q (w 0xa741508de1054a 0x228c153831910a2 0x44619184ff0752 0x28c1b3887d14b5) (w 0x8a4118870d0d7e 0x9bc486887f0432 0x1bc40b789a11146 0x28e18c8851023e)) (q (w 0x6fc09281211c41 0x1624451823d1382 0x1d5c4b641218632 0x28c114838110fa) (w 0x178409088d90432 0x1cc14e82a11bc2 0x13fc15387e500e2 0x5bc06a873b0dd6))) (q (q (w 0x4441dd87390de2 0xa2c45182a511e2 0xc64428811f0752 0x39a406b8b048147) (w 0x5bc2c480a31016 0x4441dd87390de2 0xa2c45182a511e2 0xc64428811f0752)) (q (w 0x22fc1a2896a8147 0xc6442880d70a22 0x1b1451c85928243 0x374287850d07fa) (w 0xd4c45f896b05be 0x25b4090880b069a 0x28c17e83011cae 0x1d043788a0f02de)))) (q (q (q (w 0x21fc08883bb0e72 0xa2c08f8951121a 0xa846f082a511e2 0x1f940388073053a) (w 0x21441d488a3054e 0x11d467340a38632 0x44608f85950682 0x4443c1874308ad)) (q (w 0x10cc2ab8a368223 0x28c088896d195a 0xa8414e88f11bc2 0xa2c08f88a3054a) (w 0x10ec20040a38752 0x34fc46c8145126a 0xc6442888a304c6 0x446051812d0752))) (q (q (w 0x34fc1bd82f70bc9 0x28c09688a3047a 0x5142d541118222 0x243c4a9811111b2) (w 0x28c096831910a2 0x8a41f840a39196 0x180a088c8d9023e 0x150c128805b0892)) (q (w 0x345439c8a1f186a 0x8660db889a8243 0x32a2118c15d13f1 0xc244518251854a) (w 0xc6605189430912 0x11c2088c1111195 0x228c08882891f52 0x28c4a184890612))))) (q (q (q (q (w 0x1ce42ab86588223 0x25ac33e8bb3157a 0x37fc66f89bb025a 0x24d41508de1049e) (w 0x25e4218843b1696 0x8f450d8e231bba 0x243c4a9896d0222 0x232c184871b1146)) (q (w 0xc6447880a31286 0x32b410f8de08223 0x122408884031c06 0x28c4a188a31196) (w 0x19d463641118e36 0x202a118c6050462 0x254c27f86b90956 0x28c4a1811f121e))) (q (q (w 0x44445f808711e2 0x122411888ca8633 0x44445f80a31286 0xfb43078c6c868b) (w 0xd4e25b88ca869b 0x250c48789530eb2 0x229432843a98146 0x14742ff882d072e)) (q (w 0x12ac1f6880b18da 0x23c408f87b90632 0x25b408888bf010e 0x28c4a184ff068a) (w 0xfa18cc3a912d6 0x2144238817b1ab6 0x171c27780d501b2 0x2d1439e89890d0e)))) (q (q (q (w 0x3b5c35c880b0672 0x232c55e892506a6 0xea44b5831914aa 0x228c48789530b4a) (w 0x23c44af80a31286 0x25b408888bf010e 0x2eea18cc4ff068a 0x28c4a1859b12a6)) (q (w 0x28c4a184890632 0x22fc0438d7a8633 0x4461a2896d0222 0x47c0428b4b007d) (w 0x281c46588a3068a 0x44405189430632 0x17fc50d803e810b 0x21439d8a610d4a))) (q (q (w 0x2e4c50385570222 0x28c4a188a31196 0xc641a2896d0e36 0x21609d881a807f) (w 0x20143fe84b71761 0x20143fe84830f2a 0x4ec60940a38a26 0x4461c2856516ba)) (q (w 0xa947f08ea308c1 0x1d0c77f411f810e 0xa9434f87f90f86 0x2d2c32585ff0516) (w 0x155c0be803f1436 0x2e4c50386770b62 0x1e5433d861b0096 0x203c40688070146))))))))) (q (q (q (q (q (q (q (q (w 0x20046f887ea8633 0x1ff44028b9315e2 0xfc3fa880d0146 0xc643fb880f0cee) (w 0xfa18cc807112e 0x19ec18c43458cee 0x100c72743198ce6 0xc643fe88050146)) (q (w 0xd4c2bd8b9286a7 0x12a051c0a30632 0x2f4c29b43199c4a 0x299a1a9c60519e2) (w 0x2df21d4c5590ab6 0x19c401f43f1875e 0x1864211880887fb 0x100438987f28803))) (q (q (w 0x2dd43f8817700c2 0x1fe40be90151b56 0x138a200c80307e2 0x8541b983130cba) (w 0xa1c1cf8a6b14fe 0xe7c1e4873f050a 0xf747114433854a 0x346c33e445787c2)) (q (w 0x10ce21982a5010e 0x28c435c84291559 0x3f24008810d0432 0x176c2ba8d7902b2) (w 0x21c0db8bf51466 0x34740f0839f14d6 0x2b1c69c45138b82 0x144e04385130086)))) (q (q (q (w 0xdd429bc6410d61 0x6c41e685db04ce 0x7841cf8a6b0a26 0x274c4ed45139a3a) (w 0x1ac432d857f07d2 0x176c133815106ea 0x28cc1e68a6317ea 0x7841cf8a6b0352)) (q (w 0x214a2cdc5131a3a 0x31a465e88c11832 0x16ac2ab8ef88b57 0x155c65e8ac28b57) (w 0xdd411c8261183a 0xe7c01b85ab0572 0x5f42cd85130866 0x21c1ac8323194e))) (q (q (w 0x155c65e8b6a8473 0x4b46718261183a 0x12c28980370472 0x6cc0be859b0866) (w 0x8e60438323194e 0xe7c11c86491a6d 0x10cc02583591ea6 0x8e665381b30b36)) (q (w 0x29dc71f82670a6d 0x8e668e839f0472 0x76c0f0804306bd 0x8e604382392016) (w 0x99e043843317c1 0x1d9c2388d65061d 0x7bc1e2848900ea 0x10c01b826712ea))))) (q (q (q (q (w 0x6c44dc84330096 0xfec61e4267810e 0xc3c3908c4509de 0x2134724850b03de) (w 0x99c3f6883904d2 0xdc0d8804b1372 0x21c02182390866 0xf2c2f58bc684cf)) (q (w 0xe7c043826704d3 0x19f2133c0430866 0x2f1c18082f509c6 0x21c13381b90796) (w 0x9a2133c043073e 0x10c219839f010e 0x197416884e284d3 0x10cc543804a8603))) (q (q (w 0xf1406d8d40878b 0x21c21980370096 0x99c7b4804a878b 0xc0433e45138866) (w 0x38fc29bc2b10626 0x166e11c80870646 0x11d45cb85570b1d 0x88c779862d0c82)) (q (w 0xc4c15883c90d56 0x29ac043867d0602 0x163e11c8433073e 0x166c1878721141e) (w 0x3994025817d03de 0xf1421982670086 0x138a2cdc2690a26 0xc3457b82b90c92)))) (q (q (q (w 0x1dec33e87231312 0xcc4043858f0f06 0x9a40be859b12c2 0xf1413380431cca) (w 0xc8c72844e38a26 0x1c8c180830f0626 0x8e42c787830cfa 0x7bc28983c502fa)) (q (w 0x9a402584e3100e 0x21c13380431cca 0x10cc0258d410866 0x37ec2aa4267810e) (w 0x36c76d426982a2 0x10c29b43019006 0x8e43cb8e3f010e 0x3bdc67b423984ce))) (q (q (w 0x35c0514267945a 0x18aa1e2c9b90627 0xfb4307843398e6 0x144e2ba855089c7) (w 0x28ea29bc48918ed 0x5ba1edc3db07ba 0x10844ad458f8ede 0x3c622cdc5df07de)) (q (w 0xad47f245ab8562 0xc4e18986f88b83 0x13fc28d8ba7006d 0x179631e803e8bb7) (w 0x17ae1e689651fc1 0x27141fa83f70b09 0x8f45c646039a86 0x188c50d463d92c2)))))) (q (q (q (q (q (w 0x18f414285b1171a 0x18f6203847112c2 0x84c320cb8d12c1 0x150a31ec63d080e) (w 0x388c4b784311e0a 0xee44be89371686 0x19e414588f30e36 0xdf46a88285010e)) (q (w 0x2a7232cc0071af2 0x35446ac8e7b0cf6 0x34003812d0cb2 0x37543f3400d82a6) (w 0x6140c0880d128a 0x244c4ab817d02fe 0x214c0068659905e 0x2c344a2400d8292))) (q (q (w 0x2a242a190470912 0x11c46ac86f30862 0x2dcc019850908e6 0x1dd401a82891182) (w 0x244c4ab84e716c6 0x259a32ec937025a 0x19e438d86171c46 0x18e4b0806305c6)) (q (w 0x249c5c68b3d0cb9 0xa2401989610c7a 0x30da031c0630eea 0x11c44a28a0f158a) (w 0xcc0d587410742 0xa244e983b91fb6 0xa2c131888502a2 0x4b40b7828510a6)))) (q (q (q (w 0x1f6c38288f306fa 0x1bc4520830f06f6 0x3b541dc82f70e72 0xa245b8828b03d2) (w 0x1f6c479837d050a 0x221452542f79182 0x259c3788c41025a 0x3c0c1dc86170e72)) (q (w 0x2dc414581fb12c2 0x23cc17b82850512 0xbde4ab837d0fb6 0x185c4b38abb208d) (w 0xbdc4b0891312ae 0x19c617b83788cbb 0x408401f82d1208d 0x1c843b8891312ae))) (q (q (w 0xdd449b82b90622 0x2e342398b3d0862 0x4b432e88c105ee 0x249c4b0803303d2) (w 0x19746a886710c7a 0x2dc476a42f78512 0x337c5858ed48cbb 0x365b9800d1af2)) (q (w 0x2dcc66f865d06f1 0x3432c80628cbb 0x1aa44a2400d8cba 0xbdc06d880d1c16) (w 0x2304218847502fa 0x11c449b892702f2 0xcc0fd882f08e6 0x544144863d005e))))) (q (q (q (q (w 0x4b40068853110a 0x2eba006cb730cba 0xbde0be80638a3a 0xed65448a610769) (w 0x301231ec7190095 0xa8c298465982d6 0x1f840c688ec8cbb 0x19de12b878e8ce3)) (q (w 0x1aa63e581890f8d 0x1aa40cf818d0fd9 0x5141c28366831b 0xb041928056833f) (w 0x19e401f43678416 0xb46168803e8cf3 0xfa32fc65f007d 0x276c01f46478c8e))) (q (q (w 0xb8631882e08d53 0xfa32dc65b007d 0x18c425f44b38966 0x130631884c0897f) (w 0x19f225dc4bb007d 0x18c43d6467d8c62 0x1be6318871a8d7f 0xfa386c6310f89)) (q (w 0x18c4657470f98ea 0x1c66635803e8e27 0xfa38dc9ef007d 0x18c433445af8b5e) (w 0x1d5e70e803e8cd3 0x19b23b0c6311bd9 0x3d5c01f466d8c62 0x194631886508ecf)))) (q (q (q (w 0x347219dc6310675 0x18c4642476f8c62 0x1f163188ab68f5b 0x33aa3edcd33007d) (w 0x18c45a647e58c62 0x1fce5e7803e8fe3 0xfa122c6310489 0xb6c01f4805992a)) (q (w 0x906318824085b7 0xfa405c63119dd 0x18c42aa463f8c7e 0x1026204803e8aab) (w 0xfa3ddc7bb007d 0x18c46b7403f9026 0x20b63188d029027 0x9a2428c6311239))) (q (q (w 0x18c418042698c62 0x18c63ef82d88603 0x35623efce6d1289 0x270443ec005080e) (w 0x2d2a43fcbb902a2 0x21fc019887d0f26 0x1e4e5dc81510b62 0x2b422f5c2a50bd5)) (q (w 0x534798487d83b6 0x3cc243fc1490f26 0xcb45c447938f26 0x21fc5948792910b) (w 0x38641418a7a8f27 0xeca141c87f0f26 0x1f321d9c13b0aca 0x146a947939f4e))))))) (q (q (q (q (q (q (w 0x28dc7ba859090ff 0x1ce45208f209137 0x1acc3078e8a9147 0x24da452c1e50d6a) (w 0xd9245fc92b0a0a 0x157c4d2485990b2 0xc4a465c13b0706 0x840e148d9836e)) (q (w 0x213a0e1c6c10e0e 0x2fa2383c82b030a 0x15f4299445588aa 0x29cc5e4885c8a67) (w 0x20e43fa87d11d1e 0x1ffe3ff87d090bb 0x22d2478c48d17bd 0x22e45188817032e))) (q (q (w 0x65c40b490d915e 0x20e40558494921f 0x205c0c9817f0fa2 0x1fd4486890f116a) (w 0xf2c1d28e86892b 0x243680d8d7d1aee 0x1f440cd87551169 0x5f445788b9121a)) (q (w 0x1ffc45a490f892a 0x22e40ce81990fff 0x6043ff491d915e 0x1ffe45788b9030a) (w 0x22ac3ff890f1071 0x125640b8495123a 0x1ffc455890d1071 0x1ffe0be8817123a)))) (q (q (q (w 0x20e445a80ab1401 0x22e440b817f032e 0x1ffe3ff87f5115e 0x20e445a80ab187d) (w 0x64c0c0819b0fea 0x12543ff87d1102e 0x1ffe0558c54892b 0x1f4424880ab0b51)) (q (w 0x5f43ff88390302 0x1b40484491902e 0x3ff41a78d7d1d0e 0x65c3fa819b0fa2) (w 0x5f440b8491116a 0x22d40cd87d10902 0x3ff2036c8170922 0x3052240c2a91afa))) (q (q (w 0x3d746be8095023a 0x1204246817d079e 0x22d40be82d2812b 0x205c04a87f5032e) (w 0x22d435c8c3e812b 0x1f440c9819b0fea 0x205c45788b9012a 0xb643e8406d80da)) (q (w 0x6140c087f5116a 0x22e4036883902fe 0x2172036c817115e 0x16040cb819b030a) (w 0x1b424a817d116a 0x1b8c0224095902e 0xd642d380ad0852 0x281a056cc5f0a5e))))) (q (q (q (q (w 0x5f445788b912e2 0x169a036c06d012a 0x5f404a806d0156 0x22bc3188d4280db) (w 0x5f424a81950fea 0x67445a81990fa2 0x22e440b806d1156 0x331c5ed878480db)) (q (w 0x15e430887190f9e 0xcb4716409583c6 0x259a08ecac3197a 0x1ac4324811d196a) (w 0x3fbc13184411686 0x78415682ab053a 0x155c30881e303b6 0xc2401b8cc90aea))) (q (q (w 0x2540f185790c22 0x1d2204ac689068a 0x1f3c267411d84c6 0x78c04a86b5147e) (w 0x2561fe86110e32 0x176431389710235 0x18440f186890af2 0x18a4349811a8303)) (q (w 0x1ad45f9826305a7 0x19a20c0c6110302 0x25604a8181023a 0x11020c0c2ad1fc9) (w 0x60422042d99fca 0x28b40c0ca970c22 0x19a2214c17d03c6 0xfe4215862f04c6)))) (q (q (q (w 0x78c4b884db0a66 0x5f40c044818c22 0x1adc26784890303 0x784214870d0902) (w 0x69482f44298c22 0xf6c235848d1202 0x2a5c214800b11c2 0x2a5c220442982fa)) (q (w 0xab43a4448182fa 0x66482f44818902 0x124631086950016 0x124e24984830932) (w 0x10942be849107f1 0x124c2d3862b055a 0x1ac432d8a970902 0x5f430881e30d6a))) (q (q (w 0xb62156c11d0852 0xb661d382630c22 0x207c24c8199002d 0x2c008801511c2) (w 0x98c16c82670c56 0x5f430881e3074e 0x66433483448333 0xfac2494199855a)) (q (w 0x14bc51785a70b46 0x1ff2133c04302fa 0x656470881f032a 0x1ec3d7857b0925) (w 0x10c0be8267032a 0x6060f181990302 0x12a0cac68912e1 0x16742bf4199853a)))))) (q (q (q (q (q (w 0x10ca133c3e90c56 0x402c1af81b71982 0x1ad435884df04ce 0x10c30881db03c2) (w 0x7861d38a970556 0x233c1a48f851075 0xc2401b8819119a 0x25418481e084cf)) (q (w 0xab6772804a83c3 0xb6646a860d1e7a 0xa7471d8ae70a69 0x1be416c861b0096) (w 0x18ac450811a85b3 0xa7443382d385a6 0x185c30d905b0096 0x25821d3c61103c6))) (q (q (w 0xee4196828b05a6 0x2de44d0873910d2 0x20a447689070706 0x18440f183a7062a) (w 0xb6404a81e10302 0x78637b89a68303 0x24aa042c08511c9 0x4ec49b42d399ba)) (q (w 0xcb4637868285b3 0xb6616c882e874f 0xfa630884cf0ead 0x10241f481950235) (w 0x6560c081e30e92 0x33043ab845f18d9 0x1ac426f857f0302 0x65413186b5012a)))) (q (q (q (w 0x1ad204ac4030c22 0xff43088095023a 0x30447eb40958302 0x1aaa08ec4e1024a) (w 0x3fe45d24181854a 0x20a20cace151cae 0x30a449f8263833a 0x2a521f4c90702fa)) (q (w 0x46c294851f0f9e 0xcb41958961100e 0x40021f5c9071296 0x19d44b044098c1e) (w 0xfae1f588bb0672 0x24c43a18b1b20d5 0x252c2ca854f0f06 0x1a3c3164429920e))) (q (q (w 0x22ec06d842908ea 0x24fc1f583fd0cea 0x1d6440389210cc2 0x2afc28f85150c8a) (w 0xfa4483894b0812 0x2bfa1f5c11b09fe 0x3c841fe440981b6 0x102646a867f0812)) (q (w 0x1024214c6751175 0x283c2c885571a32 0xeec39c87411482 0xa2c1f4811b09fe) (w 0xfac14e82a11e9a 0x257465a804311da 0x23b419584288813 0xc5481044298086))))) (q (q (q (q (w 0x24841fe843111aa 0x146c7878d191262 0x287c6148403067a 0xeec2048739127e) (w 0xfa408d89070852 0xa741508f4d0516 0x32d402188ed07d6 0x331441443e992ba)) (q (w 0x24fc44088d51262 0x14bc28f85e30f9e 0x3d341f488070a52 0xfac14582a1053a) (w 0x10c08d88ed09fe 0x257465a89071296 0x3f607e8d96853b 0x239a1f4c1a31865))) (q (q (w 0xfa65be83e91d7a 0x35da1f5d015108d 0x5e2045c08b0442 0x66c76940fd81fa) (w 0x2a345d342219e96 0x1a642d644098942 0x24fc13188ec8853 0x10ce23f888084c7)) (q (w 0x18e222fce7903cd 0x38f422844818f36 0x124e4c687dc8923 0x311450785910601) (w 0x125625087508603 0x2182267ca171289 0x23d226dc14b029e 0x2a4228accff1746)))) (q (q (q (w 0x186c7a445298aca 0x7940ef81e31e9a 0x7940ef81fe8a67 0x10ec18b41ff83c6) (w 0x29342bf81ff129e 0xfd40ef85bb03ca 0x234a0ffcc4907ee 0xa2c50d892f18a2)) (q (w 0x12c18b843b08ea 0x186c4a786271d5e 0x16fc2de85bb0c2e 0x7fc4448c49127a) (w 0x7940ef81e31e9a 0x7fc29988ea83ff 0x6942468f4a83ff 0x7942998def0c4e))) (q (q (w 0x16fc2de81e303be 0x77e0ff8c49127a 0x36d20f1ca1b0095 0xadc01241e59482) (w 0x1d2c33a8aaa83ff 0x19e43e284c0862f 0xfde7ff874a87eb 0x122442289e516d1)) (q (w 0x2cf4393843116a2 0x11cc32485c708e2 0x2efc3438e391706 0x214c6df8a550f52) (w 0xc5c33a803109da 0xfdc73881050fda 0x20f405c849b01aa 0x77c421884d010e)))))))) (q (q (q (q (q (q (w 0x13b452b8686862f 0xc5e33d831687ef 0x1d32299c1450ed9 0x153e30d8f3d087e) (w 0x3cfa299c5331301 0xd459e8575856e 0x41627c80b9020a 0x3dc6d183bf0095)) (q (w 0x41605c83df020a 0x4142bcc4c10cf1 0x233a082c4f90172 0x15e22bdc92b0a66) (w 0x4144ea80b909f2 0x15f61ef841c820b 0x15260ef8549087a 0x154c096840510d5))) (q (q (w 0xfec043849b0a92 0x3541fa80b1087a 0x41427b80b9062e 0x15266a78b92862f) (w 0x15fe25e83ef1539 0x13dc05c8031062e 0x13dc2bc4317820a 0x1dd22c0c0b9020a)) (q (w 0x2c4a2cec875004a 0x7340e885811b62 0xf7c0828031062e 0x122458741058172) (w 0x414c31a8b14862f 0x12c6a381df0d2e 0x2cf401780051e7a 0xf7c083851f161e)))) (q (q (q (w 0x4140868031137a 0x16060ef80b90d7e 0x16042d4c4b30f9d 0x2e40868b0f07be) (w 0x25ba2c0c1df020a 0xf7c2d445ad9722 0x41405c810d161e 0x33fc46245a983be)) (q (w 0x19f42d445158a2a 0x13b22c0c581020a 0x16ee28285a997f2 0x11b475483fd1759) (w 0x285a236c1df0062 0x1ddc27685930a0a 0x16f637a86f1149e 0x16f42dd898311e5))) (q (q (w 0x233c0a28cbe8b77 0x16ec49588e7128e 0x375c236847507fa 0xa2414582a50452) (w 0x389401780d51c62 0x405c2de857a8b77 0xdc24d8b0107fa 0x12f426b8b510982)) (q (w 0x2e4c23984310096 0xff22bdcd4f1bd6 0x16f605c85810982 0x258c2ae85051441) (w 0x16fe4988961127e 0x178e3ee8fbd0b25 0x198a2dfc61b0b7d 0x5f46eb812b194e))))) (q (q (q (q (w 0x10c42bd85bd0b7e 0x12c587847308ea 0xdc24d80d50b76 0x13641f78029020e) (w 0x135c5a88d4f1726 0x16042608deb097a 0x41405c810d0062 0x110c239402983be)) (q (w 0x3142083c031000a 0xa94236883d08ea 0x2c0471882890516 0x21546438e251076) (w 0xa44268847108a 0xbc5c9810716a2 0x37ac6a78105021a 0x135c1f983ef0982))) (q (q (w 0x35b405c8581097a 0x13e408280b9021a 0x41627b84708053 0xf7c2578483183d) (w 0x1354241410783be 0xf7c0db8aef0b4e 0x13dc4d4410d83be 0x16945d08d4e8257)) (q (w 0x4240d589ff0b4e 0x11b60ef80b907be 0x11b2082c4890209 0x12240148105161e) (w 0x11b625f8678820b 0x40c05c85a109aa 0x11b225fc029020a 0x40c05c84bf09a6)))) (q (q (q (w 0x36ea082c029020a 0x40c05c80b107ea 0x122408243f58052 0x11b619c884a820b) (w 0x32ec08b815f0ebd 0x1d0c37387770b22 0xfec275876914aa 0xfd4283849b01aa)) (q (w 0x40c217846d0346 0x2e401480ff08ce 0x1d0c564415f88e2 0x12342ca80170f06) (w 0x68c236815f08ea 0x119c217804b0a0e 0x40c07f80b91e62 0x15e200bc3f50052))) (q (q (w 0x7040bb415f9f1e 0x224c26044679782 0x119c3e784d50cf2 0x77c04383df00fa) (w 0x3aac24985a880fb 0x57c24d8475091a 0x21c08280b901aa 0x5c1fa810301e6)) (q (w 0x41403e415f8052 0xa4081801701e6 0x15e200bc15f0172 0x3fc583407d887a) (w 0x1e62079c0290206 0x11a421e84bd07de 0x2e400b88750206 0x3cc082802901fe)))))) (q (q (q (q (q (w 0x3cc03e847281e7 0x3fc081801710ea 0x5e08280290172 0x2c3c276847517f1) (w 0x35401b81091cca 0x5c08280b90936 0x3ce2a7804a80fb 0x12f20afc99f0b25)) (q (w 0x30ba1fac3f3086a 0xcc41fb87690e46 0x200c49f894509da 0xff403e8e65116a) (w 0x126c06a843b0982 0x2e400b8037020a 0x4146a48f3e80fb 0x5c0848177005e))) (q (q (w 0x110c2a680290172 0x2e46de83f500fa 0x3ca03ec4f9002e 0x3cc407943f79aa2) (w 0x1f407880b9087e 0x1941fb40f38052 0xfd400b80f10886 0x2e4014807d01ea)) (q (w 0x3cc58943f581e6 0x2e407883f5087a 0x15f403ec02900fa 0x1f423940f383be) (w 0x7642b98b8487eb 0x3cc40e881d703aa 0x5440a783f50062 0xa405c83df01e6)))) (q (q (q (w 0x13dc05c857f03be 0x1f603e84730062 0x1d3405c8f31190d 0xff473240f38172) (w 0xa40788101020a 0x20040d08da8829f 0x5dc09685451256 0x53c27687631512)) (q (w 0x5f4082849b01aa 0x5c03e803701e2 0x2e401481010982 0x15340bb41058862) (w 0xc45878473020a 0x1f40be802901e6 0x5c0958dbc81e7 0xa4079807d02fa))) (q (q (w 0x2a740be89a8802f 0x1405c84bd07de 0xa400b80f501e6 0x5f45e4401780fa) (w 0x3cc00b802900fa 0xa61aa8a14802f 0xfe203ec6910c51 0x77c51640b983be)) (q (w 0x4160ef899081e7 0x2dba095c1df14c9 0x77c241414f83be 0x7560ef8bb08343) (w 0x1ae21efc1df0eb1 0x77c00943f583be 0x3e0ef800e8027 0x3a52004c1df0011))))) (q (q (q (q (w 0x77c42b43f783be 0x119e0ef898487f3 0x349a236c1df19ed 0x77c28f448383be) (w 0x12f60ef8bb68927 0x107225fc1df1a69 0x77c5b0441d83be 0x134e0ef8c388983)) (q (w 0x28aa26bc1df1c9d 0x77c3e744eb83be 0x11ee0ef847a89ef 0x3e3227cc1df1e05) (w 0x77c79c451f83be 0x7260ef81c88a9b 0x229a059c1df0165 0x77c089457983be))) (q (q (w 0x15ee0ef8aa08227 0x2e822bec1df0fb5 0x77c823457f83be 0x16a60ef904c8b03) (w 0x79a243c1df090d 0x77c1ab41e783be 0x16ee0ef8b8086af 0x3a222dec1df1401)) (q (w 0x77c35745bf83be 0x18460ef87548c1b 0x1bea310c1df1fdd 0x77c2f7462f83be) (w 0x8be0ef822e8bdf 0x23e2318c1df1681 0x77c702463583be 0x19160ef86448cc3)))) (q (q (q (w 0x2052331c1df1b99 0x77c6a1466983be 0x14960ef85248d27 0x3752085c1df0215) (w 0x77c295469583be 0x1abe0ef8ea08a57 0x3ada35bc1df12b5 0x77c54046b983be)) (q (w 0x1b8e0ef8aee8d7f 0x39622b9c1df0ae5 0x77c1c546fb83be 0x1c360ef8d3c8717) (w 0x166a03dc1df00f5 0x77c225459b83be 0x1aae0ef86aa8897 0x107a10cc1df0431))) (q (w 0x77c0c0441f83be 0xcd60ef83348303 0x364a0efc1df08bd 0x381c2cc445f81b6) (w 0x922393cbc5079e 0x8023a4c2851b4e 0x1d2e04380431cfa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,1116995523670524024),(7,98967590600843),(9,98967590600851),(11,1728663),(18,100614307520609),(20,106114214789273),(26,117660295028871),(27,14362787926),(28,100067303481398),(29,477901378940265908474807066777),(31,1139531664957284466),(32,7896102763995906252934),(33,16980582593),(36,4361235578734075446195155582976135),(37,1425454),(38,11843327642267988451354),(39,567608602161276513951392656056229189337105),(43,52174349017582079009859655311515041832),(44,32040223946949318993838107),(47,1067467472708444296),(49,1013428124397019281),(52,16616688715103144019930474951534026758),(53,12618117929805699014681),(54,12214255649),(59,14942159963120948469778),(61,1121520017038917792),(62,136905036865712),(63,3570137398576289564596210462097434),(64,14362001441),(66,981890276178485275),(67,1581239),(68,986393883255758912),(69,58337164811516112069075084),(71,309512515282083774287235506198),(74,16979959863),(76,2535548817783202240660741470543901),(77,16617236399593237087901235419493253126),(79,58654213782778251633642296189116481565),(80,156547503123621811077211596800598703620128),(81,123709487775768),(83,282270278373146871828672757766),(85,14564114486),(86,616562149795802863070147190928),(88,14362820694),(89,116561790156994),(91,819687571398582299),(92,116561924391106),(93,1008889889078911009),(98,8633945524040234934363),(99,121510599082160),(104,126035128903319903525101618),(105,1139516821147631786),(115,9335110971466964222126),(118,138554169106493),(119,1693488162481840216),(121,1139534415279964320),(126,8265109706913365442656),(130,977399330331181209),(131,8302021240249378300102),(133,98968060436655),(134,1013428677575712921),(136,515020838632221875045396643869),(137,139104865591496),(138,25942769225122153660669548427196984680334556897306),(141,16980582616),(142,4482947376886669760739649415938182),(143,76171477274752067051053208),(144,170158797597620390137328398109107162447898),(149,129207314866330),(155,1843275),(156,12765583798203610259485),(167,1139531116678103242),(174,15638069449),(175,1400672816600842272),(184,5608467799828595482657),(185,869282149592932502),(192,1139539911294550191),(198,711652313672458273),(202,626471413024413567351008903340),(204,11879686190),(207,94905288935630121780789279),(208,123709286916290),(218,539789614310445999035886460960),(225,252569993078376515249381892130),(226,262473513392659557448776220682),(227,203417369329699),(228,9335169510566813827266),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,14905419600110310195234),(234,1013429227600052418),(235,873793445264703622),(236,873797843311214726),(239,128105185665196),(240,792356586808465621361401528352),(241,1062978719843835950),(242,15237528551280588808230),(243,98967791960232),(248,995408229403197585),(249,247603725700719154157431570448),(251,96768768680071),(252,623987672086631186031477907488),(254,1135013221453201577),(255,8633913996643820052577),(256,100066833784966),(257,3039519),(262,259998238514953939953316651042),(264,1013416031648391321),(265,1058454776566734983),(267,91818415824993),(268,8301971694054998024345),(271,139103993200809),(272,6641602578039987511329),(275,981886983951605787),(278,1819514179955556396),(279,8301989708453507367081),(280,139103993200823),(282,11745468555),(283,130306088059051),(284,139102583791803),(288,71031291804385585078034547),(289,1139547606466412574),(290,70730241085226080816947315),(291,8634071641874849464520),(292,1053944578930204810),(294,2332739577330310856679650824142879),(295,1103511113872875695),(296,114362162790575),(298,1414224301640867890),(300,1414190210337841178),(305,123158188048417),(306,56221839838157080735432850),(307,554663031953063580392747384887),(308,66196584740194986375766131),(310,2398324453952576544793),(312,86742825904327641916506138),(313,401447),(317,37782289463144991374442527),(321,118210050777247),(326,37222278495847171376844260680000602142),(327,122105197422654854925770786),(331,1751958534264283146),(332,129205569708205),(333,129204361732241),(334,139104932937830),(342,12550774830),(343,869298093518168209),(345,123157584338977),(347,1053944579668435079),(349,1013431425616298014),(351,15570837649),(355,11289920813158069854226),(356,11289920815357093109778),(358,9150566945894354174049),(360,102816485367922),(361,1008926169741352987),(362,129207314342035),(363,188030850195478),(364,1117012562408857627),(365,9150571451694414192754),(366,7870367244415686452791706793541649),(367,117570471175457090184601610),(368,819754100241612915),(369,102816552444043),(370,106115020251311),(372,282270278373169389826809610246),(376,14020088496554242416693),(379,1013428123927191585),(381,139102986346675),(383,7969808679346279465096),(384,583961764442307558823894739001171610361888),(386,9335047917224225906864),(387,58035339139943329654644769),(393,1013393482733314071),(394,119853613015067),(395,15100731527),(396,1058448726903808046),(397,581900130890490747562029564038),(398,13557489798),(410,1013430876867494082),(413,626472621359793256983292190835),(414,136904298946777),(416,12987070831177367224352),(418,1761394),(419,7158178974346951868550),(420,8265105217604838694970),(421,96768365748270),(422,139104865616077),(424,1121502422705283248),(425,9335169523211801641112),(427,9187347845152077373612),(429,1139547609419481246),(430,96722736381154319414001696),(435,427413762655321143917864083924467887513646),(439,824256599484973113),(451,7890565457472423925014783756255249),(453,1121520016971808928),(460,554634920996343352894042071099),(462,123314123386405015691821122),(467,36574286156377732552253472),(468,117269494288334069109948482),(473,940939013525403961419945697309),(474,126035128862779262621941786),(479,80273610948655),(480,792725903058739334),(482,68008792679818029053501463),(483,105563720646689),(493,1843395),(495,1121520016837673154),(497,32040223946946570214768650),(498,14794739153262386675778),(499,86871620321313),(500,123158188458017),(501,1008893188150403102),(504,1008889883777048600),(506,1013429226861772953),(507,129756802187464),(508,9298280538113918468290),(510,2039922),(512,8265109702514378547224),(513,16980386013),(514,12886196257),(516,34760011924706101771321366),(526,120410080821402),(527,14832836816),(529,15771771019),(530,1777865),(531,1908937),(532,9334921798840191492241),(534,309521583664748076135027572765),(535,963870935370252352),(537,1794253),(540,129207314784426),(544,123158188392481),(545,1053962173263995018),(547,1117020815793389728),(549,9187491972986416152736),(552,12765583798204147130397),(554,299616249482075199291347124249),(555,129205704024239),(559,11437526309087280939033),(560,1135035764528513196),(561,792356587177400500631468638240),(562,1414224295265525810),(563,1139539912905294018),(565,1704131),(566,1013430876867412128),(572,9150449853955188408377),(573,121510599155912),(574,15101288653),(576,2535600816705977789725482202652727),(577,9335110974767915237570),(579,116562259886225),(583,139104865755341),(584,2332717292293651395036583345496090),(585,1121515617918664857),(586,103367400765086945107173401),(590,7158160955549053804682),(596,940940821822832013522380488736),(597,124527033810825405953998873),(598,12470512453668838203410),(601,120410819158130),(603,15772287181),(605,120410684416114),(606,14832836802),(607,986403230916870298),(608,9335038905077705801922),(610,15772377233),(611,2028471242300489109506482273075206),(612,7018003432872599576236663391862794),(613,4612122915974116999197),(615,9298276029017134923869),(617,1139534413803561113),(619,1013430876934668482),(621,8080511661237051899962),(622,120960977551507),(625,1139523418687242416),(626,27808651527870649867649046),(629,1013431426891784386),(635,14228791490),(636,842273747646120104),(637,70729023456002577599119494),(644,10551929453568162258970),(649,1139534415481421978),(650,138551351525437),(655,8043622688235273388190),(658,1121525514932789442),(659,963853891262005337),(660,104576695600647841765367834),(661,136904969920706),(664,1121502421899804825),(665,27506087995559712257204246),(666,15704997946),(667,123708078686368),(668,1058470171273207978),(671,240188176272891670371462545434),(675,11585343440663337033754),(676,8302025744948450189458),(678,98967590625448),(679,111610229211183),(682,8080637785666051260531),(692,123314123386407213708361757),(694,15772377159),(697,1058470171944370350),(698,128655344197767),(700,1139534415347245250),(701,1013430327245988043),(702,6936818041063652671602),(703,1013431426891710658),(704,1058452577140990120),(705,15839133801),(710,12987070831177367224400),(711,3914940843157395123115444261830678),(715,2535600816706162261665970299076633),(716,810744701695393960),(717,136355079798952),(718,9150593967491581558918),(719,819751900950102150),(724,1121498023584948377),(725,123708011520153),(726,9298276029016866521177),(727,9002857887516289294450),(728,1859799),(730,36573585072016539659739153),(733,9187532510881493156044),(734,9335065929973467701393),(735,8302003221452083970208),(736,15839273105),(747,1621353597059530792),(749,846826250805483333048840445974),(751,136355079848104),(753,871585958248666644077842006032),(754,16443531378),(755,517276387849205828537089389757512491941905),(756,10551929455767118389273),(757,9298212961577841582240),(759,1139547610694648002),(761,37783211921946417352228890),(764,129207784300683),(768,869295894897615001),(769,9298172442925493125265),(772,75264303177572999966736414),(773,139103993348301),(774,15100747921),(776,1139534413803282585),(777,96722736381093845670412320),(778,130307833176253),(782,12987052816778589241376),(784,98967926169768),(791,1139539913039552706),(792,9187347846251589001384),(794,6899906540717217235110),(796,916113412467674390415538610231),(798,136903157686318),(799,68312389427989571186147442),(800,16644915320),(801,11745443889),(802,1121512869139595440),(803,1099002567986659442),(806,13872496542212319518776),(807,128655075106870),(808,940910600226868163180298600508),(809,129207314825370),(811,2515308503280075497729613917339700),(812,123155503128607),(813,139104664330354),(814,9187347839653445312657),(815,134704470073458),(816,9187491979033998590146),(817,118211728711874),(819,986391134678147211),(820,1044956624149086402),(821,138553095626845),(822,616564265563687257995042103411),(823,136355885326525),(824,864770300137709599),(827,32947139636544433706827810),(828,1499250),(830,136353804632179),(836,2072771),(838,7674638256168789745799),(841,1135030815786533009),(842,1013416579524927633),(845,15772262545),(846,849264650346164774728439889952),(852,7158178972145177116786),(853,139103993036976),(854,124527033810824856198184985),(855,129207314694298),(859,14228701378),(860,1117022462242324655),(861,14351864145614343323654),(862,14499438098204019736582),(863,1013430875457847449),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,309521584070576447955929595929),(869,3514655),(870,3547451),(871,37782916774058281973399612),(872,1121530462130741401),(873,15772377169),(874,16913350780),(877,3350805),(879,11806461178465904492561),(881,1013430875458117785),(882,3514649),(883,3547417),(885,3416349),(886,3514653),(887,3547421),(888,3383583),(891,9150593972441799458873),(892,1859699),(893,8670956109626994835591),(894,139103993200816),(895,15839125649),(896,4612122915974116933661),(897,11806461178467179749408),(898,1116998272919207993),(899,1053929181337624609),(900,1008911880251703329),(901,3219763),(902,1058466323519602882),(903,1139540463198052466),(904,134705946779861),(905,9335169523761758765171),(906,1058448728715903022),(908,1139540462795399282),(909,9003029042994028437618),(910,1589839395187032124),(911,3449143),(913,3547447),(915,869291496851210400),(917,3350841),(918,2535600816706162261670368614023197),(919,3416379),(922,14020088512500852293692),(923,80273610948675),(927,106115422871725),(929,3547457),(930,14942313105852063088706),(931,13959503921),(932,70729023469517225107775660),(933,9187532497134846009478),(934,80273610948710),(935,74961665804228828026634297),(936,12618009843415447429145),(937,309520072655047512639608127520),(941,3187027),(944,9335169523759611019379),(946,1135035764528775371),(947,837732206746263575),(949,614085966046746482738434072614),(951,139101174341747),(952,3514715),(954,1116972981198831736),(958,37781108803955435071840278),(959,9150553421901131235448),(960,1053922586415644778),(962,1917155),(963,2040035),(964,61356379956211997005307926),(967,32947139636544433371283490),(968,123617277192009961460531234),(969,37782326473739374294351901),(970,15704719384),(971,9334921798841869369497),(972,117661704454283),(974,3416435),(975,3449203),(978,542278793642921171429886263318),(979,58639839069354977142194310),(982,76473708734156024967446643),(986,12654984380961251581974),(987,9298276034514022654152),(989,76473229073762018154324082),(990,8043645190834743615543),(996,13023964301730452537376),(998,11585118278274758623261),(1004,284752808613717738307371589654),(1007,9150593986731289845789),(1010,851280397144834163),(1016,1139547060267753587),(1017,842273747041992818),(1026,74962403881174953736159346),(1029,6899902032168378056819),(1033,777502511240898437642916806682),(1040,284361177655804617240852458975203837999482091549876258),(1043,1008889886260535383),(1046,626472621950125095038565351539),(1050,139103322202328),(1051,8265010643666361106462),(1064,1666451723256750181),(1068,37783211994004011390222378),(1074,9298276034515163545800),(1076,11806208973589243494429),(1078,1000285777286429109445917474850),(1080,1139540460647653546),(1082,1008886590141939808),(1084,2454431560583041301546289728946210),(1086,1135035761374396585),(1087,129204831510667),(1088,14698545357),(1090,309521584070553915114050027549),(1092,1135006073687965820),(1093,1139539913509134511),(1094,14430060745),(1095,71334297747797115429912608),(1098,136905037275306),(1099,128653061840920),(1100,309521584070535900715876286496),(1101,3549661868815204458824508392079386),(1102,9150548933144977547322),(1103,93997561539740223081283601),(1105,11843327641718031310870),(1106,9335043403179238064309),(1112,9298167939876360110234),(1119,9150593986729276547159),(1125,240187873635531824351873859613),(1132,8301904116411758010391),(1137,138545310736445),(1144,941352381302824991),(1150,37783211917454912755327005),(1153,86441553801710807428620317),(1164,1008893188150968353),(1167,309520072249192106574746091552),(1172,299616551934913580619228512281),(1209,1654985),(1210,79171682689055),(1211,2629919),(1212,130307765690538),(1213,1117015863091576921),(1215,1292568831210160160),(1216,10551947470165694996502),(1219,100617126207534),(1220,3449209),(1221,3088705),(1223,8264979067335235330075),(1225,284755528881373903497283764246),(1226,309521583664748077784295014425),(1227,36574286124865180886564896),(1228,96718677800160054364004384),(1229,2892063),(1230,4464580488031405129753),(1232,3383611),(1233,2892091),(1237,36574286084320138245832736),(1238,86871083106351),(1239,12482723887),(1240,129207382008018),(1241,15839617219),(1242,8670987639222433071242),(1243,14430060679),(1244,963870386419859479),(1247,3547423),(1248,129205167055014),(1249,1622097),(1251,86441553801713007995387935),(1252,708131022280062442320593084447),(1253,1704007),(1254,1058470171273289903),(1255,10738720915),(1256,15637749806),(1257,87971601784967),(1259,981886984019689607),(1260,106393515870362343802937424),(1262,13624508557),(1263,3186995),(1264,282280554095039643588122443794),(1265,11437526296992653131814),(1266,9298167939323516395550),(1267,123709823778905),(1268,1139547609620979900),(1269,15772016813),(1270,1008911878036652093),(1272,2629947),(1273,1445688469694595114),(1274,309514328670813196232205615135),(1275,1135026961186775067),(1276,139103993397456),(1277,139103993348298),(1278,10671570977),(1281,13023964332520536506428),(1282,981886981737521210),(1283,15101264032),(1284,118208238706841),(1285,7121294495597609738408),(1286,139103321940141),(1287,3514721),(1288,2892097),(1289,1445708812874547232),(1291,9298276025712023183453),(1292,29319845686869884500394006),(1293,1062978719843836079),(1294,309521584070549411513952895005),(1295,3383643),(1296,29319845736440270149992480),(1297,2842939),(1298,2580767),(1299,106114617401483),(1300,12618117935304398225478),(1306,139102919434394),(1308,123315045737123898500644930),(1309,15101149382),(1310,120409610993822),(1311,14765744323),(1312,3383607),(1313,36574286084320138514333728),(1314,1950094376806252576),(1315,981902928750305415),(1316,19647073926779507122053142),(1319,3449175),(1320,1292580927314640918),(1321,26599578080260235488083990),(1322,3383639),(1324,2547999),(1326,9150593984536427307062),(1327,869283248500162584),(1328,3416445),(1329,102815075917963),(1331,14315123807345938333762),(1332,15705309280),(1334,467997858884264306003884032134),(1335,990912328974688403),(1336,2535585955985303265378411156332566),(1338,106390084357094681826557981),(1339,869297544769192109),(1340,9150598488137263218840),(1342,1843398),(1345,106115490054319),(1346,11437733493362508881970),(1347,10200932376),(1348,3416411),(1349,37783211994006760236449824),(1351,14430109897),(1352,12765664863547799822362),(1353,1135013220848730158),(1356,121508115685522),(1357,8117553796210526142598),(1358,117661167575174),(1359,9298276034511874916520),(1361,981847947531182163),(1362,138542827675707),(1363,102261427019837),(1365,9150296712869919252510),(1367,9298140884736309698590),(1368,869295894897623185),(1369,1116989476356595880),(1370,136355280978088),(1372,102265185419291),(1376,3087360039),(1377,128657894260832),(1378,138553499271261),(1380,11806208971939372072977),(1382,544759813427198308464242081834),(1383,3383667),(1385,14430109831),(1386,9298212983018721075375),(1387,16913350857),(1388,83572547919905),(1389,37783211921949166198521888),(1390,1135037413930401964),(1391,7651246166),(1392,102816753819802),(1393,139102986379445),(1394,118210453299353),(1396,1558296054712647751),(1397,120409073909919),(1398,8671019173767552827526),(1401,12618009843414642122777),(1402,20771641845889226296923010266824966161),(1403,13872496542762679066649),(1404,9298275992726473170974),(1405,139104060145757),(1406,16710942806),(1407,8053899350),(1408,123155906691105),(1409,8053997654),(1411,14362951814),(1412,86868263968793),(1415,13959880839),(1416,13651153631026661179442),(1417,128652659474566),(1419,96768768417927),(1420,9335169523762765103279),(1422,32039338462675541940060166),(1423,1116976274834137143),(1424,118208171548817),(1425,990912328639144095),(1426,1622161),(1427,1715922041670549530),(1428,118208171557011),(1429,129207314866311),(1430,12282355881),(1431,100615985512595),(1432,114361692979375),(1433,309521584070553912365539541018),(1434,14020088509751603503133),(1435,1053962170780434567),(1436,129207784136843),(1437,74961665682618988334882871),(1438,15772377286),(1439,390660774542806199975480254115423709274138),(1441,139103993348266),(1443,111062486999175),(1444,1058446529491361943),(1445,129205167063215),(1447,34758831188952601950732314),(1448,139104597401820),(1449,284753715308100463677694885914),(1450,9150449851754554531870),(1451,16710811702),(1452,13651108582383788974135),(1453,869290946021433483),(1454,4612172457219889520669),(1455,11745411217),(1457,14362566795),(1458,9298023807094487400602),(1459,309519768837001462063827255318),(1462,990912328639144083),(1464,12685009069),(1466,118208238706823),(1467,1053944579131490459),(1468,11585073225236054728730),(1469,16644808909),(1471,71334297747781722267123744),(1473,1646727),(1475,284754017687187866718277197846),(1477,14698438810),(1479,86867928686625),(1481,15101296856),(1482,1693481561116835896),(1483,1139544860908855483),(1484,15772434637),(1485,1053944578527281198),(1486,91819892490375),(1487,8670834501989950545984),(1490,9335110971466762797228),(1491,12618090910408166268950),(1492,15101198496),(1493,120407194779795),(1495,123709554950289),(1498,1135035764528881872),(1500,118208171556999),(1502,1916956),(1503,13872496542762007986201),(1505,15705260122),(1506,106115020226720),(1509,9298172442927037055136),(1510,1843360),(1512,1135030815786868896),(1514,188022327369750),(1515,123705729695889),(1516,1121499673859096746),(1517,129207314809030),(1518,11812519982),(1520,819750799357165599),(1521,119859250946183),(1522,1292586425544015904),(1523,120410617782426),(1524,10551929440923711389721),(1525,123709487833241),(1526,27808651491856696322809878),(1527,1013430876196315281),(1528,1292566082363932698),(1529,139104597278893),(1531,129757942915241),(1533,29319698144468883111936022),(1534,134702725243050),(1535,29319698112917294823981078),(1536,10551803340134145040406),(1537,37783396492986989851140125),(1539,12765709902292852490266),(1540,1704011),(1541,240188176272918688670088126495),(1542,29319845736440270149648410),(1543,11437499272096353927190),(1546,87421443293329),(1547,128103306305670),(1548,26296202859679909463449626),(1549,16926990841650492131721238),(1552,11437445235497895346198),(1553,58336574452651509752668299),(1554,12618090910408166268998),(1555,26599578080272879938953242),(1556,139103321997472),(1557,940872213031940002235445379123),(1558,13960290439),(1560,309514329630174497402702397472),(1562,37782916774043986778521632),(1565,1843402),(1567,1013430876934234265),(1569,7158124918505697648785),(1570,3514711),(1571,12765561280205473407007),(1573,29319845722928921377816598),(1574,1418687215110324256),(1575,15975443353523779272733),(1577,106113543618705),(1579,128106058031264),(1580,14020088505352482938909),(1581,1925325),(1582,1540347076943732806),(1585,824254950284402785),(1586,9335038907827223019674),(1587,11437373169657520209951),(1590,136355281240264),(1592,36573843362462369485094944),(1593,9335115465721481019580),(1595,1013424278388211872),(1596,4464548965583463874585),(1597,123709354016928),(1598,11408908334),(1599,136128400686889749762659555718424179056646),(1600,940939013525403965817992208413),(1601,1292568831210225696),(1603,1425511),(1604,65289890366482862352572564),(1605,129207046324394),(1606,120410079993883),(1607,100616052662407),(1608,32947139672586426409041964),(1609,63140865388218089759925032312006836290),(1611,13651113095330674655303),(1612,11806479223652350337056),(1613,64383048328715367900954771),(1614,7626953570371634206016490371997718),(1615,4381495706021261461097490666356870),(1616,106394622720071898432667680),(1617,86748101947868244244430873),(1618,32947139632030936394186758),(1619,106115422855328),(1620,114361424543919),(1621,12765709898993713274909),(1622,139103993299125),(1624,3039579),(1625,29319845722916825407553565),(1626,1425515),(1627,70427898814747242390536340),(1628,76473229051246218906550416),(1630,36574286124867380379582496),(1631,37781330205425513064038426),(1632,123160135155913),(1633,106115489857681),(1634,29319808829428677921341469),(1635,15839338695),(1637,9298140900131283918875),(1638,846853145309220565352855535686),(1639,819754099772031030),(1640,114359880827019),(1641,129207784661197),(1642,1139535512979595432),(1643,12765561280206010277919),(1644,27808651527885493341773846),(1645,14020088509750865256508),(1647,102816485294234),(1648,15704965174),(1650,1008893188151312417),(1652,837738256677969978),(1654,1139539910153593001),(1657,11409694766),(1658,11584825526706189361181),(1662,13651153631026661310546),(1663,138550947881021),(1664,7674696811761380884625),(1666,37782916796570231252451357),(1667,139104597278925),(1668,1441253589946597408),(1669,16643981359),(1670,120411087610010),(1671,12953444518),(1672,136905037127888),(1673,11806479192865622130720),(1674,11806479192865622065184),(1675,1058460274526994496),(1679,10671538209),(1680,7084346957107501006992),(1681,1414215499172503594),(1682,105563720712225),(1684,10551947467966604615705),(1685,1000293334364073784938147889181),(1686,11745443985),(1687,1860098252708995154),(1688,9150449852302700060736),(1692,106115422945453),(1693,15772377296),(1696,12214255663),(1698,4612095886679368613917),(1700,1008902534939811992),(1701,15100895371),(1702,120407194804371),(1704,100067303571590),(1706,819751349851873414),(1707,73753145830951484157288512),(1708,128657491804298),(1709,71031734548770148672823434),(1710,12766061198457352970266),(1711,111611101757579),(1712,100617059385513),(1713,123709823385745),(1715,16912449583),(1716,106114214731921),(1717,869298094323531929),(1720,1058470171273388209),(1721,896316391606640786),(1722,128105319817350),(1726,869296444452053046),(1727,136902151053472),(1729,86871083065377),(1731,102815948292142),(1733,819742000445841431),(1734,7932964730244871307328),(1735,93465401024551),(1736,19647258443765338347929626),(1738,8264929567876005888033),(1740,873796744135131270),(1741,64475265903537215234865257122017591328),(1742,8633913996094064517254),(1744,12953444522),(1745,873794544776331398),(1746,195),(1750,11806208973588706598929),(1751,123159328849936),(1752,129207784661162),(1753,129204025663563),(1754,11437499272096421175334),(1755,56081603338331),(1756,11745435783),(1758,963870386017198219),(1760,1008906378531954727),(1761,8264866511983328624656),(1762,8043496572600890507354),(1763,1053963823470960778),(1764,128107467563142),(1765,119311374540934),(1767,16712040649),(1768,129207784546474),(1769,12617969311018801094687),(1771,1008911880251637793),(1772,12987070831177165439005),(1773,15705047104),(1774,129207784399021),(1775,76170628652458287556067532),(1777,128102769434758),(1780,810742502202261534),(1784,37783396492986988307603485),(1785,36574286124867380446691360),(1786,1013428676904624273),(1787,869290946692645017),(1788,102816082665626),(1789,986399381686542483),(1791,102816753819818),(1792,101716571013289),(1795,12416573609),(1796,8264857502583775559738),(1797,123705729687702),(1798,16711598166),(1799,1116976276981882908),(1801,1008908577354244154),(1802,139103993397424),(1803,27808651491859996669722653),(1805,123158188507169),(1807,1139513522210095274),(1809,1058470170803527855),(1812,138553297944777),(1815,9150593984536695742522),(1816,96768768532615),(1817,810745251451093022),(1819,129207717552326),(1820,15704768542),(1821,129207784300717),(1823,1139516821147680944),(1824,1139547610761617589),(1826,15101149329),(1827,34760011924705551143452694),(1829,15570698321),(1835,139104597401788),(1837,12765556771658043711519),(1838,9150548930945954291766),(1839,1008923974476701785),(1841,104576326557677776622018591),(1842,1117015867252736089),(1843,8634085116382599127127),(1845,1139516820946280621),(1847,119857371111451),(1850,9187347845151808798750),(1851,128104917229737),(1852,15637799081),(1853,128657491828874),(1854,1135044010999939241),(1855,91819019944070),(1856,58639839069350577686372486),(1857,896308694488260742),(1862,29319845686888028321480733),(1863,87421443252359),(1864,1008905284121591904),(1865,109413622153383),(1869,37783211921949165929889821),(1870,91819959640199),(1871,120406858768467),(1874,128106460790951),(1875,864778000075071521),(1877,1008911879848984609),(1878,8633913992795529773191),(1881,106115490054190),(1884,1053962173934551174),(1885,1053959973032525995),(1887,19647221536757595215470614),(1888,7121168378859754864656),(1890,12987052816778924843040),(1893,129207382007955),(1894,15772377289),(1897,98967590600732),(1899,15772336267),(1900,846818694760842776950768074774),(1904,1058470171273412785),(1905,129205569806511),(1907,981871590588473482),(1908,103366643605651),(1909,114909770924184),(1910,37783211944481459865616416),(1912,136355213861037),(1913,8633923006042299809964),(1914,9335169523210660626620),(1919,96723215973969593341706272),(1920,124806650757288),(1924,9150404784419448447030),(1926,7158178969948368552070),(1927,123709622403233),(1930,123615100178952994481725446),(1931,703177749821777115434740563985),(1934,100617126535303),(1935,8154375214670621786270),(1936,11437499272096421175318),(1938,83572548182049),(1939,309521584070576447957808676896),(1940,15571099824),(1941,1139513522210095258),(1942,11806704430571753766944),(1943,309519770017737215563647942678),(1944,96217066455174),(1945,105563720261665),(1946,1053941280395296874),(1947,846779546028318867),(1949,8634089656273358880944),(1950,1916975),(1951,1917102),(1954,10552519497137359413270),(1955,12953460782),(1958,98967590600806),(1959,102262970826813),(1960,1116992771199459367),(1962,15570698385),(1964,11437373169657520111647),(1967,129205167055017),(1969,11843201538727830872090),(1970,87421510426759),(1971,11806208974138932191257),(1972,15033172015),(1973,87971601784979),(1974,711652310853885985),(1975,869298093786661009),(1976,16711491729),(1977,1053962171787370666),(1979,15705227350),(1980,11409891374),(1981,11812552750),(1982,123708011438234),(1986,29319808829440772280672285),(1988,14352026281799475060742),(1991,14698545291),(1992,9335061411529963667552),(1994,15772426459),(1995,792356585258722879859044245536),(1999,15772262570),(2000,1058474020235247817),(2001,557110800890329562071922311200),(2005,109413622210730),(2007,10671538203),(2008,10670530583),(2009,393702715667657787947958591520),(2010,1654865),(2011,100067437764742),(2012,123709554942105),(2015,71331087865690260811218976),(2016,299610809352780439751368302624),(2018,206716307021912),(2019,8043744286519219970071),(2020,119857371897991),(2021,7674750846159474008204),(2024,10603585566),(2025,79171347292193),(2026,113643491624268673533354039),(2030,1058470171944280203),(2031,792726453888426129),(2033,9298212975316300472413),(2034,15839133841),(2035,502641438239300500158173913110),(2037,12885426223),(2040,837722860897443871),(2041,864777996719628321),(2042,9334921798841265389721),(2043,1139535513248047272),(2045,10551974491763392094230),(2046,106115221364881),(2049,36573585121568230725640221),(2050,869297544030847121),(2052,10604380207),(2055,128649370771547),(2057,53198934889711963091337350),(2060,9150422813660022513722),(2063,581900129672843494267743715462),(2064,12765664862997775466522),(2065,9298275989428407902297),(2066,1135043453593067613),(2067,9298122867041077305433),(2068,1062946279888502936),(2070,11879653422),(2073,284753715345052498618726211606),(2074,12281905238),(2075,1058470170803527819),(2076,1008926175781429306),(2077,8633945522389490941968),(2078,8634085150470546735193),(2081,7896044216647773003834),(2082,963853889651286044),(2085,11141259310),(2089,9187577554574280925337),(2090,11409866798),(2092,1396146674501820438),(2093,15839289450),(2094,1012665177679242374300435759121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa941e6839f0bd5 0x60c0728ebe8bd7 0x45c63f81188eab 0x3f44025444d889a) (w 0x39bc1c7804e8eaf 0x2a0a3acc5650766 0x20ec41b873f1cea 0xf5c1ec8cfc8ebf)) (q (w 0x1e6e23a8ca88edb 0x4b45bc83831039 0x354072883f02f6 0x1e843668c4517aa) (w 0xf64160863b0f46 0xd8c63347af87ae 0x1f161538c7686c7 0x1c0c145837d0d55))) (q (q (w 0x2d623e7c32d0776 0x396a3edc3d707b2 0x34ea3fec3d707aa 0xa94755462f8c5e) (w 0x2c3c718848d0912 0x273c0bc873713a6 0x2fec47f47ff82fa 0x1fec23a84890a16)) (q (w 0x1cdc06a89d3161e 0x1ffc1e989cf02f2 0xa941dd88de8e6f 0x11d42e8862d0516) (w 0x1ddc3d485950d0e 0x13a43b48a550e86 0x20561eb83d30a0a 0x237c0358a550d59)))) (q (q (q (w 0x6ac24481b10ff6 0x1ffc39b881511fe 0xf4c43f83fd1222 0x1bec58346ad8612) (w 0x1ff447d87378876 0x20fc1e889c1118e 0x1c8c5448f5903d2 0x39416b87690ec6)) (q (w 0xd1447b86ad107e 0x15147d7883e85af 0x34ec47d86ad8ffa 0x1c8c3b88f2101aa) (w 0xf543ed87a30f42 0x27023fec2d707ae 0xa843ffc4711d26 0x1be450d89790c5a))) (q (q (w 0x1ff4463823d05ae 0x1be44e647fd8612 0x12fc12a85fc906f 0xf5435642558876) (w 0x95447d44bf87ae 0x3c8406a8485097e 0x1e8439186cd0ee2 0x231c16087db0f46)) (q (w 0xb5c37c87fd106e 0x12fe30d889085af 0x241216bc90505ae 0x188c44a46ad8c36) (w 0x1f6c18487fe8fb7 0xa8446f832d1222 0x224411e8b4b054a 0x23da356c2d70d5a))))) (q (q (q (q (w 0x1ebe33983fd0f5e 0xa123edc6ad118e 0xa945984237846e 0x1ff43ed88de8ffb) (w 0x3e8447d47db8d5a 0x20740fe8d450bbe 0x18b414289150452 0xcb446f82a50dfa)) (q (w 0xc8c1ea87db1222 0x1f6e35688c705ae 0xe942ff8d051229 0x1ff61528599156a) (w 0x20743fe8ced03f9 0xa9454183cf02fa 0x2444778832d11be 0x1ab446382d70646))) (q (q (w 0x1ff624488ff08ea 0x2074099856f00fd 0x18040be837d107e 0x231c15285311506) (w 0x1ebc46f407f922a 0x23fc3fe85ef00fe 0xf443ed84750912 0x1ab446382d70646)) (q (w 0xa1c7498b3c80ff 0x8a440e8d4511f6 0x231c0fe83d5050a 0x237c2f782a5122a) (w 0x1fec198832b1222 0xc8c18483d100fe 0x12fc62d86ad05ae 0x185c484407f920a)))) (q (q (q (w 0x28a203fc90500fe 0x1fea16bc3d707a6 0x19e445644bf8672 0x19ec45646ad80fe) (w 0x19d448847af80fe 0xc841a18d488fb7 0xd0c63187da8687 0x24245a4817911fe)) (q (w 0x22b430d88910c2e 0x2cb42c0434380fe 0x186c48488910686 0x1fc45683d10c2e) (w 0x9544634343920a 0x23ec0a88ecd1a76 0x2d240bd812d0a8a 0x185c30d89091122))) (q (q (w 0x1b343b889050df2 0xae431d87a30f42 0xf5c1ec83d50686 0xd0e356807f115a) (w 0x24421e8c38319e9 0x19ec33a88f705ae 0xb5e47f807f115a 0x2444631836f1029)) (q (w 0xae433d867511ee 0xb5c3b1879d0c76 0x20fc0c883d707b2 0x23fc04388df0686) (w 0x241430d88910d5a 0x12fa16bc07f115a 0x2444012881501ee 0x64433d867511ee)))))) (q (q (q (q (q (w 0x21c46f8343107e 0x224447f807f115a 0x3de16b89050c36 0x242403f82311159) (w 0x3dc48284890c2e 0x1a8c1cb881c8323 0x13a427f8b930aae 0x1e845678c450f72)) (q (w 0x64448a864b0eda 0xf5c1e987af11ee 0x1fc456808711be 0x19d4356891101ee) (w 0x72a03fc07f115a 0x3f7422b901f02a6 0x8e447340f783f6 0x1a9c2d04191928e))) (q (q (w 0xb5e641816e8397 0x10ec23984f5029d 0x37e466f81e6829f 0x326a1a1c23d1ebe) (w 0x1234569436f8962 0xf565f8816e87a7 0xc447ac805105d1 0x1fc4df87230a12)) (q (w 0x1f540c3883c85d3 0x1f5a0c3c18d0ff2 0xf5e48088e1034a 0x1d4a1ecc14507a9) (w 0x156432b44578aba 0x75225fc07f0ab6 0x6a44e944e997de 0x160630b882689eb)))) (q (q (q (w 0x20a231dc8271241 0x252443b884d0132 0x195e03f893f12c6 0x1972353c56f0e59) (w 0x4b41a1465d8366 0x13e470f46ad8a12 0x1b0c116472d8012 0x7c224805504b6)) (q (w 0x150c0b386a5014a 0x1bac530816f1956 0x1ce439d86f1143e 0x3b12052c07f0aca) (w 0x1e342eb422d9336 0x35c0c48b668ea7 0x8a46a841898656 0x1db645188688ec7))) (q (q (w 0x344a3c6c4a10f25 0x117a3d7c55d1426 0x1ab402541ef83de 0x173e2e7845e8faf) (w 0x16441a082eb097d 0x10344c487770d0a 0x2ffc60c86f50de2 0x1f6e0728509184e)) (q (w 0xd041758415097d 0x1ddc34286870b22 0x306c37a86f11312 0xa3fdc16f17fe) (w 0x1fc361400380fe 0x1b1603f86c48d87 0x1d121f2c07f07c9 0x1fc533474580fe))))) (q (q (q (q (w 0x1aee03f86ba8ffb 0x28235ec07f0d79 0x1fc03440a180fe 0x1ffe03f887880d3) (w 0x324240ac07f1e29 0x1fc51c481d80fe 0x26603f8098906f 0xb7a03bc07f00ed)) (q (w 0x1fc2b442df80fe 0x208603f88208ad3 0x29a41fc07f1925 0x1fc04d40a780fe) (w 0xe7603f839c8137 0x2cfa08ac07f0229 0x1fc1c3484b80fe 0xea603f83a8870f))) (q (q (w 0x89a03fc07f0899 0x19641f5422782d6 0xb6e1fe82da87d7 0xf12183c3071e65) (w 0x1a6432843c582d6 0x19466ad8342889b 0x2b2301c1b10c05 0x139c18040ad8362)) (q (w 0x142738b068603 0x19ec0584857887a 0x107242bc85710bb 0x10f4008885702aa) (w 0x4421e841c90af 0x319433180b890c3 0x1a546924663946a 0x1a560be8e1b078e)))) (q (q (q (w 0x107442b80051aa9 0x142242bc43d0022 0x214a433c0e514a2 0x7f2146cb55051a) (w 0x322c76b486b90fa 0x3cf44308061087a 0x3cf221ec8570096 0xc6a42bc04b0ae6)) (q (w 0x10f40e8843d1d96 0x1aec3fe431b89ba 0xc3432682c309bb 0x168c27585a68c9b) (w 0x21e61968c9c90c3 0xa1c132821b03cd 0x2e0c2f88c6c8437 0x19d414484891876))) (q (q (w 0x27cc68a426583f6 0x13602683b88513 0xb7a43ec0530389 0x964352489180e2) (w 0x3a7c2c84259871a 0x1d0452a8a0f09da 0x156c04d48938e72 0x16442ca84170036)) (q (w 0x1b945078119022e 0xc3460d80510e42 0x1fa04dc0d70316 0x16442ca801b0286) (w 0x1b2c507811902de 0x6e06b818b0dca 0x50c2ad86331819 0x277c35d83e50592))))))) (q (q (q (q (q (q (w 0x134406586d70db2 0x45c20d801d013a 0x1fe175818b0232 0x156c20a864d014d) (w 0x16442ca81430042 0x1b9c378878302de 0xc3c175807f0dc2 0x1ec43908af70d0e)) (q (w 0x62c06b809b0036 0x88c1af407f8a22 0x26e1e78bc50c5a 0x26a04ec6bb0d81) (w 0x3a74798409b854a 0x32e0878f24814f 0x2d6c629802f1e61 0x65c0be881b139e))) (q (q (w 0x3aaa175c0cb0346 0x16241758b5f1a1e 0x182404d42eb821e 0xa8c71c848d178a) (w 0xbac3848ce5010e 0x62c087858902fa 0x244680806e8137 0xad466184230d36)) (q (w 0x65c0be882b091a 0x43c1f4809b196a 0x2ad2037c0cb0b12 0x88415583cd04d6) (w 0x3c94014834f06b2 0x66c3f0409b82fa 0x12c30d80cb9052 0x360c792809b0c02)))) (q (q (q (w 0x305204dc5890882 0x3f7c6eb418b81d6 0xa840be8ea70b12 0xa866d281cc8443) (w 0x2a42155c64b0d3d 0xa82175c3691446 0x27ac025435f802a 0x13462e286368837)) (q (w 0x36422a3c54713c5 0x27c438145c586fa 0x143c26e460996f2 0x164c2228055093e) (w 0x283c62384510b22 0xc2a228c55f0ee2 0xf24140832303d2 0x2de41b5837d0452))) (q (q (w 0xa0616087210e66 0x12a01dc03b037d 0x24a43fb430b9696 0x2372319c8db2032) (w 0x19362ab855d195a 0x1a6e47281451189 0x1662370cff11075 0x2ac402546e596e2)) (q (w 0x16242008f249143 0x28c401406f80de 0xad404590128803 0x1f745ba817700ba) (w 0x1bc20088250326 0x1bc0be80fd02fa 0x19a4158844680bb 0x11b463b85190a36))))) (q (q (q (q (w 0xf6c045c489140e 0x1740be808a81fb 0xaec5f7405d9b4a 0x111e420851903aa) (w 0x111c2d18df50575 0x11b627485a2888f 0xad424c81f10b7d 0x111c0bf881f08da)) (q (w 0x1bc200817d07d6 0x17602e83e700ba 0x3a42037c17d01f9 0x3f67698de9030a) (w 0x1740be82af1ede 0x35a402e417f80de 0x3f920c2c06f01fa 0x5fc0c2826b0552))) (q (q (w 0x5fc1a78ffc82ff 0x1be0378b0100ba 0x5fe2a08cb11621 0x5f402e8a0900dd) (w 0x1f840d2893e80bb 0x40468f406f91da 0x1f540c9881a830b 0x3fcc49f419395b2)) (q (w 0x7c628e8e1a834b 0xaa60c2805d078d 0x174154803d1a49 0x17469242a9830a) (w 0x2a642d142af830a 0x3e428e82ff0246 0xaa4003817d055e 0x3e602e81851c36)))) (q (q (q (w 0x1740be8a0907d1 0x24410e80468247 0x64c0514047811a 0x2360918beb00ba) (w 0x11a048c17d0b4d 0x5f428c81d508ba 0x39142d383dd01f2 0x48c24582f702fa)) (q (w 0x12346eb4047811a 0xf1a046c04700ba 0x11c02e808d0916 0x11c02e8e1b0122) (w 0x3494023805d03e2 0x12a023c04700ba 0x674415405d854e 0x308c0bc408d91de))) (q (q (w 0x234383817d02ee 0x65c404819b0fc6 0x62c3c0408d9056 0x65c4048e8f011a) (w 0x20ac383819b0fc6 0x2462f38368811b 0xd3c1e68b711e69 0x3cf40258601054a)) (q (w 0x12a051c1a90052 0x39e401d40c5818a 0x17ac39f8ad50366 0xb0404c403b854a) (w 0x21ec4b4803b11ae 0x21c45e8589129a 0xee41580a3109e 0x13640678a9b1265)))))) (q (q (q (q (q (w 0x49c30a84f708a2 0x35407080dd0792 0x163c1aa8bf70c5a 0x85c1008d750502) (w 0x235c1438ead0266 0x234485894d10f6 0x19cc4b380a3109e 0xec04a882b054a)) (q (w 0x21c45e8f3d0096 0xa9401d80951fea 0x21c45e8f3d0096 0x11fc3db80b28077) (w 0x148428b84f30226 0x19cc485803b020a 0xff44b3403b868a 0x20ac7c280998a0a))) (q (q (w 0x21c45e803b1246 0x2ce49980a3109e 0x3f8c27281351055 0x22f4072808d0472) (w 0x1284051884f010e 0xec49189330166 0x33642af882a81f3 0x2cc25080f911ae)) (q (w 0x248c072808d1266 0x213c04388bd0076 0x9e475940b38146 0xdac188837d01f3) (w 0xc8c397871f16f2 0x142460c86f30dea 0xec49180e5011a 0x235c16080a3109e)))) (q (q (q (w 0x20aa082c087117a 0x28c42781050266 0xfec3ec410591ae 0x48e23a858b08e2) (w 0x4d63f1865d0095 0xe74277840d0b29 0x5920c2c56b106e 0x82419f82ef05da)) (q (w 0x1bac0728c190622 0x142437a871f0de6 0xf2c0d987e2832f 0x5940b1837d00ce) (w 0xb0c15e86c50192 0x21ec36d872b032e 0x1bcc375810f075e 0xd6404388bd0a12))) (q (q (w 0x11dc81d416392ce 0x3bcc0a98f0c8337 0x5941be837706ea 0xae415e8a770192) (w 0x58c0cb80190002 0xf941ce87290db2 0x14041ac819b0e8a 0x15bc28189671432)) (q (w 0x1ddc4158dd914ea 0x142437986f10dd6 0xebc046890b129a 0x22f449180e5021e) (w 0x2cc051884f010e 0xec082823912d2 0x290401083108003 0x34ac178402181ca))))) (q (q (q (q (w 0x319c1888209067e 0x1cc09a416381ca 0x20ac40a807380f2 0x213c43d850512ce) (w 0x401d89230146 0x129401186c4826b 0x29546e984ef00a2 0x4d407285910eee)) (q (w 0x21c45e808d10f6 0xec49180a3109e 0x192c65e41358002 0x234191835912ce) (w 0x41411c89691246 0x2a0c12241978076 0x3c9c1be83791a72 0x2cc491808d0a0a))) (q (q (w 0xec082823912d2 0x7560cb8001025a 0xddc36882a51415 0x3cf415c84df0096) (w 0x1c940b184bd0b0e 0x1aec361855117ce 0x29846e980730936 0x1ddc3bc872314aa)) (q (w 0x253443d85910f06 0xebc04685891216 0x248c0878087117a 0xec11c89690166) (w 0x20ac0978131025a 0x213c08281d512ce 0x1a920f8c0010146 0x3241be816908a6)))) (q (q (q (w 0x58c15c82bd06ee 0x1aec36186d70e4a 0x1bbc3918a6100e6 0x66c2c987830ef2) (w 0x4bc0f88501073a 0x7544b3882b0262 0x253443d8135032e 0x21c45e83af011a)) (q (w 0x248c051884f021e 0xec082823912d2 0x20aa000c001025a 0x25a400080738ade) (w 0x601d81050472 0x39ac5f9850501dd 0xfc1fe8f3512ce 0x1bd44c485570002))) (q (q (w 0x8e446b882b1ff6 0x248c072807312d2 0x213c04388bd0076 0x3ab46a8403f8146) (w 0xfc0ed829f1d76 0xec03989690472 0x1ada01fcf3f010e 0x12b426183fb1216)) (q (w 0x21ec02880030eba 0x2a400084ef0046 0x14ec3c189bf0a12 0x1ddc52a84ed0166) (w 0x39401f808d0b22 0x28c4278087117a 0x404c803b1246 0x40f2000c03b1246)))))))) (q (q (q (q (q (q (q (w 0x14444b385890ce6 0x2a0a011c0011012 0x92412f826100fa 0x39f431882850077) (w 0xfe21e82a50086 0x4b45cb828111ad 0x15dc6328a0f0c92 0x11d427b8595132e)) (q (w 0xd14485811f0c5a 0x44048331054a 0xfc4b38087117a 0x1652028c08d0046) (w 0x1a1c3d88a0f0f36 0x23415280510ba2 0x440489670662 0x8c01f8087117a))) (q (q (w 0x39dc5598eba80a3 0x171c4ce4073850a 0x1f623a81e917f6 0x36c039862d050e) (w 0x1e040fb8a9e8133 0x26411c82db0e7e 0x248c4ae82a50cfa 0x10f4011808d00a2)) (q (w 0x4404803f12ce 0xff2011c087117a 0x2340218fe31326 0x202406d80231266) (w 0x259c04388bd0002 0x11cc6de8d5e807f 0xfc49140519ab2 0xea42e48f88807f)))) (q (q (q (w 0x1a1c20b801d041e 0x1ea408c845f1d8a 0x295437387230eee 0x36c0358bfb0ed2) (w 0x5143ed401d8662 0x6c03f87211e42 0xfec028884f1f0a 0x21ec01f8331003a)) (q (w 0x24cc137808d129a 0x202449180db0046 0x6e04388bd0002 0x4ec15282810689) (w 0x34a4427828311ae 0x16443c18a0f137e 0x22f4046882b0abe 0x24cc0008809010e))) (q (q (w 0x259a00dc01b0046 0x6c81e85110ce6 0x3cfc00088090b12 0x6e1fd806a8003) (w 0x118c34384750e8d 0x283c39c87a90b2a 0xc2479087211482 0x76000808d0cfe)) (q (w 0x24aa011c4031725 0x208c47289390e02 0x146119804a807f 0x2664e382030c71) (w 0x28e43385cb0499 0x2e9a054c3851131 0xe9466740b38f6a 0xd02077c76f0d56))))) (q (q (q (q (w 0x26247e241058f92 0x26040a286f50ff6 0x58e3028b18826b 0x2efc1798417097d) (w 0x4642c883411f8a 0x1b9c3bb87a9022e 0x2bcc5fd876914aa 0xe940ef411781b6)) (q (w 0x3cb402541199c2a 0x65e771804a82d3 0x12c1ae89770d59 0x7561a1804a8337) (w 0x30920edc35d1075 0x128432580a1192e 0x1ddc5678a550aba 0x21e427641f18682))) (q (q (w 0x7de4c4871f149e 0x80e4668f2f11b9 0x1ff2104c9eb0a69 0x233a107cccd0eb6) (w 0x388c025421d8406 0x9164c7892a8467 0x17f2124c3b106cd 0x5600a83dd0542)) (q (w 0x218a126c0e5181d 0x192c0f88eed070a 0x394327425f8a0a 0x205a130ce391b16) (w 0x9e61c28c030c12 0x13920edc99903b5 0x1d5214fc2271c26 0x22cc4118937065a)))) (q (q (q (w 0x22a413388da8553 0x39419687fa84cf 0x8b611689c6855f 0x16542068027098d) (w 0x283c2778dd3061e 0x1a742b581411482 0x3f0416b87390e82 0x9e19683851332)) (q (w 0x3b12161c65b09ed 0x141401342db8e3a 0x25bc1c28b78804f 0x1822176c8f31182) (w 0xe0443642ef870a 0x1aec36182dd0dbe 0xb041968c1885bb 0x12840a282791186))) (q (q (w 0x22ac04c88f484f3 0xb5a04cc0b104f2 0x230a13cc2270a2a 0x25642d68947055e) (w 0x39404742af92de 0xcb4072827885e3 0x1a0213cc96f1186 0xa2c2e88d151316)) (q (w 0xbce325862b0c4e 0x262468a87470d01 0x1a843e187bf0e86 0x192c1c282f30bfe) (w 0x1b2c16f838685e7 0x92419287330d82 0x20da17bc2950526 0xe4404e42ff8d8a)))))) (q (q (q (q (q (w 0xd0e2878568867f 0x7da1aec12d0d5d 0x181438941f781ca 0x253443d82fe86cf) (w 0x1414072801c86f3 0x187200ec941117a 0x7dc3bd8ec50246 0x141405488c301ca)) (q (w 0x7de1a280b08247 0xc821c8c6b90095 0x193451043af95c6 0x2c471781e70942) (w 0x38ec012867b1b72 0x10ec46684310f5a 0x233c46d86f913f6 0x89c81c85428763))) (q (q (w 0x1ce450f83dd919a 0x236c1d888a90f9e 0x1be44fd843b0862 0x9fc684832087cb) (w 0xdac35c82b90516 0x14cc3a186cd01aa 0x51473184a10ee6 0x89c44d427f8452)) (q (w 0x3bd4656837d0aae 0x946dc8b8303ce 0x9fc49b892b117e 0x38ec5a1867b0162) (w 0x10c430289b30f5a 0x9fe37c89fb0876 0x205c1f3c55f1c2d 0x2d0c11488b51166)))) (q (q (q (w 0x1be44fd843b0862 0xf9c41743eb84fe 0x1f3c0f083e7926e 0x89c1b589a10e72) (w 0xfbc2348c6c83c3 0x155c24d836709fa 0x5bc623854501aa 0x2c439986cb0ee2)) (q (w 0x8a40a28b5306d6 0x26cc23384311686 0x1be44fd8b990c0a 0xb040f043678582) (w 0x10ec1f2827f07d6 0x2d0c4fd82290862 0x9fe29a81e18df2 0x19041f2c5750049))) (q (q (w 0x7845348ce103c2 0xdac0f6887c87d7 0x7b652089a113c6 0x100630483831779) (w 0x7843208bc3028a 0x198a1f5c27f07d6 0x10040b58a3d025a 0x3384196801d0162)) (q (w 0x185c5538608803b 0x338400e86171572 0x1be40b5885703fe 0x78413f83eb0c82) (w 0xeba00ec1e114d2 0x3542ab821b05f6 0x14142509033181a 0x318c33d80070162))))) (q (q (q (q (w 0x151a0f0c145004a 0x2c20ffca411342 0xbac42e421b8a12 0x345414582850452) (w 0x30ac66b427f870a 0x268450f8a61033e 0xbee1c287390e76 0x15420984450991)) (q (w 0x311c1a0859319b6 0x26843b88a0f0f72 0xbec13f82ed0e66 0xe1449b8a17028a) (w 0xc7202ac8db12de 0x10ec68a828b1e3a 0xda464686a484ff 0x1ce439d89a114c2))) (q (q (w 0x2cac096821a863b 0x1a942ab831b0aa6 0x1ccc4d086cb0f72 0x345413f88c10492) (w 0x17fc114831d1a26 0x15421d85f50bfa 0x25bc30d83850096 0x1be44aa896111b6)) (q (w 0x38bc0f840558bc2 0x1a0a10dc85f0162 0x164c3bd89890b06 0x143434f883f0bfe) (w 0xebe2ae8df30a1e 0x17543ff847703e5 0x283c4c485930d06 0xa2c1d787c10f7e)))) (q (q (q (w 0x15746f9850d0c36 0x283c41f859283e7 0xeec39d874114c2 0xe54286850f03e6) (w 0x11e456d8df30726 0x23442ae821b0cf6 0x7ce46a864b10be 0x9469d86231e39)) (q (w 0x33a44428818875f 0x10ec2fa83af1152 0x186c02581f3119a 0x178437c88dd11aa) (w 0x20c21f5c01d00aa 0x3c742d6828b198a 0x100649c80250cf6 0x1c7c139c27313c5))) (q (q (w 0x17f411488130e62 0x81c43e44178582 0x1c8c36689e31026 0x18241c0837f0582) (w 0x311c2188416840f 0x105e2f082070ee6 0xcb41dd81ed0e71 0x1fa41e9859e83db)) (q (w 0x1d140e98205052a 0x15643ff86870a1e 0x81c20b87b30ab6 0xdfc1c081ed0516) (w 0x230c160832d0c12 0x186c02584010132 0x258c6658959110e 0x1542f086f91272))))))) (q (q (q (q (q (q (w 0x208a04cc3eb003a 0x2c4282825f0d4e 0x7120e9c5e10cf6 0x14c1258c99066e) (w 0x17cc17d8adb116e 0x5142ae891f05de 0x7920f6c3850c96 0x26641d387390b92)) (q (w 0x192c49888b3065a 0x9ec0f641e5870a 0x178404c81d303ca 0x2661f5801d00aa) (w 0x194c28a812d0c11 0x2c459582a10972 0x48e21e832d0246 0x1b341b4812d1161))) (q (q (w 0x3c241c286a10f86 0xebc11481231186 0x10ec2fa85fd0bfe 0xfac04c8cd310ae) (w 0x15600e86f900aa 0x17cc11486430241 0x26602583850c96 0x186c4958245158a)) (q (w 0x233c4a28947127e 0x48e00e85e100aa 0xc74689827f0ded 0x17d42fe85ff0452) (w 0xe1402581230876 0x233c49f89470c36 0x15600e86f900aa 0x190200ec01d0daa)))) (q (q (q (w 0x3441bc412380aa 0x50409e841901c2 0x2a45b38adb0e76 0xcb44cc82ef074e) (w 0x192c1f28ce10582 0x14d400e83850246 0x7602a8a6900aa 0x1fc402ac4670045)) (q (w 0x25bc00e86411226 0x1fc44d9805481a3 0x3c82091c01d0c0a 0xfd409341d38626) (w 0x3540ec80cd03cb 0x222421b843f1d06 0x358461d84711802 0x364439c82290de2))) (q (q (w 0x99409984890772 0xf52066c9170c1a 0x19c09381c501aa 0x4cc0b281670186) (w 0xda403881c480cf 0x155c03386e91342 0x378c30383f51726 0xa2c1498f290c56)) (q (w 0x203c30687e9019a 0xc8c1998339066e 0x122448b89590bc2 0x99446e88310266) (w 0x43c07440678096 0x24e40dd86dd1cc6 0x2f3435e8d2d0862 0x8a40298c3b1a76))))) (q (q (q (q (w 0xf441b4801f058a 0xb5c39c89a1143e 0x18244618067076e 0x3bc428a88310266) (w 0x221c30d84890096 0x5ac09188dd12c6 0x20a2033c01d01a2 0x126c28940cd912e)) (q (w 0x4b40a284ed1786 0x328c5f480d914aa 0x2e4c27f84890956 0x2c43ca80d98806) (w 0xf6c1a6857907ea 0x14d420184891726 0x1b5403380d1003a 0x17a481a406780ce))) (q (q (w 0x305c02f40d18de2 0x14dc794862b0376 0x34439c8d150516 0x1224489816b105e) (w 0x6244608265101a 0x24da068c04b101a 0x287c4d08c811a76 0x3a639d8a610e72)) (q (w 0x7446d80d100cd 0x3c5a068c9610c36 0x155c35287c30dde 0x17fc30383f51726) (w 0x3a46d6828b0c56 0x183441787e70266 0x236c1c2848901a2 0x34600e80671226)))) (q (q (q (w 0x23f4074c4a110b9 0x192c23c8f95119a 0x17fc545410f9032 0x122428a810f111e) (w 0x344325801d0d32 0x155c04c410f80ce 0x13fc4008b93028a 0x186c24482f31f2a)) (q (w 0x2662f08339100e 0x168c2d084990375 0x2a456d84ff0aae 0xe14325816b0132) (w 0x48e4f382f28133 0x298435185570912 0xe143258d150e76 0x138465b85de8313))) (q (q (w 0x3d142c28e2901aa 0x1a843e189bf1a76 0x18b427f85ff0c0e 0x1a64179862b0246) (w 0xa2c19183850c96 0x43c04c81890912 0x266068801d00ce 0xe1404c8fa30151)) (q (w 0x74068864b021e 0x2a6320809980ce 0x34541458e770b35 0x2ed439a87c30e86) (w 0x11ac02581230aae 0x14d41c28f3d0912 0x1a6400e80990152 0x8c473401d80ce)))))) (q (q (q (q (q (w 0x23941b388ab03c2 0x1eb4778843b08ce 0x1be46ed89fb0c16 0x23d447988c511c2) (w 0x1abc34d4067803a 0x2a64708099825a 0x376a068c5670ffd 0x3292054c01d0152)) (q (w 0x301c34f80e100a6 0x1dc43dc816f06d6 0x1e8456789bf0d9a 0x712029c55d0f46) (w 0x1a0c02dc05b065e 0x2a244c4836b180e 0x43e37986f50e5e 0x1b34203876306d5))) (q (q (w 0x1a7c27f87c309fa 0x20fa0c4c55d08ae 0x7162c985910826 0x36d41b5805b180d) (w 0x1ddc39186cd143e 0x2ccc1c683890f06 0x207202dc55d0582 0x164422781e18826)) (q (w 0x3540c4805b0b26 0x17342e1810f02de 0x129c24f80530c6e 0x5fc1c4838d0936) (w 0x19ec45582c11666 0x218c2ae825f0162 0x185c32588c511d2 0x14e476861b0096)))) (q (q (q (w 0x155c4d087b90d3d 0x22ac1608acd06d6 0x17d411485ff075e 0x14c472843b0bfa) (w 0x192c46286f90152 0x12c6ed88f300ce 0x14e00e88ed0c36 0x23140748c031035)) (q (w 0x16e00e88f300ce 0x22ac054cdf11035 0x19c47988c500b6 0x8a42f9405b803a) (w 0x122402d8d1680cf 0x746ed805311ce 0x14e24787ba803b 0x5ba02dc0e503ed))) (q (q (w 0x1f3c39c86f10ece 0x2a3c05c40e99152 0x11d4636410f890e 0x5fe012861d1706) (w 0xb720c4c42118d9 0x6244fc41ed80e2 0xadc02541898c0a 0x97e369861c840f)) (q (w 0x9ee2448ad710c9 0x1a8213fc28f0771 0x89a147c5b90b6e 0x7433c80e90c5e) (w 0x3a629a88db1192 0x232409686af044d 0x2941db42b78a6a 0x237442f85151032))))) (q (q (q (q (w 0x19e423c82b70c2e 0x3a600e80e911aa 0x2c4284899b04bd 0x30ec46742c5868a) (w 0x3a4466843b058a 0x14d433c88a9056e 0x2722074c01d11b6 0xd143ef80b11096)) (q (w 0x23044418955128a 0x135a15bc937028a 0xada162c4030e1e 0x119c41782c50c5e) (w 0x1904302867918b6 0x3b1215bc91312de 0x9c43bb837d15f6 0x20c2c942718de2))) (q (q (w 0x13c39d87791b5a 0xd12041c3830abe 0x20c40b42dd803a 0xcb437b88b30fa2) (w 0x181437f85e104de 0x216c0f687d08107 0x39406f80e30e86 0x265c5ff87830b72)) (q (w 0x14145bf84750c3a 0x22d47b187ce83db 0x89c37f808303da 0x7407486790c0a) (w 0x4d2041c2dd0162 0x33841308505065a 0x2c40418a691786 0x3a433c816b05ba)))) (q (q (q (w 0x5141384083803a 0x24c449f8adf1392 0x3cf430d86051176 0x3a433c80830096) (w 0x10ac0e44083803a 0x1c3c16281a10906 0x1784302905b0393 0x1e642218f0e83db)) (q (w 0xf6c1a685a50af2 0x7b42448b93084a 0xadc00e80830806 0x7da041c01d01d2) (w 0x74041867904f2 0x7b609688928107 0xcb405887551779 0x7de1f28ce1068a))) (q (q (w 0x3643aa83f50199 0x20d419680b108fa 0x19e45348ce1068a 0x3a415b862f03ee) (w 0x5ac00e8083147a 0x1c0c1b18508819b 0x1c8c33c88c3065a 0x97c3c18743137e)) (q (w 0x36461d894681b3 0x1b5421d83450162 0x7415b8083019a 0x1e3c352408381d2) (w 0xc94090824b088a 0x28645f68a610652 0x394379808f07b2 0x2c433c88c1138e))))))))) (q (q (q (q (q (q (q (q (w 0x133c30d814505ba 0x220c4b08937128a 0x20c1c28699003a 0x6d2066c5e101d2) (w 0x112433b40d98c36 0x157461882db1816 0xcb419988b310b6 0x4862828385066e)) (q (w 0x24b44598fc7004d 0x1414090810510de 0x22d437b82f0804f 0x33433c80271256) (w 0x3a4041801d0bc2 0x3382013c2dd0162 0x29a42ae83e51f82 0x2c401386411786))) (q (q (w 0x3a4041838505ba 0x20bc09b8110804f 0x442066c489126e 0xcb440b81219812) (w 0x1d643e841378912 0x287c530860d102e 0x1cec4dc80e51342 0x4dc689808f0e72)) (q (w 0x2c4154816b01b2 0x7433c80cd068a 0x9e01380e90106 0x612047c9130d5d) (w 0x17fc12586a50d8e 0x1ce43bb85fb1a2a 0xc941148a61149e 0x1bcc37a86f10652)))) (q (q (q (w 0x39428482d707aa 0x19e446083450162 0x251421d808f025a 0xe144aa88830c82) (w 0x4de0f682d6819b 0x6160b7812d0f49 0x92c001814106d1 0x38c16389e10e2e)) (q (w 0x345402b818501be 0x1e0c3a189bf0d9a 0x22dc42d8a5d04be 0xcdc19683330dee) (w 0xe21d85e1070a 0x22d402bc35d0a11 0x1bc4507825f1202 0xc68987390e82))) (q (q (w 0x9bc33c83450162 0x3a40418027019a 0x12344ba4003803a 0xc025861b1a76) (w 0x98409b4003804e 0x266419680b10a0a 0x29a41f28ce1068a 0xe140b580cd0006)) (q (w 0x7401380e90106 0xc7ca80268007 0x20c34c800304f6 0x3b1425f86808007) (w 0x1ddc193840d0b8e 0x4d46138bff1312 0x141407286f50de2 0x22ac16e80b1138e))))) (q (q (q (q (w 0x2314474801d0cf2 0x1a6c47288ed11e6 0x62423840278006 0x9c0e488e68107) (w 0x238400e88f50c0a 0x8b405840278006 0x157433c88ab068a 0x1fe2066c8e5118a)) (q (w 0x13fc1fa8c270b9e 0x10c42a185571726 0x1bd4544871f1876 0x2c445589c70de6) (w 0x239c62d83450cf2 0x23144708027019a 0x1a6c47288ed11e6 0xc6ed801d0006))) (q (q (w 0x1bec1a28b06804f 0x740b588e10876 0xc6ed80270006 0x1a3402084708007) (w 0x12c153848d0126 0x6943848dd70c36 0xc023817d02d6 0x19c43068f6c803b)) (q (w 0x122c3e2402782d6 0x1061ed817d030e 0x3360b5860d078d 0x9c30d804b0082) (w 0x76001816b003a 0x9e2a18db30d49 0x31dc049821711cd 0x123402582a716be)))) (q (q (q (w 0x23cc476861b078e 0xc0be801d11c2 0x1de42c9400382d6 0x2e9412e86aa803b) (w 0x2862020c0e71686 0x266c0c240e78ade 0x4d60db886081d3 0x1afc09a852d0afd)) (q (w 0x14140744135836e 0x2f92074c43b04be 0x4de2c48f45158a 0x230a0c2c77d1045) (w 0x61e45a88b314e2 0x2c020c4c5650f25 0x6d60be83cf0546 0x72665a808d1585))) (q (q (w 0x25020f6c17d1799 0x44a0408d811a 0x7de7d584728003 0x5ac0da83590cb1) (w 0x287c6ae84728497 0x1634625877707f6 0x369439b425d8aba 0x4ce0998bbc84c3)) (q (w 0x2ef42ca83430b25 0x19cc23a86c512c2 0x21dc3f08ca900e2 0x283c05886171292) (w 0xa0407280dd01c2 0xa9400081330b1e 0x9c60438ce1010e 0xff40398e4b1941)))))) (q (q (q (q (q (w 0x5bc3788777068a 0x4099861700b6 0x21c6708271054a 0x4ce2468ca880e7) (w 0x32d404382a500e6 0x135432240738002 0x10ec329867d0aa6 0x334c5c582718256)) (q (w 0x1be409682a5010e 0x23a13cc073044e 0xd14058822701d2 0x4b413c805b07fa) (w 0x7f4100408f80e6 0xa1c0438b2b029e 0x58c562414f854a 0x32a423a85930ce6))) (q (q (w 0x1c7c6da8323029e 0x8a40f4836b0e62 0x283c0588285050e 0xb042c7828101ca) (w 0x23c1528073010e 0xd140b58260829f 0x9e623a8b3082c7 0x22fc3f38759105d)) (q (w 0x19ac09b8ec50b5a 0x4cc544826f02d6 0x1bcc3978a6102c6 0x1424378877701ca) (w 0x53c1fe83450162 0x21c1528073011e 0xa1411483d4826f 0x4dc0b1c18106fa)))) (q (q (q (w 0x53c1a280b101ca 0x23e1528073011e 0x2de0478087016d 0x155c784838f0be5) (w 0xc6c11488171186 0x10ec5958db113f6 0x2d5a09bc673010e 0x19c142414f89ce)) (q (w 0x15747848817071e 0x21c0a782a51186 0x21c67680ee80cf 0x4dc4598067054a) (w 0x1be405b808f00e6 0x2c5c1e04067810e 0x7f41d58303024e 0x35f47fe8a83054a))) (q (q (w 0x21c021867c81df 0x35407789b8826f 0xf52077c16b010e 0xd5c1148a8306fa) (w 0x3bc0c3867d1b62 0x2ac03380b1026e 0x1cc14c82a50df2 0x19e05b8087011e)) (q (w 0x46404380ab01dd 0x21c4dc8d7d1506 0x3be14c82a502d6 0x2974077827917fd) (w 0x2dc03383fd068a 0x1cc04382a5011e 0x5ac30d865680cf 0x1be4020804b0582))))) (q (q (q (q (w 0xd14047c07300ce 0x3a41fe8960816f 0x25846db822c81df 0x2c4077893107fa) (w 0x23c02d861b016e 0x3504033804b00e6 0x19e04380670096 0x21c48082a504e1)) (q (w 0x9142b986f919a6 0x19c53486f9025a 0xdf4064816080e7 0xcbc3a7832700d2) (w 0x19cc6da86d7128a 0x1c4261871f05be 0xdac3ee84f70e62 0x8a40f481331952))) (q (q (w 0x2c41428287104a 0x39406e80e101ae 0xa94140858f0dda 0xb04439893b1202) (w 0x1cc0338087116a 0x1a6033893f190e 0x1aba039c06714d1 0x4b412280731202)) (q (w 0x179c1ea408f80ce 0xc6c2ab8825071e 0x10ec3178b47128e 0x251a05bc26f1202) (w 0x24ac412875902c6 0x1cbc5448a61016e 0x39428486f30dd6 0xd1409980b10fba)))) (q (q (q (w 0x22d40b5826f054a 0x1cc0478067010e 0x19c49f8c8700d2 0x2f1470386e480cf) (w 0x5ac15281b5079a 0x1a603381c902fa 0x2f142cc81331b29 0x5f40b582a50532)) (q (w 0xf454e4073810e 0xafc23880930842 0x24643f082b5091a 0x12c30d804702fa) (w 0x5ac0c7806900e6 0x1cc643403d80ce 0xf449f8a6900d3 0x18142e0403d80ce))) (q (q (w 0x1ce01e853480cf 0xf4043805b1151 0x2c4074826680b7 0x16c1fe834511b6) (w 0xf4467808702d6 0xf446a806900e6 0x192c59a405b80e6 0x8041aa812680d3)) (q (w 0x4ac5958157015e 0x2372047c16b010e 0x2c744fd844900d2 0x287c53085430862) (w 0x40e42c987770ef2 0x236c10b808f119a 0x13dc11f85170ce6 0x32a4142828708ea))))))) (q (q (q (q (q (q (w 0x1fdc40c816d00e2 0x38406b80dd0162 0x217c46480d501ca 0x1be42f088cf1152) (w 0x4cc3e9807300b6 0x235430d804b054a 0x236a034c03d010e 0xdf43258a8306ae)) (q (w 0x33a4047c6a50d3e 0x17d44fd85ff11ba 0xf7205bc2a50876 0x1be401e89fb0862) (w 0x23a064c07300b6 0x164c23a862b0bfe 0x233406488dd0aba 0x2a245308777016e))) (q (q (w 0x1be446786f30de2 0x824152807300b6 0xf446a861b0096 0x4b43578f4480b7) (w 0x2324034805b02de 0x5ac3708073007a 0x47201ec03d119e 0x43427e8bd1080e)) (q (w 0x18c28e88611796 0x236405884d30dc6 0xf406a80e50626 0x16e04388a91192) (w 0x2ac5f081b9175d 0x17b43234063810e 0x1ce7ca803c80d3 0x19cc2ff82ab11b5)))) (q (q (q (w 0x100c46e8e2907ee 0x155c7a286f314c2 0xf41ed8489066a 0x176c5c9408f80b6) (w 0x1bd446d8557149e 0x89c0b7845509ca 0x1fdc04780b10942 0x12240438b990432)) (q (w 0x16c37c803d07b6 0x18a047c073119a 0xc4c244808704a2 0xf41ed84890432) (w 0xdf419180f880c7 0x2de40e9836b0622 0x320446140c98582 0x21c19a8403102e))) (q (q (w 0x155c54840dd87b6 0x37405580b11726 0x298438f80c91166 0x1bcc37a872f1512) (w 0x122410c806302de 0x89c043803d07b6 0x1be45cc8073011e 0x23e198868680c7)) (q (w 0x3ca446d889d0ba2 0x12c152834507fa 0x3d1437a89890c36 0x2354454805b0fee) (w 0x1e2202dc03d010e 0x942064c46f0aae 0x37601e8489010e 0x119c7878fe71acd))))) (q (q (q (q (w 0xf6c2448b930b4a 0x186c49888290192 0x16c18980dd0096 0x12240318c5b0432) (w 0x16e039803d07b6 0x16c45d80dd190d 0x4400a405b810e 0x13ba00ac3e10016)) (q (w 0x2f3401e40639396 0x2ed201ec05b02fa 0x37479f405b8856 0x8540f3403d807a) (w 0xa1c14d88a1178a 0x3cc2039c26f0546 0x273c2398d7301e2 0x5d2064c04b02f2))) (q (q (w 0x2cf206ec14b05aa 0x7444e981791ae6 0x324137857301ba 0x32621e80870876) (w 0x5dc4e780a716ed 0x273c43f815a814f 0x38604380dd82ee 0x5dc7b98061014d)) (q (w 0x273c43f8f3080c3 0x3e662b8ff681df 0x1042f28e57032a 0x18bc71c40e181c2) (w 0x32d4000410d807a 0x4de064811d814e 0xf32086c43d021a 0xa641528bc50756)))) (q (q (q (w 0x9820a7c6f90ae6 0xf471c814f068a 0x43621e8137021a 0x1eb409bc2a50e4d) (w 0x1d5a0a7c6f90086 0x4de01e8095026e 0x214c6fb86c90fd9 0xc8c1ab8de906fa)) (q (w 0xa941e78bc5079a 0x213430d804b0532 0x2fda0abc03d10aa 0xdf411182db0bfe) (w 0xf3405888531bd2 0xd141fe83cf178a 0x55c3ab8299054a 0x43409b885513ca))) (q (q (w 0x7209bc03d108e 0x18ac1da801d88ea 0x254135855f10aa 0xdf46f48e6f1022) (w 0xf3c5e283cd1c0e 0x4dc0008cb5054a 0x43442288471076 0x53c0704137807a)) (q (w 0x38609b810d012a 0x38400080611969 0x38609b810d010e 0x3bc1528e3102f1) (w 0x96c0f0414f810e 0x16442c98c5908a6 0x1bb450787b902ce 0x1e4c39989a1093e)))))) (q (q (q (q (q (w 0x20a47a783150f9a 0x55e498855d11aa 0x58649f88d50582 0xc541b48229004d) (w 0x9e49888d51e9e 0x1de43668a1f14c2 0x258476287830eee 0x15740b083fd15be)) (q (w 0x186c4b1893f1262 0x3842f0814f0096 0x5da070c137021a 0x408e8cb5144e) (w 0x321a070c13701c2 0xf441c810d829e 0x21c67080871176 0x274c3ba40e181c2))) (q (q (w 0x4de28681c4823b 0x38208ec87f0239 0x1e3440040e19b4a 0x19ac8228507204e) (w 0x58e2b68af282c3 0x1bf42af804f0039 0xa944088e6f06fa 0x21143e5804b0302)) (q (w 0x213431780670c36 0xf441d88410bc2 0x283c3dc84a8803b 0x8a41b287331342) (w 0x20442b7838f050a 0x7442a883b0582 0x213430d804b054a 0x88c0fe4067807a)))) (q (q (q (w 0xb6c2ff8629156a 0x214c408856f071e 0x19c1a283fd0162 0x213430d804b054a) (w 0xf400e88551076 0x6041528118803b 0x23c4b040678082 0x77c025861b100e)) (q (w 0x38543bd85d11312 0x155c1e183a50b22 0x16c45a88e571cca 0x10c03386f90bca) (w 0x38400e81a9012a 0x46623a8c4c811f 0xa141148ca906ca 0x15bc1c7804b054a))) (q (q (w 0x408c70782c10c36 0x6a4043901912f6 0x192c319416781c2 0x237440c88db0ade) (w 0x2cac0a582a082d7 0x4ae21e812b1b62 0xcc434385c91b69 0x1c8c407896312de)) (q (w 0x52e3bd89890f06 0xa04150812d1651 0x12c152887f050a 0x283c0a581570c36) (w 0x5ac16085e1010e 0x52e37c812b148e 0x4ac0a5866b0b21 0x21c0b3867d0df2))))) (q (q (q (q (w 0x38400e81a9011e 0x171c52a8af28297 0xcc453a842d0eee 0x1fdc40c88db11aa) (w 0x1f4654416791ba 0x186c0258a931a92 0x203c4b1896f01b6 0x24203ec1a9010e)) (q (w 0x22c41c7861b025a 0x10ec3e387eb100e 0x1e0c36686ef02c6 0x1de4530877714aa) (w 0x4ec02741638b22 0x1f1c3f58801071e 0x24dc16c825c8277 0x11d409d80db08be))) (q (q (w 0xa946a48ca903d2 0x58c013861b0096 0x1c8c3668a1f14c2 0x16443c187770ef2) (w 0x59c0d685e1010e 0x6a4732807d18b6 0x23c0a583450162 0x13da03ec0e1003a)) (q (w 0x28fc69d89b10966 0x23c03e8557158a 0x3204400407d8296 0x3524025413b8fd6) (w 0x6a433990428297 0x2c1c0198d4882c7 0x59e21d857308e6 0xb0433980b102c2)))) (q (q (q (w 0x38400e81a902c6 0x58637c807d011e 0x2da0b1c67300f9 0x1de40258a610532) (w 0x36c6ec861b0406 0x23743fb881911aa 0x125449c40b78df2 0x3084579416b901e)) (q (w 0x5ac0ab813b01b6 0x1ccc3e08a55143e 0x164418087770e42 0x2dc16081670cd6) (w 0x17840b081630162 0x23c070801d0352 0x7603e83fd0df2 0x7403ec03d1c71))) (q (q (w 0xdf418a8b4e811f 0x13ec0f48a83087a 0x1d247568da10662 0x14d440382a51a92) (w 0x21c30b8cb50c82 0x23c0d4801d0002 0x2de021809501c2 0xd1475d8da11969)) (q (w 0x740008095016e 0x21ac56b85de816f 0xea08fc2a5023e 0x368408f874b000a) (w 0x2dc65a82a51a92 0x4070808f0352 0x3684025401d803a 0x38540ef8c868077)))))))) (q (q (q (q (q (q (w 0x179472b83c3074a 0x29a404a80670df2 0x4ac0b34067927e 0x233c37c8df11256) (w 0x1aa047c947104a 0x1dac39085c7188a 0x23c1a280b108be 0x186c0258d4903d2)) (q (w 0x23e49f8803128a 0x8045ce80330425 0xa646a4835703fa 0x23c30d804b054a) (w 0x24fc53481a9010e 0x19e01e884700ce 0x192c6da84d10d05 0x74033408f8582))) (q (q (w 0x2b461f401d81c2 0x122404140678a5e 0x2de00e807d015b 0x7405b81b11851) (w 0x12dc2c240b78d12 0x3862448c7b0b4a 0x3ca455587ab1729 0x186c15280b1009e)) (q (w 0x15941c78757068a 0x204473783311be2 0x3840db8ec10fda 0x742c48f95108a) (w 0x2154426883b0bc2 0x2de01e80b710a6 0x2dc08fc1b11799 0x47c03e40b7803a)))) (q (q (q (w 0xaea05bc01d016e 0x4ee03d838b17a2 0x12c15282372051 0x6dc42684890c36) (w 0x4ee01e80430276 0x55e244852b0895 0x19842d085d91769 0x4ea0b0c489067a)) (q (w 0x2dc1ed813b823e 0xc40bc40b7803a 0x59e0fa804a82c7 0x12a0b5c23d0095) (w 0x8ec025416d83f6 0x12613780488303 0x26d20c7cd510095 0x368c02541b584de))) (q (q (w 0x7166ce804a8373 0x12a0e9ce330095 0x16bc02541df9c02 0x7d6740804a83c3) (w 0x12a0fdc49d0095 0x2d1c02541fd9c62 0x826505804a8407 0x12a109cf370095)) (q (w 0x9bc3d6421585ca 0x8661378572842f 0x12a116cd610095 0x9bc02042378f4e) (w 0x8ee1378a6c8083 0x12a11ed01f0095 0x9bc690423f8afa 0x79e0f3804a84a3))))) (q (q (q (q (w 0x12a12dc3570095 0xe40254235846a 0x976445804a8073 0x12a130c5f90095) (w 0x199c02542679b72 0x9e6318804a84e3 0x12a140c6350095 0x22402542859692)) (q (w 0xa1e5cf804a8113 0x12a085c10b0095 0x9bc65c42998ca2 0x93e127804a8537) (w 0x12a151c26f1059 0x310c02542a59ee6 0xaa6171804a854f 0x12a155c9790095))) (q (q (w 0x32a4025400d801a 0xb16631804a856f 0x12a163cf0d0095 0x9bc0ca42d79136) (w 0xb6e43f804a832b 0x12a16ecf310095 0x2ddc02542838506 0xb962f5804a85c7)) (q (w 0x12a178c75f0095 0x9bc42b40f781ee 0x76e0ed804a8603 0x12a189c4fb0095) (w 0x884025426584ca 0x72613781c88443 0x12a099c1330095 0x29c025411d823a)))) (q (q (q (w 0x3be077804a814f 0x12a0fbc1f70095 0x184025424b8496 0x1ce039804a80c3) (w 0x12a0a7c14f0095 0x7fc025426f8dfe 0x12e06e804a83ff 0x2e005801106bd)) (q (w 0x26a040c0470101 0x21340be861b00e6 0x1ce01e8847003a 0x24e049802d1b91) (w 0x1ce01e80731c71 0x179472b80f90329 0x25433e814f0082 0x74023817d010e))) (q (q (w 0x9ac1d5404180e6 0xad46618bc50c56 0x5f408640dd891a 0x24fa07cc073003a) (w 0x37407c80cb8196 0x106020801d02fa 0x32606480870095 0x322020c0430081)) (q (w 0x326039801d02fa 0x74020817d01b9 0x10430d80ca8083 0x29a020c0c9003a) (w 0x1cc030c061087a 0x104043801d02fa 0x7602080010c32 0x20e4020cd410071)))))) (q (w 0x74043803d807a 0x1060438040803b 0x382039c0ad0039 0x2dc0398f9502fa) (w 0x72039c01d00fa 0x7409d8073023e 0x21c01e801d07b6 0x3b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,128657894416490),(1,136352328269855),(4,98967590600839),(5,1597611),(6,1116995523334570030),(7,98967590600843),(9,98967590600851),(10,1925315),(11,1728663),(13,12618469229269472436249),(14,1581242),(16,15237402448291596328967),(17,16980386008),(18,100614307520609),(19,7708172398804168035600201123938396),(20,106114214789273),(26,117660295028871),(27,14362787926),(28,100066228879406),(29,12953403438),(31,76170591758956937809166384),(32,12953313334),(33,16980582593),(35,1761313),(36,4361235578733854013207577116074031),(37,71032435520545198366253102),(38,284745856294081232413839851546),(39,567608602161276513951392656056229189337105),(40,102815948431406),(41,76473708734155475748462706),(42,1139539913442164930),(43,708172734943687527151253585951),(44,32040223946949318993838107),(45,9298212976973017907401),(46,11879456814),(47,1067467472708444296),(48,8633913996093057916974),(49,1540345427676291094),(51,9187491964737058709648),(52,73753219811644692762083442),(53,12618117929805699014681),(54,12214255649),(55,1008911879311769633),(59,1823983689890258962),(61,1121520017038917792),(63,164713282907300581937537245383196120678425),(64,704545),(65,139104865837264),(66,981890276178485275),(67,1581239),(68,986393882181238830),(69,1013428126679048352),(70,128657893703713),(71,62481221061005004897964556338986418231),(72,4237569029563800474965969709925440927150850065),(73,70427825135873832827224209),(74,16979959863),(76,71031550103853450651754523),(77,9664471073),(78,247603725516224686323537100806),(79,58654213782778251633642296189116481565),(80,19109802627395240610011181250072821792),(81,10505725098022843752266862011004689251791003705370),(82,53337808894540999463727531619241926682),(83,8633913983998362730542),(84,475406758482079012549906882615),(85,14564114486),(86,139104865837281),(88,14362820694),(89,284753715345052498620337020950),(92,116561924391106),(93,1008889889078911009),(98,8633945524036879212590),(99,121510599082160),(102,1013415479542554655),(104,20771641865699894035115444214281109538),(105,1139516821147631786),(108,65892286903110273748820000),(115,309514329224093907508248395798),(116,581898011617301592982373523478),(118,138554169106493),(119,8670789457747272319022),(121,1139534415279964320),(123,71032730817071915744944174),(126,8264952087524081385505),(130,309514329630174497402702463008),(131,8302021240249378300102),(133,98968060436526),(135,968390481808998545),(136,515020838632221875045396643869),(137,139104865591496),(138,3166841946426044148029137236295895989476368410),(139,164715609056293214608402239853931062886425),(140,1418748788097122336),(141,16980582616),(142,5030619468536106860593798603276334),(143,15101075615),(144,62868754715842448650928157),(145,4564086917307666263687012819623968),(149,1058470171944607903),(153,100067370475566),(154,1013430325702303897),(155,517287686287241817771462964808039732551712),(156,12765583798203610259485),(165,1008897586801868846),(171,1121525514932600992),(174,15638069449),(175,1400672816600842272),(176,9298280538114791006402),(177,109412145684615),(179,100616656707630),(180,11806681854848652394528),(181,129205167022126),(182,100616522227758),(184,5608467799828595482657),(185,869282149592932502),(191,871584749765411248587496153120),(192,102815813951534),(194,539779639380968430153400311830),(195,343041848662203887345714254860955479695382),(196,4612095891077415190557),(197,87421443268753),(198,711652313672458273),(199,100066967732270),(200,8265105218154795892800),(201,864774701002792985),(203,129205569806382),(204,11879686190),(205,4766829272729370187430001906024479),(207,94905288935630121780789279),(208,123709286916290),(210,1008911880251293729),(218,8670987639222432776239),(220,873778601320824878),(225,252569993078376515249381892130),(226,8633913996092722167854),(227,203417369329699),(228,128657893220385),(229,9335156013512968044752),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,810745250309324830),(234,129205166882862),(235,873793445264703622),(236,873797843311214726),(237,435600478936107654096075691201383096385566),(239,101716235460654),(240,9002857887514409975854),(241,1062978719843835950),(242,557134680053386916845965181064),(243,98967590600750),(246,1843233),(247,93696215596118192817561625),(248,20771641890459601515178760084308377632),(249,22655773323458995543732522847959961026248321744928),(250,58639839069339032612814894),(251,111062889611310),(252,623987672086631186031477907488),(253,7158160946752423804974),(254,96767157788718),(255,1022575044854109921799393624090),(256,100066833784966),(257,111062486671406),(259,1053944579668107310),(260,7121294495597609680942),(262,259998238514953939953316651042),(263,56826809262115181792102282274938617926),(264,1013416031648391321),(265,846779545893888046),(266,106115020251182),(267,76473708734156024966963247),(268,1058470171944370223),(269,2765597333179180155368055130949331845732843552),(270,41875225666774144392830268248814780438),(271,139103993200809),(272,7084310919509421965345),(275,119859249930267),(278,100616723832878),(279,8301989708453507367081),(280,139103993200823),(281,1058470170803527726),(282,11610972206),(283,58639839069354975732744238),(284,139102583791803),(285,467997858884264295008499187759),(286,581900129672843482721797849134),(287,6936818037214422122542),(288,71031291804385585078034547),(289,1139547606466412574),(290,8265123232001669980187),(291,8634071641874849464520),(292,52174531574135881825906638357912756270),(293,9187487461129847054367),(294,93695994163116321102151711),(295,1103511113872875566),(296,7084346955458032042031),(298,777497377402035896648162828338),(300,114859537981668596111482906),(301,9187347845152077348910),(302,1139539913509134382),(303,106394143082156856221294624),(304,129207784005678),(305,123158188048417),(306,1058469619772219438),(307,11342503982),(308,66196584740194986375766131),(310,2398324453952576544793),(311,15838879790),(312,986391134677852206),(313,11437526296992653131825),(316,9187347846251588943918),(317,138555110015201),(319,8194885791725961331990504667365408),(320,6899906540716881657902),(321,118210050646062),(322,1058446528417554478),(323,8670834493743545450542),(324,309504657079788835163043348512),(326,41210611604507597074156980532410581022),(327,208915598712892),(331,1751958534264283146),(332,8670866033784344625198),(333,76473229051246218906304559),(334,139104932937830),(335,4543799549293510889592769497784342),(336,94018043199622),(337,626472621950125095036551847983),(338,1053962171787329582),(339,7158057363961128558638),(340,102816552149038),(341,130307765649454),(342,12550774830),(343,23021416385294900060731287759221440807959687061530),(345,123157584338977),(347,114361424543790),(349,1013431425616298014),(351,15570837649),(353,1139545409926479986),(354,824250549150687278),(355,7158178967747667476526),(356,11289920815357093109778),(358,9150566945894354174049),(360,102816485367922),(361,1008926169741352987),(362,129207314342035),(363,1967621539120206919593305221365786),(364,1117012562408857627),(365,129204831215662),(366,80273610948654),(367,14351814606019314769930),(368,819754100241612915),(369,1053944578527420462),(370,1053948428227444782),(372,71946777681972486200700469567958466566),(373,284754017687187867269845041178),(374,6369300612286909530330409959120922),(375,309521584070432314625576140826),(376,75263897281637281398374430),(377,515020839739211179697478524960),(379,86062899969516624201809365889015948418143135778086922),(381,6510963002542203947807878729392159),(383,2535548817784198423378719775211526),(384,124259512303663),(386,9335047917224225906864),(387,7084391982655930638369),(389,129205167063086),(393,70729023456000376361238574),(394,119853613015067),(395,15100731527),(396,1058448726903808046),(410,1013430876867494082),(413,626472621359793256983292190835),(414,136904298946777),(415,16616668454977670222599963511674191878),(416,12987070831177367224352),(418,1761394),(419,7158178974346951868550),(420,8265105217604838694970),(421,96768365748270),(422,139104865616077),(424,1121502422705283248),(425,9335169523211801641112),(429,1139547609419481246),(430,129207314694171),(439,64987621918987124745617555),(451,963203790936997240536834424849),(456,1117022462242324526),(460,554634920996343352894042071099),(462,15052993577442018517068),(468,14315123814493904920648),(472,5132063719016015047349634156937248),(473,940939013525403961419945697309),(479,80273610948655),(482,8301854571868054609943),(489,14429593735),(491,1008913531800780833),(493,1843395),(495,1121520016837673154),(497,32040223946946570214768650),(499,614084150370373081180427214890),(500,123158188458017),(504,1008889883777048600),(506,1013429226861772953),(508,9298280538113918468290),(510,2039922),(513,16980386013),(514,12886196257),(516,34760011924706101771321366),(525,15772000302),(526,120410080821402),(527,14832836816),(529,15771771019),(531,1908937),(532,9334921798840191492241),(534,309521583664748076135027572765),(535,963870935370252352),(537,1794253),(540,129207314784426),(542,1794187),(544,123158188392481),(545,1053962173263995018),(549,9187491972986416152736),(550,114855996206822390554787900),(559,11437526309087280939033),(560,1135035764528513196),(562,1414224295265525810),(573,121510599155912),(574,15101288653),(576,2535600816705977789725482202652727),(584,2332717292293651395036583345496090),(585,1121515617918664857),(597,124527033810825405953998873),(601,120410819158130),(603,15772287181),(605,120410684416114),(608,9335038905077705801922),(610,15772377233),(613,4612122915974116999197),(615,9298276029017134923869),(621,8080511661237051899962),(622,247613398103517339262421909510),(625,1139523418687242416),(626,27808651527870649867649046),(629,1013431426891784386),(634,106113543643271),(635,14228791490),(636,842273747646120104),(644,10551929453568162258970),(649,1139534415481421978),(650,138551351525437),(655,8043622688235273388190),(658,1121525514932789442),(659,963853891262005337),(660,104576695600647841765367834),(661,136904969920706),(664,1121502421899804825),(666,15704997946),(668,1058470171273207978),(671,240188176272891670371462545434),(676,8302025744948450189458),(678,98967590625448),(679,111610229211183),(682,8080637785666051260531),(701,1013430327245988043),(703,1013431426891710658),(704,1008889886596079703),(715,2535600816706162261665970299076633),(717,136355079798952),(718,9150593967491581558918),(724,1121498023584948377),(725,123708011520153),(730,36573585072016539659739153),(733,9187532510881493156044),(734,9335065929973467701393),(738,57124143319259579859337242),(747,1621353597059530792),(751,136355079848104),(753,871585958248666644077842006032),(759,1139547610694648002),(769,9298172442925493117073),(772,299616248522722925113529073690),(773,139103993348301),(774,15100747921),(776,1139534413803282585),(777,96722736381093845670412320),(782,12987052816778589241376),(784,98967926169768),(791,139103993290946),(797,1008923974476546137),(798,136903157686318),(799,68312389427989571186147442),(800,16644915320),(802,1121512869139595440),(803,1099002567986659442),(809,129207314825370),(812,123155503128607),(813,139104664330354),(815,134704470073458),(820,1044956624149086402),(822,616564265563687257995042103411),(823,136355885326525),(828,1499250),(830,136353804632179),(838,7674638256168789745799),(841,1135030815786533009),(842,106665514090529),(852,7158178972145177116786),(853,139103993036976),(855,129207314694298),(859,14228701378),(861,1751918947952836614),(863,1013430875457847449),(864,14315123789751604543522),(869,3514655),(870,3547451),(871,37782916774058281973399612),(873,15772377169),(874,16913350780),(886,3514653),(887,3547421),(888,3383583),(891,9150593972441799458873),(892,1859699),(896,4612122915974116933661),(897,11806461178467179749408),(898,1116998272919207993),(901,3219763),(902,1058466323519602882),(904,134705946779861),(906,1058448728715903022),(908,1139540462795399282),(909,9003029042994028437618),(913,3547447),(918,76471457997162163891142791),(919,3416379),(922,14020088512500852293692),(929,3547457),(933,9187532497134846009478),(934,80273610948710),(936,12618009843415447429145),(937,1837526379173314600),(944,9335169523759611019379),(946,1135035764528775371),(950,284745856257174233466464870422),(952,3514715),(959,9150553421901131235448),(962,1917155),(963,2040035),(968,123617277192009961460531234),(971,9334921798841869369497),(974,3416435),(975,3449203),(983,309514329630138468605683499040),(990,8043645190834743615543),(999,96723400680084068257685536),(1003,708172733762614003680923615263),(1007,9150593986731289845789),(1010,851280397144834163),(1016,1139547060267753587),(1017,842273747041992818),(1023,299613227610234533879222730786),(1026,74962403881174953736159346),(1029,6899902032168378056819),(1033,777502511240898437642916806682),(1038,4021867635813772754988),(1040,34712057819312087065533747433459632737751801389090),(1043,1008889886260535383),(1050,139103322202328),(1064,1666451723256750181),(1068,37783211994004011390222378),(1075,26297162157928485549760538),(1076,11806208973589243494429),(1080,1139540460647653546),(1082,1008886590141939808),(1088,14698545357),(1090,309521584070553915114050027549),(1094,14430060745),(1095,71334297747797115429912608),(1096,14351814606019314769937),(1098,136905037275306),(1100,309521584070535900715876286496),(1103,93997561539740223081283601),(1106,9335043403179238064309),(1112,9298167939876360110234),(1125,240187873635531824351873859613),(1137,138545310736445),(1144,941352381302824991),(1150,37783211917454912755327005),(1153,86441553801710807428620317),(1209,1654985),(1210,79171682689055),(1213,1117015863091576921),(1215,1292568831210160160),(1219,100617126207534),(1220,3449209),(1225,284755528881373903497283764246),(1226,309521583664748077784295014425),(1228,96718677800160054364004384),(1232,3383611),(1233,2892091),(1237,36574286084320138245832736),(1238,86871083106351),(1239,12482723887),(1243,14430060679),(1244,963870386419859479),(1247,3547423),(1249,1622097),(1251,86441553801713007995387935),(1253,1704007),(1255,10738720915),(1256,15637749806),(1257,87971601784967),(1259,981886984019689607),(1260,106393515870362343802937424),(1262,13624508557),(1265,11437526296992653131814),(1266,9298167939323516395550),(1268,1139547609620979900),(1270,1008911878036652093),(1274,309514328670813196232205615135),(1275,1135026961186775067),(1277,139103993348298),(1278,10671570977),(1281,13023964332520536506428),(1282,981886981737521210),(1283,15101264032),(1286,139103321940141),(1287,3514721),(1288,2892097),(1292,29319845686869884500394006),(1294,309521584070549411513952895005),(1295,3383643),(1296,29319845736440270149992480),(1298,2580767),(1309,15101149382),(1312,3383607),(1313,36574286084320138514333728),(1314,1950094376806252576),(1316,19647073926779507122053142),(1319,3449175),(1321,26599578080260235488083990),(1322,3383639),(1324,2547999),(1326,9150593984536427307062),(1327,869283248500162584),(1328,3416445),(1329,102815075917963),(1332,15705309280),(1335,990912328974688403),(1336,2535585955985303265378411156332566),(1340,9150598488137263218840),(1342,1843398),(1346,11437733493362508881970),(1347,10200932376),(1348,3416411),(1349,37783211994006760236449824),(1351,14430109897),(1352,12765664863547799822362),(1358,117661167575174),(1359,9298276034511874916520),(1361,981847947531182163),(1362,138542827675707),(1363,102261427019837),(1365,9150296712869919252510),(1367,9298140884736309698590),(1370,136355280978088),(1376,3087360039),(1378,138553499271261),(1380,11806208971939372072977),(1383,3383667),(1385,14430109831),(1388,83572547919905),(1389,37783211921949166198521888),(1390,1135037413930401964),(1391,7651246166),(1392,102816753819802),(1394,118210453299353),(1396,1558296054712647751),(1397,120409073909919),(1398,8671019173767552827526),(1401,12618009843414642122777),(1402,20771641845889226296923010266824966161),(1403,13872496542762679066649),(1404,9298275992726473170974),(1406,16710942806),(1407,8053899350),(1408,123155906691105),(1409,8053997654),(1411,14362951814),(1412,86868263968793),(1415,13959880839),(1417,128652659474566),(1423,1116976274834137143),(1424,118208171548817),(1425,990912328639144095),(1426,1622161),(1427,1715922041670549530),(1428,118208171557011),(1431,100615985512595),(1435,1053962170780434567),(1436,129207784136843),(1437,74961665682618988334882871),(1438,15772377286),(1441,139103993348266),(1447,34758831188952601950732314),(1448,139104597401820),(1450,9150449851754554531870),(1454,4612172457219889520669),(1457,14362566795),(1458,9298023807094487400602),(1462,990912328639144083),(1466,118208238706823),(1468,11585073225236054728730),(1469,16644808909),(1471,71334297747781722267123744),(1473,1646727),(1475,284754017687187866718277197846),(1479,86867928686625),(1481,15101296856),(1484,15772434637),(1485,1053944578527281198),(1486,91819892490375),(1491,12618090910408166268950),(1492,15101198496),(1493,120407194779795),(1498,1135035764528881872),(1500,118208171556999),(1502,1916956),(1505,15705260122),(1506,106115020226720),(1510,1843360),(1512,1135030815786868896),(1515,123705729695889),(1516,1121499673859096746),(1517,129207314809030),(1518,11812519982),(1521,119859250946183),(1534,134702725243050),(1539,12765709902292852490266),(1546,87421443293329),(1555,26599578080272879938953242),(1556,139103321997472),(1558,13960290439),(1562,37782916774043986778521632),(1565,1843402),(1575,15975443353523779272733),(1581,1925325),(1582,1540347076943732806),(1586,9335038907827223019674),(1587,11437373169657520209951),(1590,136355281240264),(1592,36573843362462369485094944),(1593,9335115465721481019580),(1595,1013424278388211872),(1596,4464548965583463874585),(1597,123709354016928),(1598,11408908334),(1604,65289890366482862352572564),(1605,129207046324394),(1607,100616052662407),(1615,4381495706021261461097490666356870),(1616,106394622720071898432667680),(1619,106115422855328),(1621,12765709898993713274909),(1622,139103993299125),(1625,29319845722916825407553565),(1630,36574286124867380379582496),(1631,37781330205425513064038426),(1632,123160135155913),(1635,15839338695),(1637,9298140900131283918875),(1640,114359880827019),(1641,129207784661197),(1642,1139535512979595432),(1643,12765561280206010277919),(1645,14020088509750865256508),(1647,102816485294234),(1648,15704965174),(1652,837738256677969978),(1657,11409694766),(1663,138550947881021),(1667,139104597278925),(1669,16643981359),(1670,120411087610010),(1672,136905037127888),(1673,11806479192865622130720),(1674,11806479192865622065184),(1679,10671538209),(1681,1414215499172503594),(1682,105563720712225),(1687,1860098252708995154),(1688,9150449852302700060736),(1693,15772377296),(1696,12214255663),(1698,4612095886679368613917),(1701,15100895371),(1702,120407194804371),(1707,73753145830951484157288512),(1708,128657491804298),(1713,123709823385745),(1715,16912449583),(1716,106114214731921),(1717,869298094323531929),(1720,1058470171273388209),(1727,136902151053472),(1731,102815948292142),(1734,7932964730244871307328),(1735,93465401024551),(1740,873796744135131270),(1741,64475265903537215234865257122017591328),(1746,195),(1751,123159328849936),(1752,129207784661162),(1754,11437499272096421175334),(1760,1008906378531954727),(1761,8264866511983328624656),(1762,8043496572600890507354),(1763,1053963823470960778),(1764,128107467563142),(1765,119311374540934),(1767,16712040649),(1768,129207784546474),(1771,1008911880251637793),(1773,15705047104),(1774,129207784399021),(1775,76170628652458287556067532),(1785,36574286124867380446691360),(1789,986399381686542483),(1791,102816753819818),(1796,8264857502583775559738),(1797,123705729687702),(1798,16711598166),(1805,123158188507169),(1812,138553297944777),(1819,129207717552326),(1820,15704768542),(1823,1139516821147680944),(1824,1139547610761617589),(1827,34760011924705551143452694),(1835,139104597401788),(1838,9150548930945954291766),(1839,1008923974476701785),(1842,1117015867252736089),(1843,8634085116382599127127),(1847,119857371111451),(1853,128657491828874),(1854,1135044010999939241),(1855,91819019944070),(1862,29319845686888028321480733),(1863,87421443252359),(1865,109413622153383),(1869,37783211921949165929889821),(1874,128106460790951),(1881,106115490054190),(1884,1053962173934551174),(1885,1053959973032525995),(1890,12987052816778924843040),(1893,129207382007955),(1894,15772377289),(1899,15772336267),(1900,846818694760842776950768074774),(1904,1058470171273412785),(1907,981871590588473482),(1908,103366643605651),(1909,114909770924184),(1914,9335169523210660626620),(1919,96723215973969593341706272),(1920,124806650757288),(1927,123709622403233),(1935,8154375214670621786270),(1936,11437499272096421175318),(1938,83572548182049),(1940,15571099824),(1941,1139513522210095258),(1949,8634089656273358880944),(1950,1916975),(1954,10552519497137359413270),(1955,12953460782),(1958,98967590600806),(1960,1116992771199459367),(1962,15570698385),(1964,11437373169657520111647),(1970,87421510426759),(1971,11806208974138932191257),(1972,15033172015),(1973,87971601784979),(1976,16711491729),(1979,15705227350),(1980,11409891374),(1981,11812552750),(1982,123708011438234),(1986,29319808829440772280672285),(1991,14698545291),(1992,9335061411529963667552),(1994,15772426459),(1995,792356585258722879859044245536),(1999,15772262570),(2007,10671538203),(2008,10670530583),(2009,393702715667657787947958591520),(2010,1654865),(2011,100067437764742),(2012,123709554942105),(2015,71331087865690260811218976),(2016,299610809352780439751368302624),(2020,119857371897991),(2021,7674750846159474008204),(2024,10603585566),(2025,79171347292193),(2026,113643491624268673533354039),(2033,9298212975316300472413),(2034,15839133841),(2037,12885426223),(2041,864777996719628321),(2049,36573585121568230725640221),(2050,869297544030847121),(2052,10604380207),(2055,128649370771547),(2064,12765664862997775466522),(2066,1135043453593067613),(2070,11879653422),(2075,1058470170803527819),(2076,1008926175781429306),(2081,7896044216647773003834),(2085,11141259310),(2089,9187577554574280925337),(2090,11409866798),(2092,1396146674501820438),(2094,1012665177679242374300435759121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577098 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf641e8b8f108d 0x39bc2af8383009d 0x186c13787cb1022 0x211401e87cf0e76) (w 0x210441d85e10c5e 0x181400e883d108e 0x74001884d10a6 0x8a42ff8858807b)) (q (w 0x1ce21d85fd0bea 0x279456d84810101 0x1cc42a8385108a 0xe1416086f915f2) (w 0xf441e883b10aa 0xc429830916aa 0x97c01b407d803a 0x344c3a08a0f068a))) (q (q (w 0x20f441d8b5510a6 0x375a05bc01d0006 0xc42380b7098a 0xd1442140b7803a) (w 0x32641e8385051a 0x174825868d0401 0x375c246861b0442 0x31e43f680c902fa)) (q (w 0x214c42380b713ca 0x20ec42a8385109a 0x1f400e8003107a 0x2f7201ec309007a) (w 0x4e440d40338066 0x4b41b587330ee2 0x363447282c102f6 0x18bc00e88c511ce)))) (q (q (q (w 0x3d47d7407d802a 0x40e402581c10a86 0x1814137801d119a 0x1ce450f80150c5e) (w 0x2d0c114807d0f9e 0x11c16d89fb0862 0xf437c82170cfa 0x3ec40ff40b78612)) (q (w 0x2dc16080c99e42 0xcb43e787391482 0x8a433e807d008e 0xb6c4fd84311686) (w 0xf437c82170612 0x236c1f38944816f 0x54317807d016e 0x8a44fd843105b6))) (q (q (w 0x1be410b867d1686 0x317203ec309007a 0x1ddc26083fb14aa 0x10ec12f8ecd167a) (w 0x21402740b78a0a 0x18743bc8d571036 0x231447388e50faa 0x13a065c5e1003a)) (q (w 0x24ac3ee882505a6 0x155c39d8fc1119e 0xdf45a880cb0e06 0x13dc2428c730cb6) (w 0x18bc137808308ea 0xdc00a86050bc2 0x32e184807d068a 0x3762828fbf0c39))))) (q (q (q (q (w 0xa1c07789d30175 0x3860be826f0177 0x68c1f882a71fa5 0x38406540f982fa) (w 0xc2401e8605003a 0x3a341148c7c8197 0x20bc23a88cb0fbe 0x543178083126e)) (q (w 0x251400e88f311b6 0x32c479894501f2 0x32e00a803d003a 0x32c070c01d1fd5) (w 0xdc06e8f68821b 0x181403e8309068a 0x1d04507832d0196 0x32c685810d0f9e))) (q (q (w 0x436246808280fb 0x74086861b00dd 0x97a037c07d0196 0x1454027407d941e) (w 0x30543ea881b010a 0x117c18787f901aa 0x239446286870b92 0x32e00e861b0112)) (q (w 0x21428a80910fa9 0x32c38281a71036 0x1c8c3668a611312 0x1e0c3bc877b0dde) (w 0xd1401b85051d8a 0x224472855d0152 0x1784184861b050e 0x23d447388ed007a)))) (q (q (q (w 0x21600e88c500de 0x2a943b68fb10c11 0x2374048c32d1062 0x1d0403e8ac48153) (w 0x20c455288691f82 0x2a41a28037065a 0xf4042806f11ba 0x35c4019407d8612)) (q (w 0x1abc69d8b3d09b6 0x7437c81f3119a 0x2062019cda50bc2 0xcc1a283490996) (w 0x1f401e8085065a 0x1cc66d89308067 0x1be4160864b011e 0x3f0412f8ac480e7))) (q (q (w 0x283c0398345006e 0x29045678a611312 0x1ce439d873d0e82 0x1f40198999070a) (w 0x214196806f0612 0x97c08289308067 0x186c0398adf0a0a 0x2b3c5308989141e)) (q (w 0x1cec39e87411482 0x26bc4cc83850e72 0xcb403780331ace 0x29541074033810a) (w 0x3f045218739099a 0x348a039c32d0e06 0x10ec35781f70452 0x12c0278dc280fb)))))) (q (q (q (q (q (w 0x17844128ac505a6 0x31c2025c92b119e 0x397c054c45f0b92 0xdc03e804b1006) (w 0x262430d808f068a 0x1cf452089a1159e 0x26641c287390e76 0x233c480893f128e)) (q (w 0xc24042832d0066 0xa1a019c06f007a 0x74476861b02fa 0xf5a025c033007a) (w 0x2e07c800b19e6 0x2c042c61b04c5 0x7401e80330096 0x5f415384408097))) (q (q (w 0x186c1f489010197 0x74019804b127e 0x4b41764033807a 0x1ce44d0817b068a) (w 0x23cc4b78385076e 0x164a025c2db0efe 0x1ccc3768a0f022a 0x20bc81282ed009a)) (q (w 0x220c581817b025a 0x1dfc4b7838512aa 0x2c01b804b05b6 0xf403788db128a) (w 0x7401988f30612 0x4b481282d68097 0xdc3bf804b02f6 0x1bc4b788db070a)))) (q (q (q (w 0x23cc4a2800b05b6 0x74184803d0066 0x207416c82588097 0x1a942098501089e) (w 0x24dc26787af0682 0x26845308a0f00fa 0xedc39c873b0e82 0xe1448989450bc2)) (q (w 0x273c08e40f992de 0x34ec08c807c820b 0x345482e839c822b 0x13c2c9873b08ee) (w 0x45449b82d9013e 0x409408281a70fce 0x25142f08309105e 0xe1448989551106))) (q (q (w 0x45416c410592de 0xc94082902505ae 0x12c07c8b1f0652 0x251401e83090016) (w 0x25bc46d83851226 0x7401988f300de 0x2e01989610c36 0x38a42ff8cc71c6d)) (q (w 0x2e4c2ab82bb0d4a 0xce42a884107ea 0xcc3f68aab0151 0x23c62d8345006e) (w 0x29045678a611312 0x266439c873b0e7a 0x2c0568855070a 0x2d5441e884d1076))))) (q (q (q (q (w 0xce184801d0006 0xcc01ec8410d29 0x2a019c01d0006 0x3ac705404b815a) (w 0x17fc6638c6c80df 0x2394218881b16ba 0x12240448c3b08e2 0x2a600e88c511ea)) (q (w 0x1cd407cc345006d 0x1fdc67f8a0500d6 0x29545308ba90356 0xa2c1dd87390e76) (w 0x11c469d82b707f6 0xcb418488dd0912 0x11c400d8036820b 0x2444078489068a))) (q (q (w 0x3514400401b8612 0x415403582290fd6 0xc241a28e93006e 0x23c18a409187f6) (w 0x10c4816809105de 0x30ec03e8471056e 0x290419683090912 0x1ce45678a551342)) (q (w 0x3694381873d1312 0x29545e681ab0036 0x41467f87030e72 0x2c019804b0152) (w 0x2dec38685848037 0x122450385a518f6 0x24c42b280268067 0x287c53088291a76)))) (q (q (q (w 0x266439c873b1342 0x235447689630912 0x74025801b0c36 0x6e00581ed0016) (w 0x10c449b8111105d 0x23cc244846f1a76 0x2c025896f03da 0x2e00d801d11b6)) (q (w 0x20f400e80990a11 0x16cc31b401b803a 0x6bc34940278b72 0x5430585ee8097) (w 0x23e339800a80fb 0x34ec23a8ce90b25 0x232402b86f10eee 0xdc005807d11ba))) (q (q (w 0x2ba427840918612 0x2663bb8a55143e 0x24446684a1053d 0xdc07286f9119e) (w 0x24641d808f0612 0x1bcc096872f1025 0x23d442a80570d5e 0xc8c689801a8153)) (q (w 0x268434b86cb0e72 0x34ec12a861f0e66 0xc2401b83ef0e22 0x540058c5b0e1a) (w 0x2e200dc43b0bea 0x8a4054801b1d9a 0x1be403e801d1b62 0x2c62d80910582))))))) (q (q (q (q (q (q (w 0x54184808f006e 0x332c25080a28037 0xb0442a89631272 0x239c53888e48147) (w 0x4164e185928153 0xdc07282c10309 0x28940cf41158612 0x2a408a8119938e)) (q (w 0xc2401b82c101ca 0x1ccc5078104822b 0x8a42d483651912 0x10c42ff86ce820b) (w 0xf8a08ec5fd0bee 0xd042c984450a06 0x51c3b88a0f0a7a 0x8a41b282eb0e66))) (q (q (w 0x21141c284a1023a 0x212441e8847155e 0x1f42f084c3022a 0xc2401b82c10df2) (w 0x20f407280a8822b 0x21bc49682fe8153 0x51409e82450042 0x13439c89e50282)) (q (w 0x2a41c28d15186a 0x102c6e7828b0bfe 0x28c08a80b90c8a 0x178400e80150036) (w 0x24416086f900fa 0x23c01b800b18b6 0x26e44c940158612 0x6e01b84ff0926)))) (q (q (q (w 0x186c18081f911d9 0x1f400e8091002a 0x80a00ac00b0df2 0x34ec58385f50c46) (w 0x23e21d812b0043 0x11c421884750a7d 0x4b45f18a9d160e 0x3d9407582dc8123)) (q (w 0x872048c09102f6 0xdc3fb904301b6 0x472054c8cf0612 0x14546e789730be2) (w 0x12842ae80a90122 0x7446788dd119a 0x1f400a808f05b6 0x2c33980370df2))) (q (q (w 0x27dc24840918612 0x24e425085151062 0x412054c01d128e 0x63c05785f11b9e) (w 0x5ec5f1815b160e 0x1ef42498dc5158a 0x239449583851f66 0x316c16d8da5003a)) (q (w 0x24405482c10836 0x23c1848673006e 0x2c37c807d002a 0x366c2228296820b) (w 0x14f42c98027038e 0x283c3cf87390f72 0x1cc44d081470ee2 0x8a41b282eb0e66))))) (q (q (q (q (w 0x157440d8385023a 0x209425081890bc2 0x2a408284a10312 0x19cc01b80910582) (w 0x540478309003a 0x5600586f900fa 0x17fc36684651129 0x10c429e86cf0ee6)) (q (w 0x2bfc76b8aa3036a 0x24c437c867f0ce6 0x235400e88ed070a 0x258c49882c10aba) (w 0x186c18088d5127e 0x2c37c807d002a 0x375a00ac00b07fa 0x4ca013c17d0176))) (q (q (w 0x214013809180ba 0x5600a801d0612 0x394250822709c9 0xdc2ab883b119a) (w 0x2e1a013c3090ce6 0x21641e88e501ca 0x1ccc07286cb1e89 0x39bc7148b790576)) (q (w 0x9c04280a3070a 0x17841848673006e 0x1224225817d0bde 0x316c1ef8b930aae) (w 0x2c00a8f9507b6 0x2c3c4eb4027803a 0x2143398a9c810b 0x3e5401384711c52)))) (q (q (q (w 0xf7c5c985ef0912 0x5400583db18b6 0x23b2013c00b07fa 0x26bc6b3861b01b2) (w 0x864005807d003a 0x55a051c0270df2 0x3ee2054c3db02fa 0x9d45a740bb8a5e)) (q (w 0xc54403804d0656 0x26bc05d861b11da 0x1f410c80a30a2a 0x2a4013801d0df2) (w 0x2c1fe800b002a 0x560d382a68017 0x372013c0891079 0x922026c7cf1422))) (q (q (w 0x1f674685931346 0x164a044c43b0aa9 0x6bc15140a39042 0xee2054c4891852) (w 0x1ce43bb87b90146 0xcac06d80b28147 0x2ee171817a8167 0x366005801d1bb5)) (q (w 0x3d54246809308e1 0x41600585348127 0x2c00e80031c71 0xb0452080c8822b) (w 0x21a45de40c9865a 0x190419680c90e72 0x454082800b01b2 0x42400880ca8193)))))) (q (q (q (q (q (w 0x2d4171802f1cfe 0x5f4023817902ee 0xc2400e81150192 0x7b406440118016) (w 0x188c38c40118022 0xa9474984710d6e 0x3aec7bd8f7920aa 0x25400583091b4a)) (q (w 0x3cf2008c011068a 0x2022008c0110016 0x319c06b80370a46 0x227c16083091e42) (w 0x1f8c29a801d1bb6 0x46c27f8f3d0122 0x2c14e861707fa 0x2ea05ac3090022))) (q (q (w 0x36d479081e901aa 0xa2c15b40c98016 0x1ce42ca83bb08ea 0x3243908a41141e) (w 0x376c04a80b50486 0x13fc29a8f3d003a 0x4400583fd0236 0x11fc68840b58612)) (q (w 0xcac40484930c1e 0x185c08d890b016a 0x746ed829d14d2 0x202205ac0110016) (w 0x14bc5e180370166 0x8c27f833d0a36 0x376c14e85350c2e 0x440058309003a)))) (q (q (q (w 0x8e00883fd016a 0x2c04686170539 0x1ea059c0230022 0x4405983db0806) (w 0x341a008c02302fa 0xada011c3ed0cd2 0xcb47d940b388ea 0x1b5400186411c72)) (q (w 0x14d400e8ddb0022 0x2b046da40b58016 0x1ce471c8a4113ea 0x1b5479e8d131f66) (w 0xb0400e8ddb0022 0x3832064c00b0a6a 0x345439c8a41049a 0x1c417b40cb8612))) (q (q (w 0xd941148d8e81b3 0x345406587391342 0x21ec4ae87e301b2 0xb041c28f3d129a) (w 0x8ac14982888197 0x29641c340d9870a 0x1b040e188910622 0x21dc4a487e101b2)) (q (w 0xb0479e80cb0c2e 0x2f0a065c329064a 0x3a940888b9b1f1e 0x11bc23884310eca) (w 0x2ef42b7807d08ea 0x14d418480c9129a 0x4436a801d1bb6 0x3aea03ec00b1e7a))))) (q (q (q (q (w 0x2e6c82a80f5046a 0x59205dc00b0176 0x1ccc09386ed0186 0xb5c5bc802b09fe) (w 0xc240bd812d038a 0x1d3205dc0bb0016 0x3ac583818f00ca 0x15bc05d80f501e2)) (q (w 0x1f430b8807177a 0xc8c19580cb1c72 0xe1405a80910192 0x29a46ed8f3d0a6a) (w 0x44184801d0daa 0x54403407d8016 0x68c04d89071fe6 0x7245348ddb0c2e))) (q (q (w 0x2c00e807d011a 0xc2408c8e0c802b 0x214032831280fb 0x1f471c846f054a) (w 0xc2405a81611786 0x376c1ed80110daa 0x14d41608f3d003a 0x7b400a800b0912)) (q (w 0x10cc1fc4015802a 0x126402e8c7680cb 0x171c2e9807280fb 0x3f047ea85050ad6) (w 0x5429d8345006e 0x1cf44c4827b14d2 0x266439d8a61051e 0xc71c806102fa)))) (q (q (q (w 0xe1432083091e7a 0x1b5400e8ddb0a6a 0x3e204dc00b0022 0x257404d8fe31d8a) (w 0x283c13d8a69002a 0x1840be89990e82 0xc2479e80031c72 0x746ed80110daa)) (q (w 0x26e00586410a6a 0x15ac20a89cb00e5 0x3f047ea850508ea 0x14ec1a280371942) (w 0x262413d8a69002a 0xa3c3a08a0f0e7a 0x5f44cc873b14c2 0x3cf40018e3900c2))) (q (q (w 0x14d41c286410612 0x4436a801d1bb6 0x1ce04d86170016 0x1cc5e183b31779) (w 0x268450f8a610136 0x5f44cc87390e76 0xc3208e3900c2 0x376c00886d50612)) (q (w 0x2c29a8f3d003a 0x1d4a005c01507fa 0x2f8c69840118f22 0x7400188e7004e) (w 0x7ec5d581b8802b 0x5e2013cda5087a 0x2d8c0bb4061850a 0x11c0be80a700e7)))))))) (q (q (q (q (q (q (q (w 0x20e433980028137 0x82053c00b003a 0x366a010c6f90876 0xbec35d8a1f0f72) (w 0x37c071807119ae 0x22cc0c384a10aba 0x216c05380b10042 0xe1404887d1116e)) (q (w 0xc62d85ef1186 0x22ac45488af1072 0xff400588b5003a 0x2c00e88390006) (w 0x3e5409088b28043 0x17bc46188a91156 0x316c4578489102e 0x8400e88390006))) (q (q (w 0x8600580390016 0x86010800b19c1 0x1de44088e6f009d 0x5fc422837d0aae) (w 0x181405b8ef5195a 0x74c5c188410bc2 0x9482587cb130e 0x2112027c853058a)) (q (w 0x21540f88cbf06ba 0x14141458229009e 0xb14058898720aa 0x1784010867b004a) (w 0x210441d883d10a6 0x13e00e80031066 0x38a2053c4890461 0x215409182bb1f2a)))) (q (q (q (w 0x13c4238489014e 0xc429883d1076 0x8433a8021003a 0x13e00e80031c72) (w 0x1bc43bb859514d1 0x8433a804e814f 0x3bd42e28014809f 0x1214114812d0516)) (q (w 0x2d0c0bd83910762 0xa1430280ad0106 0x13c6d286f90042 0x2d8c1668a688107) (w 0x9c33d82071d72 0x415205ac207015b 0x110c6a58cd1063e 0x2d42448c3b069a))) (q (q (w 0x840418207004e 0x86c46e4027809e 0x20e46d88cf119a 0x220c49b809f105d) (w 0x9416b859312aa 0x251c1cc892a813f 0x11d408840b5928a 0x27c4b78937105e)) (q (w 0x2b1400a80b5004a 0x7458384310a2a 0x2c4142817b025a 0x1be4027808f0106) (w 0x2f8c01080270bc2 0xa140bd86f9011e 0x8433d8021009e 0x2a741f78dde802b))))) (q (q (q (q (w 0x11c421b867b1b96 0x5424482651876 0x13c37c8021011e 0x9ec0564015804e) (w 0x840138015040e 0x19e40108675009e 0x9442340158042 0xfd40c640218566)) (q (w 0x122403e8a07096e 0x214c41e88410042 0xf2010c17d00c2 0x5403680210136) (w 0x19d400e80030016 0x56005801500da 0xe00e80031fa2 0x8600a800b1a81))) (q (q (w 0x201a013c0e10029 0x155c7dc8adb0672 0x192c179812309fe 0x19e40548963070a) (w 0x2584012893f0912 0x7430d88d5120e 0x9c0018021002a 0x2f8a013c0151e7a)) (q (w 0x2a9c1dc403d9f2a 0x1f843c182910e86 0x10bc23a848d1942 0x186c00380050cf6) (w 0x3fc0bd803d002a 0x1600180270042 0x9c0028d3b0109 0x1600a8f3d0006)))) (q (q (q (w 0x34c4012819d105d 0x21d407d8d1e802b 0x2f34013c17d191e 0xc76b8c8f002a) (w 0x1b4023817d003a 0x11ea01ec00b000a 0x30a42d2846f00b6 0x9c24483db140e)) (q (w 0xc6478073002a 0x5f4023806d007a 0xe005801d000a 0x82002c52b0bdd) (w 0x1fe2001c0030cea 0xa005cad90326 0xd1411c401586c2 0x10ec0fb401d8006))) (q (q (w 0x1be433c800302d6 0x86001843b0466 0xa013c1d50005 0xb3c001403d8596) (w 0x16e1688002809f 0xa030c39b0005 0x5ac001406d8742 0x1f6354800280e7)) (q (w 0xa041c1550005 0x544001408582a6 0x26e0a68002811f 0xa04fc3730005) (w 0xdd400140a98292 0x2c61bb8002815b 0xb2205ac37b0005 0x14400140b7802a)))))) (q (q (q (q (q (w 0x2ee0c0800280a3 0xa061c39f0005 0xe8c00140c986da 0x3661b880028197) (w 0xa06fc7970005 0x329c00140e197fa 0x3d65b6800281c7 0x382207fce3f0005)) (q (w 0x7840014105802a 0x4466c380028213 0xa08ace410005 0x37fc001411995c2) (w 0x48e0fa80028243 0xa095c4f90005 0x37ec00141338412 0x4ee79580028273))) (q (q (w 0xa09ec2130005 0x3e4400140d381a6 0x51678f80028283 0xa0a3d0050005) (w 0x8ec0014149846e 0x53e11e8002829b 0xa0a8c23f0005 0x40dc001415396ca)) (q (w 0x55e3f9800282ab 0xa0adc51f0005 0x2c8c00141658e2a 0x5fe575800282d7) (w 0xa0c0c8710005 0x78c0014185832e 0x62612e8002830f 0xa0c6c30b0005)))) (q (q (q (w 0x184c00141939dd2 0x65e1208002832b 0xa0cecbd90005 0x9c4001419f94de) (w 0x6be66a80028347 0xa0dac2790005 0x202c00141b98502 0x7166ee80028387)) (q (w 0xa0e9c63f0005 0xa6400141d5941a 0x78e127800283c3 0xa062c0c50005) (w 0xd400141ed8552 0x7c618c8002806b 0xa0f9c2390005 0x9a400141f599be))) (q (q (w 0x36006800283f3 0xa0fdc3070005 0xab400141ff858e 0x81e21480028407) (w 0xa104c2830005 0xb94001420f94c6 0x85e00a82f08427 0xa07bc0f70005)) (q (w 0x6440014219868e 0x86e00a82e88323 0xa10ec7d70005 0x5403f42218e5a) (w 0xe0cd8002802b 0x44403fcf7903cd 0x10c40fb419b83ea 0x1f425d81d283eb))))) (q (q (q (q (w 0x92c10b422783fe 0x8a633d8034842f 0x30c09989d108c1 0x8ae05882031e8e) (w 0x4c0cf902d0609 0x8c6101806d0cfa 0x14142ab819f1eed 0xcb4325889915b6)) (q (w 0x33846ed86410daa 0x1cc0ff822b0462 0x19f2115c0b106fa 0x280c36a423198ca) (w 0x11d42ab85930c82 0x101c25784710aa2 0x2e4118867d0467 0x8ac5c1841d086a))) (q (q (w 0x29a4058837d00e6 0x3d1c54f422b80e6 0x15bc1968e9a8463 0x1b545de8ddb0c96) (w 0x99c1188ce10c82 0xcec53482318406 0x80c1338b830012 0x36404282a1046b)) (q (w 0x8ae03980bb0456 0x13dc5c188810171 0x12ec25982a1046f 0x1e1411580bb03a6) (w 0x197c323423980e6 0x99c11b80090966 0x8e404282a10477 0x1e1405d82030456)))) (q (q (q (w 0x11a415b422b80e6 0x42c33e80c709fa 0x2fc027813901ea 0x32405d81ff1b32) (w 0x3b411940c78456 0x19f420e84350172 0x2e0c19d82151bb6 0x1cc00382e10192)) (q (w 0x29a4115809f018e 0x42c1a540c780e6 0x31c03e805b02a2 0x2ec115809f0192) (w 0x3260d78b42818f 0x16c076c10b1ef5 0x1b411881d881eb 0x214041820300fe))) (q (q (w 0x8453480c70336 0x2b411a81ce8217 0x66c04180850216 0x2c4a085c021018e) (w 0x2d40d180850476 0x3d40a8c7850406 0x31e06380210216 0x3d60c28cf31bad)) (q (w 0x185c0d2410b80e6 0x5f4085808d0426 0x372c238408d818e 0xd6c686823709ee) (w 0x272063c6730086 0x1a9410582570fde 0xee47b383b7051e 0x1e0c3bc874314c2))))))) (q (q (q (q (q (q (w 0x28642c9812f0262 0x376c5de86d50ade 0x26e471c8ce114d2 0xdf418181bf024a) (w 0x15bc0af409d85ce 0x33845de86d50622 0xbe453481271372 0xac04e80b10572)) (q (w 0x7a4100802f0032 0x11d43488bdd036a 0x39f431586290a9a 0x66c04886730406) (w 0x1c042c08e668033 0x29a46ed8bbd0daa 0x276181802f824e 0x27405882f9005d))) (q (q (w 0x11c46e48031005a 0x46433286970c4a 0xa2c7a3902d0c42 0xfcc6868add0032) (w 0x80c0cd80c700ca 0x2340108673006e 0x2ef407386d48033 0x4a44dc8e3914d2)) (q (w 0x1a3c348802b037e 0x7f45ee81b508ea 0x99c048862b0c52 0x14241cb897e8057) (w 0x33846ed8bbd0daa 0xa2c7a3802d9c72 0xfcc4f48add0056 0x80c06c82a1046e)))) (q (q (q (w 0x2340108673006e 0x64042812d087a 0xfec4e180a68057 0x13fc0558c270a12) (w 0xb4101824306b6 0xac7bd828b1e8e 0x19cc01b8019025a 0x375a00cc08d0042)) (q (w 0x2340488019042e 0x6e437c80f68033 0xae039816502ae 0x7640f8816d0641) (w 0x2b406483ad0242 0x2147bd81990256 0x1cc116802b0106 0x94534402b810e))) (q (q (w 0x19d4016c2290c82 0x2f7200cc0190056 0x4b4013402b966e 0x18140c0807e805f) (w 0x15ac068406580e6 0x29844c4869f0d06 0x1cec39e83950726 0x192c19681951516)) (q (w 0x21bc498893911ca 0xbc2a1408d9166 0x287c562802f8862 0x23d419681950e72) (w 0x1ee450f802e813b 0xbe325855d0d3e 0x234017809d1185 0x17dc2fe85ff030a))))) (q (q (q (q (w 0x3410180650df2 0xc07c402f80e6 0x614472832d011b 0xabc47a409d9166) (w 0x87437887770682 0x6141a280370a0a 0x66c096820300ca 0x1cc006802f013a)) (q (w 0x7d460340c98032 0xdc7628777143e 0x324461855d068a 0xbc0cd812d013a) (w 0x3400c820300ca 0x322c01b402f80e6 0x283c6038ec50862 0x76c39c8741143e))) (q (q (w 0x4b40c28b55107a 0x211455788550336 0x1cc006802f1072 0xbe00c820300ca) (w 0x384350837d0339 0x1ef424986970c92 0x24e447280030646 0x298403988950bfe)) (q (w 0x1aea001c21d0de6 0x15741d4896307fe 0x14f409f81430a06 0x40845d381c709e2) (w 0x293c42880030942 0x1bcc37a8a890f3a 0x10c433980e5043a 0xe03987870bfa)))) (q (q (q (w 0x1fd404ec1e320a5 0x28841be8507033a 0x230c250855d023a 0xdc1fe88b30156) (w 0x1e1c2fe84310ce6 0x2743f640c980e6 0x28841be8507033a 0x2154250801b023a)) (q (w 0x3240018845155e 0xdc1558431030a 0x1e1c33988950bfa 0x1cc7cf802f07fa) (w 0xe00c820300ca 0x1a0c2b185610ffd 0xe4c53089890d3e 0x2a2c39d873d072a))) (q (q (w 0x61437b88e7032a 0x1be42fb864b0bfe 0x1944a38873127e 0x1cc006892b0406) (w 0x1bdc04688e68037 0x6e45a801b030a 0x158420783ff09b9 0x13c409f81430ac6)) (q (w 0x293c810853d1db2 0x128437986f51512 0xdc21880e5043a 0xff43c386730bfa) (w 0x21cc49589470036 0x22d4423893f1276 0x80c03280730006 0xe03980f50032)))))) (q (q (q (q (q (w 0x84c07f80df0379 0x6e00182031e8e 0x1c8c05882b904e5 0x7c038833e805f) (w 0xbc096816f177a 0x21ec4a687e3052a 0x26fc04b825306fa 0xbe3918272803f)) (q (w 0x4b403882df02dd 0xae415e80c10d82 0x1f840678295005e 0x185c43b8949100e) (w 0xdf40c98253003e 0x35c82c401f937e 0x7e1968723003e 0x49c404861712f5))) (q (q (w 0x1a0c32486b309c2 0x17442cd8223044a 0x11d427f85110c5a 0xbe80785930b22) (w 0x12c400f87830f66 0x7fc44681930172 0xa2c271802b0886 0xcb438183bb06fa)) (q (w 0x40b40598592803f 0x1b45de854d0abe 0xbc05c40718406 0x7fc2218193111a) (w 0x164a017c02b09c6 0x44c2ab84431f6a 0x40b42a68e7b114a 0x26245078071005e)))) (q (q (q (w 0xcb400f873d0e82 0x80c04881ed1bb6 0x7e3208bc30cfa 0x4152017c06d00fd) (w 0xbc05682b9150a 0xcb40b487391482 0x80c00f800d1bb6 0x6c00c8e3919c2)) (q (w 0x2ef200dc0030122 0x38e45e186412006 0x6c1a2803719c2 0x2ef200dc0030032) (w 0x11d40538bc31206 0x1a3c01180370b76 0x19cc27f80ab0d16 0x29a200fc2430236))) (q (q (w 0x80c00c801f0036 0x2904542401b8006 0x2b439c82b920aa 0x2ef200fc32d02d2) (w 0x3142ae8ddb110a 0x6c3208bc30daa 0xc67080190006 0x14141a28f76805f)) (q (w 0x2ef2046c64100e3 0x376c038832d0996 0x19045e186d5018a 0xbc00d80030032) (w 0x3aca017c00319c2 0x3d1c73e825b0266 0x276569818e80e3 0xdc07284a10131))))) (q (q (q (q (w 0x157467083fd0ce6 0x39472340999786 0xfec2188673006e 0x33840f68d5908de) (w 0x164c23a8bc30aba 0x1b542ae83fd0132 0x6c0178e391786 0xc53480190006)) (q (w 0x5f41098dd68037 0xe00180910036 0x1cc11480250019 0x474250891a8037) (w 0x6244a38ac50cf6 0x98410c80ad06fa 0x1be403980030452 0xc00d80191256))) (q (q (w 0x190200cc0030cf2 0xb2017c229004a 0xc33a80030032 0x4c065813c8007) (w 0xc104867c8033 0x35640b18eb8805b 0x79a04cc20903da 0x74c02d807d04ce)) (q (w 0x10f40bd8111002e 0xb404780270f0a 0x80c03240a78006 0x6142a1803e8157) (w 0x7dc21880ab158a 0x27643bb8a1f00e6 0x29c10480370a0a 0x9c7bd828b025a)))) (q (q (q (w 0x63c0f88179001a 0x784238847500e6 0x64201fc00305b6 0x7e34c8141003e) (w 0xef43a187730a85 0x2b140c289ed11ce 0x24ac59d801f128e 0x10c40f88179007e)) (q (w 0x340fb818f1ef2 0x4b401c80a70412 0xc0138f7b0516 0x116c35a400d80e6) (w 0x82423782470886 0x188c639401f9cf6 0x3ae40158e7b003e 0x1c046ed401f8412))) (q (q (w 0x2ef404686d51e8e 0x36400f802b0516 0x82475c803102f6 0x340f682a51ab2) (w 0x29a4001802d014e 0x7ec082400d801a 0x2640f880ee805b 0x5f4053803982f2)) (q (w 0xba006c003001a 0x9c534401b8036 0xc114801b020a 0x3edc3a5400d801a) (w 0x3534048814b0382 0x5dc21e800d05ba 0x6e001808f0042 0x6c5ce8f650295))))))))) (q (q (q (q (q (q (q (q (w 0x6e001808f02ee 0x9c6ac80311d71 0xbe10481ed02f6 0x14e201fc01b0006) (w 0xff40c680730df2 0x7a046c1e108e2 0x291204cc0030136 0x14a46ed8773072e)) (q (w 0x2f0c36a8bbd1e8e 0xff41458209006e 0xa9401580d90132 0x4b400d800d011a) (w 0xfc04d80a905ba 0x6c01c402b8006 0xe001802b02fa 0xe00186750019))) (q (q (w 0x67c2758a8f0afd 0x63c0ff867d0006 0x41c2758550801b 0x10742bd840708e2) (w 0x36001800d0cfa 0x6e0d08c2d0171 0xae2b884b30aa1 0x1e14113847d0035)) (q (w 0xac21e80210336 0xcd2006c00d0006 0x84200dc7f10806 0xbd41e4402b80c2) (w 0x19f201cc7e505c2 0x9c13d80030036 0x16c09d403f8006 0x3ca42ee8f3a811b)))) (q (q (q (w 0x34046854d205a 0xc1a2805100e6 0xc039827b007e 0x6c13d403f8336) (w 0x1cc001867d0037 0x122404e867c811b 0x112046c08d0006 0xfd40f28b931c52)) (q (w 0x3f240198ee70376 0x16c09080ad0606 0x3dec7a3807f205a 0x80c0328f9f0122) (w 0xfc00180730042 0x7fa022c1ed011a 0x27c02880850476 0x4240e58cc680cb))) (q (q (w 0x3f240ac83f5153a 0x74614834d0376 0x9ec00183450912 0x244244806508e2) (w 0x23401f800301b2 0x196022878503da 0x201438d80bd0a91 0x1fc02d80e102a2)) (q (w 0x1e140328203068a 0x23401f8003008a 0x16941fa81ba807f 0x61c2a586230b42) (w 0x1747a384390bfa 0x1c2022c0731ef6 0xfc03980510086 0x31c0b0403b8076))))) (q (q (q (q (w 0x10e001803f0042 0x1140b0833d1069 0x1be4001803f0086 0x1a3c34580228087) (w 0xc01f811b07be 0x91c2138bb48047 0x3c3c3478764808b 0x1224022807b1726)) (q (w 0x2e4c6e3846e808b 0x6ec03d40518912 0x14bc1ef846f08b2 0x7b4021803b00a2) (w 0xc244803f0122 0x51417e815a8077 0xaac5c984df0d2e 0x37440c385251bbe))) (q (q (w 0x18f401d80730bfa 0x1be4001803f0912 0xff401182030086 0x23c0064023807e) (w 0x78453e400d8046 0x36400f827a8077 0x7b4017803b054a 0x3600680230006)) (q (w 0xea01fc1ab02ed 0xee001802305b6 0x48c1d681190cd9 0x15fc2388b0f0842) (w 0x4440b5851309d6 0x5ec1fe8f7d002e 0x8c0018177005e 0x7c0224017801a)))) (q (q (q (w 0xc10482a501b2 0xec011808f0136 0xc82006c017001a 0x3b9c0ad816703be) (w 0x5e03980ad00da 0x2bc0908e29193d 0x3b9c0ac815b0b42 0x7e24483f50c1a)) (q (w 0x7c67981bb0065 0x2b41358017045a 0x37441308219029e 0x19e437c8675030e) (w 0xc13280870042 0x8ba00bc073001a 0x1b400c84b5205a 0x11f40ff827b0a26))) (q (q (w 0x10f40a48219016a 0x66001800d0452 0x3433c801b0005 0x3411480bb1d72) (w 0x66409580b48037 0x6c116859b0c5a 0xc244800d0032 0x7e33a800c8033)) (q (w 0x3b2010c0170032 0x8a40ff4023807a 0x6c0068021010a 0x3c589401b802e) (w 0x884056806d0026 0x8b400b827b03aa 0x8c00680030036 0x1d32007c00d0036)))))) (q (q (q (q (q (w 0x3a009c0850106 0x99416e400f803e 0x3ae200bc0a90136 0x26c04782090452) (w 0x6601380188037 0xc00c80170035 0x3433a800f001a 0x18140c08f008007)) (q (w 0x12344d6400d9686 0x2d0c2a6821f0c36 0x3cf400186f9038a 0x3dc43f0400f8006) (w 0x667a6801780ea 0x3f940ad822500bd 0x1f843578f55091a 0x3d34158800300ea))) (q (q (w 0x1be40e280030c36 0x4200dc0031fa2 0x1c0c34186850832 0x4619687390f52) (w 0x7e087836f0e99 0x354403842307a6 0x9b43f082b9006e 0x1d44f18f59061e)) (q (w 0x44520827d04ee 0x3d34325832d040a 0x25244b0896311da 0xc30d8b9910ee) (w 0x6c37c81c5001e 0xc6a080031fa2 0xa007c0031e7a 0x12342f140118c36)))) (q (q (q (w 0x6200dc4750912 0x3c0e280030022 0x3cf40018fd10df2 0x60c414400f8006) (w 0x35fc33e401991da 0x7140088f4d0032 0x3c023817d0df2 0xc7e880031e7a)) (q (w 0xe415a9008801f 0xc03080b1009e 0x15747234019801e 0x11bc49f83fb0862) (w 0x24c4246860d08e2 0x39403a86af0fc2 0xc136880715fa 0x2134001827d12c6))) (q (q (w 0xa010c01911da 0x452010c02104ee 0x8600780210c0a 0xdc2118ad3003d) (w 0x6c40382b901aa 0x278c1878f590fc2 0x9f403a86af04da 0x1ce45208003109a)) (q (w 0xcb41dd8741141e 0x844b086f91732 0xc13b801911da 0x192424b888e8037) (w 0x1aac72b8ef504a2 0x6c0368b430c0a 0x23b40108961065a 0x3c0ee86f90006))))) (q (q (q (q (w 0x66001861b0032 0x350200dc06106a1 0x1ada00cc0030032 0xad400d401f998e) (w 0xc00c8f3c8043 0x18408c83ca8033 0x3c00c817d0d2a 0x10ec7708d3a801f)) (q (w 0x2a8c65588288033 0x6c54480191262 0x139c284867d0de6 0x3baa00dc12d0df2) (w 0x34ec5e283c9069e 0xd0200cc0610032 0x1bcc530855d026e 0x31b2011c6f10eee))) (q (q (w 0x155c714869f0bfe 0x8c49f83350912 0x25242f086f314c2 0x8e498867312c6) (w 0x1d406b8a5f0fc1 0x8e001802302de 0xd3c2ae897b1be5 0x22c1e5893f0646)) (q (w 0x192c00c89310046 0x6c01b8aff0ce6 0x1be442689631732 0x186c030800f025a) (w 0x5742ef40198006 0x1f4415f8021091a 0xc00c883900ea 0x3bac69d401983ba)))) (q (q (q (w 0xf341e4802306aa 0x5c4b082b1025a 0x2c9a00dc003109a 0x10c4498844d0aca) (w 0x17f46d888290bfe 0x6c1be80d90bee 0x5c33e89610c96 0x22ec4268f4d12c6)) (q (w 0x714007812d0006 0x186c37c80191732 0x2a8c43340198006 0x1dc052827e8037) (w 0x1d3404b882911c6 0xfec00d803707a6 0x123469d84711262 0x178417380750fc2))) (q (q (w 0x252443b86f91672 0xc00c88ed12c6 0x20a200dc00f025a 0x34ec4988277143a) (w 0x5c3f08961091a 0x23b400d8f4d00ea 0x1be40e2801912c6 0x3f44001861b0006)) (q (w 0x5e0018d410006 0x116426f801f0171 0x27ec06c86b50d62 0x6637c8b430c0a) (w 0x3a00dc1b3040d 0xa007c0170032 0x14c454f40179a82 0x6cc15a802901c6))))))) (q (q (q (q (q (q (w 0xc0078f3c803f 0x40943698592801f 0x1864000402181d2 0x8e33a800e8003) (w 0x3a013c43f02a9 0x5340a940298cf6 0x1c3416a88350272 0x21c001843b0026)) (q (w 0x192c47e88288027 0x24c4551805512c6 0x8643a6893f0026 0x3b5c4908b99004a) (w 0x21c37c896111da 0xd4001861b0046 0xc79e800f0052 0x4e7e88002801f))) (q (q (w 0x51c07e400f801e 0x35a45e2817d1602 0x5f45808659056a 0x9670d800e8047) (w 0x3c01280cd1a49 0x945e68022804b 0xc7e8800f02fa 0x8e0e681c2801f)) (q (w 0x3c012c1971652 0x5f40bb800e8053 0x3c0cb8022805f 0x3ec76b859c8047) (w 0x5ec00786750206 0xa479e4039801e 0x1642c940298006 0x1433e403b8a7a)))) (q (q (q (w 0x283c01d8a90807b 0xee439c8741143e 0x62c3f088e30522 0x2842818501104e) (w 0x24fc01e89630aba 0x252443b88ed1546 0x3c01186af1262 0xdc00186190c36)) (q (w 0xe40018f3d0052 0x702014c0031e7a 0x5dc0788031164a 0xa6007802902f6) (w 0x3c054809b0e99 0x2bfc44289628063 0x139c33d80191176 0x28c62740399052))) (q (q (w 0x238c2818773143e 0x22ec0508a9112c6 0xe401a8921007a 0x2e642af80b90986) (w 0x21dc476893f1052 0x4b437c89311292 0xa40188b83011e 0x3c001861b0c32)) (q (w 0xb2014c0031e7a 0x27f422083e91d1e 0x2dd2014c00f0052 0x21c012402d835a) (w 0x960078bb90052 0xa401280010005 0x7442a785fc804b 0x26c0018039839a))))) (q (q (q (q (w 0x1d8201dc00f0152 0xf606180d30be2 0x258c4b08597100d 0x2b1430d8041127e) (w 0x1240ee82e1007a 0x2b944db847108ea 0xec0808407005a 0xa404380030ce6)) (q (w 0x3c012808f0152 0x9601480030002 0x10ec45886f919a5 0x3ac0b9402d83e6) (w 0x24fc41380a08077 0xf630d893110ee 0x8c0168ac50076 0x9401b81f30006))) (q (q (w 0x3c01485e1010e 0x3c4562803c805b 0xb4003817b0112 0x7cc00780030bc2) (w 0xa40438025006e 0x1e01480030002 0x1c001861b0061 0x24c443b80a0805b)) (q (w 0x178404380370c76 0x7cc562861b127e 0x23c01684f50002 0x3c0018025000e) (w 0x9601780078052 0x2a404d81710209 0xbe2468f24805b 0x24ac204861b0c75)))) (q (q (q (w 0x5e406a8b0f005e 0x4b4040817d005a 0x11c0f9808f158a 0x3c0148007004a) (w 0x274c01c40298006 0x26c0be80030052 0x1c00780250152 0x1e00180070392)) (q (w 0x9610c81cd0169 0x19b2014cb29001d 0x19f45ed81191b92 0x7e4275817502a6) (w 0x10ec76582d5017e 0x8c003800f0ca6 0xc00282a2805b 0x11ba002c0070912))) (q (q (w 0x2b242b287391a5e 0x1f8440389630656 0x23b449888291546 0x122401b80031176) (w 0xb4017c005000e 0xc014861b000a 0x8c007800717ae 0x8e37c8026800b)) (q (w 0x140118b2f0049 0x3cf40014005801e 0x5ea002c0050047 0x1c0078005062e) (w 0x3c01f8006800b 0x3df40074005800a 0x27f40024025800e 0x2b2002c00f004a)))))) (q (q (q (q (q (w 0x75c0e681d9075a 0x2a404d81cf004b 0x12013c00f000a 0x107a00cc0230032) (w 0xba014cd630916 0xc33986750c36 0x23c00c804b0016 0x8c0078005000e)) (q (w 0x2e0078007023e 0x11c420380350cf9 0x12240058019004e 0x22c53c4027800e) (w 0x640d88bd10016 0x140478007004e 0x274c1df400b801e 0x26c054800b0356))) (q (q (w 0xc0078007000a 0x942003c345000b 0x2540068ab50b7a 0xc302805306a6) (w 0x141fe400b800a 0x211c0268852801b 0xa007c6051072 0x9f452440199fd6)) (q (w 0x3994529402784ee 0x2cf461d812d07f6 0x1433c80370d5e 0x35c013402d8876) (w 0xc30d88bb100e 0x4c00286790032 0x23c35740279a4a 0x1f9c1488a48805f)))) (q (q (q (w 0x7bc65040319ea2 0x1d0423a8a41141e 0xc43e78b7f0e72 0xc601b860501b6) (w 0xc4406804d1005 0x2c30280371cca 0x9c0018345021a 0x1433c800d0e0a)) (q (w 0x16d445a400b8032 0x1f445bf84750912 0xd1472e810d0c0a 0xc00587f51182) (w 0x1433c800d0e0a 0x2e0018f3d0032 0x3bfa018cd0b0005 0x104432a8743041a))) (q (q (w 0xd0408b8cbd0f06 0x258c498855d132a 0x142c002800310ee 0x28ec3248068806b) (w 0xae41fd849b1356 0xc3403584ed04ea 0x12ac5208a5508be 0xd449f848916fe)) (q (w 0xc06d850b0c36 0x9c003802f006e 0x1c1400c800b0062 0x2a1c0028679001a) (w 0x19e40018d410006 0x2e0018f3d000a 0x5f4079802915b1 0xa600583e90032))))) (q (q (q (q (w 0x2c0be817f004d 0x640258ad88063 0xa4013800b07d2 0x1400e400b8062) (w 0x1bc43bb8020803b 0x21c4dc802c8043 0x52013c00d0016 0x24fc49883311f0a)) (q (w 0x201c4a4887712c2 0xdc73280270c36 0x21c0068003000e 0x560018f3d0016) (w 0xd1401b876900c5 0x9e2448087000a 0x9c391827d08bd 0xc40389610a4e))) (q (q (w 0xd1401b83c5001a 0x2c0438005002a 0x35040018fd10022 0x5600580870006) (w 0x1c2c3c54027805e 0x195420885d7016e 0x10b4251830d03d6 0x2bcc198845f15ee)) (q (w 0x29544c480db0ea2 0x20a44b189310e46 0x1ddc3bd880712c2 0x2b142c8861b0f06) (w 0xdc7328f69004e 0xc006800703e6 0x40058005010e 0xca000c00b0006)))) (q (q (q (w 0x1c00581b103e6 0x479e8027801a 0x21c00b80150006 0x2c2440340018016) (w 0x24a00ac0010022 0x4023817d056a 0x3c947b4400b8016 0x9c00080030016)) (q (w 0x60018f3d002a 0x2e072802100ad 0x2c03a8daf08dd 0xdc21d862f0006) (w 0x560068013000e 0x5441c88f108dd 0x1433c80030876 0x86008893e802b))) (q (q (w 0x9e03a810d0fcd 0x283c7ac80dd1b81 0x1f3c39c87411482 0x1ad2014c605065a) (w 0x32cc1be8ef51982 0x22d430288170abe 0x340038a5d1166 0xa447f287d0805b)) (q (w 0x9c014802d0516 0xc00c8007006e 0x9e00680150c0a 0x2d540078007006d) (w 0x3e0068027107a 0x1e0c03c827d0435 0x24c44b185050682 0x3940088961127e)))))))) (q (q (q (q (w 0xdc6a080050006 0x3c00a8003000e 0x1433c8013001a 0x18340088974801b) (w 0x3f4400680010006 0x3601184050006 0x2a740eb89dd1f95 0x2c94246820f160e)) (q (w 0x69c747818b1642 0xa6a007c00d0002 0x140018b510586 0x283c30d8ca08027) (w 0x11d47f58f970e82 0x330477a8c6d06fa 0xc31786050026 0x141a283fd001e))) (q (q (w 0x2bd2009c0031e7a 0x258c3f089310a0a 0x186c45d8961127e 0x640038037005e) (w 0x34002800307fa 0xc79e8013001e 0x2003c00f0882 0x3e00680070c22)) (q (w 0x274c107807d0049 0x6ac0378005001e 0x19e4000800d000e 0x3600e8007800a) (w 0x1c00080611ad5 0x6cc6b481470012 0xafc5768001000e 0x34000801f091a)))) (q (q (q (w 0x260028007068a 0x3e0038087002d 0x34001800b1e79 0x141a2803707fa) (w 0x3f44003800f010e 0x840048b010006 0x24c480188288013 0x84007801112c2)) (q (w 0x21c1fe8345006e 0x3f440048005000e 0x83c1df40098006 0x240d484f51ed6) (w 0xe00380010006 0x260038001026a 0x6dc2d580e302b5 0x400380030056))) (q (q (w 0x6c301400b8012 0x1c00580010006 0x19bc38d40098012 0x7340e880ad016a) (w 0x1afc27a820f00fa 0x2c037800900ce 0x40038003036e 0xda5000a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h78 h95 h103 h115 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577098 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z967 u115 115),(R Z1769 u39 39),Z2773⟩,⟨⟨(R u7 Z357 7),Z4012,(R u7 Z357 7),(R u7 Z357 7)⟩,(R (R Z1177 u95 95) u119 119),(R u103 Z2041 103),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z556,Z4086,Z556,Z556⟩,(R u82 Z1329 82),Z2224,Z3493⟩,⟨Z779,Z1502,(R Z2378 u78 78),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3950 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1010 82),(R u98 Z1828 98),(R u120 Z2898 120)⟩,⟨⟨(R u1 Z417 1),Z4029,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1215 120),Z2076,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z612,(R Z4118 u115 115),Z612,Z612⟩,(R Z1388 u95 95),Z2258,Z3578⟩,⟨Z795,Z1533,(R (R Z2482 u111 111) u128 128),Z3840⟩⟩,⟨⟨⟨Z185,Z3968,Z185,Z185⟩,Z1069,Z1898,(R u123 Z2942 123)⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,Z1248,Z2116,Z3323⟩,⟨⟨Z632,Z4136,Z632,Z632⟩,Z1421,(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨(R Z829 u78 78),Z1644,(R u98 (R u82 Z2587 82) 98),Z3878⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3986,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),(R u98 Z1943 98),Z3003⟩,⟨⟨Z529,Z4066,Z529,Z529⟩,Z1285,(R u98 Z2161 98),Z3432⟩,⟨⟨Z692,(R Z4156 u115 115),Z692,Z692⟩,Z1447,Z2335,Z3716⟩,⟨(R u82 Z910 82),(R u98 (R u65 Z1695 65) 98),Z2700,(R Z3912 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),(R Z1796 u115 115),(R u120 Z2783 120)⟩,⟨⟨Z399,Z4016,Z399,Z399⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u120 (R u103 Z2045 103) 120),(R u123 Z3099 123)⟩,⟨⟨Z562,Z4093,Z562,Z562⟩,Z1341,Z2231,Z3510⟩,⟨Z783,Z1507,Z2435,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3955 u78 78) u115 115),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,(R u98 Z1838 98),(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4034,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1222,Z2086,Z3221⟩,⟨⟨Z616,Z4123,Z616,Z616⟩,Z1399,Z2265,Z3586⟩,⟨Z809,(R Z1547 u78 78),(R Z2487 u128 128),Z3858⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3973,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1074,(R u34 Z1911 34),Z2965⟩,⟨⟨(R Z483 u2 2),Z4052,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1260,(R u34 Z2125 34),Z3333⟩,⟨⟨Z656,(R Z4141 u115 115),Z656,Z656⟩,Z1426,Z2309,Z3633⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1654 u95 95) u128 128),(R u55 Z2601 55),(R Z3896 u78 78)⟩⟩,⟨⟨⟨Z261,Z3992,Z261,Z261⟩,(R u82 Z1119 82),(R u103 Z1985 103),Z3013⟩,⟨⟨Z536,Z4071,Z536,Z536⟩,(R u18 Z1290 18),(R (R Z2191 u47 47) u59 59),Z3451⟩,⟨⟨Z697,Z4161,Z697,Z697⟩,(R (R Z1471 u31 31) u61 61),Z2342,Z3724⟩,⟨Z917,(R u98 Z1731 98),Z2706,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3940 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,Z995,(R u34 Z1802 34),(R u120 Z2794 120)⟩,⟨⟨(R Z403 u71 71),Z4020,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1190,Z2052,(R u123 Z3106 123)⟩,⟨⟨Z575,Z4099,Z575,Z575⟩,(R (R Z1367 u31 31) u59 59),Z2242,Z3546⟩,⟨Z787,Z1512,(R (R Z2458 u47 47) u64 64),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3960 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1046,Z1852,Z2912⟩,⟨⟨(R u65 Z440 65),Z4039,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1226 120),Z2094,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z620,(R Z4127 u115 115),Z620,Z620⟩,Z1404,Z2269,Z3593⟩,⟨Z813,Z1617,(R Z2538 u115 115),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3978,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1083 18),(R u34 Z1918 34),Z2972⟩,⟨⟨Z501,Z4057,Z501,Z501⟩,Z1268,(R u34 Z2137 34),Z3384⟩,⟨⟨Z660,Z4147,Z660,Z660⟩,Z1433,(R (R Z2325 u111 111) u125 125),Z3651⟩,⟨(R u82 (R u65 Z866 65) 82),Z1659,Z2647,Z3901⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3998,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u55 Z1133 55),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z543,Z4076,Z543,Z543⟩,(R u18 Z1303 18),(R (R Z2196 u47 47) u59 59),Z3460⟩,⟨Z751,Z1481,Z2356,Z3739⟩,⟨Z937,(R u98 Z1737 98),Z2736,Z3921⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3945 u78 78),Z88,Z88⟩,(R u82 Z1000 82),(R u34 Z1813 34),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u1 Z408 1),Z4025,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1210,(R u120 Z2057 120),Z3177⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,Z1381,Z2254,Z3560⟩,⟨Z791,Z1520,Z2472,Z3830⟩⟩,⟨⟨⟨Z158,Z3964,Z158,Z158⟩,Z1058,Z1886,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4043,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2103,Z3317⟩,⟨⟨Z627,Z4132,Z627,Z627⟩,Z1413,Z2274,Z3614⟩,⟨Z823,(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3873⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3982,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),(R u98 Z1936 98),Z2992⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,Z1277,(R u98 Z2152 98),Z3417⟩,⟨⟨(R Z666 u78 78),Z4151,(R Z666 u78 78),(R Z666 u78 78)⟩,Z1439,Z2330,Z3690⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1669 1) 34),(R u120 Z2690 120),Z3907⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4006 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u55 Z1142 55),Z2029,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z547,Z4082,Z547,Z547⟩,(R u82 Z1322 82),(R u123 Z2212 123),Z3467⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R (R Z1497 u95 95) u125 125),Z2363,Z3759⟩,⟨Z951,(R u98 (R Z1745 u66 66) 98),(R Z2749 u119 119),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3931,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z969 u115 115),(R u103 Z1777 103),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z363 7),Z4013,(R u7 Z363 7),(R u7 Z363 7)⟩,(R (R Z1178 u71 71) u119 119),(R u103 Z2042 103),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z557,Z4090,Z557,Z557⟩,(R u82 Z1331 82),Z2228,Z3495⟩,⟨Z780,Z1503,(R Z2379 u78 78),Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3951 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1011 82),(R u98 Z1829 98),(R u120 Z2901 120)⟩,⟨⟨(R u1 Z420 1),Z4031,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1216,Z2077,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z613,Z4119,Z613,Z613⟩,Z1394,Z2259,Z3579⟩,⟨Z796,Z1535,(R (R Z2484 u111 111) u128 128),Z3841⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3970,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1070,Z1903,(R u123 Z2952 123)⟩,⟨⟨Z459,Z4049,Z459,Z459⟩,Z1251,Z2117,Z3325⟩,⟨⟨Z633,Z4138,Z633,Z633⟩,Z1423,(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨(R u18 (R u1 Z833 1) 18),Z1646,(R u55 Z2595 55),Z3879⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3987,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),(R u98 Z1948 98),Z3004⟩,⟨⟨Z530,Z4068,Z530,Z530⟩,Z1286,(R u98 Z2163 98),Z3434⟩,⟨⟨Z693,(R Z4157 u115 115),Z693,Z693⟩,Z1453,Z2337,Z3718⟩,⟨(R u82 Z912 82),(R u34 Z1719 34),(R u55 Z2701 55),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3937,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z981 18),Z1799,Z2787⟩,⟨⟨(R Z400 u71 71),Z4017,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1182,(R u103 Z2046 103),(R u123 Z3100 123)⟩,⟨⟨Z563,Z4094,Z563,Z563⟩,(R (R Z1363 u31 31) u59 59),Z2233,Z3512⟩,⟨Z784,Z1508,Z2446,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3956 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,(R u98 Z1839 98),(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4035,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u120 Z1223 120),Z2088,Z3222⟩,⟨⟨Z617,Z4124,Z617,Z617⟩,Z1400,Z2266,Z3587⟩,⟨Z810,(R Z1551 u78 78),Z2499,Z3859⟩⟩,⟨⟨⟨Z194,Z3974,Z194,Z194⟩,(R u18 Z1077 18),(R u34 Z1912 34),Z2966⟩,⟨⟨(R Z484 u2 2),Z4054,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1262,(R u34 Z2132 34),Z3337⟩,⟨⟨Z657,(R Z4142 u115 115),Z657,Z657⟩,Z1427,Z2311,Z3637⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1655 u95 95) u128 128),(R u55 Z2606 55),Z3897⟩⟩,⟨⟨⟨Z262,Z3995,Z262,Z262⟩,(R u82 Z1120 82),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3015⟩,⟨⟨Z539,Z4072,Z539,Z539⟩,(R u18 Z1297 18),(R Z2192 u47 47),Z3452⟩,⟨⟨Z724,Z4165,Z724,Z724⟩,(R (R Z1473 u31 31) u61 61),Z2343,Z3733⟩,⟨Z922,(R u98 Z1732 98),Z2710,(R Z3918 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3942 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R u34 Z1810 34),Z2799⟩,⟨⟨(R Z404 u71 71),Z4021,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1196,(R u120 Z2054 120),Z3111⟩,⟨⟨Z579,Z4100,Z579,Z579⟩,(R u123 Z1371 123),Z2250,Z3553⟩,⟨Z788,Z1513,(R (R Z2459 u47 47) u64 64),Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3961,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R Z1875 u39 39),Z2922⟩,⟨⟨(R u65 Z441 65),Z4040,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1227 120),Z2096,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z621,Z4128,Z621,Z621⟩,Z1407,Z2270,Z3595⟩,⟨Z820,(R Z1627 u31 31),(R u34 (R u18 Z2551 18) 34),Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3979,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1087 18),(R u34 Z1924 34),Z2977⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4058,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,Z1271,(R u98 Z2145 98),Z3385⟩,⟨⟨Z663,Z4148,Z663,Z663⟩,Z1436,(R (R Z2326 u111 111) u125 125),Z3661⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1663 1) 34),Z2655,Z3902⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3999,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z544,Z4077,Z544,Z544⟩,(R u18 Z1308 18),(R u123 Z2204 123),Z3462⟩,⟨(R (R Z771 u71 71) u95 95),Z1490,Z2357,Z3741⟩,⟨Z940,(R u98 Z1739 98),Z2745,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3946 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1007 82),(R u34 Z1815 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u1 Z411 1),Z4026,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1211,Z2064,Z3195⟩,⟨⟨Z597,Z4115,Z597,Z597⟩,(R u123 Z1382 123),Z2255,Z3572⟩,⟨Z792,Z1527,Z2474,Z3833⟩⟩,⟨⟨⟨Z160,Z3965,Z160,Z160⟩,Z1063,(R u103 Z1892 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),(R Z4044 u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1236,Z2109,Z3318⟩,⟨⟨Z628,Z4133,Z628,Z628⟩,Z1414,Z2276,Z3615⟩,⟨(R Z824 u78 78),(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3874⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3983,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1095 18),(R u98 Z1937 98),Z2997⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,Z1280,(R u98 Z2154 98),Z3420⟩,⟨⟨(R Z669 u78 78),Z4152,(R Z669 u78 78),(R Z669 u78 78)⟩,Z1440,Z2331,Z3697⟩,⟨(R u82 Z906 82),(R u98 (R u65 Z1689 65) 98),(R u120 Z2691 120),Z3908⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u39 39),Z4007,(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,(R u55 (R u7 Z1145 7) 55),(R (R Z2034 u39 39) u56 56),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z550,Z4083,Z550,Z550⟩,(R u82 Z1323 82),(R u123 Z2216 123),Z3488⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R (R Z1499 u95 95) u125 125),Z2367,Z3760⟩,⟨Z960,Z1746,(R (R Z2750 u119 119) u125 125),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3933,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,(R u103 Z1779 103),(R u120 Z2781 120)⟩,⟨⟨Z369,Z4014,Z369,Z369⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u120 (R u103 Z2043 103) 120),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z560,(R Z4091 u115 115),Z560,Z560⟩,(R u82 Z1332 82),Z2229,Z3496⟩,⟨Z781,Z1504,(R Z2380 u78 78),Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3952 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1012 82),(R u98 Z1836 98),(R u120 Z2904 120)⟩,⟨⟨(R u1 Z421 1),Z4032,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1217 120),Z2080,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z614,Z4121,Z614,Z614⟩,Z1395,Z2261,Z3581⟩,⟨Z797,Z1539,(R (R Z2485 u111 111) u128 128),Z3848⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3971,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1071,(R u34 Z1906 34),(R u123 Z2953 123)⟩,⟨⟨Z460,Z4050,Z460,Z460⟩,Z1254,(R u34 Z2119 34),Z3327⟩,⟨⟨Z634,Z4139,Z634,Z634⟩,Z1424,(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨(R u18 (R u1 Z836 1) 18),Z1649,Z2598,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3988,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),(R u98 Z1949 98),Z3007⟩,⟨⟨Z531,Z4069,Z531,Z531⟩,Z1287,Z2166,Z3437⟩,⟨⟨Z694,Z4159,Z694,Z694⟩,(R (R Z1469 u31 31) u61 61),Z2339,Z3719⟩,⟨(R u82 Z914 82),(R u34 (R Z1729 u2 2) 34),(R u55 Z2703 55),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),(R u34 Z1800 34),Z2788⟩,⟨⟨(R Z401 u71 71),Z4018,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1184,(R u120 (R u103 Z2047 103) 120),(R u123 Z3101 123)⟩,⟨⟨Z564,Z4097,Z564,Z564⟩,(R (R Z1364 u31 31) u59 59),Z2235,Z3521⟩,⟨Z785,Z1509,(R (R Z2456 u47 47) u64 64),Z3800⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3958 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,(R u98 Z1840 98),(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4036,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1224 120),Z2089,Z3223⟩,⟨⟨Z618,Z4125,Z618,Z618⟩,Z1401,Z2267,Z3589⟩,⟨Z811,(R Z1552 u78 78),Z2511,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3975 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u18 Z1081 18),(R u34 Z1916 34),Z2968⟩,⟨⟨Z488,Z4055,Z488,Z488⟩,Z1264,(R u34 Z2134 34),Z3339⟩,⟨⟨Z658,Z4143,Z658,Z658⟩,Z1428,Z2320,Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1656 u95 95) u128 128),(R u55 Z2607 55),Z3899⟩⟩,⟨⟨⟨Z289,Z3996,Z289,Z289⟩,(R u82 Z1121 82),(R (R u103 (R Z2007 u71 71) 103) u119 119),Z3016⟩,⟨⟨Z541,(R Z4073 u115 115),Z541,Z541⟩,(R u18 Z1299 18),(R (R Z2193 u47 47) u59 59),Z3456⟩,⟨⟨(R u7 Z735 7),Z4166,(R u7 Z735 7),(R u7 Z735 7)⟩,Z1478,Z2344,Z3735⟩,⟨Z926,(R u98 Z1735 98),Z2732,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3943 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z998 82),(R u34 Z1811 34),Z2804⟩,⟨⟨Z405,Z4023,Z405,Z405⟩,Z1199,Z2055,Z3117⟩,⟨⟨Z581,Z4101,Z581,Z581⟩,(R u123 Z1376 123),Z2252,Z3555⟩,⟨Z789,Z1515,(R (R Z2460 u47 47) u64 64),Z3820⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3962,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1052,(R u103 Z1880 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4041,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1228 120),Z2097,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,Z1410,Z2271,Z3596⟩,⟨Z821,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3980,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1088 18),Z1929,Z2978⟩,⟨⟨Z512,(R Z4059 u115 115),Z512,Z512⟩,Z1273,(R u98 Z2148 98),Z3399⟩,⟨⟨Z664,Z4149,Z664,Z664⟩,Z1437,(R (R Z2328 u111 111) u125 125),Z3670⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1666 1) 34),Z2656,Z3903⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4000,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u55 Z1136 55),Z2011,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z545,Z4078,Z545,Z545⟩,(R u82 Z1316 82),(R u123 Z2210 123),Z3463⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1495 u95 95) u125 125),Z2358,Z3756⟩,⟨Z948,(R u98 Z1740 98),(R (R Z2747 u119 119) u125 125),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3947 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1008 82),(R u98 Z1826 98),(R (R u55 (R Z2829 u39 39) 55) u56 56)⟩,⟨⟨(R u1 Z414 1),Z4027,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1212 120),Z2065,Z3196⟩,⟨⟨Z599,Z4116,Z599,Z599⟩,(R u123 Z1383 123),Z2256,Z3574⟩,⟨Z793,Z1528,Z2476,Z3835⟩⟩,⟨⟨⟨Z172,Z3966,Z172,Z172⟩,Z1064,(R u103 Z1893 103),(R u123 Z2940 123)⟩,⟨⟨(R u65 Z450 65),Z4045,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1239,Z2112,Z3319⟩,⟨⟨Z630,Z4134,Z630,Z630⟩,Z1418,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨(R Z825 u78 78),(R Z1632 u64 64),(R u98 (R u82 Z2583 82) 98),Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3984,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),(R u98 Z1938 98),Z2998⟩,⟨⟨Z524,Z4064,Z524,Z524⟩,Z1282,(R u98 Z2157 98),Z3424⟩,⟨⟨Z674,(R Z4153 u115 115),Z674,Z674⟩,Z1441,Z2332,Z3703⟩,⟨(R u82 Z907 82),(R u98 (R u65 Z1692 65) 98),(R u120 Z2692 120),Z3909⟩⟩,⟨⟨⟨Z353,Z4008,Z353,Z353⟩,(R u55 (R u7 Z1148 7) 55),(R u103 Z2039 103),(R u123 (R Z3068 u115 115) 123)⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,(R u82 Z1325 82),(R Z2218 u111 111),Z3489⟩,⟨Z777,Z1500,Z2369,Z3761⟩,⟨(R Z965 u115 115),Z1754,(R (R Z2752 u119 119) u125 125),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3934 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),(R u103 Z1790 103),(R u120 Z2782 120)⟩,⟨⟨Z379,Z4015,Z379,Z379⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u103 Z2044 103),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z561,(R Z4092 u115 115),Z561,Z561⟩,Z1337,Z2230,Z3498⟩,⟨Z782,Z1506,(R Z2381 u78 78),Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3954 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,(R u98 Z1837 98),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4033,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u120 Z1218 120),Z2083,Z3220⟩,⟨⟨Z615,Z4122,Z615,Z615⟩,Z1398,Z2262,Z3582⟩,⟨Z808,Z1541,(R (R Z2486 u111 111) u128 128),Z3854⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3972,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1072,(R u34 Z1910 34),(R Z2963 u125 125)⟩,⟨⟨Z472,Z4051,Z472,Z472⟩,Z1259,(R u34 Z2122 34),Z3328⟩,⟨⟨Z638,Z4140,Z638,Z638⟩,Z1425,Z2307,Z3632⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1653 u95 95),(R u55 Z2600 55),Z3895⟩⟩,⟨⟨⟨Z249,Z3991,Z249,Z249⟩,(R u82 Z1115 82),(R u98 Z1950 98),Z3010⟩,⟨⟨Z533,Z4070,Z533,Z533⟩,Z1288,Z2170,Z3439⟩,⟨⟨Z695,Z4160,Z695,Z695⟩,(R (R Z1470 u31 31) u61 61),Z2341,Z3722⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1730 98),(R u55 Z2704 55),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3939,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z986 18),(R u34 Z1801 34),(R u120 Z2793 120)⟩,⟨⟨(R Z402 u71 71),Z4019,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1187,(R u120 Z2051 120),(R u123 Z3105 123)⟩,⟨⟨Z565,Z4098,Z565,Z565⟩,(R (R Z1366 u31 31) u59 59),Z2240,Z3525⟩,⟨Z786,Z1510,(R Z2457 u47 47),Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3959 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,(R u98 Z1841 98),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4037,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1225,Z2091,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z619,Z4126,Z619,Z619⟩,Z1403,Z2268,Z3591⟩,⟨Z812,Z1606,(R Z2537 u115 115),Z3861⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3976,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1082 18),(R u34 Z1917 34),Z2971⟩,⟨⟨Z489,Z4056,Z489,Z489⟩,Z1267,(R u34 Z2135 34),Z3341⟩,⟨⟨Z659,Z4144,Z659,Z659⟩,Z1432,(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1657 u95 95) u128 128),(R u55 Z2613 55),Z3900⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z3997,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,Z1129,(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),Z3017⟩,⟨⟨Z542,Z4074,Z542,Z542⟩,(R u18 Z1302 18),(R (R Z2195 u47 47) u59 59),Z3458⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4167,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1479,Z2345,Z3737⟩,⟨Z935,(R u98 Z1736 98),Z2733,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3944 u78 78),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z999 82),(R u34 Z1812 34),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z406,Z4024,Z406,Z406⟩,(R Z1205 u56 56),(R u120 Z2056 120),(R Z3123 u128 128)⟩,⟨⟨Z588,Z4102,Z588,Z588⟩,(R u123 Z1377 123),Z2253,Z3559⟩,⟨Z790,Z1516,(R Z2461 u64 64),Z3823⟩⟩,⟨⟨⟨Z147,Z3963,Z147,Z147⟩,Z1053,(R u103 Z1881 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4042,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1229,Z2100,(R Z3229 u128 128)⟩,⟨⟨Z625,Z4131,Z625,Z625⟩,Z1412,Z2273,Z3613⟩,⟨Z822,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3868⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3981,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),(R u98 Z1932 98),Z2990⟩,⟨⟨Z518,Z4060,Z518,Z518⟩,Z1274,(R u98 Z2151 98),Z3412⟩,⟨⟨(R Z665 u78 78),Z4150,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1438,Z2329,Z3675⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1668 1) 34),(R Z2670 u56 56),Z3905⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4005 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u55 (R u7 Z1139 7) 55),Z2026,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z546,Z4081,Z546,Z546⟩,(R u82 Z1319 82),Z2211,Z3465⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R (R Z1496 u95 95) u125 125),Z2361,Z3758⟩,⟨Z949,(R u98 Z1742 98),(R (R Z2748 u119 119) u125 125),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3948 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1009 82),(R u98 Z1827 98),(R u120 Z2897 120)⟩,⟨⟨(R u1 Z415 1),(R Z4028 u115 115),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1213,Z2070,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z600,Z4117,Z600,Z600⟩,(R u123 Z1387 123),Z2257,Z3575⟩,⟨Z794,Z1530,Z2479,Z3837⟩⟩,⟨⟨⟨Z184,Z3967,Z184,Z184⟩,Z1065,(R u103 Z1894 103),(R u123 Z2941 123)⟩,⟨⟨(R u65 Z452 65),Z4047,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1247,Z2114,Z3321⟩,⟨⟨Z631,(R Z4135 u115 115),Z631,Z631⟩,Z1420,(R Z2298 u47 47),Z3617⟩,⟨(R Z827 u78 78),Z1643,(R u98 (R u82 Z2586 82) 98),Z3876⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3985,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),(R u98 Z1942 98),Z3001⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,Z1283,(R u98 Z2160 98),Z3427⟩,⟨⟨Z690,(R Z4155 u115 115),Z690,Z690⟩,Z1444,Z2333,Z3704⟩,⟨(R u82 Z909 82),(R u98 (R u65 Z1694 65) 98),(R Z2697 u115 115),Z3911⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4011,(R u7 Z356 7),(R u7 Z356 7)⟩,Z1156,(R u120 (R u103 Z2040 103) 120),Z3071⟩,⟨⟨Z555,Z4085,Z555,Z555⟩,(R u82 Z1328 82),Z2223,Z3491⟩,⟨Z778,Z1501,(R Z2377 u78 78),Z3762⟩,⟨(R Z966 u115 115),Z1766,Z2753,Z3929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
