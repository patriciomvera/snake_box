import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2209581 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128657491050586) (lf 155655) (lf 155655)) (lf 11879653543) (lf 1794139) (lf 3309863)) (node (lf 5301739535) (lf 63225878454323) (lf 860261) (lf 3490145)) (node (lf 3691175955) (lf 68723570860061) (lf 62129722695761) (lf 9664053264)) (node (lf 1288081172622163982) (lf 1712269) (lf 68727329235005) (lf 16107044899))) (node (node (node (lf 2617434119) (lf 16643981413) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 68725987057755) (lf 3424567)) (node (lf 82209907429028706310520840) (lf 7852204085) (lf 62129454243913) (lf 3359083)) (node (lf 10268876937) (lf 1450145) (lf 132506722107568) (lf 10939990040)) (node (lf 10805813401) (lf 114363102478478) (lf 8658067569) (lf 15704342574))) (node (node (node (lf 92919001391241) (lf 138555109113976) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 16980386013) (lf 3350935)) (node (lf 7674638256168252833928) (lf 1396146674501828646) (lf 136355549880488) (lf 3359091)) (node (lf 6107127819) (lf 127007486173319) (lf 68727597867123) (lf 10940022812)) (node (lf 1466531) (lf 132506252353743) (lf 3547567) (lf 16912449590))) (node (node (lf 11476885643) (lf 26941189333009) (lf 106390194929471084095471648) (lf 3490127)) (node (lf 14161240211) (lf 12416524441) (lf 68726792478765) (lf 3219847)) (node (lf 103914386186381) (lf 14698537163) (lf 138555110105268) (lf 1335342)) (node (lf 56628540203047) (lf 133605361344659) (lf 3522845) (lf 15704342595)))) (node (node (node (node (lf 1335431) (lf 138553095848026) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 12765570287955625000986) (lf 3326251)) (node (lf 3154239495) (lf 63225610002451) (lf 57731273482311) (lf 3309923)) (node (lf 83573018345606) (lf 12685058205) (lf 62129454063665) (lf 113259361976336)) (node (lf 2214830105) (lf 1062970472298791052) (lf 14020102025498287898684) (lf 16643981347))) (node (node (node (lf 10134560903) (lf 133056342933606) (lf 10134560903) (lf 10134560903)) (lf 94569476931722) (lf 68725718605853) (lf 3211577)) (node (lf 97316511015049) (lf 12685058227) (lf 66528037642313) (lf 3506539)) (node (lf 1269787) (lf 614467) (lf 1666395641519816786) (lf 10201096216)) (node (lf 15100813469) (lf 53331750412361) (lf 8657969249) (lf 16912449582))) (node (node (lf 1812062219) (lf 15906218125) (lf 1135030266232520860) (lf 3227973)) (node (lf 3422740499) (lf 1515577) (lf 1630362445917470762) (lf 3277173)) (node (lf 120407060603019) (lf 7047028807) (lf 68727329415221) (lf 10469531676)) (node (lf 10773348927599370633250) (lf 15101206673) (lf 3457297) (lf 15033172026))) (node (node (lf 1155085) (lf 11216124826914660876304) (lf 15101206689) (lf 3342675)) (node (lf 29139004497941) (lf 33539064487963) (lf 139104396091627) (lf 3441021)) (node (lf 6936696433977169445004) (lf 14698504331) (lf 1693423836756607032) (lf 1335354)) (node (lf 88859811084653856798556166) (lf 7852499029) (lf 3473695) (lf 119860592590926)))) (node (node (node (node (lf 89070240874630) (lf 131956428636256) (lf 89070240874630) (lf 89070240874630)) (lf 8560118009301034123400) (lf 120410684874907) (lf 3506479)) (node (lf 113809185431687) (lf 98968060313746) (lf 1612345298024710182) (lf 3424615)) (node (lf 10330428900450345598984) (lf 16980091037) (lf 13577380161132188794928) (lf 126453501706256)) (node (lf 6509830169) (lf 52232104534087) (lf 139104597410012) (lf 442414))) (node (node (node (lf 13355835527) (lf 133056611369066) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 68725718556701) (lf 3440955)) (node (lf 114910844559501) (lf 12685058197) (lf 108807751488355205353373736) (lf 3342701)) (node (lf 32437539397651) (lf 1459221260487163970) (lf 134706483716307) (lf 10201374744)) (node (lf 15100813457) (lf 62127843434513) (lf 3227907) (lf 14630469686))) (node (node (lf 5033385995) (lf 25841409253391) (lf 6376087631) (lf 3211591)) (node (lf 82814444134824463330082835) (lf 66524279136297) (lf 129758144512202) (lf 3375481)) (node (lf 119857170497674) (lf 1663051) (lf 112434676557187076642734132) (lf 10469810204)) (node (lf 1482921) (lf 63228026200147) (lf 3277077) (lf 16107044922))) (node (node (lf 10537246859) (lf 11879653521) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 99516339658901) (lf 1414163272303001626) (lf 139104127639725) (lf 3441023)) (node (lf 8117414155484147122316) (lf 129206509461643) (lf 136905641238713) (lf 14630469667)) (node (lf 1384489) (lf 1728663) (lf 3277089) (lf 128656685744206)))) (node (node (node (node (lf 4764803079) (lf 15435874405) (lf 4764803079) (lf 4764803079)) (lf 58827831877675) (lf 120960977551514) (lf 3162419)) (node (lf 113259295359110) (lf 3825639475) (lf 127558852591782) (lf 3178857)) (node (lf 101715094462601) (lf 1548473) (lf 132506789224625) (lf 136349106503696)) (node (lf 53328528777233) (lf 12322848423038629232654) (lf 1139544861982818492) (lf 14630469678))) (node (node (node (lf 13745036271623) (lf 136355548954736) (lf 13745036271623) (lf 13745036271623)) (lf 7315365933) (lf 123709890977949) (lf 3178813)) (node (lf 7674566190327676371080) (lf 31339772796967) (lf 136905372803241) (lf 3457393)) (node (lf 50031738724379) (lf 12027628456416746422278) (lf 134156727763122) (lf 133051108442136)) (node (lf 417827) (lf 62128917192721) (lf 3350935) (lf 15704342582))) (node (node (lf 11476770955) (lf 1360112928808026126) (lf 53332555735073) (lf 3342667)) (node (lf 14161191059) (lf 11511025036863824265240) (lf 129207784521898) (lf 3473785)) (node (lf 85837127663781805736280084) (lf 58829979607051) (lf 139104933028021) (lf 133051376877596)) (node (lf 30239724216359) (lf 12470512450370236071954) (lf 3522841) (lf 13825065027))) (node (node (lf 11611119757) (lf 1080961228892078224) (lf 128658297348258) (lf 3375457)) (node (lf 1677910035) (lf 33539064504349) (lf 16175177901) (lf 83572547584016)) (node (lf 2214780943) (lf 1941707) (lf 2072701) (lf 1335397)) (node (lf 3825606697) (lf 1843353) (lf 3260709) (lf 138552290541646))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131956025983066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416524455) (lf 51133398278219) (lf 3326247)) (node (lf 43433863553039) (lf 63225475784723) (lf 893029) (lf 3514795)) (node (lf 3691175943) (lf 11658617006051033448476) (lf 62129722695729) (lf 9664118800)) (node (lf 1288081172622131214) (lf 1941725) (lf 14020102025498824900700) (lf 16107462768))) (node (node (node (lf 4765048839) (lf 16912449637) (lf 4765048839) (lf 4765048839)) (lf 90067113590792198824411146) (lf 53332555816989) (lf 3473719)) (node (lf 82209907429036952849072140) (lf 7852236853) (lf 62129454243881) (lf 3391851)) (node (lf 12416393365) (lf 12685025441) (lf 1085497268139327664) (lf 10200924184)) (node (lf 123705863938201) (lf 114363102445710) (lf 8658067553) (lf 16107044910))) (node (node (lf 92368641532038) (lf 11879686285) (lf 15101304989) (lf 3547567)) (node (lf 1204243) (lf 1396146674501828630) (lf 1925227) (lf 3391859)) (node (lf 6107389979) (lf 15503777927) (lf 66528306159701) (lf 10469359644)) (node (lf 1859747) (lf 123709085573265) (lf 3383707) (lf 548922))) (node (node (lf 13624369291) (lf 62125695688745) (lf 12987084341976450596896) (lf 3539279)) (node (lf 14161436819) (lf 16711622825) (lf 68727060930605) (lf 3375485)) (node (lf 103914386137229) (lf 15772278987) (lf 2039929) (lf 442403)) (node (lf 56628003266567) (lf 133055538421906) (lf 3359007) (lf 16107044931)))) (node (node (node (node (lf 1204363) (lf 15033213024) (lf 1204363) (lf 1204363)) (lf 12416524425) (lf 12765570287955624935450) (lf 3408175)) (node (lf 5301723143) (lf 92487031301390908245950482) (lf 1612345848116297798) (lf 3342691)) (node (lf 1253401) (lf 16980091061) (lf 70926083956785) (lf 119856431841296)) (node (lf 2214830097) (lf 1695823) (lf 139104664527069) (lf 16644333688))) (node (node (node (lf 13355786375) (lf 136354877866086) (lf 13355786375) (lf 13355786375)) (lf 128654404575394) (lf 68725987057749) (lf 3309881)) (node (lf 97317584773263) (lf 16443154611) (lf 66528037642281) (lf 3539307)) (node (lf 1946378259) (lf 680003) (lf 1666395641519816754) (lf 113259898847256)) (node (lf 10805780625) (lf 44535523123217) (lf 3162371) (lf 475190))) (node (node (lf 2885804043) (lf 26941189349415) (lf 6510338139) (lf 3260741)) (node (lf 3422773267) (lf 31339772813337) (lf 1630362445917274154) (lf 3309941)) (node (lf 85772310036618) (lf 7047094345) (lf 68727597867093) (lf 113260167282716)) (node (lf 1384611) (lf 16174948497) (lf 3490065) (lf 827450))) (node (node (lf 24740957921293) (lf 11879686289) (lf 123709823778976) (lf 3359067)) (node (lf 46731190542357) (lf 33539064422427) (lf 16175177963) (lf 3359103)) (node (lf 8117288054694580748428) (lf 15772246155) (lf 1693419988130267192) (lf 1335363)) (node (lf 88859811120682653817520134) (lf 6241820693) (lf 3490079) (lf 123159127523406)))) (node (node (node (node (lf 1105927) (lf 133055940280416) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 120960977617098) (lf 3522863)) (node (lf 79174434898054) (lf 133052988022946) (lf 128108608643271) (lf 3457383)) (node (lf 84122774184073) (lf 139100905971869) (lf 13577380161131920359472) (lf 128652524994576)) (node (lf 6509830161) (lf 12322848423588720623686) (lf 139104597409980) (lf 475182))) (node (node (node (lf 13356032135) (lf 136355146301546) (lf 13356032135) (lf 13356032135)) (lf 7315234859) (lf 12839492372788973043740) (lf 3473723)) (node (lf 114910844559497) (lf 16443220149) (lf 136905372803303) (lf 3285391)) (node (lf 50029725442067) (lf 1630279) (lf 134706483716275) (lf 126454038577176)) (node (lf 1335331) (lf 62128917192777) (lf 3260675) (lf 15033172022))) (node (node (lf 5033517067) (lf 1360113478899417126) (lf 778331) (lf 3342663)) (node (lf 10134659219) (lf 66524279136281) (lf 129758144512170) (lf 3408249)) (node (lf 1286173) (lf 58829979639883) (lf 139104933028083) (lf 126454307012636)) (node (lf 1482925) (lf 63227623530515) (lf 3375385) (lf 16241279034))) (node (node (lf 95118293082253) (lf 16174686377) (lf 106994141352965631956762658) (lf 3539291)) (node (lf 98966248267922) (lf 1414163272302936090) (lf 15906726061) (lf 3473791)) (node (lf 8117414157133615890572) (lf 129207314768011) (lf 16712114361) (lf 14631067738)) (node (lf 3288670247) (lf 1630359) (lf 3178789) (lf 131955220676686)))) (node (node (node (node (lf 1543626759) (lf 15704342629) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 120410617757850) (lf 3309875)) (node (lf 1187857) (lf 4094074931) (lf 127008761233574) (lf 3211625)) (node (lf 10268893321) (lf 1548465) (lf 132506990739664) (lf 138548129792016)) (node (lf 53328528744465) (lf 114912858300559) (lf 1056863) (lf 15033172014))) (node (node (node (lf 40133852274697) (lf 138554572243056) (lf 40133852274697) (lf 40133852274697)) (lf 11879686315) (lf 16980353243) (lf 3244349)) (node (lf 7674638247921714299016) (lf 31339772796951) (lf 136355549880550) (lf 3482023)) (node (lf 3959644179) (lf 12027736542807803314182) (lf 1099011914909499570) (lf 136349643374616)) (node (lf 811043) (lf 15101206735) (lf 3449251) (lf 16107044918))) (node (node (lf 10403045515) (lf 1450033) (lf 12987084341976450695248) (lf 3359055)) (node (lf 10403111059) (lf 11511308765289616048152) (lf 1941613) (lf 3506553)) (node (lf 103914654638235) (lf 12175256455500754599946) (lf 138555110105330) (lf 136349911810076)) (node (lf 56628003282983) (lf 16309248211) (lf 3244315) (lf 14630469699))) (node (node (lf 1171471) (lf 1466419) (lf 133056343859362) (lf 3408225)) (node (lf 30238247673875) (lf 68723570860085) (lf 16980484269) (lf 85771570872336)) (node (lf 1812127759) (lf 1663117) (lf 70926889558077) (lf 15436374118)) (node (lf 7046832169) (lf 2039961) (lf 3309861) (lf 123159932829786))))) (node (node (node (node (node (lf 1138823) (lf 133055537627226) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 51133398212635) (lf 3162411)) (node (lf 3154239499) (lf 32439284424723) (lf 958565) (lf 3539297)) (node (lf 10268893331) (lf 11658900734477227950124) (lf 70926084186193) (lf 9664151568)) (node (lf 1288081172219478030) (lf 1810573) (lf 14020102025498824900668) (lf 16241279011))) (node (node (node (lf 79187223900077411688054791) (lf 128658296356966) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 90068884478223274941366282) (lf 68725718605909) (lf 3506487)) (node (lf 82209907429036952849072136) (lf 93091568025198314593337364) (lf 66527500755017) (lf 3441003)) (node (lf 12416393353) (lf 103366442483872) (lf 1990771) (lf 10200989720)) (node (lf 10805813393) (lf 113813011087502) (lf 8658034801) (lf 16241279022))) (node (node (lf 92369178402950) (lf 15906250925) (lf 139103322218653) (lf 3178821)) (node (lf 1812111379) (lf 1396146674501730326) (lf 59930564976683) (lf 3424627)) (node (lf 85232590957988797898440714) (lf 126457663250566) (lf 66528306159669) (lf 10469425180)) (node (lf 368681) (lf 132505178595473) (lf 3424519) (lf 13825065018))) (node (node (lf 13624500363) (lf 62125695688721) (lf 15101305041) (lf 3162451)) (node (lf 1220629) (lf 16711622809) (lf 13429788191944845590572) (lf 3391869)) (node (lf 121508719730837) (lf 13893197963) (lf 1693423836756607080) (lf 1335350)) (node (lf 56628540137479) (lf 6241820755) (lf 3408159) (lf 16241279043)))) (node (node (node (node (lf 1335435) (lf 126458870415456) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 12765570287405265141786) (lf 3440943)) (node (lf 5301985295) (lf 92487031319405306755432466) (lf 1612345848116297766) (lf 3359079)) (node (lf 31338296188951) (lf 12684992669) (lf 13577380161132188991568) (lf 123154966773776)) (node (lf 6509830173) (lf 44535523139655) (lf 139104664527037) (lf 16912449571))) (node (node (node (lf 10134610055) (lf 138553901154406) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 53332555767837) (lf 3359035)) (node (lf 114910844559503) (lf 12416622741) (lf 108807456308923179341512744) (lf 3178861)) (node (lf 3959660571) (lf 811075) (lf 1666395641519685682) (lf 119856968712216)) (node (lf 123705863905425) (lf 62128917192783) (lf 3187075) (lf 548918))) (node (node (lf 5033287691) (lf 26941189349391) (lf 6510338127) (lf 3293509)) (node (lf 5570256915) (lf 66524279136309) (lf 1630361895557480490) (lf 3342709)) (node (lf 119857237680274) (lf 5436416009) (lf 68727597867061) (lf 119857237147676)) (node (lf 1482915) (lf 132506252353681) (lf 3424531) (lf 15435874362))) (node (node (lf 86321394720907) (lf 16174686381) (lf 1859683) (lf 3391835)) (node (lf 10182981059645553156114) (lf 32439015923739) (lf 132507057873069) (lf 3383707)) (node (lf 8117414157133615939732) (lf 129207314800843) (lf 1693423836756508728) (lf 13825064995)) (node (lf 92370185240710) (lf 7852433429) (lf 3522847) (lf 13825253454)))) (node (node (node (node (lf 1006706695) (lf 136354475212896) (lf 1006706695) (lf 1006706695)) (lf 32438747504683) (lf 990912328639266970) (lf 3178801)) (node (lf 113259362508938) (lf 133052920774802) (lf 127558852821190) (lf 3506535)) (node (lf 101715094462613) (lf 139100905906333) (lf 132507057856689) (lf 131951059927056)) (node (lf 18143888220177) (lf 12322848423588720623630) (lf 139104597278908) (lf 548910))) (node (node (node (lf 7305658333200028598407) (lf 138554169589866) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 15101305051) (lf 3506491)) (node (lf 114910844690577) (lf 16443154581) (lf 132506789404841) (lf 3375473)) (node (lf 32437539397643) (lf 56630151028807) (lf 134156727894226) (lf 128653061865496)) (node (lf 319523) (lf 53331750363153) (lf 3293443) (lf 827446))) (node (node (lf 9597722763) (lf 1360113478899417102) (lf 778319) (lf 3162443)) (node (lf 10403094675) (lf 66524279119897) (lf 129758144315562) (lf 3424633)) (node (lf 51129237069845) (lf 50033081278475) (lf 136905641320629) (lf 128653330300956)) (node (lf 98967590600866) (lf 63228026183699) (lf 3424537) (lf 16643981370))) (node (node (lf 10537279629) (lf 132503030800529) (lf 106994141370980030466244642) (lf 3244381)) (node (lf 98966516703378) (lf 1414162721943142426) (lf 16980517101) (lf 3506559)) (node (lf 2214813719) (lf 1712331) (lf 16712016057) (lf 15033172003)) (node (lf 3825541159) (lf 14094483606) (lf 3195173) (lf 133054732320846)))) (node (node (node (node (lf 2617368583) (lf 16107044965) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 1810525) (lf 3424565)) (node (lf 44533509398537) (lf 7852171315) (lf 1908841) (lf 3309929)) (node (lf 12416393367) (lf 1548449) (lf 132506990739632) (lf 85772107743256)) (node (lf 10625756950164750401552) (lf 114363102478534) (lf 25636634718) (lf 827438))) (node (node (node (lf 84122371432583) (lf 136355683172466) (lf 84122371432583) (lf 84122371432583)) (lf 12684992683) (lf 14832853149) (lf 3277117)) (node (lf 7674638256168252850316) (lf 31339772698647) (lf 131957033582760) (lf 3506545)) (node (lf 6107127827) (lf 15503843527) (lf 133605831098546) (lf 138548666662936)) (node (lf 1368227) (lf 16174948559) (lf 3482023) (lf 16241279030))) (node (node (lf 11476787339) (lf 26941189365777) (lf 12986944728738600452128) (lf 3408207)) (node (lf 12013723795) (lf 12416622745) (lf 68727060930667) (lf 3539321)) (node (lf 86322065875085) (lf 12175328513094792527882) (lf 136355885498548) (lf 138548935098396)) (node (lf 56628540153895) (lf 14698569875) (lf 3375389) (lf 15033172035))) (node (node (lf 25839664226315) (lf 32439284441139) (lf 133056612294818) (lf 3440993)) (node (lf 1677910023) (lf 33539064438813) (lf 1974385) (lf 9663963152)) (node (lf 1288047087359016974) (lf 1810641) (lf 68727329366109) (lf 15704342563)) (node (lf 7046897705) (lf 16711950489) (lf 3326245) (lf 14630559834))))) (node (node (node (node (node (lf 1204359) (lf 136354072559706) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 12765570287955625001034) (lf 3309867)) (node (lf 5301723147) (lf 63225878470707) (lf 1892455) (lf 3162467)) (node (lf 10268893319) (lf 11658900734476825231388) (lf 70926084153393) (lf 9664225296)) (node (lf 1318945) (lf 1941645) (lf 14020102025498824769596) (lf 16241680498))) (node (node (node (lf 9597689991) (lf 131956831289446) (lf 9597689991) (lf 9597689991)) (lf 90068884532266470469812234) (lf 51133398294557) (lf 3522871)) (node (lf 97316511015053) (lf 12416622771) (lf 66527500754985) (lf 3457387)) (node (lf 6789122479188201341064) (lf 581699) (lf 64329148555347) (lf 10201022488)) (node (lf 123705863938193) (lf 1712209) (lf 8658034785) (lf 16643981358))) (node (node (lf 1138699) (lf 15906349229) (lf 16980353181) (lf 3195205)) (node (lf 3422724115) (lf 1396146124410372118) (lf 1630362445917470794) (lf 3539315)) (node (lf 120407060603027) (lf 5436416071) (lf 68727329415253) (lf 10469457948)) (node (lf 434217) (lf 16175079633) (lf 3375377) (lf 14630469690))) (node (node (lf 7453250302387237781643) (lf 11215841098488869093392) (lf 15101304993) (lf 3277139)) (node (lf 15944596496403) (lf 1116994424494424216) (lf 13429788193594314358828) (lf 3416479)) (node (lf 121508719730829) (lf 15772377291) (lf 13872528070710125199416) (lf 475171)) (node (lf 88858040197222780681601030) (lf 7852433491) (lf 3440927) (lf 16643981379)))) (node (node (node (node (lf 1335443) (lf 128657893703776) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 121510733439179) (lf 3457327)) (node (lf 113809185431691) (lf 133602810945683) (lf 1612345848116068390) (lf 3408231)) (node (lf 10330428900450345598996) (lf 16980091053) (lf 13577380161132188991536) (lf 9664503824)) (node (lf 2214797329) (lf 44535523139599) (lf 139104664395965) (lf 16912769148))) (node (node (node (lf 11208351879) (lf 131957099724906) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 68725987057693) (lf 3391803)) (node (lf 97316510998665) (lf 16443187381) (lf 108807751456828358694338600) (lf 3244397)) (node (lf 6107144219) (lf 696393) (lf 1666395090623021106) (lf 123155503644696)) (node (lf 15100813465) (lf 53331750412305) (lf 3195139) (lf 13825065014))) (node (node (lf 2885902347) (lf 26941189316623) (lf 794719) (lf 3342661)) (node (lf 5570453523) (lf 31339772715033) (lf 130307900334283) (lf 3252619)) (node (lf 119857237680266) (lf 7047028745) (lf 112434676543674628493180980) (lf 123155772080156)) (node (lf 1417385) (lf 1728595) (lf 3178773) (lf 15704342586))) (node (node (lf 95118293049483) (lf 132503030833297) (lf 63229100089443) (lf 3473755)) (node (lf 86321931657363) (lf 1414163272303001642) (lf 16980484331) (lf 3408255)) (node (lf 8117414157133615939724) (lf 120410416439435) (lf 16712114409) (lf 13825761358)) (node (lf 126455045701766) (lf 1728711) (lf 3178785) (lf 126457662455886)))) (node (node (node (node (lf 2617319431) (lf 138553498501216) (lf 2617319431) (lf 2617319431)) (lf 58827026571307) (lf 120960977617050) (lf 3326257)) (node (lf 113259362508934) (lf 1482805) (lf 127558852821158) (lf 3539303)) (node (lf 10268893333) (lf 1135011022027194524) (lf 132507057660081) (lf 133050571571216)) (node (lf 53328528777241) (lf 12322848423588720590862) (lf 139104060407996) (lf 13825065006))) (node (node (node (lf 1122313) (lf 133057014022256) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 139103322218715) (lf 3522875)) (node (lf 6493974569610265067656) (lf 9002857885867424759956) (lf 136904835915945) (lf 3441009)) (node (lf 50029725442059) (lf 56630151012359) (lf 134156727894194) (lf 131951596797976)) (node (lf 352291) (lf 62127843385361) (lf 3326211) (lf 15435874358))) (node (node (lf 10403029131) (lf 1360113478899384334) (lf 1843297) (lf 3244363)) (node (lf 12013707411) (lf 66524279021593) (lf 1062978719843958954) (lf 3449251)) (node (lf 51131384569877) (lf 58829174300683) (lf 139104664576181) (lf 131951865233436)) (node (lf 1368103) (lf 12470404363979179180050) (lf 3490073) (lf 16912449594))) (node (node (lf 11611021453) (lf 16174686353) (lf 133606435250403) (lf 3318163)) (node (lf 1237015) (lf 1548349) (lf 139104396091565) (lf 3539327)) (node (lf 2214813711) (lf 1810635) (lf 136905574121656) (lf 15033720928)) (node (lf 7046766631) (lf 2040033) (lf 3227941) (lf 136353267253326)))) (node (node (node (node (lf 4764852231) (lf 16241279077) (lf 4764852231) (lf 4764852231)) (lf 58827026554891) (lf 53332555817045) (lf 3408183)) (node (lf 82208726765350394861289480) (lf 4094107701) (lf 66528037642343) (lf 3342697)) (node (lf 101715094446217) (lf 1515697) (lf 132506990543024) (lf 10200834072)) (node (lf 88521223381137) (lf 936862535504150670) (lf 8658067577) (lf 15435874350))) (node (node (node (lf 92919001325703) (lf 138554706460786) (lf 92919001325703) (lf 92919001325703)) (lf 15906218155) (lf 139103053766813) (lf 3309885)) (node (lf 7674638256168252850312) (lf 30239992635415) (lf 136355080093864) (lf 3539313)) (node (lf 3959644171) (lf 13893165191) (lf 2007157) (lf 10469269532)) (node (lf 1400995) (lf 14027448465) (lf 3514795) (lf 16643981366))) (node (node (lf 13624270987) (lf 62125695688749) (lf 12987084341976450695200) (lf 3457359)) (node (lf 12013756563) (lf 16711622837) (lf 62129722712109) (lf 3187075)) (node (lf 103914386186389) (lf 12175328519691862294538) (lf 138554908754100) (lf 376867)) (node (lf 30239724199943) (lf 16309182611) (lf 3391773) (lf 15435874371))) (node (node (lf 3154255887) (lf 63225610018867) (lf 827491) (lf 3473761)) (node (lf 3691192343) (lf 68723570860077) (lf 70926084186217) (lf 10939924496)) (node (lf 1288081172622163990) (lf 1941713) (lf 68727329366077) (lf 15704809578)) (node (lf 7046766601) (lf 16644833432) (lf 3211559) (lf 126458467762266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210e38682650f35 0xe4a272c48309c9 0x122a422c3ad089a 0x1232423c327065a) (w 0x952424c1b50376 0x1bb4346484b80fe 0x178e37685e28d1b 0x1a44426c6d70c19)) (q (w 0x203424f8814909f 0x214e0a1817e90a3 0xe8242ac05d0125 0x1b5c36a4857877e) (w 0x1b5436b86b690b3 0x216e0a187c88dab 0x159242ec4770929 0x50c3e6485f893e))) (q (q (w 0x178c33c48618ffe 0x1672432c18310c7 0x1baa2e1c5c30dd6 0x167433c88678dda) (w 0x1b42435c46310d3 0x217c245886d8d1a 0x1bb4316486f893e 0x193433b85fa8c5b)) (q (w 0x1a4a438c3310392 0x21d624888738b7a 0x1b4243bc07f0e21 0x21e62ce886790ce) (w 0x130243dc36d0825 0xf6c209487d840a 0x22061ba83a290ff 0x17b2441c0df0a79)))) (q (q (q (w 0x1a0c2e548858b82 0x221e0f082528b97 0x1bda37ac6f50b39 0x17b62f6859d0b82) (w 0x222630786bb0bd1 0xe92445c1430301 0x114c3fd48819102 0x87412a488d889e)) (q (w 0x17cc36f8618911f 0x158230cc1c90516 0xbec2c24891855e 0x143a449c59f0a9a) (w 0x143a44ac2630956 0x137424f856d0daa 0xef41a246d58b3e 0x22664448180912f))) (q (q (w 0x226e0c880ff0305 0x164a44ec2a70521 0x146a44fc23d047e 0xc440b748a189d2) (w 0x10641ba846a9147 0x229e21b81af114b 0x1a02454c3110fad 0x1aec32f48ab8d06)) (q (w 0x1982456c6f30cbf 0x22be30886618d06 0x11822ddc5bb0c41 0x1bb433548b190c6) (w 0x18d2459c6790cd7 0x1b9c31748b58b7e 0x19c245cc5e5116f 0x1dcc00848b5916a))))) (q (q (q (q (w 0x22ee33586e28ee7 0x4245ec78f0021 0x1da400848bf8eee 0x23062dc864e8ed3) (w 0x1672461c33d0739 0xeec23548c58de2 0x1062464c441118f 0x233621d88cb86c2)) (q (w 0x183a467c4371149 0x2c0a648d18b7a 0x9ec178414d829e 0xb142df8624829f) (w 0x16ec2f348d38bd6 0x144c2e086be91ab 0x1d963b2801091af 0x183c46cc6bb0de5))) (q (q (w 0x236e12b860f8b3a 0x1b9246ec5c10c25 0x16fc2f548df8dce 0x17ae32283308b7f) (w 0x17f23c7c78f03a9 0x10622dcc1c90b72 0x154c29b45fd86de 0x238e23b84d291c3)) (q (w 0x19e432dc6ed0cb5 0x239e373866c91cb 0xe8a474c8d502f9 0xf0441d48eb867a) (w 0x197c2f448ed8ff2 0x168c2cf881491df 0x16942d4881491e3 0x23d627a851e91e7)))) (q (q (q (w 0x23de3d985a70f7d 0x3d2310c84d0c41 0x24a07ac2b102ca 0xac61d1839d00be) (w 0x213623583770739 0x11543cb48f98776 0x23f6229880691f7 0x1fda47fc49f091d)) (q (w 0x1d84008490188aa 0x1dbe3b780109207 0x203a482c44f1019 0x241e227881308de) (w 0x5aa3bbc44f0eed 0x169c4154909887a 0x22240c1490b901a 0x225c290490d84ae))) (q (q (w 0x243e25f851c912f 0x24463e6812d0ea5 0x20e2489c5ed0305 0x23ce47988110b4e) (w 0x11f248ac5bd0d71 0x1fea48bc06309aa 0x24663a788170852 0x246e11e824709a9)) (q (w 0x1b44350c6ed0d41 0xc0410e82f2923b 0x73c0e982e6923f 0x248e36b86c49243) (w 0x16602c805d016d 0x1472360c6ed0d81 0x7843ff492589b6 0xcfc1d249278f62)))))) (q (q (q (q (q (w 0x24ae1d383a29253 0x16aa310c62104b1 0xc2f9892d8dbe 0x85c10f892f8392) (w 0x24ce2a185689263 0x1b4249ac6e70d85 0x147c40849378d82 0x24ee10e82589273)) (q (w 0x49a49ec2d30e5d 0x16ac001493f8152 0x22dc34745ab8b5a 0x25062a0852c8b5b) (w 0x18bc4a1c6e70c15 0x1f5410e87a68c5f 0x251e02e8228928b 0x18da4a4c28705e9))) (q (q (w 0xb4c2b445c18b82 0x11ee0e1847a9297 0xbc44a6c62d0dc5 0x16f62de8622929f) (w 0xe924a7c94f0b0d 0x17c26c495186da 0x127c2b6495380ba 0x255e27484d292ab)) (q (w 0x256622784550fd5 0x16424adc88d06da 0x13a42c8495d8a7e 0x2586227872e92bf) (w 0x14ba4b1c44f0f65 0x10ec2094965850e 0x1dde3bb801092cf 0xb4c07f88e90585)))) (q (q (q (w 0x1b0e4a186c291d3 0x25a629484db12b9 0x16524b5c44f0f35 0x113c407496d8a7e) (w 0x25c635d86a692df 0xacc2c849738c66 0x16f434949758b2e 0x25de14382f08b7b)) (q (w 0xbca4bcc21d0995 0x1a8a4b9c4cb12e6 0x9c405b497b8dce 0x25fe26d859692fb) (w 0x1b1636286d70d49 0x1a8a4c0c5c105dd 0x133412a86a39286 0x260e26d851a9287))) (q (q (w 0x1914332c6df0cc9 0x195636f8654930b 0x261e198835b0c8a 0x25524c4c5410ff1) (w 0x13742c449558b36 0x26361ed841a9317 0x1a424c7c4dd0a21 0xcf41d249918dae)) (q (w 0x265602d83a09327 0x105a4cbc4350825 0x82425f499986ee 0xfd24cdc51b0a3e) (w 0xf0428f499d867e 0x15a449b852c933f 0x25a426349a18a82 0x123c2de82c492d3))))) (q (q (q (q (w 0x268e4b884ca8b7b 0x42309c8d70c25 0x24b432247218e42 0xe4322c3310006) (w 0x44407580e70076 0x24ba46bc195021e 0x1582496c27d050a 0x163e2c789a58566)) (q (w 0x15da0e5c1cb0021 0x11343cd49a7893a 0xee423149a98f2e 0x26b634186bc9357) (w 0x26be21d83670831 0x16524d8c36d0739 0x1fc38149b3886e 0xde42c849b58f22))) (q (q (w 0x26e6431845e936f 0x104c094841d02fe 0x106a4ddc3db131a 0x37c0a549999332) (w 0x26fe37385e4937b 0x6c44e0c3c908d5 0x167443385689387 0x117a4e3c541138b)) (q (w 0x239c37749c990d2 0x27362ce84071397 0x273e22585a30842 0x60a4e8c4770a69) (w 0x14ba4e9c2c311aa 0x14724eac4cd05da 0x239422d49d784e6 0x131a4ecc3ad072a)))) (q (q (q (w 0xac02249db89ba 0x277e259852093bb 0x102a336c9bf0cd9 0x146a4dfc353025e) (w 0x1aec33749e18706 0x218c23146a78d4e 0x2041d7818110c7 0x2796096817e93c7)) (q (w 0x279e37c818b0e39 0x30405e80270089 0x27ae19e83f493d3 0xac24f6c4210815) (w 0x2652158c3a3005e 0x22cc22f499580c6 0x16dc32086589167 0x13424f7c00306ba))) (q (q (w 0x26b434049f189de 0x12841d9850c935b 0x27d61ed879893e7 0x27de23188e50725) (w 0x1ea24fcc8d50585 0x16942cf87a309d2 0x27f6431817e93f7 0x118a4ffc3ad0a19)) (q (w 0xeb43d14a018752 0x6443914a0388c6 0x5c60b88742940b 0x117a503c5ed10a5) (w 0x1bbc2ce4a098cf6 0x283621789c89417 0x1bba507c4211391 0x1674372c6e50dce))))))) (q (q (q (q (q (q (w 0xcc2508c5830ddf 0xf4093464f8c9e 0x285637185849427 0x1bd250bc5ed02fd) (w 0x1a4a50cc6710d06 0x127c245859d11b2 0x6bc46448d98f46 0x2876379859c9437)) (q (w 0x23643cf4a1f8d76 0x1674372858891b3 0xa4400582288dcb 0x288e2e086f69443) (w 0x189a512c59d05ea 0xb0c37b86278c86 0xc043a14a278b3a 0x28ae18086e49453))) (q (q (w 0xe72516c1911391 0xc41ce4a2f874e 0xb41d24a318742 0x1e42519c99d067e) (w 0xc041784a3585a6 0x14344d6845a946f 0x28ee31382c69473 0x5c251ec53f1421)) (q (w 0x4406f80d7031a 0xee417b8701011e 0x19e4371845b0b12 0x16744e486eb0dda) (w 0xe843d185a10ec2 0x19e422d41719466 0x28fe2ce86eb0dda 0x1e5c1d687a30b42)))) (q (q (q (w 0x112c3d181711483 0x28f429c41718842 0xe0c1bc84db02e2 0x1e8c2d0838706fe) (w 0x1ea4210844b09d6 0x114c2ce417189de 0x1a4c35d86f3147b 0xfdc3d3849f0916)) (q (w 0x1d844a384d908da 0xe84199879f0f46 0x1ea43d185a1073a 0xec44e187009487) (w 0x1bac37686b50a1a 0x1e9c24f8a458b3a 0x1e7c3d185a107ee 0x290c3cb84510f52))) (q (q (w 0xdfc27981710f36 0xde427784eb0706 0x21e442f417189b6 0x291e03082289487) (w 0xde40b884130f31 0xaac51041718706 0x11dc29a853d09b2 0x1d841bc84f302e2)) (q (w 0xee40c9846082e3 0x23c37687010cf2 0xf7c2ce80110dd6 0x16a43b083a11462) (w 0x1e8c0b88a410f46 0x13bc1bf87a90842 0x287c35c4a218896 0x1e6a50fc50d0d73))))) (q (q (q (q (w 0x1c02510c4eb1442 0xde45104a418326 0xfdc4fac17113ea 0x29261f7839c9443) (w 0x29243cb84511489 0x1e8c24f83db0f32 0xde41c1837f0f3e 0x27ec4fa817109b6)) (q (w 0x27d62758a210f4e 0x153c32686770d95 0x15b415089fb8662 0x1b444f98a218aca) (w 0x291624f85a90d6a 0x1e6a525c49f0915 0xfbc24a4a4d87ee 0x1e5c1d68a39093a))) (q (q (w 0x136c1bc837f1186 0x10840b889f508ee 0x1062527c7a30896 0xe0c27984d9148e) (w 0x293c3cc847706f2 0x1d8427787a913ea 0x192419844f3949a 0x291e1d68a3e8c93)) (q (w 0x21f624a887d0935 0x13cc43e83ef02e1 0x5c627589f508ee 0x1ea42d084eb0f45) (w 0x1c8a0b8c17109de 0x13ce3c882d3035e 0x28fa4fac5530b21 0x27d43d48a4f8842)))) (q (q (q (w 0x1741d083a706fa 0x29461b184d50896 0x294e0c883fb0e45 0x112c2108a559392) (w 0x154c44f822894af 0x1d845288a570f52 0x281244fc36309aa 0x29463b08011020a)) (q (w 0x135244fc171113d 0x293a52bc21306a2 0x1e8c3cb83ad0896 0x1d0c0cb89c8949f) (w 0x29664fa841d088e 0xfec3918a4f0f52 0x227e0b8844b113e 0x1e444dd80ff0e45))) (q (q (w 0x115c4b5818d07f6 0xd9c209843d0e86 0x227e526889f0f32 0x1e4c4ddc14305e9) (w 0x1e6c22089f4949f 0x296e2d085a90f52 0x1e6452ec367132d 0x11ac0d3870094bf)) (q (w 0x102a530c3a70762 0x296c44f4a638286 0x215244fc7a302e2 0xccc440839d077e) (w 0x1bc436b86910916 0x11b426a8a330b3a 0x112c0b8836309a2 0x1e9c24f85a514cb)))))) (q (q (q (q (q (w 0x74c2b04a678f36 0x4406f82290a72 0x299c3cc899900c2 0x1d841b18a3309aa) (w 0xcc2533c57902e2 0x19dc19a864d8c9a 0x72423685fb0916 0x152c2a681f90a6a)) (q (w 0x217c2b685130a7e 0x1a0c36d86950d7a 0x28e422d84e30d02 0x1a061d6849f0b4a) (w 0x1e6434ac3670825 0x26a4340841d0842 0x1e543cd8a670f2e 0x1e8c3cf879d0ebe))) (q (q (w 0x1e62340c89f0f4e 0x1aec3798a3d132e 0x11b4199848b0d26 0xd8c1dd84d1073a) (w 0x1e7c3d1849f0b4a 0x28f4433856c8d27 0x11b429a46bd85a6 0x122c433c53f0de7)) (q (w 0x1b5c368869110be 0x169437586f10dda 0xaac2b04997893e 0x1672533c5350a7a) (w 0x1e8c3d385a5132e 0x230430149978f3e 0x152c16b81e70662 0x1a4442f856d091a)))) (q (q (q (w 0x1bc437686d70da2 0x1e5435e8a3d0dd6 0x127c2d2879d0ebe 0x15e4533846d0f4e) (w 0x180e43c856c83cf 0xcdc0f3469185a6 0x1e8c2288997066a 0xfe43918a5f0f3e)) (q (w 0x5c434086930f2e 0x1e6a0f3c89f0f4e 0x10744ae468194ca 0x19e4368845b10be) (w 0x1e5c1d685c30b4a 0x5c43cd844b0d02 0x227c3d3849f0b4a 0x79c3d4879f0f46))) (q (q (w 0xe8402a82288d03 0xeec26a891b0712 0x21e42b2469386c6 0x14fc349879708a2) (w 0x1a0422085910b2e 0x127c2d281710ec2 0x1e7c3d1889f0f4e 0x259a340c1e70f52)) (q (w 0x1a043cc469386ce 0x79e0f387a90d26 0xe8428f823b128d 0x1a061b183bd09aa) (w 0x168c3cb845114a9 0x7dc25846938842 0x1a4a0fbc48b0922 0x1d840b881e70d02))))) (q (q (q (q (w 0xe9c51f4681949a 0x1e6c0f381711336 0x167c3cd844b0842 0x266a349c6810f4e) (w 0x1a0434986eb878e 0x752340c1e702e2 0xaa448d851b0972 0x14e42c9837706fa)) (q (w 0xbca349c55313ea 0x1bdc32186370286 0x169c17b87930b3a 0x1e6c4d485970426) (w 0xdd41e3837d09aa 0x1a4c3d3899b077a 0x5c43b086810f52 0x50c3c9463783ce))) (q (q (w 0x8a411d851e8d03 0x2664209806106fa 0x79c0b884d50ec2 0x79e31b879906ce) (w 0x1c0231bc9850661 0x1bb60c9869384ee 0x1672378c6830ce1 0x290c3d148799446)) (q (w 0x84c527489f8f3e 0x21e417848c184f6 0x1e7c52587a290f3 0x10842c887a892cf) (w 0x272c2044985883a 0x127428e49978b3a 0x272e22085909353 0x299a511c23d0451)))) (q (q (q (w 0xddc2cb8a3d87ee 0x11dc26880651446 0x1d840b881e711c6 0x19c40a189ec947f) (w 0x23043c986350d06 0x1e642cb87a90896 0x28fc3cd836706ee 0x13440328a2306a2)) (q (w 0x79c47184770a7a 0x146a0f3c76102e2 0x22b42ce46718966 0x22b604081808ec3) (w 0x16943d348c1825e 0x70c23c4a2394b6 0x7b60de81ec88f3 0x11f20f7c1bd03dd))) (q (q (w 0x6fc114447d8386 0x8ae0df822a8453 0xa4a14ac1c10529 0x70414842938382) (w 0x22760e0889c8523 0x217a112c1b70449 0x1204256485f8b4a 0x153e242854e895b)) (q (w 0xd7a19dc3270675 0xca41ae435f8652 0xd6e194835a86bb 0x12ba113c1b7044d) (w 0x120425844af8902 0x154624285508963 0xa2a146c1b90519 0x120c273428b8372)))))))) (q (q (q (q (q (q (q (w 0xf5e19583d689cf 0x88a1ecc32b07b1 0x6d40f54223836e 0x7a60da81e883d7) (w 0x11ca19cc3270671 0x6ec23844738376 0x11d60dd847488e3 0x252a44dc44f1135)) (q (w 0x114c429494b8b4e 0x27b622589ec90a7 0x21ba44ac5a51129 0x16a44d5486f8b4a) (w 0x18660dc86189357 0x27624a3c1bf128d 0xca44f749d98b52 0x245e0e1891693df))) (q (q (w 0x27da498c1b71261 0x11544f149f7889a 0x283e2258a0e93c7 0x28e24fec44f13f9) (w 0x63c4294a398b52 0x16d62da8002947f 0xa2dbc5b70005 0x16c400145af8b5e)) (q (w 0xe2d980028b63 0x342012c5c50049 0x17cc0e440d18b9a 0x17162fa81c88b67) (w 0x7222e6c5f70391 0x17ec0e445f38bf2 0xa9630e82a48393 0xcc22fac6470661)))) (q (q (q (w 0x1bdc2ce43318c96 0x177e37385de8b3b 0x922eac6d70ba9 0x1b5c06840258dae) (w 0xa9636b82a481a3 0x175a2e4c6bb0b91 0x190c2ec45d78d06 0x178632185e08bb3)) (q (w 0x18122fbc6df0d0d 0x1b842d745f98dbe 0x171637085c48b5f 0x16c22fac6e10be9) (w 0x1b3c2e645b18d9e 0x17ee36786488b9b 0x17ca001c6b30005 0x1acc19845f38d66))) (q (q (w 0x16d633b85b48663 0x1822302c6770c99 0x190430b46098c82 0x16de32085b68c2f) (w 0x420dec1bd0021 0x70c00841cd839a 0x6ce0d980108387 0x420dfc1bf0021)) (q (w 0x1dac00841c18382 0x19063bc80108c3b 0x42321c77b0021 0x1e0c00846478f0e) (w 0x192e3a080108c93 0x42326c78b0021 0x1bfc00846778efe 0x2600481d48023))))) (q (q (q (q (w 0x752006c00d03a9 0xcb4239400f801e 0x11c6196847083ab 0x752239c32d08e9) (w 0x11fc23841d588fe 0x11ce23f847288e3 0x245a23ac44d13b1 0x64c4f1468380c2)) (q (w 0x1ace2d18a0e8d0f 0x1e8a35dca350ad9 0x216435d849f0dd6 0xfe43d38723118a) (w 0x1aee0b8879f07ee 0xe72367c89f0f4d 0x114c35d46d78666 0xf1c1fb899a8d77))) (q (q (w 0x5c435d8a230f46 0x1aee0f383db0f32 0x38c11481d30521 0x1b86190851e8dbf) (w 0x11ac1fb83ef10fa 0x13440f3837706ea 0x1aee35d817108ee 0x1ea2373c6e10f45)) (q (w 0x143426d84dd1396 0x1bde35d87a1093e 0x28da37fc8e70cb9 0x11e429a47418272) (w 0x240e0476b8d76 0x1bdc3d14779801a 0x110c23583a7078e 0x245445b87410e86)))) (q (q (q (w 0x1e5a37bca1d1416 0x1d063cc845111f2 0x11044e5837f08d5 0x1d043c986f70f52) (w 0x1bde13d879907de 0x289a3bdc3770741 0x9ec3c884f301fe 0x1bdc1fc872308a6)) (q (w 0x1e6435d84790a6e 0xfdc3d3876b0f3e 0x1dae1c1851e8def 0x1ea43d184f51395) (w 0x1e9a3bfc59f0b4a 0x1bdc3bf878387ee 0x1ba442c85648def 0x227c22887968dd3))) (q (q (w 0x227a3bfc3c70776 0x266a3c3c79908a6 0x1dfc3c3878b89ea 0x14fc35d847914ce) (w 0x1e1e3cc86f70f4e 0x245e25284a710e1 0x161a3c3c3f70f0d 0x276620e84431452)) (q (w 0x1d024f1c6b90a21 0x276437185c307de 0x1d0623384410f52 0x170c36884f30ad1) (w 0x1d0423584530f4e 0x1e643d3877f0f26 0xfdc37b87870a7e 0x1e8c27a86ea89e7)))))) (q (q (q (q (q (w 0x1e9c2cf85a50f52 0x16d430d46eb87ee 0x13ce37584f28def 0x52a375c3651205) (w 0x37c533859702b6 0xdd423583f70a7a 0x2664209836906f2 0x1aec1ed843508f2)) (q (w 0x288c3d144f389e6 0x6023a0c37f078e 0x1e1e1cc877f91de 0x1c043a18081025e) (w 0x27660c381b10352 0x1e8c4ed89711439 0x22ec2054a0f8f42 0xc0421481390b12))) (q (q (w 0x28a621489be9177 0x276a379c3cf0de5 0x11b429e4a3788da 0xf240d3846a949f) (w 0x25c451b41a78886 0x296e45d8792946f 0x2041ca4a5f86a6 0x29840d387010ec2)) (q (w 0xd4c52f87430886 0x1aec3d087a309ba 0x297e1dd88c28ec3 0x11ac52d81a90e85) (w 0xeec52f835106ee 0x137427987610f2e 0x1d8635d87a10f46 0xd441a988c30f2d)))) (q (q (q (w 0x297e094816e94b7 0x28fc349c6930a41 0x1bd435e85bf093a 0xf1c3c8879301fe) (w 0xfdc1fc87a70e46 0x2448146bd8ec2 0x14e23b0c00d001e 0x298613d8a3f879e)) (q (w 0x27123bfc77f0729 0xfe4391879105a6 0x1e9c1bf89cb0a7e 0x1dfa532c6bd0f52) (w 0x165a3bfc0810762 0x230c1bc8a69863a 0x29b627a8a6894d7 0x29ac3cb877f0f46))) (q (q (w 0x6a43808743025e 0x11ac0c38a5b1386 0xf3c5274a6b8882 0x29945354a4f84f6) (w 0x1ea427986bb0f42 0x1b9235dc3f70d7a 0x1af63d087a309ba 0x1dfa372c94d05e5)) (q (w 0x12cc4f04a65831e 0xdd421a887e94d7 0x278e26e89e294df 0x29be35d8a6f0f31) (w 0xde43cb8a650dcd 0x104c094835106c2 0x1c0439183db1332 0x10d423589c3035e))))) (q (q (q (q (w 0x29961bc85968dcf 0x29c61fa83431205 0x1e62539c51b0f45 0x1aee53786bb0dce) (w 0x1e62373c3750825 0xd0c1fa4a6f88a6 0x104c1b088fa94eb 0x1aec537843507b6)) (q (w 0x167c53587a68d77 0x110451187a90f46 0x1aec3a084f30706 0x1e8c27a86e089e7) (w 0x1e0c2cf85a50f52 0x1aec3a084f308d6 0x1aee2cf878289e7 0x1d0616f82e30ec1))) (q (q (w 0x12a4255823510e1 0x143428885851126 0x1a72511c6b50dc6 0x17b40c04a6b8c0a) (w 0x276a53cc12f14ef 0x1504237885f123a 0x26545188902923b 0xc440b64a7b8822)) (q (w 0x138c4384a7d8e86 0x2a061a8841294ff 0x165a460c8c10e01 0xacc2ae4a838566) (w 0x5bc06a80f2950b 0xc41fa4a8782e6 0x159424e851a9513 0x164454285969517)))) (q (q (q (w 0xcea546c37f150b 0x7c2fa8a8f8ca2 0x159442283950952 0x231437a88590cc2) (w 0xc443a14a91875a 0x107421185951527 0xeb437a88ab08b6 0xddc2684a958f46)) (q (w 0x131c11984e6952f 0xc442cb4a99899a 0x1d0c20e84f51537 0xc2c3b04a9d8846) (w 0x147c25a8241153f 0x16442c9837d0a36 0x18dc1ec4aa189ea 0x27361a989cc8c6f))) (q (q (w 0xe54422801f0675 0x8bc1794aa3875a 0x16540e4879305ee 0x1d7c3ce853f0a8a) (w 0x100c2944aa5883a 0xd4c2028471154a 0x181432886891546 0x127c25584a90bea)) (q (w 0x1e543ce850d0a22 0x16742e083ad083e 0x1bd433088c51246 0x12b2551c5c30d6a) (w 0x27142b284ad83fa 0x21642378527154b 0x1a6c3578a99118a 0x27341e885f50bf6))))))) (q (q (q (q (q (q (w 0x149e505897b06a6 0x1d0c18884470b2d 0xd442034a99831a 0x79c23b83cf09a2) (w 0x2aa61e783f4954f 0x2aae3d18a470f35 0x1e6a556c5b90d61 0x1e5c3d187a71546)) (q (w 0x2a8c26d8a849547 0x2a42551c41d0a4a 0x170c54a8a450a7e 0x1e8c3d487950f3a) (w 0x136c0b887a106a6 0x238a522c7a50f4e 0x10143d082f30426 0x167454885c106a6))) (q (q (w 0x121c20f87950f3a 0x1e4c29f82f7113e 0x1e9452289850b2e 0x2aac20e841f1546) (w 0x1e5c3d3879b0f46 0x13d43d44a458f52 0x2a5613b851e9523 0x116c1d383af0e02)) (q (w 0x117a551c6f51156 0x2a9c4cd4aab8322 0x13d454c89c8954f 0x1e6452287a90f36) (w 0x2ac61888594955f 0x108c3a18a911535 0x1e6c5228aaf083a 0x1032522c7a90f32)))) (q (q (q (w 0xea429349d593aa 0x7e42b3452788b6 0x160a557c4ab0a26 0x10845234ab389ba) (w 0x115c1c58a44956b 0x2ad655a8a458802 0x2a8e3d484e91545 0x15942c1849d1305)) (q (w 0x231442c8aa30a82 0x116c1d38a0b11be 0x7224c1c6f51156 0x161c14f81fd09c2) (w 0x271c30285650b06 0x273429383d10a82 0x116c1d489830f42 0x282c455885911be))) (q (q (w 0x1e543ce86f5118a 0x2ad43d187a70ebe 0x260e2108a448a4f 0x9dc29045278a4e) (w 0x1e92551c49d148b 0x160c548417182e2 0xea431b84db07ce 0x22ac205845b019a)) (q (w 0x282c37a88e711be 0x5c43d08353139a 0x2a9a0b8c7950f3a 0x239c455845b074e) (w 0x1e940b88a0b0dea 0x2a4652387a30a4e 0xea431b83e71515 0x102c22d80cd074e))))) (q (q (q (q (w 0x1bd442c88e71156 0xd4c4e688c51416 0x1e740b88a910f42 0x1e8c29387a70f2a) (w 0x11dc5334171948e 0x2a2e23b84d08a4f 0x2a462b682a10a9d 0x15920b8c98302e1)) (q (w 0xc4419249839522 0x2a9e2ab85369523 0x1a6c46288591549 0x12b42b4469b8bea) (w 0x1bb423144ad8aca 0x2a9628d851d074e 0x138c28882350b09 0x11c429582990392))) (q (q (w 0x159425486050d12 0x248c2a089c7155e 0x282c46f88c510b2 0xc0a557ca1d122a) (w 0x1614511829f046a 0x10ca181c541138e 0x14d2219c5fb0cea 0x33c1eb4675879e)) (q (w 0x79a067c52b0a52 0xd9c2684a2387b6 0x13a45424ab589d6 0x2a962758aa4956f) (w 0x10641ee81491205 0xc240064ab98826 0x12541a18ab89577 0xe4c1a88aa508fa)))) (q (q (q (w 0x15941d4849d0692 0x1e7429285410d36 0x198446288590f2a 0x121c27e86f51156) (w 0x2af608383f4954b 0x51c48183ff0686 0xf6c209841706d2 0x115c3d38aa50f4a)) (q (w 0x10ac0b88799083a 0x1a4a552c42f0e86 0xd7a349c3a7075e 0x2afe1cb8393009a) (w 0x1a4c067848908de 0x17ec2f586570cca 0x15042b2849d094a 0x216449187950f3a))) (q (q (w 0x10ac37a8661118a 0x1a4e1bd80b88913 0x3e40158723033e 0x21c07b85b707ea) (w 0x193c0c0817f00f6 0x1e741d383a908b2 0x1d0c215875f0f2a 0x1c8a560c013085e)) (q (w 0xe4c0c88333157a 0x1a1c3808ac108c6 0x4a403181471206 0xf6c209841706a2) (w 0x2af62178743083a 0xeb434d84890f45 0x10ac3ca879d0752 0x12243cf469b8a82)))))) (q (q (q (q (q (w 0x2af43d287a7154a 0x221437a86611156 0x12260b887990b3a 0x137431d83030a21) (w 0x217c2548aaf0bf6 0x159434d84890f46 0x10ac55e87a50a82 0x1d7c3ca879d085e)) (q (w 0x170c0b887990f4e 0x231442c859d110a 0x22ac3308a0b11be 0xc0e50e89150dea) (w 0x1074244c4f51509 0x18ee29283030f52 0x1a6e288825b1521 0x1594254818d0865))) (q (q (w 0x231442c87950f3a 0x2a4637a88ab08c6 0x14fc2ca818d1525 0x118c3d4841d1522) (w 0x2a4637a88ab075a 0x1d0c16484db0d35 0x2a442168933150a 0x1e8c1d68463030e)) (q (w 0x10743d385250c76 0x1bd445588c510b2 0xc0c3d48a1d122a 0x9dc291463b82e2) (w 0x260c24e84f50d37 0x1e543ce86050d96 0x67c05c49838f52 0xdec1fa83ff0056)))) (q (q (q (w 0x6040bf807b01ee 0x10b43a181471206 0x11643d187011306 0xe9c1d483ad075e) (w 0x18c09484570f4e 0xf6c20e84170826 0x2812015c7990f4a 0xfd44c1ca51020e)) (q (w 0xac23183930666 0x104c20b835100c6 0xc0c31d87a507b6 0x221442c86611156) (w 0x10742ce88c50dea 0x240a015c1710f32 0x9dc192430387ba 0x161c16482f70c77))) (q (q (w 0x61c50588df138a 0x21645518564940b 0x260c5384a51918a 0x104c20b836901be) (w 0xe1402d80b894e3 0xfd44c1811b1332 0x1c8c53889e10926 0x29c61ed81870322)) (q (w 0x14e453881e708f1 0x15043d283db0a6a 0xe9c4e48a050a7e 0x281637a88ab08b6) (w 0x1222538c4e91529 0x6343a14a918a4a 0x11e2549ca91087e 0x14fc53885351542))))) (q (q (q (q (w 0x2a4c3d283db14a2 0xebc3808a050f52 0x2724455845b074e 0x1e9c52387a30dea) (w 0xae0b887990056 0x8a20b8c287129d 0x1504559494f847a 0x61c0c68a7c940b)) (q (w 0xddc5454a5188c6 0x29f607b83f494e3 0xa842dc86b109c9 0x217c2b6823703f2) (w 0x19f448a88590a26 0x127c22d8a390cfe 0x2a8e458817e9527 0x2a9608381051205))) (q (q (w 0x53a557c3c708d5 0x2ace20b85390252 0x1c8a560c5f703a9 0x28d61fc89c7146a) (w 0x1e6a561c3510831 0x1e943d3802b146a 0x11c42944a358f52 0x1e6c2798a34958b)) (q (w 0x2a342354a358056 0xac3cd8a350882 0x6c44568700958f 0x106437a81290b7e) (w 0x1e6c51a8a8506f2 0x28d656381870056 0x6a43a181b11181 0x28d43cc86f50b7e)))) (q (q (q (w 0x2b1c0c3802b0f36 0xac3cd8ac708ce 0xae015879b09e6 0x15da460c38309a1) (w 0x21a42304a358a7e 0x2b261ba8418958f 0x131a565c3ad10d5 0xcc0f64acd8afa)) (q (w 0x2b4627a8590959f 0x10641e7835112d1 0x2b3c24a4969882e 0x10744e44acf892e) (w 0x125c019830295a7 0xdd428d4033892a 0xdcc01984cf0607 0xce25984170832))) (q (q (w 0x1c0427582770a39 0x12cc01981290d0e 0x118a019c79b0056 0x2b563d183ad14a6) (w 0x22ac3cd802b0066 0x11ec55a40338dea 0x22ac0198ad515af 0x1e643cd802b0dea)) (q (w 0x2b5603082288067 0xac25983a713c1 0x14fc3a0857695b3 0x107426d84ed0b06) (w 0x19ec46f837d0a36 0x1ea42598ad908b6 0x1d0656b802b083a 0x1e8a56bc4eb0a35))))))))) (q (q (q (q (q (q (q (q (w 0x10743cd8741148e 0x165a3a0c7990066 0x136256cc4f11236 0x2b5620c8ad915aa) (w 0x1d0c569c18d15a5 0x1e643a08033087e 0x51c20b40338f36 0xda448183dd0e83)) (q (w 0x272421787431572 0x12cc24a83430f52 0x1c8c0c8802b08fa 0x27da55cc02b07f6) (w 0x125419983ef1502 0x19fc48a850d093a 0xaa4fbc3ad08c6 0x13744fb8a8194a6))) (q (q (w 0x1e8423e8ab90f46 0xa0429549f78f52 0x18242dc82230a92 0x160a2a4c75f0f3a) (w 0x1524327842b0a8e 0x1434288822f0946 0x13741ab89f30992 0x1e743d18a0f075a)) (q (w 0x1b8c35a846f0f2a 0x25ec46289230b86 0x33a2a3c7a11416 0x7de0fb838d159a) (w 0x18142f5869d0cca 0x118c4e483a90856 0x26442e1867908de 0x282c4bd88c51246)))) (q (q (q (w 0x1e7c2a384fd14a6 0x1e543ce87a913ee 0x1e643d2802b0ac6 0x151e01987a10f36) (w 0xfbc20984f50605 0x2a6a181c4b3092a 0x2a04231454989b6 0xc0c3d18869075a)) (q (w 0xf9432743038056 0x21c29483a90b6e 0x118c4e480fd01f2 0x2a6450b81810a7e) (w 0x1d7c3ca879d0b22 0x1bd42df85c30cf2 0x280a07cc8c51246 0x4a407c819109ea))) (q (q (w 0x25ec1fd89690e46 0x231450586791246 0xc0c3cf846f0b86 0x1e643d2802b0a8e) (w 0xcc3d0847d0f36 0x107452a802a8067 0x27c2019c79b0066 0x17e411140f986ce)) (q (w 0x248c29440fd8b66 0xfdc0194223918a 0x127424740338056 0x151e18a85968607) (w 0xc543b045f989e2 0xf542db46098626 0x193c3c989d50442 0x1d7c3ca879d083e))))) (q (q (q (q (w 0x13ec2cb4665899a 0x1c041e58a4489f7 0xfec39186b30336 0xac52387a30966) (w 0x16524f8c0330842 0x107421187430c12 0x108c2fc874293ef 0x18242cc45f9883a)) (q (w 0x107421184db0e86 0x1ad41d68a470a1a 0x12cc25b85c30f46 0x1ea4019849d0ade) (w 0x1e8a501c02b13e2 0x294e1d383ad1142 0xfec391819110d5 0x1ea452aca530056))) (q (q (w 0x1482540ca0313e2 0x21141c987a3074e 0x125c56783330402 0x11f437a8661092a) (w 0x1e82422ca031502 0xcc422835314aa 0x1e6c50189f10f52 0x27c62758a94908b)) (q (w 0x1e8c1d383af0e02 0x1e6c2108a4708b6 0x280e01985c30cf2 0x13bc39189851555) (w 0x170c33c879b07f6 0x280c3d4856f0066 0x199455549858056 0x11bc2458337066a)))) (q (q (q (w 0x12744c287a106a6 0x1bc42e186790f36 0x25ec46289231322 0x1bd41fd87231416) (w 0x1e9401988450f3e 0x2a6c3a149858056 0x118c22d8197083a 0x280c3d484ef14a6)) (q (w 0x1c8c2e186790f36 0x26164c2802b07f6 0x66c1d3869b0e01 0x19e4555879a8d37) (w 0x280e1fd87230b86 0xcd43324a538056 0x29562378353066e 0x12441d4801d0cc9))) (q (q (w 0x294c52a83930732 0x26143d0835308de 0x1bc44c8892312f6 0x1bd44628a0b0cc2) (w 0xcc3cd88450f3e 0xf1c56b40338f4a 0xac1fb8032908b 0xeb426e8a388067)) (q (w 0x1e8c2598478930b 0x12742b789850a6a 0x3fc0bf49858f42 0xe0c1bc84129473) (w 0x295621d89f494a7 0x1aca540c3db14a5 0xac1fd87230322 0x1a6c3d14a998f36)))))) (q (q (q (q (q (w 0x291c4e4898508b6 0x19e42df8661157a 0x79c39185c30dea 0xac1ed83fb1502) (w 0xcc54c87990f36 0x2964391469b8f52 0xac3cd83fb09de 0x291a4c2c0330d36)) (q (w 0x12cc25b87a313ee 0x1a6c01585530f36 0x2a843d14a598066 0xac2a9879b148e) (w 0x27da54cc0330d36 0x29642bb8a9905c6 0x1a6c01585530f36 0x7441484a598066))) (q (q (w 0xf3c1ef89cd13ee 0x296423c85350a6e 0x1a6c01585530f36 0x26164c287a10066) (w 0x1e644fbca8114a9 0xac019869b130a 0x1a6e27b85928057 0xae01984f30055)) (q (w 0x1252019c3510dad 0x14c4c34985867a 0x295603d8180930f 0x17452cc23f0451) (w 0x230c23d84d909a2 0x23c4814a818742 0xa742a84a998122 0x164a550c5290a5e)))) (q (q (q (w 0x4a452a4aab89e2 0x2af621e84189573 0x230a566c0f70305 0x1ec5664ad786c6) (w 0x2b6e2778a84959b 0x116c1d383631501 0x1bd4455802b0f2e 0x1741d04a818f36)) (q (w 0x2b7e1b884d915bb 0x2b861b68ab90831 0x106453dc0e114f5 0x7b2571c36d10f6) (w 0x2b9e1d18ae5805e 0x261419e849b040a 0xac3cb8a8108fa 0xcf41de887c95d3))) (q (q (w 0x2a0423e8ae91406 0x2b9a574c02b0f2e 0x161a573c205067a 0x194419c4aeb8a82) (w 0x150c24685f50046 0x236444f849f0766 0xac3ca879d0f46 0x2bb646289910f3e)) (q (w 0x17c20389831551 0x260e1ce83a306a2 0x122c24e86ed0a41 0x1e7c4c18aa98666) (w 0x1e5c4e4845b15da 0x170c33c846f0056 0x23144c886f50de2 0x1e943cc87a70f3e))))) (q (q (q (q (w 0x2bc61b0839c95df 0x272422d8aed1552 0x19e4237802b0f2e 0x1e7c46289910b86) (w 0x2aa63d28aef0f4e 0x2aa4576c3a708b5 0x1322554c5c30cf2 0x72426f850f045e)) (q (w 0x15b4246860503ea 0x127c1d985430a8a 0x1e543ce87a3113e 0x1b4435a846f0ebe) (w 0x25ec46289910b86 0x1e82577c79f1416 0x17d43284aa99552 0x2a045748aa895e7))) (q (q (w 0x2a7a540ca030f36 0x7742464a9f861e 0xae42b341dd894e 0x2aa654f8594894f) (w 0x2a64574c3510741 0x79c1e783df139e 0x280e50187a6939f 0x260c3378a3710f9)) (q (w 0x117c22d83a714b6 0xac3cb833d10d2 0x21f251bc5630f46 0x1e5c19e8a5b88ee) (w 0xe9c4c14af58056 0x2bde33c86f108b6 0x158c57a8a370f41 0x1e6c5408a030f52)))) (q (q (q (w 0x19e45768af0946f 0x28dc576c7990b86 0xac3cb879b067a 0x8d40fc8266946f) (w 0x1e8435e84dd0a1e 0x1c0432789cf0c2e 0x15b41d383b90766 0x19e435a86d108b6)) (q (w 0x1e7444f85c30a96 0x127c01587970f2a 0x227a133c7a30f3e 0x288c23c85350a7e) (w 0x1ea4133879907b6 0x28dc3cd8a811406 0x1bd457b89c884cf 0x1e5c19e879b0b86))) (q (q (w 0x1e6c19e8aed0056 0x1d0230bc02b0f2e 0xf840c68743087e 0x19d420446bd9532) (w 0xccc46c814308da 0x1bd429f86f11306 0x116c1d38793113e 0xac3cb886908be)) (q (w 0xccc5178a928ceb 0x11e44b384c306da 0x217c29f853508da 0x19e433e868d10b2) (w 0x1e7c3d1875f0f3a 0x273e1b083a092cf 0xe9c1dc87010d7a 0x1e8c4b3845f08b6))))))) (q (q (q (q (q (q (w 0x19d43cc83db0af2 0x102a33ac02b0f2e 0x50c35ec6f50de2 0x227c43388d892cf) (w 0x99c30b867490cf 0x99e540879b1406 0xe8230bc07b0741 0xd8c42b467586e2)) (q (w 0x28be1bc851a9447 0x79e1b18a4903cd 0x222a51bc3630739 0x64c22f4a939372) (w 0x2a6447387010cf6 0x27ac1e783df080e 0xd941b08aa50f32 0xcf4461888106a2))) (q (q (w 0x239c4c18798954b 0x282c4e483ef07b6 0xffc552847914ce 0x1e5c540879b03ce) (w 0xef450185630056 0x79e015879704ce 0x266a4c1c2a90521 0x12d44eb4aa586f2)) (q (w 0x1a063408a5495db 0x2b341fa83db0f32 0xe8c22f8685110a 0x1e2a566c02b0f2e) (w 0x1e5c5668af5867a 0x1e5c1de85630056 0x4141fa4acd8056 0x2bde1d18a9907be)))) (q (q (q (w 0x1c8c38083c515ea 0x158c56681910326 0x280c0f3802b0f2e 0x79e540879b04ce) (w 0x118a133c6050d95 0x261a501c50d135a 0x25ec48a84c913e6 0x11bc5058a1d141e)) (q (w 0x137401587950f3a 0x232a4c3c7a10f46 0x273c03d81810252 0x19e42df8463074e) (w 0x1e6420e85c30dea 0x1ea43cd81e70842 0x1332465c02b0f2e 0xf843a04a0f8442))) (q (q (w 0xb41f189ea87c3 0x230c1d1805f1206 0x1a041d24741867a 0x2a0619e879906e2) (w 0x1e5c566c33d1101 0xf8c5194af58056 0x2a044818af50736 0x1e5c34288850e82)) (q (w 0x222c3c9439b8056 0xcf434083a29503 0x24a57ac02b0f2e 0x2bd419e8881077e) (w 0x22141cd80070016 0x1e6401587970d0a 0x1ec2f68a808737 0xe6c23183a70746))))) (q (q (q (q (w 0x1e640158797067a 0x2994461439b8f36 0x182423183a714cb 0x12542e182050cf2) (w 0x1d0c1cd847d0936 0x232c3cd87990846 0x1e5c19e81e7083a 0x80424c439b8056)) (q (w 0x38406d89ea8c13 0x2bd61b183a09503 0x16fc01587970d02 0x19e423183a70dea) (w 0x122a57cc79b0b86 0x1994280848d0046 0x2bbc5508403098e 0x1bc43cf857908de))) (q (q (w 0x282c49a897b0dea 0x181436588c51322 0x1e543ce87a30766 0x19960f3879b083e) (w 0x118c3328af90f41 0x1e6c46585c30cf2 0x134c1b882288ccb 0x17e627485f909a2)) (q (w 0x1ac41ea80230b6d 0x2754110848d0916 0x8cc3c9849d09ce 0x13d426384cd0a36) (w 0x1d7c3ca839d06a2 0x11bc27e87990af2 0x29541d043d58f42 0x136c2638351080a)))) (q (q (q (w 0xccc245849d0a36 0x264423183a707aa 0x16fc378897b126a 0x1bd450588c50cf2) (w 0x17e43d0846f0b86 0xe6c3cf847b0cca 0x232c3cd87990f4a 0xe6e015879703ce)) (q (w 0x2b821eac6d10ac9 0xdb41d383a510c6 0x79c20e879b15c6 0x10160158797067a) (w 0xd844668ab90749 0x2b9c1d38863067a 0x101423e89850936 0x232c1cd879b067a))) (q (q (w 0x7b2202c02b0f2e 0x140453945f98402 0x136c199848b093a 0x2ae426383a70746) (w 0x16fc4bd899108c6 0x1bd450588c50cf2 0xd443d0846f0b86 0x1e6c209841710f6)) (q (w 0xac3cb81e7083a 0x1e94202879f0736 0x1e4e1b68ad48ccb 0x118c4b483a714f5) (w 0x282c33c897b126a 0x1e4c3d0846f0b86 0x232c0f3841d0f36 0x11ec01587970736)))))) (q (q (q (q (q (w 0x19943d284050f3e 0x99e1338aa08737 0xccc2a988670f4d 0x1a041d083a3136e) (w 0xe6c20e802b0f2e 0x118c1d381e71196 0x2be43cc44058f36 0xd442a484c68ccb)) (q (w 0x1a042fb83a103aa 0x118c1d383b30bd6 0x282c2df88ab12f6 0x1e543ce87a30dea) (w 0x149420e802b0f2e 0x1d0c20f88cb0736 0x1e843cd81e70846 0x79c3328487153a))) (q (q (w 0x15263cd87991196 0x1baa332c3790739 0xe8c1d083df067e 0x1e5c1cd84050d02) (w 0x1e6c23183a70056 0x13d44fa899a880b 0x22ac23183a7080a 0x10742a486f50b7e)) (q (w 0x1e6c0f388cb0736 0x154c36744058f32 0xd8420945498a7e 0xe6c0f3841d07b6) (w 0xe6e0158797080a 0xd844668a7b0825 0x1a064d68512880b 0x1e64367c33d15e1)))) (q (q (q (w 0x1e5c3cd81e70842 0x2b0a375c7a90056 0x136c54c84c7028e 0x1bb44bd851f139e) (w 0x1e7c4c3846f1416 0x107457186eb0f42 0x64c38087a50856 0x10843cc842f0e86)) (q (w 0x1e6c1cd81e70f52 0x1c041df802b0f2e 0xe6c01587970326 0x2a6452046eb8f36) (w 0xdbc19f89028ddb 0xf8437683a10746 0x1e6421787430dd6 0x79c20e87a90842))) (q (q (w 0xac3cb879b0736 0x1e5c1df87008dd7 0xe6c0c986eb0056 0x1d043cb46eb8f36) (w 0x2a0452846ed8056 0x22ac0c8872301de 0x1bac22c841d0dea 0xe6c0f384230e86)) (q (w 0x1bb401587970f36 0xac3cb83bf0f32 0x1bb63cd839b1482 0x14fc44f83fb0f4d) (w 0x64439183110b2a 0x79c2118743083a 0x1bb43cd839b0dd6 0xefc57b46ed8f32))))) (q (q (q (q (w 0xe6c0c88723067a 0x1d0601587970f36 0x10743a085491561 0x1e6c0f384230e86) (w 0xe6c3768a410dd6 0x1e622a4c79b0f32 0x1e6c0f38549153a 0x107420245498dd6)) (q (w 0x1524015879703ce 0xac3cb83bf0dd6 0x79e1cd879b1482 0x1e921cdc541113d) (w 0x6a4235454989e6 0x79c376c3bb0dd7 0x5a23a0c02b0f2e 0x110c3a047938612))) (q (q (w 0xd8c23e474183ce 0xe6a431c87d073a 0xfdc19e87a71336 0xac3cb81e70776) (w 0x11ac47c83830737 0xac3cb81e70776 0xcf443148678f52 0x1e5c0f383bb113e)) (q (w 0xac2431c7a70056 0x11f428f849b0156 0xe741b18379154a 0x136c50840ab8746) (w 0x150443180ab0736 0x79c1dd83f70f4e 0x10a4292802b0f2e 0x1d043a187a90f32)))) (q (q (q (w 0x22d417940ab90ce 0x10542f68ab88563 0xe741d0818707de 0xeec21a836108d6) (w 0x2ac015879703ce 0x79a055c1e70a92 0x110456d439b87ee 0xe6c0f380ab0a93)) (q (w 0x1e7c23788d88e83 0xeec1d188eb0666 0x1ec015879703ce 0x6a43a1812f0302) (w 0xeec220846b030e 0x79c055802b0f2e 0xe6c3d3859d110a 0x1e943cc87410f42))) (q (q (w 0x2ac22084888e83 0x13cc3a0839b03ce 0x10dc202439b83ce 0x1e5c1dd80ab0736) (w 0x2aa2015c1e70056 0x1652055c4b90ade 0x9cc3b08a9f0ab2 0x2ac28d852109ee)) (q (w 0xe6e1c1859283cf 0x101625c856f153e 0x10143a0c4f50a35 0x1e8c2d387a703ce) (w 0x10162d187a90b52 0x13d42cb89d7153d 0x1e9c055c37d0156 0x1ea42d487a30b4e)))))))) (q (q (q (q (q (q (q (w 0x1e7e3cd84050b46 0x1e7a431c6bb0055 0x219e01587a90d76 0x274a44fc44108d5) (w 0x16943c148b581fe 0x1e0e015879f0f46 0x27a465c3f70f3d 0x16e419d806b0032)) (q (w 0x17d432782d70ca2 0x14fc21383ab0ad6 0x16642058395052e 0x172432f89d90ec2) (w 0xc8c24388e710b2 0xd4c12d820904da 0x266c2f285e70bd2 0x13d445687a10a3e))) (q (q (w 0x1c04040812f0a92 0x6a40d887230e86 0x11042358187035e 0x1e543ce849d09e6) (w 0x165200cc7a70ebe 0x643a0406b8aae 0x27e2ab85928033 0x1e5c3cc88cb0031)) (q (w 0x1e0c433802b0f3e 0xac3cf8783078e 0xb5e2e082f28033 0x16a43d183bd0809) (w 0x1e6a00cc0190056 0xc8e3d4801910c6 0x12221d5c0191499 0x1e8c191840589e6)))) (q (q (q (w 0xac1d587a70b4a 0x1e6c22080190f36 0x79a00cc3230032 0x1e8c2d387a70876) (w 0x2ac2d187a90b52 0x168c3d387a30f52 0x6401585a70b52 0x10120f3ca4d0157)) (q (w 0x1e9c2d287a3086e 0x1e6c35d87a903ce 0x6600c802b0156 0x13d42c8856f0a35) (w 0x2ae2af85768057 0x29fa0f3c46d0919 0x1022191c54d0a96 0x11dc26c43ab8272))) (q (q (w 0x109e1808588880b 0x29fa2afc33f1101 0x16da255c4a90956 0x16d22b5c13b027e) (w 0x23d22ccc13d0282 0x343b245f58796 0xbc2fc46bb801e 0x1aee00486ba8bf3)) (q (w 0x104a380c0f713d5 0x11aa3a0c41901c2 0x81c4ee47438786 0x1aea3afc0b9017a) (w 0x123a3c1c30d0612 0x5ca3cbc56d10da 0x27a206ac16f01aa 0x165a3ccc0c1041e))))) (q (q (q (q (w 0x1d923cec241048a 0x276a3cfc091011e 0x90428f46f38de6 0x36c4ca87648f43) (w 0xb7417086ba8f4f 0x4bc229818090c7 0x232e1c184d490cf 0x8a246cc3fb0e5d)) (q (w 0x11e42b084d503a6 0x5c2475c53d0a72 0xc0447588130a82 0x1d0420e843b102e) (w 0xfec1b08a53102a 0x37c094800b0b36 0x1d3c1ee89591502 0x5c644687c9028e))) (q (q (w 0x18d42df861702f9 0x1b920bec95905e2 0x14fc26a85870426 0x204c29e853908f2) (w 0x205c180817d050e 0x1d0420e843b06fa 0x4a42cd836114a6 0x25641ee8a8101be)) (q (w 0x22343e481470e9e 0x5c44b080ff0312 0x258c44681470e9e 0x26c41bf84d082e3) (w 0x185e04983a082fb 0x1b9620a80db0eed 0xc0448f894d1315 0xcfc04883a291d7)))) (q (q (q (w 0x253621d84169207 0x22344ac8a330dc9 0xdf402d84148dcb 0x25861b7839d074a) (w 0x2b7a372c37d0dc9 0x134419f877706fe 0x26c24b4c95b12b2 0x11ec268896906fe)) (q (w 0x22344ac83dd07b6 0x173432b496992b6 0xe724c3c35b053a 0x22344b083f50dca) (w 0x22344ac836112b2 0x26540b887768dcb 0xcfc20d841306fa 0x223422786e506c2))) (q (q (w 0x2574294417192b2 0x204c1e7860b126a 0x113c446817107b6 0x95c0f089628dcb) (w 0x210c4b588170dca 0x85c4c346e5889e 0x14bc29481db043e 0x1b0412b825513b6)) (q (w 0x1afc35a88dd0d42 0x25bc48386e5131e 0x166c243847b02fa 0x1dd440584010716) (w 0x1ec1ed8813079e 0x10441ce837f074e 0x1ddc048884312d6 0x223444083dd00b6)))))) (q (q (q (q (q (w 0x113c4ac817107de 0x84c46e825482fb 0x11f428984d50d7e 0x203424c849b093a) (w 0xdfc4b5884302fa 0xe9c3bb802f0122 0x22041ce807b00b6 0x113c4ac859b0822)) (q (w 0xfbc44683db07ba 0x256c20c417d82e2 0x184c12b41db911a 0x25ac421859b0c27) (w 0xd841ce83bf074e 0x125424d849d03ae 0x113c4ac888100f6 0x1afe0b883ef111a))) (q (q (w 0x5f444685fd12b1 0x5f4564888c8bfb 0x250c10e87c88dcb 0x2564372839d06a2) (w 0x241c4b7896b07de 0xf6c23e86bf120a 0x5f40ed888d02e2 0x1ddc048844f1086)) (q (w 0x5c41ee89590bfa 0x2564440807b111a 0x22320bec17107de 0xe720edc95906c2) (w 0x20440ed85fd877a 0x113c4ac83ef02fa 0x210c49c417d82e2 0x1a5c46e825704b6)))) (q (q (q (w 0x25ac1c181e10922 0x1ddc199807b011e 0x113c518839d0742 0x2564461890507ba) (w 0x22340b8817d081e 0xf6c4b4890712c6 0x103c4ac88c3120a 0x5c6446817102fa)) (q (w 0x5c60b8837d02f9 0xa420bec37d0831 0x76e29e85350556 0x1612207c3df1105) (w 0xd141fa44e189c2 0x1afe1ed853c868b 0xf6c29a82ab0a79 0x1dde118892e8dcb))) (q (q (w 0xf6c37282910a79 0x126c10281ec8dcb 0x8744074205892a 0x11b426644958f92) (w 0x18be31782ee9107 0x223626c8a5909a1 0x126a482c3fb0e55 0xccc2484907867a)) (q (w 0x250e0be83a09273 0x16524acc33d0409 0x11bc294439b8736 0x2576132870492b7) (w 0x25861938af30671 0x25524b1c37d0741 0x24d4296486d90da 0x25ae46e825292d3))))) (q (q (q (q (w 0x22024b7c2870581 0x11fc497498787de 0xcf424c498f865a 0x26de0f08470935b) (w 0x135a347c97b0d1d 0x135e1b384190706 0x126a317c62f04b1 0x20324e7c02f0062)) (q (w 0xbec17749d383c2 0x39c0ac49d584fa 0x11bc29541338266 0x13bc4c1859293b3) (w 0x154c29b853501c6 0x134c1bc84d893d3 0x141f782049467 0x74427584bd0dbe))) (q (q (w 0x1b7e0718a330522 0x1344520c36b0451 0x74c2bb86df149b 0x38c5198291113a) (w 0x1c2236fc5370a6a 0x62528c08d00fe 0xfdc0b84a5591f6 0x16a41d68a0294b3)) (q (w 0x29ce04689129407 0x3024e9c9d30f65 0xf6c29a4a7b80ea 0x1f14096874a94ff) (w 0x1f4409687569533 0x2a7e27684d2953b 0x27fa554c3ad0729 0x26042ce49ff8b52)))) (q (q (q (w 0x3400486469303 0x3400487689563 0x2b0e28f87ba9573 0x2ae237fc6ff0729) (w 0x224429b4ab9801e 0x14741bf85209593 0x2b6e23b849a95ab 0x1fca56fc477092d)) (q (w 0x1d72570c3af0772 0x243a571c4210846 0x1dc0604ae789da 0x1f24211874680ef) (w 0x16e434581d495df 0xe4e1a9839295e3 0x5ca579c3530729 0x2bde221846b0702))) (q (q (w 0x221a2c3df0689 0x202257cc2df05c6 0x2b8e571874d085e 0x1eda4c4c9890fe9) (w 0xe0405f4afb88de 0x14fc51f4afd816e 0x24665718918947f 0x2b8e1b981490831)) (q (w 0x143a57fc3ad08c1 0x8041924b01893e 0x2a0c4af4b038406 0xdf42cb495f89d2) (w 0x2c16259851c9507 0x27223d0c4f70f41 0x248c2974b078846 0x2c2e27485929613))))))) (q (q (q (q (q (w 0x287a586c3530815 0x132250fc5a109ba 0x13045674b0f843a 0x11dc4f44b11839e) (w 0x2c5603181509627 0x210258bc36d0741 0x2c6647888170b4e 0x21d623788751439)) (q (w 0x20d235ec1390d79 0x1ad42864b1b86a6 0xf041e68a50963b 0x2c8625c8ad4963f) (w 0x19da51cc1891471 0xb7c57c800d001e 0x25fc2884af985c6 0x170c52386b5083a))) (q (q (w 0x24fc1d0497f875a 0xdf448183770f4e 0xc9403a816902e6 0x9cc13686ba8f4f) (w 0x1ebc1bd83a0927f 0x1ec04689b50172 0x13bc2cb4b238f22 0x10bc3dc87c1164b)) (q (w 0x95422f821d083a 0x17a42f188d10cf2 0x2c9e0c6812d0302 0x1ec43d989ed0f81) (w 0xddc1b3846b0056 0x1ee427584d506a2 0x234412a8213043a 0x6042f285e911ce)))) (q (q (q (w 0xc8412d8277136a 0x6243d5812d0f22 0xe8a594c3fb0e4a 0x2c8c3d7827113ba) (w 0xc8403d808d136a 0x16a45934b238f22 0x11ac1bb88ca9657 0x8743dc8b2b0f66)) (q (w 0x17a446882550426 0x62459487bb0302 0xc6c190825b025a 0x2c8c39287ab0f22) (w 0x110c23548cb87f6 0x1ec42d18a929653 0x1074223843d0f82 0x1eec1d687ae9527))) (q (q (w 0x5240e184eb1462 0xd9c20c874109aa 0x10843d84b2b9466 0x168c231845f1656) (w 0x8743dc8b250f82 0x234433c82550426 0x5ba595c5e90bc6 0x4a43d8841906f6)) (q (w 0x2a4c59581811116 0x1d1459487b30322 0xc8412d8b231196 0x1c943d587910636) (w 0x84c26a48cb87f6 0xefc3d74a938f72 0x2cae3c8808d136a 0x2c9c0c08a5f0e89))))) (q (q (q (q (w 0x118c34288851656 0x6442cb87c10b46 0x1c941c0837f0f66 0xe9c1be83fb07ee) (w 0xc8412d8a591196 0x232e3d587910636 0x4b452fc16f0e89 0x10f40b64b278252)) (q (w 0x4a409687b10e8a 0x297a596c1811116 0x1a4094812d083a 0x22ac051818108c2) (w 0x28e37a85cb0b7e 0x16944da87030772 0x9ac13886ba8b97 0x1eec12d85ca94bf))) (q (q (w 0x22922e5ca5f127e 0x1ec43a28b2f8872 0x6044458129025a 0xc842e587b30bda) (w 0x1eec2d287ab0636 0x26d446587bf127e 0xdfc26a45cb94be 0x2cc6235893f86ea)) (q (w 0x1ecc599c3f90e49 0x172c0c9818f166b 0x231a2e5ca5f0e06 0x114c3d787b1086a) (w 0x29e2463c17108aa 0x1ec43a2859f0312 0x1c945918b290f82 0x1efc1fc8441086a)))) (q (w 0x29e619088c71196 0x2c8e1e383c904f1 0x1eba53cc37d14f1 0xe843d74b29811a) (w 0x2cde3c8807b011a 0x39413d853f056d 0x237c0ac82f10b0e 0x2ce618085df116e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(12,770094),(18,127242025229758921382625287),(21,1139547611097432272),(25,114363101438023),(44,6494024117452704669832),(53,1139544311153000629),(59,7674638263316085088392),(79,1139544312226742453),(81,2096487850646323534968090334872543893639012366),(85,9298280542513306992820),(103,111838108835827811588194388),(104,127242468005662085500534803),(106,8117414157133615882380),(122,121508719665298),(124,139103993348315),(126,2028384577127457100133599765872650),(153,703177750965524787600633831443),(166,14631010459),(167,1414228693312036890),(184,1835103),(190,120410550648986),(211,15100780689),(217,80273610948643),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(228,14905419600110310195234),(229,92918531571846),(230,99515601338502),(234,194621209362531),(237,133605831098514),(238,13208413748962376736809),(243,1612413468148555814),(244,10847144907794660253702),(245,10847144912192706764806),(246,11275657350),(247,15436406918),(251,10215804678950112822160356924273177021203743819307332139276236253135757384),(258,127008761233542),(273,4722888963654916227154),(274,10994736874783114616842),(275,10994736881380184383498),(276,11544125578),(277,15704883371),(307,61479310120983581664529046252072534082),(325,11289920813158069854226),(326,11289920815357093109778),(328,12081062034),(329,16241819827),(330,16241811602),(338,127243722429311588778786836),(344,1562782060006162458),(363,1950091627960025114),(385,1612416766616059942),(401,20771641895413477735266988153133924386),(408,1805998431794692162),(412,1468216364308684806),(413,1468229558448218118),(418,8966153560996902494342),(429,1486237360290619402),(430,1486246156383641610),(431,1486246157188947978),(457,100949253964441708053258310),(461,16980541628),(469,104575551798932480008347677),(490,1855553423341944936),(491,1522266157712302098),(492,1522279351851835410),(496,1094495670428213395),(514,1094503917571096746),(519,133605830647955),(531,114852675792881974466011165),(537,307039356319764441765111152668),(568,194620672491619),(569,194621209395299),(570,4169401060405050687502),(572,15705358563),(573,16242229475),(574,16242262243),(580,1139547061408899292),(586,1053965464549842987),(595,930969599633468175430514532391),(597,20771641885508748347590385332159676450),(598,931039717589282765553613455432),(599,13282196222757367775272),(600,13282196226605859799080),(619,1058470171944239258),(624,114852675792886373519163437),(626,1639378441399517228),(627,1639378441600868396),(633,16309297198),(637,139102986404013),(659,9298276039463637147858),(675,1139540462862180509),(676,1139547061408850145),(679,13724936101522781667380),(680,13724936103172250435636),(687,13892698247),(693,15089733922307694616582),(711,136355885326525),(716,14942272563556993163270),(718,28992077918),(725,14351864145614343323654),(726,2941243),(727,14499438098204019736582),(728,14647012050793696149510),(729,14315123789751604543522),(730,14942159955973048975366),(731,15089733908562725388294),(732,15089887040847405711394),(733,3449143),(734,31435871654542306642804758),(735,3514655),(736,3547451),(737,27717009502),(738,14499591230488700059682),(740,3481873),(741,98967925538870),(742,14647165183078376472610),(746,3449113),(747,3514649),(748,3547417),(751,3416349),(752,3547421),(753,3383583),(757,1747451636638875714),(758,19261292638),(761,14794739135668052885538),(762,139104395591825),(763,3187043),(764,11879637135),(765,1787984033285210178),(766,132505044336838),(769,576527279736995896),(770,1824012830304174146),(772,1044962120431968425),(775,20335034462),(777,316946806048744545341571121166),(779,7674777890846378377350),(780,282280554095039643588122443794),(782,80273610948675),(784,1400645325454360590),(787,3547447),(790,3383611),(791,18136064235225958058344462),(795,34458075586179676653502482),(797,1085470876638642321),(800,80273610948709),(801,1035908187906162790),(802,247613397955916365074981273606),(803,1089951383434608754),(804,1080944184179867760),(805,702641815480746012),(806,1116972981198831736),(807,1837523629186285634),(810,3187019),(813,3383631),(815,3481935),(816,3514703),(818,130306088231110),(821,3383643),(822,2842911),(824,1121528814205984976),(826,1058460275534053515),(827,1053922586415644778),(832,13023977838920633810992),(833,1090000867430719627),(835,576514083919183889),(838,3383655),(839,2974055),(840,4722911475605470371865),(841,7674759853358191853704),(842,129207382008018),(845,1139544862318100653),(848,3383659),(849,2973999),(851,2974043),(857,68725987041312),(860,24764219486),(861,98967590600758),(862,38689094629935189449990173),(863,133605831172274),(864,3383667),(865,3039535),(866,3039595),(871,127008291553487),(874,37783396483988588098682928),(875,114363102478407),(879,1121530463943221474),(880,132506990543009),(882,133605831172242),(883,120960977617105),(884,1715941834893459560),(885,123709823778973),(886,123709823770781),(887,25569525854),(888,3514715),(889,896342341883292443312474710090),(890,28723642462),(891,11326598117525976858630),(895,12802463769505168965646),(896,127007687565335),(912,684627416971264024),(928,120960977551507),(929,1013430876330262673),(943,62871485144761566481203340),(944,98967590600750),(946,80273610948662),(948,80273610948666),(949,132505983910064),(951,927821796849270862),(953,981864992377716826),(955,16616688737389691836617105506075492358),(956,810746350761476242),(957,121509995208846),(959,34155622747824186221346833),(961,103915124400182),(963,28412671679812289194835982),(965,1139547061341700304),(967,1135006073687965820),(969,6678442016945235722380),(971,38690090808164962095530022),(972,70427603630808318149271692),(974,139102986313901),(975,932325396946477110),(976,1139543210836074669),(979,4198924309027158448266236249907254),(1057,1008885488952279089),(1058,132506923630817),(1059,196819561537603),(1060,196819561537571),(1061,1360113478899417105),(1062,1013424279260807328),(1063,2941231),(1064,9150621011627119288416),(1065,1288079525166710806),(1066,94017909022854),(1067,113813010653326),(1068,3449209),(1069,123151745507355),(1070,1094503917638443206),(1071,1693419988130340967),(1072,126458467762203),(1073,101716369547318),(1074,1589822347655954446),(1075,1288079523354746894),(1076,23690477662),(1077,576514084926259232),(1078,13245307242607689850936),(1079,4464634545523806453830),(1080,247613397955916374972330999842),(1081,3481959),(1082,38689869460746878073749542),(1083,1035907085977903119),(1084,4722789854223926706202),(1085,1058466873409683663),(1086,1117024664487215302),(1087,133605428519114),(1088,13893157006),(1089,1630427866859126826),(1090,3547423),(1091,11142297321521979711530),(1092,2482463),(1093,10551960998558575099918),(1094,129207784521866),(1095,11142315338119512449038),(1096,138555110105273),(1097,14020088512500382261301),(1098,13577348635934796931113),(1099,8892375605098747134086),(1100,1364642366287462414),(1101,1288082823433101326),(1102,12416606354),(1103,139103322112160),(1104,1139543212648366288),(1105,9335043381186522202252),(1106,1013430877135569050),(1107,1139534415480963225),(1108,103914385932346),(1109,3514721),(1110,10551960991959693344785),(1111,2744623),(1112,86745150360733360006496288),(1113,12802616901239355179040),(1114,28411823044005510519136270),(1115,3416379),(1116,2580767),(1117,316950432973840415854866948125),(1118,1134987379708313724),(1119,1008886590141939808),(1120,129207784677578),(1121,127007553347786),(1122,28186771550),(1123,10738196534),(1124,139103322103968),(1125,16711557174),(1126,139102919450778),(1127,1139534415481012378),(1128,3481903),(1129,1292563883072208918),(1130,2547999),(1131,46525008256857432120329658076886081546),(1132,136904230830104),(1133,4722789847626051534862),(1134,3547439),(1135,3416445),(1136,1139547611231699122),(1137,1094504467595583658),(1138,2892111),(1139,3416411),(1140,36572035410388215885144078),(1141,2596457948433337581042625440620570),(1142,9298172437973059895374),(1143,2744607),(1144,136354475286653),(1145,136355549806721),(1146,139104395854000),(1147,136354475286582),(1148,123708951281824),(1149,13825204270),(1150,136354072559711),(1151,13208413754460270542886),(1152,136353267253343),(1153,114363102011527),(1154,136903022723096),(1155,127008761307302),(1156,8080394566547161645196),(1157,1117019166458519654),(1158,28411527860064937077555214),(1159,9150670557827942449320),(1160,126454307012635),(1161,576512431497592846),(1162,3481969),(1163,2454431560583631633385445453561890),(1164,1135030266030686301),(1165,129206173802669),(1166,37783396492999086157127754),(1167,94905289007684416478355482),(1168,136351858401432),(1169,3449203),(1170,132506721845357),(1171,1035947767102824487),(1172,113813010628743),(1173,113812742193233),(1174,16616688732438838669006218255830958086),(1175,2028404384168011861222355525255174),(1176,2170465435547780508135207559380998),(1177,13872528070710057934904),(1178,3416435),(1179,3088755),(1180,1612398074918617126),(1181,11142315338119445266446),(1182,8264825958692135837751),(1183,15772295338),(1184,13651153631026661179442),(1185,986402131404865678),(1186,136347495784491),(1187,11544125583),(1188,11585073224686030372890),(1189,13872496542762679066649),(1190,139102919475354),(1191,12684976266),(1192,1058466322848465038),(1193,129207784038539),(1194,13872496541113814605880),(1195,1139543212648317098),(1196,127008761307270),(1197,13651113095330943262802),(1198,648580472641036335),(1199,1139543212648267957),(1200,3689727159996395347974),(1201,121509928059022),(1202,13651108582383788974135),(1203,4722789871818260430907),(1204,1878064824006098994),(1205,1950085030084952102),(1206,139102986403957),(1207,11437499272096421175334),(1208,3481963),(1209,32644945066126123295129626),(1210,139104060407989),(1211,11585073225236054728730),(1212,13355929156954310008879),(1213,3416427),(1214,6235720152578331345032),(1215,626454484114799749630328954928),(1216,4722789854223926706218),(1217,12685041810),(1218,127558852821199),(1219,14161666190),(1220,9298248997517256466510),(1221,114852675792884724251983932),(1222,133605361270938),(1223,245127845437653925773738852358),(1224,3449191),(1225,127007486197902),(1226,114363102093451),(1227,4722789871818260496410),(1228,14698561690),(1229,1117025214578606288),(1230,115462613680263),(1231,1085497267669557424),(1232,38690238458685343312314418),(1233,1914089222441615402),(1234,138555110105277),(1235,136905573728361),(1236,132506990280809),(1237,12987016787982039646225),(1238,127558852665510),(1239,139103993290906),(1240,1058466322915647686),(1241,1139544861244612796),(1242,9664118799),(1243,13060772240176380764199),(1244,10589007612394208985120),(1245,1414180314733232170),(1246,98416760938634),(1247,104576031423286146071388189),(1248,123709823385745),(1249,15101296785),(1250,576527280542302264),(1251,4722929499351238295608),(1252,576514084926357536),(1253,139104597410017),(1254,38689574254288856049926223),(1255,127008760782983),(1256,1099011915513651410),(1257,1035951066040360999),(1258,11585118260682304167978),(1259,132506990739625),(1260,13651113095330943262770),(1261,13356005721448725102666),(1262,109412682498185),(1263,1121528813870252208),(1264,132506722214096),(1265,38690238422652149052342320),(1266,10551960980964577091606),(1267,702645114417455128),(1268,1139547611231772898),(1269,127007687565462),(1270,12765709902292852490266),(1271,32039412249651836778266630),(1272,132506923434129),(1273,111225898279994892151955529),(1274,1139547611231781084),(1275,139104933011675),(1276,1292563883072307222),(1277,307044495029306091031178526772),(1278,4722803376016112959510),(1279,13577312604388730871887),(1280,106390194929471083222999072),(1281,34156139369260889317957664),(1282,940873120095347694268727517276),(1283,4722789871266356789270),(1284,15348267583411273302048),(1285,27918336094),(1286,4722929486155688968221),(1287,13355924648406880313355),(1288,4722929496601989464156),(1289,55616491349509745386070151),(1290,15200693646216236204092),(1291,576512431497625622),(1292,23287824478),(1293,139103322103961),(1294,28455207006),(1295,4612194984016132948048),(1296,62476312257366017395436925937101897794),(1297,129206508986510),(1298,4722789853673566847002),(1299,4722789852024635015190),(1300,104576695564620694282690589),(1301,38690238400127003955519517),(1302,576514084926357529),(1303,132506722107595),(1304,114363102478471),(1305,15772434602),(1306,136904768422005),(1307,129206576603334),(1308,10551960978765352484889),(1309,1950088878576943126),(1310,1135040711928586450),(1311,133602609111123),(1312,129206240772267),(1313,4722911482203815600222),(1314,132506722107537),(1315,4722875442960161013839),(1316,116012437070026),(1317,13208413754460270772294),(1318,1062978719843713195),(1319,133597307232307),(1320,113259361722383),(1321,15906595026),(1322,1687598),(1323,129758143275051),(1324,2039903),(1325,9150679567226556440774),(1326,129207717552338),(1327,98967925956662),(1328,134156726722611),(1329,12765570287955624935483),(1330,9335092953771195097276),(1331,1135043461848514770),(1332,139104060407969),(1333,1625854446699872322),(1334,139104395952289),(1335,14630510638),(1336,1094504467595583709),(1337,4722789864668481716246),(1338,127007687098503),(1339,576512431497625614),(1340,123709890633782),(1341,7674638256169058181256),(1342,14094483479),(1343,134156727894235),(1344,127007485812883),(1345,139104060317884),(1346,1139547061408858332),(1347,66497856865312223794495628),(1348,115458788417671),(1349,1094504467595583690),(1350,1139547061408727249),(1351,1765467133854670854),(1352,1139547061341618291),(1353,1062960569847824427),(1354,132506990542993),(1355,129758144512221),(1356,113260167282715),(1357,139104060407965),(1358,131951865233435),(1359,1085496717980573866),(1360,921139219441970303187357958226),(1361,316941969976585266137389023254),(1362,1117025214175772875),(1363,1139544311555596466),(1364,100949475338883040650280974),(1365,1139544861915447469),(1366,13466573562360965169186),(1367,132506252443808),(1368,8929034874177625145458),(1369,777500098112323837167787278395),(1370,132506923581659),(1371,9335169527061703123164),(1372,98967590600762),(1373,851274898848587915),(1374,120410080518298),(1375,827043686533885362014318616646),(1376,213862662848611),(1377,1062963873080803382),(1378,111838699131638170830815314),(1379,4722803383716721328160),(1380,9298276039463032791218),(1381,4722875442960160907296),(1382,15503843470),(1383,127558852821160),(1384,139104597450972),(1385,995365892903387165),(1386,16175136944),(1387,129208120115407),(1388,1139539913106604205),(1389,1094503917571063974),(1390,936862535503929483),(1391,1094503917638443174),(1392,1080977166776803345),(1393,1058466873409249419),(1394,11275657359),(1395,74962293205222904917500072),(1396,114363101986891),(1397,114852675792889122835365948),(1398,132506990731433),(1399,1008892084679827514),(1400,282281160255261575416230772770),(1401,100949253964441708053258254),(1402,129206576603278),(1403,1013413280990077076),(1404,1121524962492252266),(1405,1035891143395270710),(1406,792721505079378056),(1407,871548477452536443168008822816),(1408,111225898316026438285582384),(1409,103365435777184),(1410,1121528814205984944),(1411,4722803383716653826077),(1412,1896078671618916402),(1413,1139544862318485692),(1414,104576031423286146071388186),(1415,13355929156955920621615),(1416,1117024664487215277),(1417,1139547611231772903),(1418,119860391796882),(1419,1058466322915647630),(1420,138555109933185),(1421,9298212923638247186507),(1422,15200693639618629533776),(1423,1085491219280551951),(1424,136905372336297),(1425,1013424827003142312),(1426,139103993299132),(1427,66497856775229229553336347),(1428,113253321924623),(1429,14026194959),(1430,5801234660461642488434065144021006),(1431,1013430323420307610),(1432,1058469622255534240),(1433,15099936792),(1434,6442893336),(1435,114362765721615),(1436,567622228614437842636289078378078121730074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209581,get4 s2209581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107419088c708bd 0x232c53c88f70f66 0x23dc19088c710d2 0x291a434c8cb14f2) (w 0x1eec3d387af083a 0x1c943a2827701e2 0x64c0c8818d0e06 0x29e43d988f710d2)) (q (w 0x172c465831b063e 0x185a3d3c321118e 0xd8458a46179462 0x265430b837b01aa) (w 0x1ecc38186870f5e 0xffa30bc12908d6 0x1d430b468781e2 0xc6c343816d02e6))) (q (q (w 0x11ac47b88c70b96 0x185e46583210f4e 0x1a1e2178b391411 0xc7c15a85950f82) (w 0x23dc46385cb0636 0x6343d5812d1196 0xc843d3846b0f66 0x6340968686856b)) (q (w 0x1bd42df8b2c8d0f 0x1f042cb8379166e 0x1d140c682b50d0e 0x1eac18d831f0c2e) (w 0x23dc3d988c70b96 0x232c19087a708d6 0x8741a88a92856b 0x144412a839509b6)))) (q (q (q (w 0x287448a88d10cbe 0x96c13b87bb0b4a 0x231c46587bf0f56 0x23415a83a70642) (w 0x2c8c3d946178f22 0x172c0e981d10326 0x1a1e15a8321118e 0x231c53b8381164d)) (q (w 0x165c3e0859f0d0e 0x185c38182790a2e 0x1eac3c8831b011a 0x74c0e888cb0f7e) (w 0x1e9c19088c70b96 0x23dc0514517856a 0x9e434383c10f66 0x1eac18d825b0e06))) (q (q (w 0x172c0e981d11196 0xad41d38321118e 0xad41df85170f5e 0xad459585170f5e) (w 0xad61bf8a828147 0x1de228bc45314c5 0x167c57545cb801e 0x1a1e2d0898a8c2f)) (q (w 0x22b23bcc451137d 0x114451447a788aa 0x222e229888a90d3 0x280a456c1710031) (w 0x6ec4c748c7889a 0x262e2d48afe9197 0x23aa31bc32b0c6d 0x73c57348eb8b42))))) (q (q (q (q (w 0x26fe2d28a42931f 0x291a4e3c59f138d 0x11543bf4a038b52 0x12ae24084aa8eff) (w 0x245a191c4830645 0x11344bf49178902 0x254002809692ff 0x25e2d489f2812b)) (q (w 0x262a4f9c44d1551 0x1694502498b889a 0x280e2268a02940b 0x25fa4e6c4511399) (w 0x6343ae497f8b52 0x158429b4a09902e 0x290e0168a889453 0x1232523c49f0f75))) (q (q (w 0xdb44a14a6388de 0x1fe41d7871a94ef 0x2a26260849694f3 0x18a62e2862905b1) (w 0x2a4e416849f1081 0x1322526ca4d09a5 0x1faa554c5b31582 0x1932560c70d0762)) (q (w 0x2b9e004800d001e 0x422575c3530999 0x1a9c2664aff81b6 0x2c562ae869a8d4f) (w 0x193445e85411561 0x2c8e004800d001e 0x24006800f0385 0x2cae00781bc964f)))) (q (q (q (w 0x1efa07ec23101f9 0x1bbc30b4b2d8a82 0x28fc2c346ef8b3e 0x1bc43718a3f8812) (w 0x267a59bc6f50b86 0x12dc055499f84e6 0xb8c2bb4b3985c6 0x2cf614382c29677)) (q (w 0x15dc59d82df164d 0x2cfe229872c9677 0x2cfc5a0c43502e1 0x3400787209687) (w 0x2433b4b458012 0x6fa5a3c00f001a 0x1dba5a4c00f0012 0x2d2e007800d0012))) (q (q (w 0x2d363f781e10f5d 0x2d3e1a483e712c1 0x2d462bb858d0a39 0x9cc25c82b50a41) (w 0x2d56541851e96a7 0x13d42c94b5789ea 0x164c28a857696b3 0x2d76096874c96b7)) (q (w 0x2d5a5afc1811116 0x1b142954b5b96b6 0x1b16143846f161e 0x94a5b0c4b3159d) (w 0x784361c52b0d86 0xa1c5b0864308de 0x874593825b0146 0x2d1c3b4826d0ec2)))))) (q (q (q (q (q (w 0x2455881bf12ae 0x1564593800f001a 0x2d4c5ad853f0aa6 0x28d25a9cb5704da) (w 0x248c246852b093a 0x18c423781e110e6 0x2d8417786430c66 0x2d1c3b08287043a)) (q (w 0x6fc55c82f712ae 0x2c9c2e588e11562 0xc3c007800d0012 0xc3c35d8b530616) (w 0x179a51acb530616 0x4b43aa4b5b9246 0x22dc17782f1043a 0x15da5b1cb5f0bca))) (q (q (w 0x8744b94b658aa6 0x2d9e472845c92e7 0x2da63f583530ff5 0x2d425aec14316b9) (w 0x2d4c51a82730972 0x2d4618f851c946b 0x7ec25883e714d5 0x1244297852b0692)) (q (w 0x11bc10e8253091a 0x24d4311887311a2 0x78414382c10c3e 0x29ac4ab8af894d7) (w 0x190c4708ab11572 0x7040df86410c3a 0x1aec164856309fa 0x28d416f82e3164e)))) (q (q (q (w 0x28d417182df0012 0x28d416f82e3001a 0x28d417182df001e 0xb7c1718b2716c2) (w 0xb8c16f8761146a 0x15c434d41c1946a 0xc3c1368a350a3a 0x16f20e0c4f50382)) (q (w 0x8743dc45bd83c2 0x2445f461d8f56 0x21aa34dc00d001e 0x4bc3a347618b4e) (w 0x1ee457987ae946b 0x63c0c8870c95e7 0x954444888a95f3 0x2dae006801096a7))) (q (q (w 0x3400780090c85 0x2ac60078ab096db 0x3fc03f81e11219 0x2dbe39387050f9a) (w 0x22be12a88af0729 0x2dc626d83510995 0x16725b9c07f16a5 0x2dd60f0896b92d6)) (q (w 0x2dde10e819316e5 0x26625bcc3c50a41 0x2344324b7b87b6 0x11543c348659316) (w 0x2df62d08a1c8f0f 0x95c129804b0eed 0x2dfe0968a388eef 0x12140fa82a10391))))) (q (q (q (q (w 0x2e0e04687ea9703 0x223c3dc81e11049 0x13745874b8584ae 0x2e260058290970f) (w 0x2e2e2d083b113c5 0x19f2158c2b10815 0x1fc0c0467d8baa 0x10ac3024b8d8286)) (q (w 0x2e461598a28971f 0x7525c9c42b0c9d 0x15345784b958d12 0x12a43274af18a82) (w 0x8601081e8972f 0x2e6616882cd0b71 0x2e6e24f81e10919 0x1322574c07b15d1))) (q (q (w 0x8045674b9d92e2 0x23c1b783a0973f 0x2e8e09f85aa9743 0x2df25d2c4b30aed) (w 0xe8a5d3c4dd173a 0x2ea61e085210926 0x16725d5c3cd0a3d 0x127449242d785ae)) (q (w 0x2eb61b184d4924b 0xe342454baf89d6 0x237c4738a3e9763 0xbcc45c8184947f) (w 0x2ed608185aa9767 0x113c0a184211545 0x108c1d54aa38b46 0x2ee615a846a976f)))) (q (q (q (w 0x16522a8c3e70aa1 0xd242584bbb8aa6 0x2c3a258c48d0922 0xb444974bbd89b6) (w 0x2de2497c1010206 0x7641604b7984ee 0x5ec1634bbf85a2 0x4ec5d14bc184b2)) (q (w 0x77c0ec85b31747 0xbbc4ea8bc105fe 0x170431388dd144a 0x4045da49d58b3a) (w 0x77c0ec892c976b 0x26025e1c2150436 0x15442974981843a 0x17dc36684710a56))) (q (q (w 0x14aa2a8c5b30b72 0x1a240e484710a8a 0x22404285b48d9b 0x143c1a584ae978b) (w 0x12be11a82390a22 0x1d0a5e3c4e90a3d 0x111445247438362 0x2f2e44482549793)) (q (w 0x2f362108143147d 0x13644a980611285 0x50c0a78bcc979f 0x2f361a98516829f) (w 0x91611d824509a9 0xf2c27cc4f90a3d 0x2f4e10e82ee97a3 0xe525eac4471775))))))) (q (q (q (q (q (q (w 0x2ab42734bd78106 0x2f661a8839e955b 0x222a5edc3350915 0xec0524bdd811a) (w 0x2961a989788077 0x27024bccae90995 0x1cc0b941ad835a 0x2ba62a0875c9383)) (q (w 0x201a146c6f70519 0x126237bc8410842 0x176c0a24bdf8666 0x222412c41458b62) (w 0x32c14645db8306 0x10842c3428d8372 0x91c1208b0497c3 0x2f9603f86fa97c7))) (q (q (w 0x2b8438483ad0e29 0x2f9e2d0881095c3 0xf1425c82750a41 0x2fae046818297d3) (w 0x2eb25a4c00d1691 0x1ae42894bad89de 0x236e0f088da8d73 0x262a296c96d0a59)) (q (w 0x1c2a340c3ad0d02 0x193a5f6c71b0842 0x22144334bef885a 0x2fce13d887897e3) (w 0x2fd63f481390e95 0x2fde24284810ac9 0x2da5fcc21304b1 0x3c5b54bfb8082)))) (q (q (q (w 0x1c0a84b6b8012 0x50c3d54bfd800a 0x3006078812697ff 0x300e078831302d9) (w 0x30160a481470edd 0xb1a4a2c9451065 0xa1c43c46218c42 0x30265b4880e980f)) (q (w 0x842605c041024d 0x13743f94c0d83de 0xdf40b54c0f8fe2 0x24007864a9823) (w 0x3c324464b801a 0x21c2609c00d0012 0x21c63fe87710fb6 0x305641a84211001))) (q (q (w 0x15da60bc9ed060d 0x2e645134c198aaa 0x8744dd4c1b84f6 0x307621187789377) (w 0x1a9e10e86a70a2d 0x82460fc23b1691 0x308e0c687469843 0x2c52612c1e114c5)) (q (w 0x2fc43394c27861e 0x307660e818d17e3 0x20d441781c11065 0xd4c097877e9853) (w 0x1f3c5c687128eff 0x2340c68b5e971b 0x30ae3e387e90e9a 0x2c9a616c26d164d))))) (q (q (q (q (w 0x219a617c30f0616 0x30ba458c4231162 0x64c37d4c31896e 0xc2c1cd4c33831a) (w 0x30de0f68a88986b 0x247a61cc8850301 0x21043ad8c3b825a 0x64c3824c3d8faa)) (q (w 0x16a42d1883a987f 0x1f4410e882e9883 0x311644587d69887 0x9e2434cbf110d1) (w 0x1f1213cc1d103a6 0x8743174bf1811a 0x25764ae87d08c5f 0x311e3f982650e11))) (q (q (w 0x1d3a624c18d13c9 0x4b437d4c4b8316 0x313654e82650e0a 0x2a8a5c6cb8d1001) (w 0x243b94aa38326 0x1c72627c00f001a 0x2bb2628c191031a 0x2f744014c5389d2)) (q (w 0x50c3ea4c558fa2 0x8fc5454c57900e 0x1fc3824405880a 0x1d2c21787f898b3) (w 0x9ac13b8c1298b7 0x64c0c886f898bb 0x31862108a0298bf 0x318e39581970e95)))) (q (q (q (w 0x319639b81970ead 0x319e0d2826b0649 0x2232634c3091561 0x14042b24c6b86da) (w 0x31b646288591422 0x31be1868309189d 0x285a638c5cb11c1 0x2882639ca731532)) (q (w 0x74c6134c7587d2 0x31de2748a4c984f 0x319a622cc451011 0x26e44294c67861a) (w 0x20224dcc4210322 0x147a63cc7d70286 0x1f1a63dc8c306f2 0x1c1263ec7d70842))) (q (q (w 0x5fc03f870b0286 0xc3455d4c7f8306 0x30f661e88329903 0x1c5a641c1490829) (w 0x20da642c7f5075e 0x21f2643c83b138e 0x87441a4c89867a 0x321c41c4c8b8fae)) (q (w 0x340048b2a990f 0x2fc40a187e89657 0x32360c1817f011a 0x180a555c30f1555) (w 0x2bbc3e34c8f893e 0x32460d2816c95df 0x280c2e1857d1639 0x15f61d6849f137e)))))) (q (q (q (q (q (w 0x9cc58ec4b515a9 0x22ac636845a9927 0xecc63a4c6d8dea 0x1d844e489bf0da2) (w 0xc923b0c49f0b86 0x1f1a63ac1a11902 0x1ae2097c747025e 0x214c3a646b9893e)) (q (w 0x13745084c9593ca 0x226644c8254992f 0x190c3268c8f0c91 0x1c6404187f68c87) (w 0x19360da8b808c93 0xe4a5c0c27118b9 0x112c5db439388a2 0x113e2278c48976f))) (q (q (w 0x2ce2613c1c1184d 0x11345004b3983a2 0x2c062d28b009403 0x3f258ac1d31629) (w 0x6ec57840fd836e 0x2f0e0dc8bc295e3 0x2ab23bfc18b0efd 0x11344324aad8906)) (q (w 0x7160e284ae889b 0x29ca257c1b91259 0x112c458486588aa 0x24b65fb8a209163) (w 0x2c1a0a7c44b029d 0x169c500444b8896 0x28862d18be09403 0x2bc2228c4511619)))) (q (q (q (w 0x16a43404a73890a 0x278e2d089e28d03 0x22c2137c26f17a1 0x168c0a748b1831a) (w 0x2bc61d78394829f 0x2d22583c3e31485 0x10ec244423f847e 0x1f140418af0961b)) (q (w 0x163429b4b498e0a 0x2f8626e880e97a3 0x87462182650e25 0x317609c875c9893) (w 0x219a37dc18f0df5 0x20243ae807f0316 0x6243ae48678e36 0x326e0c487569933))) (q (q (w 0x279264ec3090d35 0xc241924c9f8312 0x279c0c486fa9943 0x279e2a0873c8df7) (w 0x30ce6198c4b0e19 0x1cda1dbc3b70c09 0x210c4084c4b9936 0x328e0c4874e9937)) (q (w 0x1c42652c18f0e31 0x2582653c82704ca 0x194c19c4ca98a86 0xbc453083aa9957) (w 0x2972656c62d0cd6 0x4b41784caf87b6 0x6243ac4cb18602 0x30ec4184cb38e72))))) (q (q (q (q (w 0x7aa61dc7590fa6 0x171430c85ff0002 0x120c58740018372 0xa6c0f9800108fe) (w 0x26ec1798259046a 0x25ec468821d111e 0x50c2f285e9116e 0x7ae22085968003)) (q (w 0x11420f9c27b1375 0x45ee44838272 0x64c4d545c5811a 0x26ae13883248c33) (w 0x2c0428983b30645 0x127c4238849137e 0x23144c885c30d6a 0x211e0a48abc8647))) (q (q (w 0x21263e28a070fd1 0x49a33ac08f0ce9 0x105a580c0ef033e 0x10c0934cb5887e) (w 0x2b760328adc996f 0x1e2a65ccaa50739 0xd1c2474cbb877a 0x255c11e8c76997b)) (q (w 0x330623c8a66997f 0x180c2a6854b122d 0xf145d04cc3938a 0x114c22a87e89743) (w 0x22341a0847a998b 0xd06002836d12a2 0x1fca663c4550fdd 0x11543954cc988aa)))) (q (q (q (w 0x333665781709997 0x2022667c4530ffd 0xf8c4ce4cd188a6 0x1c583499d800e) (w 0x1dbe22a876e960f 0x1dca669c4550ff1 0x114c4014cd588a6 0x127c2cd86e899af)) (q (w 0x336622988048dd3 0x336e66b8ccf123a 0x1c2a66ec4531001 0x294c5424cdf88a6) (w 0x33860b8843707e2 0x1fd2374c6e91409 0x276c2378a0588aa 0x137428686b50d42))) (q (q (w 0x11543f84ce38b36 0x1b041e7895a99cb 0x14341a886b50826 0x166c24f854119c6) (w 0x338e5028ce509ba 0x15044ad893710bd 0x24de0b883f71202 0x337a374c5410dd1)) (q (w 0x337466b86d504ca 0x21ba36aca6f19a2 0xfdc3c5486f8066 0x339e0b88cdf8782) (w 0x21f2674c3831335 0x33ae1ed83ef08fa 0x2a32676c4550f89 0x25243a24cef87ee)))))))) (q (q (q (q (q (q (q (w 0x161420a83010252 0x96c28f84db06f2 0x23742e088df111e 0x12742b286dd0da6) (w 0x23ec5678a51043a 0x15040d881a90b36 0x5c423583f71202 0x115622a87ae9293)) (q (w 0x25041e78c931291 0x1b443608ce5050e 0xb4c66985410ad2 0x166c22a83f91996) (w 0x33b40b883f71202 0x5c41fb8a050912 0x3fc59e494988fa 0x15a436e862719da))) (q (q (w 0x5c41fc8ccb05a6 0x24042a0859b08aa 0x33ac52946dd99a6 0x28144a486dd150a) (w 0x21f236ec17107ee 0x1b04294846d156a 0xfbc2a085690da2 0x152452e8cd3079e)) (q (w 0xb4c502859b0dba 0xfdc48083f91996 0x104a36ec45502e2 0x1b044ad83cf154a) (w 0x334c2a085690da2 0x332c169859b0912 0x5c41fb890107f2 0x331c5028ce508aa)))) (q (q (q (w 0xf943f689608913 0x24dc48e8347071a 0x292c0118ce30dd2 0x2554368868d091a) (w 0x5c41fc8ccb05a6 0x3394237849f08aa 0x1214654438d940a 0x14344ad8391068e)) (q (w 0xfd426d83cf098e 0xe346698ce1150a 0x292c24683330046 0x1a3435086c1122a) (w 0x127c4aa86d10db2 0x339423784891992 0x332c1698a050b36 0x5c41fb890107f2))) (q (q (w 0x8e36e8cc708aa 0x25041c6c28719d9 0x33244aa86d10d82 0x297455a8cd3079e) (w 0x331c23d80230a92 0xfe466582d30dba 0xfdc4808455140a 0x2684669402382e2)) (q (w 0xb4c2098a85079e 0x2404665837506fe 0x5c42cd83f707f2 0x28141c68455140a) (w 0x332a011c02308aa 0x11540b882d3035e 0xd845248412871b 0x5c401183bb0046))))) (q (q (q (q (w 0xde42fc851e8047 0xe464618907159a 0x3f2229c4530f61 0x131c029848103c2) (w 0x9fc24584910b0a 0x136c0ee84c9050e 0x266c23789d90666 0x237c1c88ccf1972)) (q (w 0x1b4c34686a10d82 0x2cfc16985690da2 0x33140b8859b07f2 0x336447e854108a6) (w 0x14e23e802319ba 0x1504662886f19b5 0x3364667846f19ae 0x23f466280531912))) (q (q (w 0x14e23e802319ba 0x216424684a713b1 0x1ad435b868d0d82 0x333c24f846f0a1a) (w 0xf0466b8c8909ba 0x337423e8053074e 0x114c66281710b36 0x8c66c88fd0a82)) (q (w 0x3f6275899a80a7 0x29ba244c3631186 0x1a3447f84a783c2 0x217c1ce86d10666) (w 0x333c662845306c6 0x33142448cd715ae 0x14c66c88fd0a82 0x2cfa029c02319a2)))) (q (q (q (w 0x114c0b882d3035e 0x5c41dd80528d6f 0x5c41fb8023198a 0x11f41c88c8880a7) (w 0xe741bc8a848723 0x1b443468a4b0666 0x11bc6738cd712aa 0x11ac35b8391199e)) (q (w 0x5c40298cc519b2 0xfdc01188fd19ba 0x5c466283bb02e2 0xfdc2a440238046) (w 0x8e029802302e2 0xb0c3b780f714e9 0x14fc29c827b01be 0x1a9431388590ad2))) (q (q (w 0x332c169859b0d56 0x14e22a817107f2 0x33241c8c6e1155d 0xd440b8805313b6) (w 0xf6c20b841300c6 0x299c23684790046 0x33944808cd314a6 0x104c1b0802307b6)) (q (w 0xf6c373802307b6 0x87426640538046 0x1a842368ced11f6 0x15a44de86d10d7e) (w 0x165c1c6853f02b6 0x1b9c529846b0b22 0x14c2cd8ce51202 0x104c031835102e2)))))) (q (q (q (q (q (w 0xd8401183db082e 0x296401183db0826 0x14c666802280a7 0x230c1bc86e080a7) (w 0xe361f78a3c82b7 0x56c23c8ce71972 0x56e0b8846b07ee 0x6f416283df0e01)) (q (w 0x127424c81d7005e 0x1a9431388590ada 0x115619e859b0d56 0x11544ed8a6919a1) (w 0xd441bc836508da 0x230c19e8acd10fa 0x2cfc1698023198a 0x114c1fb88fd07f2))) (q (q (w 0x14c66b817108d6 0x23fc0f084f288ab 0x8c662839d0666 0xb4c4aa86d10d1a) (w 0xfdc47e83f9167e 0x1ade029845302e2 0xf7c66a89030da9 0x11e435b836514ce)) (q (w 0x335c66e8455199e 0xfe459f82d302b6 0x8c1fb88fd08a6 0x29a40298cc502e2) (w 0x335c23586b706f2 0x5c40ad8455199e 0x14c66e8023198a 0x14c66281710776)))) (q (q (q (w 0x127c25387968047 0xe741698ccf0666 0xfe41b18b3f1186 0x335c47e84530b36) (w 0x33141fb80230912 0x33141dd805302e2 0x2d04011c17100a6 0x56e1bb88c280a7)) (q (w 0x5c41e0845599d2 0x129e0298cc50046 0x335c64486e9199d 0x107466e847d094e) (w 0x11046688cd911fa 0x14c0b88023198a 0x166e1bb88c0894f 0x129c56b847b0046))) (q (q (w 0x5c42328053198a 0xfbc66044a78046 0x119c1bb88f91186 0x8c22084a7198a) (w 0x5c4232805302e2 0x119c01146b78046 0x21b452546c182e2 0x23e45a1833305a6)) (q (w 0x114c011817107f2 0x333c0298cc511fa 0x335c2cd846d08ee 0x129c01186c108aa) (w 0x11940298cc50d6e 0x5c41fb802302e2 0x4c409a85aa8047 0x4c65fa82f280a7))))) (q (q (q (q (w 0x1ee43a2891f0f55 0x125c1008b20826b 0x3ca0b8cb610966 0x167c41d40f381b2) (w 0x114440442018b4a 0x2022229c8350ff2 0x2864228445598ba 0x167c2d08838894f)) (q (w 0x244c040870a8b37 0x8c4248023140e 0x8c0a184088d6f 0x1fa45bb87088d83) (w 0x1cba369c7eb0fe2 0xb5a36acc5f15f2 0x2fd410e859f0602 0x1fc43fc87f70e96))) (q (q (w 0xc0415846d98046 0x1d1236ec0230272 0x8c3ad871d0d22 0x1b9e1a986dc8dc3) (w 0x201c39686910f61 0x1a4601186e10dce 0x167c40386e70eb5 0x137451546918d22)) (q (w 0x8c2cd88030e9a 0x114417586868dcf 0x25c437886e30996 0x16845be86f50b86) (w 0x2722374c02309ba 0x2f3440147018046 0xeae50c83aa8edf 0x1e5e0118bf3166d)))) (q (q (q (w 0x1e5a424c38314e1 0x167c505486d8272 0x87447386dd0eb6 0x8c0a1835308a2) (w 0xc042cf87968dbb 0x50c36e87551066 0x133452784068dbb 0x18b41a9821d17a6)) (q (w 0x18b601186a10cd6 0x2dd2437c3530561 0x1c6a460c21304b6 0x8c3fc8a7917ae) (w 0x19b6336845091f3 0x96247dc1430f2d 0x183e01181e10c1e 0x203a47ec37d0ed5))) (q (q (w 0x50c253c7eb094e 0x240620e87010046 0x62253c023094d 0x9dc47e491d843a) (w 0x1c4a49bc709123f 0x282c4738451123e 0x24dc0118143083a 0x107448084a70326)) (q (w 0xdf467444a78286 0x22145ee80189203 0x1fac40784510ce6 0x24de0118143083a) (w 0x96c13b86d314a9 0xddc12288fc8da7 0x1ba61a986e89293 0x1dba436c30110d9))))))) (q (q (q (q (q (q (w 0x310c43746e98dd2 0x53a3b7c023105e 0xe143cc486f916e 0x3fc4dc479986fa) (w 0x17040f9853692ab 0x1144353867308da 0x11320f9c14306a6 0x2102226c19101fe)) (q (w 0x1b7400c46a78402 0x12744f046dd8046 0x200410e86e70d22 0x107442486d90dba) (w 0x641fc83f708ca 0x266c3ab46918046 0x1d6c3a986e1093e 0x266c2cd46d990da))) (q (q (w 0x266c40146d98db2 0x167c3d882d3191e 0x1b64403872d0ffe 0xfe422186910706) (w 0x8c20e846507ee 0x1b665f088108d23 0x203c1a9841d12cd 0x24da36ec0230fd6)) (q (w 0x20441fd891f0daa 0x1fec36e85a111e2 0x14e45da8c1a8dbb 0xf3c1d985eb0c9e) (w 0x116c29f854b06b2 0xbfc63685170d82 0x1e5c3f988e71156 0x50c2538a0b0dea)))) (q (q (q (w 0x1db43fb87f10f5e 0x1b742d187ed0fb2 0xd66011841d0d22 0x1a4436e85a3094d) (w 0x239c374882e894f 0x8c2d18a0b1406 0x1a4436e8359094e 0x2a543854359883a)) (q (w 0x280c4e488030326 0xdf420e83590fd2 0x1a4436e85a30706 0x137405243598046) (w 0x5fc07f87ae894f 0x50c22f8685110a 0x168c20e872b0322 0x1b544e446e18046))) (q (q (w 0x1b9e011841d123e 0x168c39b89550f75 0x11343dc46e98046 0x19e435084a70e6a) (w 0x6437483ad08b6 0x1b8437380230b46 0xfec36e85a3083a 0x1134516872c889b)) (q (w 0x1b742d1835907f6 0xd660118691083a 0x281c0c280810339 0x17cc2d985f1176a) (w 0xf3c533846d03ba 0x1b0417d82ff06aa 0x264447d81430a2e 0x1bd446288e70b7e))))) (q (q (q (q (w 0x203440a87b31416 0x202c3ee87750fd6 0x8c58c810b0ff6 0x9dc19187f283bb) (w 0xb24168832504b6 0xbdc17f87091986 0x1f644e487970326 0x1ebc01181430eda)) (q (w 0x612191c7f70fde 0xd541c78cc3125e 0x53c28b82fb05fe 0x1f8c41387bb0286) (w 0x280c41c881d0f02 0x282c47388b70646 0x1bd4455845b0b7e 0x280c401414f8046))) (q (q (w 0x266c0a787e90647 0xffc58c81a103ba 0x23400c414f82a6 0x3fc37a85bf030a) (w 0x1cbc01181430f66 0x641098b7283bb 0x1c3436a84d504b6 0x1684408891f0ed6)) (q (w 0xddc3fd87eb03ba 0xd64424814f07f6 0x1a44224837d0706 0x1caa0eec023083a) (w 0x1cda226c023145a 0x8c4e48a030322 0x168c22685f18dce 0x53c0ee841d07f6)))) (q (q (q (w 0x11241be83831092 0x53e1ac841d0d22 0x1fea0eec35313b5 0x9dc433435997ba) (w 0xbdc13d8ac9064a 0x133417982f508da 0x20d422a80191916 0x804505444d8046)) (q (w 0x22142e08971089a 0xd4c339866f11ce 0x20243fc883508a6 0x113601184551082) (w 0x20ec64782d30f81 0x2124480882d0402 0x110c420873d089a 0x10741fb83f908ce))) (q (q (w 0x20ea100c023029e 0x11364248a031336 0x202441a835312cd 0x2c6422680230ff2) (w 0x205c1be87f9083a 0x11361008383029e 0x107428b81911165 0x1fe4404883506a6)) (q (w 0x2d9c47c44538046 0x29e438d80190336 0x10742298c41123e 0x1fe4404883506a6) (w 0x114e1fd873d0046 0x1fe440b841d0be1 0x20c1098b5288cf 0x135412d87a90336)))))) (q (q (q (q (q (w 0x310448f876b0e36 0xddc40b837d08ce 0x114c3fc873d0706 0x80440b844d07f6) (w 0x170a0a7c14f1012 0x120c3a7419b8046 0x203c5b485168403 0x239c455845f089b)) (q (w 0x114e0118a0b0dea 0x119e01188d302fd 0x11360118a190899 0xeae01183ab0e9d) (w 0x203c3fd81f30fd5 0x30ac2d385ec8907 0x114c28bc023100e 0x7cc61444538906))) (q (q (w 0x30ca0f9c5a70fee 0x145c0f98453123e 0x13f42bc841d0906 0xbd20f9c0230032) (w 0x16943f944539172 0x169441744838fee 0x169440145179066 0x169c3fb45ed900e)) (q (w 0x169c57345f18fd6 0x9cc13686918d36 0x2d1c60e869a8d43 0x9b4528864b189e) (w 0x2bb447e82770da6 0x25142d3880e8da7 0x1b760118019043a 0x1b8640385a70ff5)))) (q (q (q (w 0x1b9e41585a5104d 0x1ba62d283b10e31 0x1b4e2c585570da5 0x163c3698a831335) (w 0x50c17846d38b16 0x1ea642489008f2f 0x1faa433c21d1105 0x1104473880f0402)) (q (w 0x806011841d1416 0x147a226c41d0899 0x7c434d888384da 0x25c42ab80a5155a) (w 0xbf417c866f0736 0x4e4158845105ee 0x1d3c36e8b690706 0x11043ba87eb101e))) (q (q (w 0x107400c820106fa 0x8c27e814f0af2 0x1132052c14f088e 0x53c052844111e6) (w 0x24b42368bda814b 0xf9c36889910a6a 0x26fc2e188c50a7e 0xeac4068851079e)) (q (w 0x15e4292841d1092 0x204447987dd102a 0x29422087eb0f52 0x53c2238023029e) (w 0x6436981f2814b 0x29422b8023029e 0x806501875683e7 0x8c4e4818d0e96))))) (q (q (q (q (w 0x7cc1d5c45711e6 0x53c22380a5083a 0x10743d483aa83e7 0x53c22381f3014a) (w 0x1fec2d38ad2814b 0x294220874d100e 0x53c2238023029e 0x4e448e82b0814b)) (q (w 0xfdc407874f16d2 0x18b409841f38046 0x87434286790b82 0x1fc4631845f0263) (w 0x4e465642b18046 0x19e409887550757 0xeb463241318046 0x8c158845f08b6))) (q (q (w 0x1d5c09c876e8563 0x4c415885a90fe6 0xac625b8b3a8263 0x4c400c444d88f2) (w 0xfec20e81f30382 0x53c2a9839b05ee 0xc8a098c023014a 0x4c43f487fb0382)) (q (w 0x53c05283f7083a 0x1d2a098c14f088e 0x7ce0118bf5195a 0x1b02191c0230755) (w 0x22dc473879714c2 0x640c483590bca 0x1cbc011874f0fd6 0xc8c10043ab8aa6)))) (q (q (q (w 0x18dc36041f383e6 0x4cc2f280eb11ce 0x1cdc62a83a902b2 0x16a43f9881d0eae) (w 0x31440a1845f08ba 0x14940f985dd0cf2 0x7041d580190046 0xbdc1fd855307ee)) (q (w 0x14c0ac40eb8046 0x173455f80e9066e 0x139435686af0caa 0x12744ff8681046e) (w 0x2d942f0865b122a 0xb8c34286790cfe 0x313c1d6898b03e2 0x704555830b1006))) (q (q (w 0x1cb43a687ff032e 0x1ff43b887e90ff6 0xe6c17b80eb0fb6 0xfdc2bc841d1092) (w 0x2941fd814f0aa6 0x111c01181310986 0x11b40ee4053829e 0x25ec29f86f2814b)) (q (w 0xd4c5058c97139a 0x282c473877881d7 0x1f3c3e287c7083a 0x4c601180530e8e) (w 0x4c2075c02301d5 0x14c3eb87d50b3e 0x53e2cd86a68263 0xfe464782d30e4d))))))))) (q (q (q (q (q (q (q (q (w 0x1f343e887ab0046 0x14c480814f0faa 0x4c622481311092 0x7ce38881e10e05) (w 0x4c622483f70261 0x806011866d0301 0x287432f891f1691 0x6422187c90647)) (q (w 0x1f143e783530262 0x8c02987d70b3e 0xc8a19bc0530faa 0xd4c1fb87c90b46) (w 0x1f143e787d70032 0x168c3fc43238046 0x14c19143ab8fd6 0xc8e02987c7066e))) (q (q (w 0x1fe43f88c0f0991 0x112636c8816866f 0x1f3c3eb80eb0fa1 0x14c191814f0f8a) (w 0x3ae02987c7083a 0x22b43e28bf108e9 0x1f3c3e887c906a6 0x1f1c1fb841d0f8a)) (q (w 0x3ae191805301d6 0x2232098c4430261 0x280c3e8432388da 0x11d6501883888bb) (w 0x170e41381e10f75 0x23f426a88c10031 0x117401183770706 0x1f343d587c90b46)))) (q (q (q (w 0x14c20e87c50fae 0x3ae07581311092 0x4c66208be7102d 0x307222ec44101d5) (w 0x1f1c00c87c517e2 0x8c3a387c90f9e 0x3ac223845d00a6 0xeb45f888b08bbb)) (q (w 0x1f1c00c87a90fa2 0x1f243ea85a70f8a 0x177401180530e8e 0x4540b4462d88ba) (w 0x3ac223862c8c6f 0x4dc07481588c5b 0x1ab435785ab0b9a 0x123411b84e503ca))) (q (q (w 0x2d9424e8681118e 0x1a3409981f105c6 0xbdc61781970bc2 0xe6c39386850cf2) (w 0x10743a383fb08b6 0x1f2c3e387670af2 0x1f3423685530f86 0x7043e883ad0b52)) (q (w 0x2c4c22380230f92 0x1774261862d13d2 0x14c3e287ab08ba 0x8c462405381d6) (w 0xec4041861281d3 0x4ce44286aa81d7 0x31c209bc023132d 0x1bfc20341e5964e))))) (q (q (q (q (w 0x1fda203c02306a6 0x8c0bf445d9312 0x60e011818282ff 0x117a231c02308c5) (w 0x8c0c0445f8046 0x61601181848303 0x1022205c0230815 0x8c23044098046)) (q (w 0x116e011845a88c3 0xe52206c0230819 0x8c1cb43958046 0xe660118398872f) (w 0x24322e6c0231225 0x8c4e345dd8046 0x184e01189e48bc3 0x2712316c023144d))) (q (q (w 0x8c2ce465b8046 0x19b60118a0a8b3b 0x2872337c0230de9 0x8c512467f8046) (w 0x1a360118a168d03 0x62353c0231175 0x8c43540198046 0x1af601186bc8da7)) (q (w 0x21d236cc023143d 0x8c11146f38046 0x1bd60118ac68447 0x28e237fc023137d) (w 0x8c579476f8046 0x1e5e01188ae8ef3 0x2d7a3d4c0231421 0x8c5b747db8046)))) (q (q (q (w 0x1bbe01186ee9093 0x2cda428c02310f1 0x8c5bf486b8046 0x21e60118b8a90eb) (w 0x2d8a446c02316f9 0x8c5d348ad8046 0x22c60118980915f 0x28fa459c02313c5)) (q (w 0x8c4ea48bb8046 0x23160118bb29183 0x236a463c02312d5 0x8c16b48d38046) (w 0x236e0118c3885af 0x301a45ac0231169 0x8c3b048f18046 0x23e60118b8c8ec3))) (q (q (w 0x323a44cc0231131 0x8c64348fb8046 0x244e0118c96921b 0x176a2bec0230af9) (w 0x8c57845db8046 0x190e0118642923b 0x31fa48fc0231929 0x8c64f492d8046)) (q (w 0x180e0118602925f 0x323249bc02318e5 0x8c50649558046 0x259e0118aca92b7) (w 0x281a35cc0230d71 0x8c5f5496b8046 0x8e01186189303 0x168c41b81c1107d)))))) (q (q (q (q (q (w 0x16fc3d346198b52 0xb8c05547a78c6a 0x2ae0e081d10972 0x1882424c8490f55) (w 0x9b427c498983c2 0x13b4122851e89f3 0x5fc4298a349317 0x26860408182932f)) (q (w 0x1e5a4dcc07f0305 0xe5a3cbc353043a 0xde455e49bd97be 0x6044458129100a) (w 0x27160468396937f 0xe5a262c4c504a9 0x4b40c049c791de 0x2e4c02885b69393))) (q (q (w 0x60a4e6c461072a 0x276603f89d59796 0x3161f580c50c89 0x11821eec3dd13d5) (w 0x13b458243eb91ca 0x5844be8ab08c8b 0x231a4bec30d0612 0x87424782db03f6)) (q (w 0xf9c4f7833910be 0x194433383d9065e 0x2f142d780030c56 0xb1c162828504fa) (w 0x1fd44c9882903c2 0x614205808d0112 0x1bc431386d110e6 0x16740cd867f0b7e)))) (q (q (q (w 0x1f943de81370cde 0x16a409480f70f0a 0x319c1388ab08007 0x44c08a80f1016e) (w 0xc2420e81728227 0x9c441b8ab10006 0x1ce4089826b04ee 0x10408c8c748007)) (q (w 0x20143d28003016e 0x16c0a480630fa6 0x1c5c39c804700da 0xb6e16e8ab08007) (w 0x44c05c837d02e5 0xf6663087f4865f 0xb6a4f1c0750eb1 0x278c19742db85c2))) (q (q (w 0x191c016802912fa 0x1c5c39c80db0006 0x41432340038eb2 0x1d6403681070053) (w 0x2ac41388bfa865f 0x44c0b4830d0612 0x129a089c759065e 0x2234418880512e2)) (q (w 0x1e943fa84d50832 0x17402f883706fe 0x3d432383cb011e 0xb40608c1101a6) (w 0x154014405d907e 0xc44558804100ba 0xb419287d30612 0x3c43c9402985b6))))) (q (q (q (q (w 0xa405382711562 0xc3431b8c668053 0xc089802900e6 0x63439c87170eb2) (w 0xe0c381910326 0x47c014c37d0181 0xc34633816f02d2 0x201202ac26b00e6)) (q (w 0x5f441b83bf07b2 0xc441ba83cb107e 0x9c402083250182 0x15416d80f11562) (w 0x5a40208c6880bb 0x15416d805d024e 0x58c4d58ab080bb 0x2ac2053c2db01e2))) (q (q (w 0x49c02080af1942 0x15416d805d014e 0x63438b875900ab 0x17600181870326) (w 0x57419280af024d 0x49401440a782c2 0x319c091817301a7 0x44e1358073061a)) (q (w 0xc240af8c0b1561 0x280c3fa415d85b6 0x2cc20e83770742 0x3c409381730152) (w 0x9dc13888371562 0xb6c053815d064a 0x63438b87590226 0x17400181870326)))) (q (q (q (w 0xc0c887388007 0x17605881728007 0x614053c8850b39 0xc0d388128163) (w 0x5765e182c48227 0x1ce4089818f0e2d 0x2f0c12b41139966 0x9dc0c5871682c3)) (q (w 0x11ac22187590ed6 0xf1c0018813030e 0x2ee216dc0031026 0x295c35e432f888a) (w 0x109c40282d709b6 0x107421a812d0602 0x69c0d687591876 0x110c59843d98fa6))) (q (q (w 0x95444782131062 0x9940c5807f0eb2 0x170437183d90e2e 0x22342ce819b11a2) (w 0x204c0c3883f0b42 0x1e943e981130006 0x2a3216dc2db106e 0x61c16d846b07fa)) (q (w 0x110408980031026 0xe001881305b6 0x44e0b581210181 0x74426042db80ea) (w 0x129e10e8680884f 0xeb423188e5072d 0x191e132884a8c6f 0x18662d386191079))))))) (q (q (q (q (q (q (w 0x7aa35ec2350b71 0x12d43c5479389d2 0x198a3d2c3c7108a 0x271c4d0484b91b6) (w 0xe1c05d48db8102 0x78414386c28177 0x8e411982f28d87 0x23be47783948467)) (q (w 0x146a4bec46f0d85 0x212c1ca49ab878e 0x271e1a883989097 0x22d22a3c4f70a8d) (w 0x1fc0c049e3850e 0x1f3446987aa93cb 0x22e417949e9970a 0x247c4cb87c6940b))) (q (q (w 0x281e2748a82923f 0x165a505c37509a1 0x13dc4ab8949047a 0x118620e84609293) (w 0x21b248ac9150cfd 0x16843fc486d8852 0x10a621488ba92af 0x61245dc9690cd9)) (q (w 0xf1428f4969811a 0x268e4d1867e941b 0x117a508c443155d 0x12d42904a178842) (w 0x1d41e580c09433 0x287e16f8c18943b 0x2852512c9710cfd 0x285626e85a10336)))) (q (q (q (w 0x6b20f7c02f03dd 0x15641cd4a278882 0x68e0d18a109457 0xe524d1c3531345) (w 0x31244ae4a1186a2 0x2a12516c25704b2 0x1dac2354a358882 0x28e62a087a88ed7)) (q (w 0x110451ec3f7029d 0x2343d14a3f88d6 0xe841bb846a9493 0x1ec52487f3149f) (w 0x1c5403f87a29493 0x29261d38a490362 0x28fe40883a7147d 0x27542ea809d0221))) (q (q (w 0x119c3098bc30bce 0x2a7416980ff11d2 0x1f8c3dd87a30fa2 0x292441c8757103a) (w 0x6c438a81a9030e 0x204451f81af0e6e 0x1e8e40883f7013b 0x1f42512ca250999)) (q (w 0x1672524c8030286 0xa1c3404a3b9476 0x22e645c8cb08d03 0x283252ac28710ea) (w 0x295e1d0827706f2 0x1d6440985a90895 0x296600181a50362 0x201452c83fb0ebd))))) (q (q (q (q (w 0x23fc41e836106f6 0x78419980e91322 0xe8452b88370f7a 0xe8c19e88290032) (w 0x20f41fb88128ebf 0x20dc3af85a50b52 0x994469475f94ae 0x295e3de801900fe)) (q (w 0x204c2d483b90da5 0x1d7c38b800307ee 0x20f42d28a5694b3 0xcf438b882914b2) (w 0x1352414c3a30ebe 0x8f42694a579422 0x9242cb4a598b2e 0x1d7e1e2875e8493))) (q (q (w 0x602530c0a71115 0x26fc2cb40a7814e 0x1d6417b883f087a 0x20140968bd31182) (w 0x9645ee8181057e 0x167446e88850b82 0x1e1440f87e510ca 0x26fe10e808d0006)) (q (w 0xc44534c1a9065d 0x136c1ab84ca94df 0x7640ef8597095e 0xbd412c82f705fa) (w 0x22dc4bd88d105e6 0x4b40c085e50bd2 0x207c3f28a6f0eb2 0x204c10e808d0006)))) (q (q (q (w 0x1ef400c89bf0c32 0x29e61fb883c94eb 0x8044024a8d8b3e 0x1d6420e8437025a) (w 0x2a3441f8a6f14ea 0xc4df86191026 0x80600c808d0f7a 0x26fe41b85a514f1)) (q (w 0x11044df81c1156d 0x4b40c085bf0cde 0x2340018a6f0eb2 0x26fe10088310032) (w 0x6044028129135d 0x18642ce888517ba 0x23400189bf1026 0x80610088310032))) (q (q (w 0x68402a8c8508c5 0x604094812d0eb2 0x3fc33c88850e72 0x21940cd859d01ee) (w 0xe2c3de80030b46 0x80441f8019011a 0x229421c8758935f 0x6bc4028129025a)) (q (w 0x221439c8bdd0302 0x2a34432859d01fe 0x80441f89af1026 0x643de8003011a) (w 0x50c59788048403 0x69c38b44398252 0xc21c818100fe 0x1fc1ec87168873)))))) (q (q (q (q (q (w 0x4b443a81810e72 0x643de87d30006 0x1704442819b0dc6 0x6a421c43d98b3a) (w 0x167444283d90eb2 0x1a321ecc7d30032 0x1ce43ac80ff025a 0xf6441f8a1b14de)) (q (w 0x8043fa87bd0006 0x2ef441843d98fa6 0x226412d87930a3e 0x12bc2fb808503aa) (w 0xbcc17b82fd0b66 0x7840ec81df1786 0xb4c16182c504fa 0x1f940e083c1107a))) (q (q (w 0x640018785103e 0x25ec45b812d01fe 0x21d42f385bb0bca 0x8043fa8a1b0e72) (w 0x10e653787590f7a 0x223c1098bad1061 0x1c5c03f82650c8e 0x234400c889f0362)) (q (w 0x286c39c88750bd2 0xeec53787590f7a 0x2a3441f8439106e 0x1f4c10087f507b2) (w 0x154011871687b3 0x4b439c87590342 0x60444d80f70252 0x19e43de80030b9a)))) (q (q (q (w 0x18642ce88850336 0x1c5c1df88288047 0x20dc011807b00fe 0x1f4c10087f50032) (w 0x1c5a011c3d91026 0x6403d807f0ebe 0x8c3e982010fea 0x1d641b08abc8047)) (q (w 0x4a40a1812d100a 0x204c30c8023014e 0xc10087f507b2 0xdb45e740038fa6) (w 0x1561ba86928047 0x2282100c0ff12d5 0x22621eccbc70412 0x281c5e3443980fe))) (q (q (w 0x17605a805c8c33 0x177205ac08d0731 0x6ac060469380fe 0x205c4f987f88e2f) (w 0x1d661d688b28e73 0x20423afc36b09a9 0x232a3c2cae11582 0x1b5434947bd83fa)) (q (w 0x1f223e9c70d1086 0x1b764a286dd0b4e 0x17c62f881c10755 0x60a180010301) (w 0xd1e1a383490a19 0x184a286c5530735 0x169457347e59172 0x255c3f947f59826))))) (q (q (q (q (w 0x2b9c2cf878e900b 0x1c342d387189027 0x10e60968438903f 0xc92414c59f0fed) (w 0x14d2418c27105c2 0x6ac41848378aa6 0x20f62d18a169063 0x122241fc20b0089)) (q (w 0x168448944898782 0x22962d1895a9143 0x165a35cc5a50d71 0x67c16d48b389ea) (w 0x15f62d4857c85b7 0x23ea45cc5a31399 0x16a431b48fb8b4a 0x244e2cf8a388c6f))) (q (q (w 0x33ba4abc5a912cd 0xb74004446588ca 0xefc481495b85c2 0x25644e78acc92cf) (w 0x26fe1bf83a0935f 0x1062270c2ff09c1 0x273621b8a3506f2 0x281e26586a304b1)) (q (w 0x1f5204ec6e90139 0x2a742d2875b025a 0x1c642d287148dd3 0x201c2cf8808942f) (w 0x1c6c2cf8718946b 0x29d607b81829473 0x1f5a035c30b00d5 0x1d6a53cc7d50b3e)))) (q (q (q (w 0x28d409c84550b3e 0x1d6c2d2875688ab 0x1f442d287d4951b 0x16c02f817c952b) (w 0x3144651872e953b 0x147c610851a9563 0x2ade51984eb1416 0x2afe39680ff0f61)) (q (w 0x205416980ff0c59 0x15c0b94ac18e5e 0x196a0a6c151029a 0x50c3e24ac785a6) (w 0x2b043d94ac98fd2 0x2d7450287da9583 0x2b4e16988069597 0x60256bcb890451))) (q (q (w 0x176a3edc7db025e 0x16c0a84ae181fe 0x2bce58d880895e3 0x17c457985a31811) (w 0x3fc3464b138262 0x1ce258dc7b30e5e 0x1ce63fc883b15e6 0x2bce0c983af0de9)) (q (w 0x27d2598c1430ff5 0x1caa59bcbbb048e 0x1fa43d787c50402 0x2c060828b00967f) (w 0x5b25a0c4210ff1 0x2d043f4414d829a 0x134411f84d89683 0x13661b78846847f)))))))) (q (q (q (q (q (q (q (w 0x1352423c333091d 0xdcc20c806109de 0x165c4a784d49687 0x10ec5a1836709de) (w 0x2d0e1be89e0929f 0x1b7a5a4c3ad0fa1 0xea45c94b538aaa 0x22ca5afc45f08c6)) (q (w 0x1dfc3dc4b61888e 0x1dfe3dd87450e06 0x4ba5b1c3530729 0x87416b412f96ba) (w 0x2d961398a1896bb 0x1ec25b3c3331389 0x99441c4b6997fe 0x2dd6169874496df))) (q (q (w 0xd125bbc98d00a5 0x2dd438e4345800e 0x7f40fa848c96eb 0x29662788a5896fb) (w 0x2dfe03d888114a1 0x2e16582837f13bd 0x1ea25c4cc931859 0x11bc3e647a98b46)) (q (w 0x2bec3dc4b8b8f9e 0x2e3610e888695f7 0x89a5d3c34d0189 0xf6c52142278c0e) (w 0x2a5e2748a969767 0xb5a5dcc49f1849 0x10a5dec8511786 0x10842034bc7841e)))) (q (q (q (w 0x245648a8512880f 0x28c25e5c07f0e29 0x13525e6c37d06ee 0x30a21b8c37115ba) (w 0x148a56ec5a70b46 0x2a225e7c37d0706 0x1b325e9c497041a 0x14044894bd78c0a)) (q (w 0x2f6e0cd867908b6 0xa7c2dc82ff0e8d 0x1cfc3a885010b0a 0xa7c35e450183fa) (w 0x1b3235ec5850a22 0x138c2558bdf8532 0x2e3c28086bd09ba 0x15940fe84a91726))) (q (q (w 0x1d2439f87510dfe 0x1b4435a842b0a82 0x3a4491819b0dc6 0x17843ad45018b4a) (w 0x14063a7875b0a02 0x14040cd8bdb07a9 0x1d6c2a085a50e9e 0x14060cd86d087ab)) (q (w 0x17821eac3f907a9 0xf563ad83d516ea 0x223c4438bc51729 0x183c0ea46bd843a) (w 0x16cc0e485f7178a 0x2e1c35e825f04c6 0x30c459d46bd843a 0x29b65368aae9677))))) (q (q (q (q (w 0x163e4c1858f0a71 0x157a5bacb9f092d 0x2b96483895915ca 0xdf45c3c15b00a5) (w 0xd8c4c582289727 0x260a4c5c3bd175e 0x20dc5cfc53707be 0x3fc4294baf8aa6)) (q (w 0x2ebe5d78bba90a7 0x2f6e184830d001d 0x14e424980dd07e9 0x2f9e2b78be18a6a) (w 0x27e25f5c0ff13b1 0x1dbe07f876f05a6 0x2aba4fcc18b13c9 0x58421c4bf3886a))) (q (q (w 0x5864e485e911a2 0x25e2011c02318d5 0x25e633f85cd12e2 0x44a5fac0ff1301) (w 0x84c4ea4113833e 0x10741f5839493ab 0xfae20d841706a2 0xd4433c84610825)) (q (w 0x4a40c0884b0bc6 0xd444f643eb87d6 0x826104860888c3 0x612304c18f1341) (w 0xf4c297484b8286 0x1abc2d585fb0506 0x140c2738aad0d5a 0x13400f823703f6)))) (q (q (q (w 0x298c12c88c70692 0x19fc439859d11ba 0x11bc512866d126a 0x15244f386fe809b) (w 0xf4e39d85250507 0x19fc23688730915 0x8a2245c57914ce 0x13bc56c84d506e2)) (q (w 0xc245873d0882 0xfbc399849f07a6 0xd8c51b88c30666 0x1cac1fb873b0b4a) (w 0x272c1f7866487a7 0xeec37f853f0a6a 0x1cac66f873708f2 0x122e39983f70e76))) (q (q (w 0x7241db89c30df1 0xa842a581f9045e 0x23ec36c850f0996 0x1c7c24f84dd0dfe) (w 0x66c35a87310e52 0x1cd42cf867f12e2 0xddc1a883f70e76 0x139c4cd873689cf)) (q (w 0x1cac1dd83f706f2 0x139e245873d0e66 0x122c273838d0739 0xe3623c872b0776) (w 0x19fc43986d71495 0x1cec39583bb0b4a 0x8c448b448b87ee 0x15942c284c9053e)))))) (q (q (q (q (q (w 0xf9436886e312e2 0x244c111819b0cfe 0x136c2a0859f0bc2 0x1c7c65d899b0e7a) (w 0x1ccc237873b0e52 0xde4542873c89cf 0x1bfc245854106ee 0xc23784e70e6e)) (q (w 0xfdc39d8733071a 0xe3639a872b0776 0x322448385f918f5 0x2b341fb852508fa) (w 0x122e39583bb071a 0xddc63d8321155d 0x1cac1dd838d1186 0x61c53a89ea89cf))) (q (q (w 0x1cf44e5884d0a62 0x1cdc43e846d13b6 0x19fc442897109ce 0xcf439a83f70b3a) (w 0x2b3403d837906a2 0x1cac1dd838d1186 0x31ea245c48b0006 0x1cf439b85970636)) (q (w 0x122c39d859f0b4a 0xe34461837706f2 0xe3639583bb07ee 0xe3424483d30e6d) (w 0xe361fb872b0776 0x1be40f0826501d5 0x14c4e1872509e6 0x16941c6838b195e)))) (q (q (q (w 0x1ccc1fb873b093e 0x1cec141800281d7 0x3ae1fb873301d6 0x3ac39b83c701f9) (w 0x14042b240eb87ee 0xf1c275839081fb 0xc2a080fc8507 0x10d439e8b930b3e)) (q (w 0x211424e82830882 0x3f607583f70e76 0xc37783010e4d 0xe0c39e871d14e2) (w 0xe4620e84410886 0x16cc1e885f71589 0x8e62a082390956 0x18140e482ff0e4d))) (q (q (w 0xa7c11c8913084a 0x248c39887290e3e 0x12a40fe85a501d2 0x12ac3028bde8473) (w 0x161c2c2842509c6 0x1cc4394871f0472 0x248c0cd86e30a82 0x12a40fe85a501d2)) (q (w 0x14a4236887c8473 0x1cb452e83cf07de 0x1b4449185650472 0x15042f0819b01d2) (w 0x3ac24384c30006 0x1cdc1fb873b0b4a 0xfbc293423981fa 0xfdc2bc823914b6))))) (q (q (q (q (w 0x290207ec0fd01d6 0x11dc26888e314b2 0x3f439e854909de 0xfdc39d80eb0722) (w 0x10945cc8b9681d7 0x29cc450865b0aca 0x1b440ee89a3042e 0x66c35a84dd112a)) (q (w 0x3f62d2867f12e2 0x270c37c826510f1 0x1c7c07e872d086a 0x3f639287310e52) (w 0x14fc0eec3db1565 0x1cdc26d89aa8473 0x159450a8585093a 0x7760ee80028723))) (q (q (w 0x1cec1c8853f0a82 0x170421a872707ee 0x66c37186d10b3a 0x621c8c0eb0e6a) (w 0x6a4557873701fa 0x1cec1c883010e3a 0x3ac39a838d07ee 0x3f621a8727090e)) (q (w 0xfdc4e683db1299 0x8e611c80028723 0xc2cb837910fd 0x8745ae868105ee) (w 0xe4409487250e46 0x1c9c39a80fd0e7a 0x1cda07ec43501d6 0x167c2d2873d14da)))) (q (q (q (w 0xfdc39d843501fa 0xec4132879681fb 0x1c8c0418a6d0e6e 0x1c9c0758735071a) (w 0x270c37c80fd0e5a 0x197c1c943918882 0xec443e867f0666 0x21a21c9c4fd0b4a)) (q (w 0x1be438e87230106 0xe341e8c9c30352 0x3f439680eb0e6a 0xf4e0c383910e7a) (w 0x2aba1e8c18707a1 0xc0437743d387a6 0x2e1c38e8003084b 0xf1c1e9841d0886))) (q (q (w 0x3f439383f70e76 0x2921e9c3910e7a 0x167c33f839312e2 0x1a9c38e81a70df2) (w 0x167c1e9873709ba 0x1cb41a983910e7a 0xfdc39d872701fa 0x2961c680eb0e6a)) (q (w 0x270a07ec5411429 0x14fc37c8a7f00a6 0xe2c36c86ff0762 0x3ac23c838d0e6a) (w 0x1ccc1fb873b093e 0x2e7c29a4391814a 0x14fc37f43938b2a 0x1ccc1fb873b0726))))))) (q (q (q (q (q (w 0x110407580a508f2 0xe4639b83910e7a 0x16e426f82190991 0x25c452583350c9e) (w 0x26441508b7d0a86 0x3a430186ff0cfe 0xe44001846f0e4e 0x1c7c39b85a5093e)) (q (w 0x3ac39a87310e52 0x1cec0528733071a 0xa04314433587ee 0x13845be852b050e) (w 0x3a437189911246 0x167c2f085410336 0xc237878b0e7a 0x1cec39987310e3e))) (q (q (w 0x2abc0d4871c8723 0x266a1c9c41d0862 0x1cec2cf858309b6 0xe4c16689168763) (w 0x159427083b10e4a 0xf1c394871f0cb6 0x66c37186d1066a 0x3ac39a87270b3e)) (q (w 0xfdc39d80a50e66 0x14c1e88aae8727 0xe4c29f8a7f0e5a 0xe4423c838b0e7a) (w 0x29419a83c70e4e 0xfdc0758735071a 0xf1c1fb80a50f16 0x107436040eb866a)))) (q (q (q (w 0xe3620f85ea866b 0x23021c8c43f1145 0x84c4604393843a 0xe4c39a837300ce) (w 0xdce38f87290e62 0x254c2368b0901d1 0x168c1c9873506e6 0xf3c14383910e7a)) (q (w 0x5245bd89990006 0x1cc4394871f00da 0xdce39387230e4a 0xf3c297846d09ad) (w 0x1c9439382871332 0x84c07489230006 0x1cc400182871182 0x1c7c39487270e46))) (q (q (w 0xec6392873d0b46 0x10f419989c70825 0x23405880f707ea 0x1c8c52183410e56) (w 0x1044191852e8683 0x51c3908341079e 0x198449183b10252 0xc143866f01d2)) (q (w 0x168c1b987270e4a 0xbb430743238e7a 0x3dc04682c70162 0xccc4a883f50e56) (w 0x11dc39981e10922 0x1c5d986e508da 0x189c1ed87270e4a 0xd0633f88730b3a))))) (q (q (q (w 0xd04390843d07c1 0x1c8c191873d0b46 0x10f443f432386e6 0x1afc23684cd06a2) (w 0x25c413d82870006 0xd0610e867f0726 0xa1c13e82850d79 0x19fc1c988dd12e2)) (q (w 0x1afc00143738b3a 0x168c1a087348763 0x1ca438f873d0646 0x1c9c39187250e62) (w 0x4a434080028647 0x132c1a8841910fe 0x1cda1a0c67f12e2 0x169c2d4873b0382))) (q (q (w 0xd0610e834087a3 0xf441a08b250e69 0x10fc188859709b6 0x1c9c55886d50646) (w 0x61c392872f0e46 0x168c1e8873c8647 0xf4643780028683 0x1eba1e9c0eb0e5d)) (q (w 0x1f4a040c7030102 0xf8600c85a913a6 0x2f2c3dd85c30c41 0x1eca1f0c01907c2) (w 0x1cba208c7bb0b52 0x3418682 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135779342),(1,1982578),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(12,46),(16,10847144907794660253719),(17,129207784661199),(18,127242025229758921382625287),(20,8154253602084701175944),(21,1139547611097432272),(25,114363101438023),(29,673463562581079987266189926414),(38,11693395901397533929811390012770551132068507861026),(41,133605495619790),(42,914318695018381448),(44,6494024117452704669832),(46,66498631664601462463430801),(53,139104530170037),(59,7674638263316085088392),(64,113259361779727),(74,13825605775),(75,13577312604388663763017),(78,74962255901851660701016143),(79,1139544312226742453),(81,1450038),(82,127008693747736),(83,70370891874318),(85,136905439977641),(88,70370489188366),(90,1504245711217672239),(93,8744693536427575722120),(98,2028471238975573999544143318171654),(103,111838108835827811588194388),(104,127242468005662085500534803),(105,66799977621737040052887692),(106,8117414157133615882380),(116,3440768),(117,15100739608),(121,116010557571221),(122,121508719665298),(124,139103993348315),(126,4612231017211802509372),(137,544756487922148345432622899340),(151,14631010331),(152,138554573062273),(153,2973983),(154,94909310618605151255388186),(155,576511335945879578),(162,1825580289944514897476308764278790),(166,66498963705985443386523794),(167,138555110064257),(173,127008425771215),(174,51509613241051774149857492653679403030),(176,136123914096138966376646545428456040177678),(184,136905372786914),(190,120410550648986),(191,157232310468630),(192,157232310468622),(193,157232310435854),(194,157231907782670),(205,3383424),(209,132506251927705),(211,15100780689),(214,123709823328401),(217,80273610948643),(222,91819019944070),(223,94018043199622),(224,16980582641),(225,124804368777350),(226,911232676960712175905661231149),(228,14905419600110310195234),(229,92918531571846),(230,99515601338502),(234,194621209362531),(237,133605831098514),(238,94909679841768682671276091),(242,9335174031206992150696),(243,1612413468148555814),(244,10847144907794660253702),(245,139104060448956),(246,11275657350),(247,15436406927),(249,1035907082286850064),(251,10215804678950112822160356924273177021203743819307332139276236253135757384),(256,4722776342875020197913),(258,127008761233542),(260,127006882013353),(273,576524531696156754),(274,10994736874783114616842),(275,14905446625006609326090),(276,11544125578),(277,15704883371),(281,1414190210337841178),(284,94908794393493469892411451),(287,1058470170803470504),(290,129206173704365),(292,1139531664621674637),(307,61479310120983581664529046252072534082),(311,16174653585),(316,131953543487632),(321,132506923573468),(325,11289920813158069854226),(326,282270278373146871828672757766),(328,12081062034),(329,16241819827),(330,16241811602),(338,127243722429311588778786836),(344,9187577554025263235241),(346,16980254908),(363,576493741612023834),(365,66498594717059124198318225),(385,1612416766616059942),(401,1008926723255050264),(407,1139534413400637597),(408,1805998431794692162),(410,1558366973212639291),(411,896344759624742151614636867626),(412,1468216364308684806),(413,1468229558448218118),(416,123155503915032),(418,1094501167113879699),(419,13577380161132188737607),(428,708169410360348741612343779360),(429,1486237360290619402),(430,1486246156383641610),(431,1486246157188947978),(440,1062978718636040331),(441,21270183513565901759080624585122897954),(454,117269494288334069109948482),(456,9335038877586894831756),(457,21270183498708504413061611276277768226),(458,1504246261309063182),(459,1504246261309030414),(460,1504245711217672206),(461,16980541628),(469,1135030265225158734),(472,124259512238194),(475,122407908650548009959440401),(488,126035128894307208792604731),(489,10201333784),(490,9150287690829002579996),(491,1522266157712302098),(492,1139543212648169641),(494,1040451924338589843),(496,4868347824999926533880703590154262),(501,542281210535329704456755609614),(514,1094503917571096749),(515,309517352166097983006294269966),(516,1558296054712647706),(517,1558296054712582170),(518,1558295504352788506),(519,133605830647955),(520,131956428775478),(530,4612231017210392829981),(531,136355549880501),(532,8458366497383761163933457907425306),(537,307039356319764441765111152668),(540,17833426938439130822189073),(548,9298240005718076661856),(549,576514084724539421),(550,9187577555674530676905),(551,1288082823701569558),(552,12765628834750780792858),(553,1292565532004139034),(554,76171477202652687275352091),(557,1585337444088905808),(558,9298276038911934242894),(559,1585337444088905760),(560,12766061198457352970266),(561,1585337444088807456),(562,139104463102161),(563,2066283055127843782678),(568,194620672491619),(569,194621209395299),(570,9150665990447714500687),(572,15705358563),(573,16242229475),(574,16242262243),(577,1117024662808698958),(586,1053965464549842987),(595,4722848400468722704410),(597,2535600816102142132265419658395682),(598,931039717589282765553613455432),(599,2028404386284037923462673126735878),(600,891425031574052344718489354278),(610,91277921253038966408863758),(619,1058470171944239258),(620,120410416062603),(626,1639378441399517228),(636,16174940333),(637,139102986404013),(646,139104933011644),(651,1117024664687747178),(659,9298276039463637147858),(662,111834973357749775526150194),(675,1139543211641249949),(676,1139547061408850145),(679,13724936101522781667380),(680,4125806661722910743014263376384913609589063714),(687,13892698247),(693,15089733922307694616582),(702,4612231016111619711055),(711,9150679556779517911186),(716,14942272563556993163270),(717,136355549028477),(718,3539072),(725,14351864145614343323654),(726,2941243),(727,14499438098204019736582),(728,14647012050793696149510),(729,14315123789751604543522),(730,14942159955973048975366),(731,15089733908562725388294),(732,15089887040847405711394),(733,3449143),(734,31435871654542306642878486),(735,3514655),(736,3547451),(737,1080990361922691111),(738,2312459644815663563120083932143648),(740,3481873),(741,98968060395688),(742,70370891841550),(746,3449113),(747,3514649),(748,3547417),(749,1734183115005916004366),(750,1771099121151471960078),(751,3416349),(752,68727597850680),(753,3383583),(757,1747451636638875714),(758,1117024663614005338),(760,1085490669324083278),(761,14794739135668052885538),(762,139104395591825),(763,3187043),(766,132505044336838),(769,70376865202232),(770,1824012830304174146),(772,1288072925815160849),(775,4722830383870988599310),(777,1288061931168702486),(779,14020088512500852293692),(780,1139543212648005808),(782,128646484713515),(787,3547447),(788,247605237042488134778759692312),(790,576491542320398358),(791,32340979549720044529565710),(795,4169401053257620783118),(797,1085470876638642321),(800,80273610948709),(801,614090803520885369427733774392),(802,9187564045425672847533),(803,1360149213027319825),(804,9150512881256066572303),(805,810742502202245148),(806,1819518574713471015),(807,1837523629186285634),(810,3187019),(813,70376865300536),(815,3481935),(816,3514703),(821,3383643),(822,3408000),(823,3506304),(824,1121528814205984976),(826,1058460275534078091),(827,1053922586415644778),(830,2892057),(831,3473536),(832,4722884429266077171738),(833,1090000867430719627),(835,14020088508102268911676),(838,70370891874326),(839,2974055),(840,9150593965844059193473),(841,1771099121151471960081),(842,129207382008018),(845,1008905284121591904),(848,9150670551227517247617),(849,2973999),(857,68725987041312),(859,65894057876144377401966614),(860,544997684231667760),(861,98967590600758),(863,133605831172274),(864,1558296054712647739),(865,2353044271366085089298874074783786),(866,287236849716500806075570118703),(870,549957784193497929607120731413282958934050),(871,127008291553487),(873,70375254392864),(874,123155504037921),(878,1117021365481775147),(879,1121530463943221474),(880,1117015867520983130),(882,133605831172242),(883,1117024664419311718),(884,1117024659453255707),(885,123709823778973),(886,123709823770781),(887,563016481593065532),(888,3514715),(889,4722884455657577693222),(890,576514084792041504),(891,9298276025712023183453),(893,85772108693537),(895,66528239034471),(896,70375254491168),(907,7674638252319962136712),(924,6774948801943641015287354764525582),(928,120960977551507),(929,123709823770769),(940,4612194984015663063088),(943,129758144053387),(944,21270163250965454835942612282781483040),(946,80273610948662),(948,80273610948666),(949,1085491219214500000),(951,4464359791306953932825),(953,981864992377716826),(955,3367548648892260790728930442054176270729756678),(956,100953939941839588544659470),(957,121509995208846),(959,72544182955744959367077942),(961,103915124400182),(962,1080987069696835665),(963,2914918868503589240846),(965,1139547061341700304),(967,1135006073687965820),(969,1139543212648308924),(972,8597178130634061840529),(974,139102986313901),(975,932325396946477110),(976,1139543210836074669),(977,1080934836585889873),(978,9335169526511544574121),(979,1418677315478700049),(980,563013732344275036),(990,259997331267128355574866067462),(1005,1288149350664634382),(1010,4611951758295341178902),(1018,9150666023438097121409),(1026,1135039061318180942),(1033,9298276004824792498305),(1039,1117015862554927120),(1044,1117005965943611470),(1048,103365435662481),(1051,1139547611231699154),(1054,1585335794821455904),(1055,101715027239046),(1057,1008885488952279089),(1059,1612398074985766950),(1060,69518843086589820649463840),(1061,1288079525166628878),(1063,2941231),(1064,576493741612089370),(1065,10551947470167238508569),(1066,94017909022854),(1067,113813010653326),(1068,3449209),(1069,123151745507355),(1070,1094503917638443206),(1071,1693419988130340967),(1072,126458467762203),(1073,101716369547318),(1074,576504186167099414),(1075,13356465085309967097903),(1077,601692661014597148005957599258),(1078,8965694149300729634845),(1080,65889777961272512348520488),(1081,3481959),(1082,1288061932712206361),(1083,1035907085977903119),(1085,1058466873409683663),(1087,133605428519114),(1088,13893157006),(1089,132506990543021),(1090,3547423),(1091,11142297321521979711530),(1092,2482463),(1093,1288079525166710798),(1094,28455182449),(1095,11142315338119512449038),(1096,138555110105273),(1097,14020088512500382261301),(1099,8892375605098747134086),(1100,1771099123350495248398),(1101,1288082823433101326),(1102,12416606354),(1103,139103322112160),(1106,68725986557981),(1107,1139534415480963225),(1108,103914385932346),(1109,3514721),(1110,4746623636261940145002764738756622),(1111,563012083009732650),(1112,4722848401019082522671),(1113,139104395952316),(1114,2066283061724913541134),(1115,3416379),(1116,2158003661430264906565246617357488003359393888857611157510),(1117,576524531696025650),(1118,1134987379708313724),(1119,1008886590141939808),(1120,21270183481367067735327128900281384994),(1121,127007553347786),(1122,2213875024314650247182),(1123,576487143736950822),(1124,139103322103968),(1125,29922832695026112912244742),(1126,139102919450778),(1127,1139534415481012378),(1128,3481903),(1129,4722830383871055749134),(1130,2547999),(1131,46525008256857432120329658076886081546),(1132,136904230830104),(1133,2951834874649145163793),(1134,3547439),(1135,3416445),(1136,1139547611231699122),(1137,1094504467595583658),(1138,2892111),(1139,3416411),(1140,36572035410388215885144078),(1141,309519165923766777377276010522),(1142,9298172437973059895374),(1143,1292577078822649870),(1144,4722884429816101527578),(1145,136355549806721),(1146,139104395854000),(1147,136354475286582),(1148,86446830160536372779540512),(1149,66528037625912),(1150,16175046832),(1151,13208413754460270542886),(1152,136355616964829),(1153,114363102011527),(1154,136903022723096),(1155,127008761307302),(1156,8080394566547161645196),(1157,1117019166458519654),(1158,9298276038914215903288),(1159,9150670557827942449320),(1160,126454307012635),(1162,576522881690370096),(1163,299613227610234528381664591906),(1164,1135030266030686301),(1165,129206173802669),(1166,12322861933837510909966),(1167,1288149350664634390),(1168,136351858401432),(1169,3449203),(1170,132502963200105),(1171,1035947767102824487),(1172,113813010628743),(1173,113812742193233),(1174,10552519474048621871126),(1175,1288061930967343126),(1176,2170465435547780508135207559380998),(1177,13872528070710057934904),(1178,3416435),(1179,7600761190282103619606),(1180,1612398074918617126),(1181,11142315338119445266446),(1182,8264825958692135837751),(1183,15772295338),(1184,13651153631026661179442),(1185,986402131404865678),(1186,136355146301483),(1187,11544125583),(1188,1139543212648317101),(1189,13872496542762679066649),(1191,16980467931),(1194,10552519508133482332182),(1195,62128917176352),(1196,127008761307270),(1197,101716369547399),(1198,1080943079298834479),(1199,1139543212648267957),(1200,3689727159996395347974),(1201,121509928059022),(1202,13651108582383788974135),(1203,13892722823),(1204,1288072927291588630),(1205,576510784042172438),(1206,139102986403957),(1207,11437499272096421175334),(1208,3481963),(1209,32644945066126123295170586),(1210,139104060407989),(1211,11585073225236054728730),(1212,515045622976736181873918869526),(1213,3416427),(1214,2353044272575195376354240345006122),(1215,9334899240155895947312),(1216,1288072927291637782),(1217,12685041810),(1218,127558852821199),(1219,14161666190),(1220,31131869222130632009891854),(1221,132506923425930),(1222,133605361270938),(1223,9150670557278186635437),(1224,3449191),(1225,127007486197902),(1226,114363102093451),(1227,1288115261442097174),(1228,14698561690),(1229,1117025214578606288),(1230,1089990970483851399),(1231,1085497267669557417),(1232,1288072926284922897),(1234,138555110105277),(1235,136905573728361),(1236,132506990280809),(1238,127558852665510),(1239,15503999183),(1240,1058466322915647686),(1241,1139544861244612796),(1242,9664118799),(1243,13060772240176380764199),(1244,1288055334098878481),(1245,11585037213481465954351),(1246,100953866267494516076961806),(1247,130306021081230),(1248,66497856833787026402869393),(1249,15101296785),(1250,1504246261309030447),(1252,1288061931168702478),(1255,127008760782983),(1256,1099011915513651410),(1257,1035951066040360999),(1258,6309002671831451353102),(1259,132506990739625),(1260,1771099123350495215633),(1262,109412682498185),(1263,1121528813870252208),(1264,132506722214096),(1265,34758794281953104350093326),(1266,1288055334098911249),(1268,91282533493029285021474830),(1269,127007687565462),(1270,12765709902292852490266),(1271,32039412249651836778266630),(1272,132506923434129),(1273,12322934001327489499150),(1274,1139547611231781084),(1275,139104933011675),(1276,1288055333897584657),(1277,307044495029306091031178526772),(1278,4722803376016112959510),(1279,13577312604388730871887),(1280,12987052816778052313120),(1281,62128917282895),(1282,1292566082363932698),(1283,32644945066118975328665614),(1284,1135030261869674529),(1285,129758144512209),(1286,1085497266461343889),(1287,13355924648406880313355),(1288,1504313881341321230),(1289,55616491349509745386070151),(1290,563013732679901244),(1291,1117024658647949328),(1292,1085494517749383337),(1293,139103322103961),(1294,8892123365033888587912),(1295,136905507012789),(1296,14020088509750865256508),(1297,129206508986510),(1298,576519582752784426),(1299,139103321661585),(1300,9298276039463032750258),(1301,139104932561077),(1302,91282754871981364071415822),(1303,132506722107595),(1304,114363102478471),(1305,15772434602),(1306,1135043460169998426),(1308,1135043455203942416),(1309,576490992228941846),(1310,138554573070465),(1311,8855157802246981025873),(1313,14094033031),(1314,132506722107537),(1315,1080930438069674038),(1316,131956025983003),(1318,129758144512172),(1319,1013424279260496014),(1320,113259361722383),(1321,15906595026),(1322,4612203964823819755545),(1323,100954013859463703286112270),(1325,9150679567226556440774),(1327,98967925956662),(1328,576510784042172430),(1329,13208386729564038815782),(1330,9335092953771195097276),(1331,1135043461848514770),(1332,139103321948317),(1333,163354646046384696539016463816118745096239),(1334,139104395993308),(1335,16980385949),(1336,1094504467595583709),(1337,37783396502000237560561704),(1339,1058466322848104590),(1340,138555109154874),(1341,7674638256169058181256),(1342,14094483479),(1344,127007485812883),(1345,139104060317884),(1346,1139547061408858332),(1347,66497856865312223794495628),(1348,9150666051479267508390),(1349,1094504467595583690),(1350,1117024659453255708),(1351,1765467133854670854),(1352,1139547061341618291),(1353,9298276032309361516649),(1354,136355549028410),(1355,1139543212648317149),(1356,113260167282715),(1357,139104060407965),(1358,120410550165643),(1359,1085496717980573866),(1360,921139219441970303187357958226),(1361,37782510941179011878010897),(1362,1117025214175772875),(1363,1139544311555596466),(1364,492747810991224017340240771176099479879714),(1365,139104597401773),(1366,37480832969646964994277410),(1367,132506252443808),(1368,123155772538913),(1370,132506923581659),(1371,132506923581620),(1372,98967590600762),(1373,851274898848587915),(1374,120410080518298),(1375,119856968712215),(1376,9150593950447943024690),(1377,1062963873080803382),(1379,576527280541982745),(1380,119860592492571),(1381,65892212823396703455674382),(1382,15503843470),(1383,127558852821160),(1384,139104597450972),(1385,9150566894760553275417),(1386,16175136944),(1387,98968060395691),(1389,1094503917571063974),(1390,1053913238821748833),(1391,1094503917638443174),(1392,16624464202816157068238862),(1393,1058466873409249419),(1394,127008761307304),(1395,1116991675178483832),(1396,9297861641219789971484),(1397,13355924648408021327914),(1398,132506990731433),(1399,1008926173768163386),(1400,119857170497679),(1401,576514084792033297),(1402,129206576603278),(1403,1013413280990077076),(1404,123154966257689),(1405,1053968764360220726),(1406,792721505079378056),(1407,85222352937094),(1408,6789108968389117878408),(1409,103365435777184),(1410,1121528814205984944),(1411,133055537864839),(1413,1139544862318485692),(1414,1139547061408899291),(1415,13355929156955920621615),(1416,1117024664487215277),(1417,76170960720874311200546891),(1418,9335169527061702738093),(1419,1058466322915647630),(1420,138555109933185),(1421,8264825962540426330138),(1422,132506654736553),(1423,1085491219280551951),(1424,136905372336297),(1425,76171477310752275358351477),(1427,124806650757288),(1428,113253321924623),(1429,98967590600871),(1430,1116961434917298230),(1431,1013430323420307610),(1432,1008926169741352987),(1433,15099936792),(1434,6442893336),(1435,1139547611231649965),(1436,1135044011537260713),(1437,76473745668179320563540140),(1438,11437499272096421175318),(1439,8043708241232077111328),(1440,9298140911124588765262),(1441,16175136989),(1442,810742502202212376),(1443,1053941280395296874),(1444,1080917242319331386),(1445,927840490828922958),(1446,1035941169227751463),(1447,35364954490388980070670342),(1448,132506990739641),(1449,1121529913650462901),(1450,1139543212715114672),(1451,139104395690160),(1452,139104597450940),(1453,3039519),(1454,4722848401019082498074),(1455,8276094666767776804783862839787552),(1456,139104395690141),(1457,12322906976431257542670),(1458,132506654998697),(1459,1504311682318065711),(1460,14630174747),(1461,810742502202146832),(1462,1035926881885814886),(1463,9150665990444492906513),(1464,1630433370859986986),(1465,27505239328232134907527185),(1466,127558852821169),(1467,1094496219311980698),(1468,132506722099345),(1469,16309248154),(1470,1612345298024603689),(1471,108861315211279),(1472,98967925956720),(1473,1008919572671488015),(1474,136905372786864),(1476,1085494519024484529),(1477,1053968764360220730),(1478,91277847448039477437923375),(1479,122408351372412926619615298),(1480,76171477324297712480788658),(1481,133606166733018),(1482,222109000056931),(1484,123617129618052973334986786),(1485,108203325476538538166509615),(1486,1914089222441812010),(1488,1085487920612253835),(1489,14351864159359312551942),(1490,1121530463808970936),(1491,16617236411970822911402467010646450182),(1492,72846304049984285953097870),(1493,1085497267669303441),(1494,139103993192618),(1495,1139547611231699164),(1496,108202698242201285848326219),(1498,14351864157160289263626),(1499,12765583798204147130397),(1500,886401642377635721902182293551),(1501,1139547611231649980),(1502,2596396037224760788993072257359898),(1503,11437526291494759424041),(1504,767614100285683728870908674075),(1505,247607957310063223079140941863),(1506,14942159963120948363279),(1507,128102769434758),(1508,9335065931620453425306),(1509,1080943082922696719),(1510,14832754823),(1511,132506722214064),(1512,9335147006313780191410),(1513,9150666051479267647654),(1514,1139547611231387805),(1515,33798574714909144209789510966414134534069094252578),(1516,936862535235256395),(1517,103915124400275),(1518,10551947481162623344672),(1520,9003105610788320723091),(1521,1121528813870096557),(1522,702640709861343247),(1523,9187573051525416239251),(1524,1121528812259319953),(1525,16624501118824501647450129),(1526,9298140877039728304144),(1527,123314123386407213708361757),(1528,113253590360079),(1529,132506252435616),(1530,10551893424772149936153),(1531,206716776947813),(1532,1360181098864492558),(1534,14631002247),(1536,55617266144289887205113992),(1537,76472675473257231524511897),(1538,8080601732130087682126),(1541,55616823422429918951276689),(1542,70126183868681498328629382),(1543,8855491110951476633678),(1544,7711459685072970612876),(1545,1080962878159519856),(1546,9298212975316300472413),(1547,57495520299320238845096499909224529946),(1551,98967926169768),(1553,85768417001505),(1554,108203104088588605979025455),(1555,139104463233197),(1559,139103456174248),(1561,123155772473377),(1562,16980541621),(1563,9150666051479267508358),(1566,94909975115782900746747951),(1567,79171347234849),(1569,1080992560945946667),(1570,10552672637123050078222),(1571,8855364976073895190575),(1572,72544182901655031775617067),(1573,1080949682677350433),(1574,8855139796090580492315),(1575,981883686357368922),(1576,85772108308513),(1577,1139543212648358057),(1579,136354072559643),(1580,79168729899023),(1581,9298086840441269624910),(1587,101166680875153),(1591,981888633891168346),(1594,6789194545029046280331),(1595,1139543212648317100),(1596,138553095847963),(1598,1135026959375114298),(1600,103915124400267),(1601,8117553796212875042955),(1605,1135035757279698987),(1608,8117414155484147122321),(1609,16175128745),(1612,1134992876326101017),(1613,1080987065535692849),(1614,8264992619920727711840),(1618,1116971880478416921),(1619,8855473062466562695215),(1621,1837511533753065478),(1623,133606435201243),(1624,1414199006430904349),(1626,1139531116342124698),(1627,455612715245090992391564951686),(1629,1139547061341700303),(1630,13208337187767570735142),(1631,1139543212648317117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c638c81931029 0x1fea244c2df056d 0x118a245c8030b52 0x87421c44df8b4e) (w 0x1d1438187b90f56 0x4b462c44e18032 0x17345f2868d0b9a 0x310c2d4849489cf)) (q (w 0x125600c86dd0382 0x61c3aa8bc91001 0x60c094812d0286 0x6c444f44f3830a) (w 0x1fc3f887130786 0x5743b74501811a 0x2eea0aec12d05a6 0x1254001850f8882))) (q (q (w 0x7842b18c8b0aa2 0x22dc17882f7126a 0x2e8c12881850bca 0x6dc10a81d90b66) (w 0x1f8440d8bc303be 0x61600c861d043a 0x168c298c3f7101d 0x61600c821d030a)) (q (w 0x14c42c1c5a915b9 0x161e2208aae8a63 0x3fc2f385bb02b9 0x1ee40d4875510ea) (w 0x160c40787e11036 0x5762c1880f0b0e 0x57439a81af0b0d 0x14c44a2859f1916)))) (q (q (q (w 0x20bc2c1880f0f9e 0x616165818482bb 0x3fc0b085dd116a 0x1d543898c490a02) (w 0x6bc0d481b10e6a 0x1f8440d87b9030e 0x145c2d088350f9e 0x160c407815d09fa)) (q (w 0x2f0c1e48a2c82c3 0x1f3c3f0881b0f72 0x20d427e8161113e 0x160c407815d0b42) (w 0xb1c0c282c282c3 0x17a42dd88d102c2 0x140407f84f30bce 0x168441a87cf0f72))) (q (q (w 0x203c0ae84fd0a2e 0x145c1fe87350b06 0x160c407815d09fa 0x1f242d18c8a82bb) (w 0x5860ae821d092a 0x8740b083f714f1 0xfdc0b0418582ba 0xff42c38a9487fb)) (q (w 0x57410e8161030a 0xff60298aae830b 0x1c5224ac8290ff1 0x1e3a279c71b0b42) (w 0x3aa280c69b0b46 0x16943df45f981fe 0xec30245fb8f76 0xc140ac83e5076e))))) (q (q (q (q (w 0x18f4073812b01a2 0xb2c0e485f31262 0x85c10e81b7116a 0x77c0ec85e70b42) (w 0x17242f285df0bba 0x1fc07f81830bd2 0xec15c88d68077 0x60c2ee85e70baa)) (q (w 0x1c144ae80ff00fe 0x6a40d887270e8e 0x1f0c0b08c43035e 0x8740db861d0f96) (w 0x6140c3815d043e 0xc7422088b28077 0x8740b083f714f2 0xee01d818502ba))) (q (q (w 0x34640685a31059 0x39e39e859f0e75 0x1c32095cb19035e 0x203a0acc71b0b46) (w 0x213c612415d8b06 0x168c3e04161910e 0x269c0b041858f66 0xfec07f8340843f)) (q (w 0x18342dd82c70573 0x3440c2888703c2 0x140416f82ab174a 0x9cc12d827b1632) (w 0xaac5ac430584da 0x704348803b060a 0x9cc136803b060a 0xc141908586860b)))) (q (q (q (w 0x1f042cf87be876f 0x28e44ec80ff0b07 0x161e0c383f70256 0x50c2d0cbf31469) (w 0x95430588b705ea 0x161c51c8a7900fe 0xc141db83f70076 0xc1612d827b04ee)) (q (w 0xede0a783f70261 0x10e450b45c9860a 0x61c0d481b1151a 0x10e60c584388bbf) (w 0x1b9c50b82711511 0x94c44389f903ae 0x18cc31a88d10b7e 0xcbc54686e905ea))) (q (q (w 0x143429988f3152a 0x28c1cd82ab0526 0x96c18285c90642 0x1b9a182c27b0076) (w 0xb040eb81e117a6 0x1ba417a86310b76 0x2a54192832f0592 0x23a441c43218bf6)) (q (w 0x285c132807f0e6e 0x6a40d885df0dd2 0x17ec1908187035e 0xf1c47a4321952a) (w 0x172613d85330642 0xa4c2e484410b29 0x1f6a2e4c3050076 0xe6a2f9c12f08a6)))))) (q (q (q (q (q (w 0xa4a2e4c5c90556 0x143e2e48a2b0a1e 0x23cc515850d0525 0x17241828b568b93) (w 0x22d42c1450f8a1e 0x61c51c812b00fe 0x18861fb85c98362 0x16f4265833317b1)) (q (w 0x277c24e84db01a2 0xf145bc8a0d12e2 0xb0c1d581590c46 0x3fc03d808d00fe) (w 0x61458c8131116a 0x2ac447e8c908b7b 0x35c1a085bd15f2 0xb2444e82e501be))) (q (q (w 0x2c640ae827b0076 0x16f6182850f0262 0x5c45d2853308f9 0x19961fd83408c7b) (w 0x18f406882b91311 0x4c413d803b0b7a 0xae628781851632 0x784247868f0995)) (q (w 0x1274068833306a2 0x277c1d183a109b6 0x5641e28a0d16f2 0x1ec046807f0756) (w 0x57458c81850572 0x143c182803b0262 0x125455283a08573 0x1ec58f83f7011a)))) (q (q (q (w 0x82c17289dc8b7b 0xf0c05f83250746 0x1fc40284f30362 0x2fe03d814f011a) (w 0x23424a8ba915c9 0x2c7c2de8c9313be 0x1daa05fc07b017e 0x21fc14a420b8362)) (q (w 0x17cc529837901c6 0xe0c23581870352 0xf1c28f8a7904f6 0xae405f8a3d07ee) (w 0xae601d83050a1e 0x11aa182c3bb149d 0x29441e480bd070a 0x227a182c07b060a))) (q (q (w 0x62c56544f38792 0xfdc50b8a8d152a 0xc4418284f31332 0x260c06f80e3147a) (w 0xae417b803b063a 0x2f82287c2b90636 0x271419982050a66 0x147c1d383c1092a)) (q (w 0x18cc32f890f15aa 0x29e400380e305de 0x204c12389830526 0xaa417b827b0076) (w 0x1e1fb850f0572 0x11e44c180e314cd 0x143c00382b91926 0xae4154829307ee))))) (q (q (q (q (w 0x9cc1fb8812800f 0xae415480070482 0x9cc00740078a1e 0x1fc0c588988a67) (w 0x16344cf83448b7b 0xf1c50c84790a6a 0x38c06e85330b96 0xc3c28782931306)) (q (w 0x1e15c82a9000e 0x1a442998a190f15 0xaa418781c11306 0x1402287c0070572) (w 0x9dc5f48a0d048e 0x23403f83ab02b2 0xf1440f45339632 0x143c046807f0be2))) (q (q (w 0xae415485330382 0x169c3ea450f800e 0x2dec45645a78f92 0x18f613d82b905ee) (w 0x2ac461982e11815 0x35c2d3863d030e 0xa4c34880dd01be 0xc4418781c11306)) (q (w 0x143c00382b90552 0x7845f180d081af 0x2c6417b862f062e 0x168c3eb40dd830a) (w 0x324c280463d8f92 0x3740f0830d01a2 0x35c0c2863d0c5e 0xaa417b827b0a1e)))) (q (q (q (w 0x35e003815d0572 0x20dc23c82b1164d 0x260c14980e30aa6 0xaa44798131061e) (w 0x1e15c800701ae 0x12cc0b88a1f08f9 0x17045e082f481af 0x132206ec8dd0c4e)) (q (w 0x1a5c3558a63124a 0x11bc31e828701ba 0x7840ae803b0006 0x1afc58940e3830a) (w 0xef403f83ab072a 0x9bc27c8159074e 0x14dc59085550a02 0x121c23c8b19000e))) (q (q (w 0x9bc03f81588527 0x155446e850104b2 0xa4c29b8b210cc6 0x78458c80070076) (w 0x38c2438479030a 0x1d742d1874e81c7 0x1b5407f85dc8527 0x25f400142b18682)) (q (w 0x3c4244853f0aaa 0x18f421c82930562 0x9b40ac850100fe 0x38c12d827304ee) (w 0x574003803b03c2 0x2e12071c1851632 0xac60b880d71712 0x2ac41868b210a01))))))) (q (q (q (q (q (q (w 0x38c0f085330bb6 0xec58c82b101a2 0xae60c2834101fe 0xa4c0968a0510e9) (w 0xbdc0c283090c7a 0x176c13b86d48757 0x3fc1d585330572 0x34407181e10682)) (q (w 0xec58c81850562 0x2b82071cb1907f6 0x160c51c81e100fe 0xac60c383f70256) (w 0xa1c0018b910a6d 0x96430588b705de 0x28e453c81e100fe 0xbdc003803b0b06))) (q (q (w 0x38c1fb848708f2 0x20b42cf882a8573 0x10e61fb80e28757 0x30f4096818b0f4d) (w 0x29e440983090eb6 0x14061e3851e8913 0x28e424a8489048e 0xae41d580e31926)) (q (w 0x1daa244c4390b3e 0x122607184890782 0x1fc09680ff1189 0x6a4095875b0a1f) (w 0xbdc01d859f0912 0x10e453c8a390b06 0x143c3ae448981c6 0x143e2c181a90256)))) (q (q (q (w 0x4b40c58a051391 0x29e43ae853380fe 0xc2418688128aab 0xeac64984890aaa) (w 0xec15c84391472 0xf3410542b985ee 0x20d2105c0e30572 0xa1c2cf88231552)) (q (w 0x160c01d8a79187a 0x188414d8aad0372 0x30f42cf82d30a1e 0x6d42f288b712f6) (w 0x98407f85db0306 0xac42c18a7904ba 0xfdc09585871472 0xec0c381a90362))) (q (q (w 0x82c07180bf09fa 0x4ae1e3876a817f 0xe8205fc0e3017e 0x167c419420b8782) (w 0x278423542b1906a 0xa15cc3c1097e 0x1004575846f07fa 0xff629e8002878f)) (q (w 0xae424a83c70b41 0xeac443860b12f6 0x38c12d858704e6 0x2fc13b85830076) (w 0x114215cc4390562 0x10d42218a3508aa 0x182c4738aaf083a 0x96c2c3808304aa))))) (q (q (q (q (w 0x2fc13b8a390076 0x38c21c8a790562 0xf040ad846a8563 0x10e415c82b1092a) (w 0x2fc12d82770b0e 0x110405fc03b01c6 0x1a42071c0bf14da 0x165c28f89750482)) (q (w 0x2d9427a815b8382 0x132423780028483 0x56c34884db00d6 0x56e0e0827304da) (w 0x136c2478033140d 0x56c290851f093a 0x182c306897b1322 0x90448581e104b2))) (q (q (w 0x70447b815d0076 0xce07185f1017e 0x70457689750d21 0x1fc1de803282b7) (w 0x17c405f81c1103e 0x13d40ad42b181c6 0x1b14120890a82b7 0x1ac2ca80030a7e)) (q (w 0x136c1e288f702ba 0x17c413b8a0d0b4e 0x2fc18581c101c6 0x1ec05d42418562) (w 0x904348820f0066 0x2de450683c509ee 0x2fc0e082b104ee 0xbba019c0e30be2)))) (q (q (q (w 0x2ee1438a630b5a 0x906187830b0d21 0x3094158c49d16f1 0x37403f8697103e) (w 0x23dc14381e11312 0x14bc2408b4e8573 0x1b1c61284910a56 0xae406e81030d2e)) (q (w 0x2b9448581e108de 0x17c40e088f7050e 0xec292847d0b4e 0x38c05f81c102ba) (w 0xef4441869081bb 0xc5ac858b0aae 0x38c2f8824101ba 0x37601980bf0382))) (q (q (w 0x147a15cc38315d9 0x11e429b83bd0b16 0x169a15cc2730572 0x2a0c0f082f70176) (w 0x2bb428f849d1216 0x9cc0e088f713ae 0xf1e25a89848177 0x12745bc807f103d)) (q (w 0x23744c88259184a 0x11bc26486ab0d4a 0x136c1e3890b03c2 0xc0e088f702ba) (w 0xcc06e82b908fa 0x1c05f80e30be2 0xae400180bb0076 0x5742f8803301ba)))))) (q (q (q (q (q (w 0x2fc003803b01c6 0x3761398b548067 0x4a41a8898d0dc1 0x1984179839516c6) (w 0x9643058611116e 0xe9c1e5881f0106 0x2ec00188f703c2 0x37417b85a70a3e)) (q (w 0x70401d8aed1216 0x9cc0ae8033017e 0xd4c35f86e08177 0x2fc27a80ba81bb) (w 0x96435184c88177 0xa071c1e108de 0x7840718a0701ba 0x1c01d84791216))) (q (q (w 0x70447b815d0066 0xccc24d40dd817e 0x1aa40eb86610732 0x38e1a984cb140e) (w 0x1b8421d8c2702b5 0xec292847d01c6 0x2fc0e0815d0066 0x9b45ab40dd81ba)) (q (w 0x7041208aa70d22 0x95412d8b5681c7 0x11b426486ab11ba 0xec06e800301c6) (w 0x2ec120815d000e 0x169a06ec0bf0382 0x111c228874f0272 0x2c343708597083a)))) (q (q (q (w 0xd4c48e81c1013e 0x207c0ae8b0d0dc2 0x9b4348809f04ee 0x182c47381c10482) (w 0x96c12a86110cc2 0x23406e84db0076 0x2d5405f80bb0066 0x90404680dd09b6)) (q (w 0xcc05f81c10176 0x37627a80be8177 0x7aa071c2771755 0x37605f80bb01ba) (w 0x2dac07f8a271689 0x2340968533118a 0xc2c3258ab90d76 0x37417b8311061e))) (q (q (w 0x2ec01980bf0076 0x2fc22080ba8067 0x14020adc0bf15a2 0xcc0ad858d04e6) (w 0xce06e80bb017e 0x7840ea8aad161d 0x257414385f28177 0xcc01d812f1132)) (q (w 0x1f442d487c8817f 0x1d5c2d4874e81bb 0x132c2828a3e82b7 0x12bc17742b9872a) (w 0x304c2d4869a86a7 0x7cc13285c2878f 0xcc01d825904aa 0x11562998a168873))))) (q (q (q (q (w 0xcc479803b0362 0x4e446785ec8913 0x28aa09cc8f30252 0x16a45e544cb8616) (w 0xf1a280c07f0e1a 0x87a282c26b04e2 0x29ac36182c90a7e 0x1334264832909fe)) (q (w 0x584305848112f6 0x5862b1888708de 0x87e40685a9104d 0x61c424816110ed) (w 0x111c27d83c689ff 0x176c0eb8497096e 0xec0d2850107c2 0xf860c380330996))) (q (q (w 0x56c43a812d08a5 0xec08580ff07c2 0x374001828708fa 0x114c4e443e18066) (w 0x6ac0ad8501025a 0x61c1f083410342 0x37400182870076 0x10fc0ad43e18066)) (q (w 0x26ec3ce812d0916 0x12dc45b83c705ea 0x87c12a8b750c16 0x96c28281610a02) (w 0xa1c23e84cb0076 0x114e01980dd0006 0x122c21f82490721 0xbd44dd815b0252)))) (q (q (q (w 0x187c2df88b710ea 0xd0407f8b3d0c4a 0xb2417182e5078e 0xa1c1f08453064a) (w 0x374265803b0006 0x14c41fb850d0066 0xe4622089c28493 0x9940a9818b09c1)) (q (w 0xf8601987bb0e06 0x92401983f70821 0x1d141c883e08493 0x92418880330822) (w 0x126c5b38c4687c3 0x234432f843904aa 0xbbc317863303ae 0xec001847d050e))) (q (q (w 0x11340f244538066 0x1e8a226c8e10aa6 0x294422982550a16 0xbbc31988d10066) (w 0x114e01d8003050e 0x13fc2838c250e21 0x26bc21c8bcb00fe 0x21cc22988c91436)) (q (w 0xa1c177863311a2 0xf8417b80330076 0xc2c226847d0006 0x115c0038249061e) (w 0x4a4453872688a7 0x16f40c58beb017e 0x1d1c382895d00fe 0xf8418880330076)))))))) (q (q (q (q (q (q (q (w 0xc3c185844d0006 0x1c4a05fc0070492 0x2fc22987550a66 0x92418882f70076) (w 0x3ec03e88ca817f 0x14ac12e82cb0036 0x94c4b782c704b2 0x125c2bb81d70a7e)) (q (w 0x7c4143803b096e 0xb2c556407d85c6 0x58453584c904ba 0x1c5403e821f08de) (w 0xec3c0881d0fc6 0x7c40ae85630066 0x58403e821e81f7 0x3ec2d488430e1a))) (q (q (w 0x19940ae80330076 0x23444b885bb1246 0xa1c17786330c62 0x11f405f80dd078e) (w 0x1c01d844d0006 0xc3c17b85790066 0x1f61f082490616 0x18d42df88750cc9)) (q (w 0x1134001828705de 0x1c01d80dd02b6 0xc2c18782f70066 0x1e1f082490622) (w 0x1e003839100f9 0x2a3437489f9142d 0x184419784f30b7e 0x17ec01d88870bbe)))) (q (q (q (w 0x1c01988f3152a 0x10e444489f880fb 0xc145468a17017f 0xcc479832f09e6) (w 0x1fc05f40fb800e 0x6c40d48a17151a 0x96c19082e901f6 0xec243847900fa)) (q (w 0x1c01988f3152a 0x2fe55684c880fb 0x16cc4bd85f703aa 0xbe43c0881d0bca) (w 0x3134546826513f2 0xec0d881a9142e 0x7c454a85170af2 0x8d4003803311e6))) (q (q (w 0x17944bd80be81f7 0x9944fc846d0f02 0x1ba450b8bd305f2 0x2c0c2798325151a) (w 0x96c11a80fb065e 0x2a5428b85790076 0x1f437388f303e2 0x285a03ec033000e)) (q (w 0x13cc54686e90b7a 0x2a5401d85df065e 0x2fe003803311e6 0x3ee27984551519) (w 0x23cc54a803b065e 0x2a320aec0070066 0x1f40ae81a90912 0xcc54a88f3017e))))) (q (q (q (q (w 0xc7407d407d800e 0xec03e82f70622 0x1c0198a9511e6 0x2fe2ab8c3480fb) (w 0x9ac1928a2705cd 0xd5c15c40fb861e 0x286c0ef8483095e 0x197c17382f504b2)) (q (w 0xc9445b897b11a2 0x20743f185e50bd2 0x9944fc825b04c2 0x17ec01d807f0b7a) (w 0xc3c11684570a2e 0x2fc3fa80fb142e 0x1c54a813911e6 0xcbc54640fb8066))) (q (q (w 0x1fd418788f301f6 0x3ee01980bf000e 0x16cc12c85f70175 0x1e0440e897b11a2) (w 0x98413285e50bd2 0x1fc2de89f905f2 0x285c54684890dd2 0x8b407d81b10352)) (q (w 0x23cc2bc803b0fea 0x1c54a85170bf6 0x1f40198003017e 0x23cc51380ea80fb) (w 0x27e450b8033000e 0xbd431a85bf10ea 0x2a54143803b0dd2 0x1c54685fb00fa)))) (q (q (q (w 0xdfc2cb403b8066 0x1114235807d8622 0x1fd207dc8f30177 0xea0aec30f0616) (w 0x3ee019800701f6 0x23cc07d81a90075 0xeda003c033000e 0x21d2003c0070066)) (q (w 0x121423f852b16b6 0xa041784033850e 0x63c349403b85f2 0x9dc51c80fb81fe) (w 0x5862c1814f04b6 0xfdc0a780e70256 0xeac1998ada8257 0xe424681ed004a))) (q (q (w 0x12bc00184730026 0x127453c821b050e 0x16e434584690a42 0xb1416987e71042) (w 0x6dc2dd8991058e 0x98412e85db0bce 0x1fc07f81610306 0x61c0d88a3901f6)) (q (w 0x53c2c180e70256 0xa5c1fb80070986 0x3ec1698b6e8027 0x1ba450b80ff08ce) (w 0x6c40d486190bf6 0x960038325030e 0x50c546818908cd 0x17ec2f6844501fe)))))) (q (q (q (q (q (w 0xabc58589b30b2a 0xc2c00380250592 0xe43c98a948073 0x1cda01cc30b000e) (w 0x1cec3c980fb8b4a 0xc2c1fb80070072 0x1c220895e8073 0x4a0b0c0130257)) (q (w 0x58413c89c30882 0x29e2009c0130072 0xa01cc58313c6 0x63c01c416194e2) (w 0x28e4073858305a6 0xc01cc3f701c6 0x23b42c3846a83ab 0x13f40418251049e))) (q (q (w 0x93e23b8a4c8493 0x160c0f083ab03aa 0x75600381d307ee 0x92424a88ed0ef5) (w 0x28e40ea807b0106 0x167c27e83f701c6 0x9dc1e6876a83ab 0x1c27581d48493)) (q (w 0x1a0eac12b0026 0xaf43f2425389d6 0x61c0d485c90eb6 0x11aa13cc8410b06) (w 0xc2422183250a32 0x295445a875b0592 0xa1c1fb818f00fe 0xfdc42080e70b06)))) (q (q (q (w 0xc53c828704f2 0x160c0f083ab049e 0x1c0718a3903a6 0x33417842b987ee) (w 0x86c2bd81c90b6a 0x954297852b042a 0x197446e85c1126a 0xa1c23689bd0cc6)) (q (w 0x2b3c2c1800314f2 0x7640da81d7052e 0x20843f3884103be 0x160c0f083ab049e) (w 0xe9c28e825b03a6 0x146c1e08649092a 0x38c009812b0572 0x7541fb800704a6))) (q (q (w 0xcc3b78550819b 0x22dc49a82f5042a 0x1ba40c486130bca 0xc1438a69151a) (w 0x2a54544847701fe 0x3ac0ec81e10dce 0x53c2cd85fb02ba 0x4c0eb81b5019a)) (q (w 0x1c1fb84c3052e 0x1fd427881ea8027 0xfdc0ae80070026 0x1c5938c768067) (w 0x9b41878618819b 0x4c0038033019a 0xe413c82588067 0x13540018213050e))))) (q (q (q (q (w 0x197c1ca8351080a 0x61c5fa85e911a2 0x263c0738583064a 0x20c1d382e714f2) (w 0x9b428f83c1092a 0x204c27680e31472 0xcc0a780070026 0x23bc5fa403987ee)) (q (w 0x160c48d86fb06a2 0x9b428f83a701ce 0x20c0a7800709da 0x125401c830d1472) (w 0x13b4071851f0782 0xcc0a7881304da 0x4e1fb80070026 0x17a4109865f14ad))) (q (q (w 0x7840c789a10bb6 0x29441d58a39074e 0x2bb4071851f092a 0x53c1398007133e) (w 0x39c2c180ff0026 0xfdc0a784eb07ee 0x2b6c2a44033800e 0x75c10180248073)) (q (w 0x961fb80130066 0xcf4241809d11b5 0xe404ec09b0666 0x4c0198c5308ae) (w 0x63c012800707ee 0x3ec39d402581fe 0x941c88a168073 0xcc62985fb0072)))) (q (q (q (w 0x961fb80070026 0x82437d80ff0139 0x285c01c845714d2 0xfdc01282710bf6) (w 0x1c009803318a6 0x11dc5e888e2804b 0x25dc178800304f6 0x14cc2f28213116e)) (q (w 0x4e407f807f0306 0x2a5450b8195063a 0x2a3417b85fb0072 0x314c1fb80250622) (w 0xe4400380130066 0x141c24640258066 0x2242fb85dd08e6 0x86c10a84af0b66))) (q (q (w 0xa1c0f080070986 0x21412f84ae813b 0x27412c88870112 0x20e43f388210f12) (w 0x234416582d3058e 0x17a423385bb1322 0x21d40c4812d0bce 0x17ec07f8a9503c2)) (q (w 0x2745378a8c813b 0x1b9c019801303e2 0x1e9401c802507ee 0x1c1fb80130066) (w 0xf142f8401387f2 0x4c03f808d02b2 0x21cc0f38a9e804b 0xb1c4c486230426))))))) (q (q (q (q (q (q (w 0x8fa019c1e1000e 0x165c243847b06ee 0xf1c187800709e2 0x24b201cc0130262) (w 0x56c633843f15f2 0x14ac363888510ea 0xe410f8acf08da 0x154c2cb8003050e)) (q (w 0x13c429f85730ade 0x1c1e3830f1556 0x104407f80dd0262 0xe600983fb0682) (w 0xc2c2ac84ef0b25 0x8a41b88052813b 0x13bc26884d508f6 0x15dc25b83770876))) (q (q (w 0x56a066c37d039e 0x1b1c4428875088e 0x2934143846d0a56 0x14fc2a9858b0006) (w 0xd0420880dd019a 0xe417181cf07f6 0x1c0098131013a 0x1b1c442892e819b)) (q (w 0x11b4188852b02b6 0x4c40038a4d0b2e 0x104406e828701fe 0x154c00184ef0026) (w 0x73c1fd83410a7e 0x4c098809d0072 0x164201cc0cd000e 0x4c4066803909de)))) (q (q (q (w 0x94c01cc013000e 0x61c31d86d4813b 0x37613b8a0c819b 0x3272071c92d12aa) (w 0x1b540c880cd04de 0x9ec29c83db01c6 0x189c43a82c70526 0x12e42468697110a)) (q (w 0x3fc31e849d0aea 0x11b404e83fb0682 0x1b7c23b80d103c2 0xe40e08185000e) (w 0x2d442bb40e38026 0xcc012851e81cf 0x134c52682870476 0x38c068847b0006))) (q (q (w 0x274073849d0966 0x61407f863d000e 0xfec1a080390382 0x275426a40338026) (w 0xc6c1ba8025019a 0x1c28e851b04b6 0x4c1a0818501fe 0xcc2b9856f09d6)) (q (w 0x1c1fd80390382 0xce02989f4804b 0x30cc1098b730b4d 0x2d841bb86e109aa) (w 0x207c2cb825b161a 0x9b4348809f04ee 0x314c12084e90c32 0x9458c800711e6))))) (q (q (q (q (w 0x9b452640398026 0x2c6447984e90c32 0x32fc0038013004a 0x9458c88f3000e) (w 0x2fe426a409d8026 0x207c2f883750106 0x1a5c46e83cb077a 0xf644eb849d091a)) (q (w 0x1c58c84e9185e 0x23dc48581e111e6 0x2742368013004a 0x27c35040d18072) (w 0x27423d80d10c32 0x23cc58c84e90072 0x640038013004a 0x4e1a28002800f))) (q (q (w 0x96003808d014d 0x103201cc0071229 0x320a04ec14106aa 0x28ea053c36f087a) (w 0x1c340828704a2 0x38e471800281a3 0x2412073c47716a5 0x71417740fb81fe)) (q (w 0x784128869f0b66 0xb1c2b58ba303ea 0x1fcc07d80d1167a 0x2243ec87ed0eda) (w 0xa1c2b18297011a 0x2fc40cd86b51652 0x16742e080e90b76 0x29440018277000e)))) (q (q (q (w 0x4c61ed80028257 0xa09cc28f0005 0x14dc001414f8aae 0x56e29a800282b3) (w 0xa0aec5390005 0x11dc00141858a76 0x756292855c838b 0x118a0f3c52508f9)) (q (w 0x1c22f41eb800e 0x87e2a980028413 0x15b211dc0070ad1 0x1c2b2423f800e) (w 0x94e00385668483 0x1442137c3df0005 0x1c2c44279800e 0xa4e0038584851f))) (q (q (w 0xa5215cc00708b5 0x1c28942958a4a 0xb9e00385cc8597 0xa17ac5250d05) (w 0x149423d4305931a 0xcbe00389328643 0xa1a0c0070e01 0x1c316434594ce)) (q (w 0xe464fa800286ab 0xa1d5c00713f9 0x217400143b78a4e 0x66e003819a878f) (w 0x12b21e6c0070cb5 0x1c2ce43d9800e 0x3a600380e887b7 0x19ba1efc0070cd9)))))) (q (q (q (q (q (w 0x1c33f43e1800e 0x1036003868c880b 0xa208ca8b0005 0x1494542443993ee) (w 0x114e52d8002889b 0xa22ac6e50005 0x1c369445b8dbe 0x118e00386f288bf)) (q (w 0xa111c0070445 0x28a4001446991c2 0x11ee00386f488ef 0x2c8a23ec5251629) (w 0x149459c44838a4a 0x76e0ed80028913 0xa245c00710a1 0xa24ac00710d6))) (q (q (w 0x1c458449b96f6 0x12ce5dd8002895b 0x230225bcbd50005 0x1c46344b9800e) (w 0x13460038bf68997 0x2192270c00711a5 0x1c16b44f1800e 0x13ce00388f085af)) (q (w 0x243227dc0070ec1 0x274400144ff8a4a 0x141600386428a03 0x309a283ccaf0005) (w 0x1c301450b8a4a 0x143e00389368a1b 0x2c32288c00712d5 0x149458345138a4a)))) (q (q (q (w 0x1466292899c8a2f 0xa232c52508c9 0x14c001440f881e 0x146e003860e80a7) (w 0x4da28ec87f0005 0x1c4364137800e 0x1c35b45278006 0x1176292845c8a63)) (q (w 0x27a2055c5250155 0x1c3404533800e 0x80600382008a6b 0xa29bcadf0005) (w 0x1c5124539943e 0x112e003844a8a77 0x156a058c0070161 0x1c1a3453d8a4a))) (q (q (w 0xc0038428868f 0xf8e29283e28853 0xa2a4c0071175 0x7940014551966e) (w 0x154e5bb800283cb 0x129a035c06b0005 0x1c56344a7800e 0x155e0038ac08aab)) (q (w 0x2d7a2acc00714c1 0x1c59f455b800e 0x15960038b1a8abb 0xa2b3cb930005) (w 0x1c5ae4569975e 0x15ce0038bbc8adb 0x2bca2bac58f0005 0x2f9c001457b800e))))) (q (q (q (q (w 0x161600389788b07 0x1321f5c00707d5 0x1c1c9404d800e 0xdce00383728727) (w 0xa003c00709cd 0x2fc001409f813e 0x93e1278002817f 0xa019c0330005)) (q (w 0x1494095400381ce 0x4ae21a81ac81cf 0x6b6202846f1739 0x139e3e784630f99) (w 0x54606a815102dd 0x149640a8bb70eb5 0x298a0d7c1af0bf1 0x1ec4954587893e))) (q (q (w 0x1f3461287aa8b13 0x2bbc1a0458b8f9e 0x255c3e2458d8f92 0xd522c7c7d10f92) (w 0x6343aa4591850e 0x166e14384a68b27 0x167618889c110c5 0x11043d9818d0681)) (q (w 0x10743df84250f82 0xd022cfc7ab0e8a 0xfdc39287b3032e 0x1d1420e859f07f6) (w 0x16860cb88a48b3f 0x1eba2d1c3f90f65 0x1e7c1d145a592ae 0xee43d78703067a)))) (q (q (q (w 0x1c0a2d3c3a712ae 0x1d142cf81951386 0x27222d4c3f901d6 0x16a42cf89c3136a) (w 0x1eac3a283e10b7e 0xd6c48b8bb08b53 0x131c11082190a8a 0x1edc57d81ad019e)) (q (w 0x3a449189910ec6 0xcc4333840512e2 0x1eb43da85eb0caa 0x42c1ff42198986) (w 0xf3c55042218b52 0x230c209894f15f6 0x1ebc19883610d92 0x1ec43dd89570766))) (q (q (w 0x108c21683a70382 0x117c49187c1083a 0x1ed407485a10682 0x16a43d981970f5a) (w 0x88611085630e8a 0x822209c42f0849 0xecc10c4425831a 0x1d040c6845f0b4e)) (q (w 0x136c27783790f72 0x1ec428987bb089a 0x167c2128423085a 0x66c33c84130f82) (w 0x88439283fb0f7e 0x1d143d585a90f66 0x88651387028433 0x88a051c0a30649))))))))) (q (q (q (q (q (q (q (q (w 0x1ee41f28a4d08da 0x275c3dd8a150956 0x1e0c30b829309b6 0x6a405182f7061a) (w 0x12741fc872505aa 0xb2436886e30482 0x1d8c2a085e10336 0x1efa111c2190f5a)) (q (w 0x1baa111c22307ee 0x88c3e0844508ca 0xb9405142238432 0x1eca16ac1910e4a) (w 0x104e20e82230682 0x1e0c52f80410e2d 0x1c9438181670612 0x104c0c8819305aa))) (q (q (w 0xdf411187b30432 0xc4430b87c082cf 0xbec31442d585ee 0x1bbc12081fd05fe) (w 0x1d8c3da8b2d0bc2 0x111c3e044138f7e 0xd0436881910826 0x86420e81670336)) (q (w 0x59e3d582230f66 0x1f0405181230b39 0x64c39284130e06 0x8641a082d50322) (w 0x1b443df82230f66 0xf3216ac19b0dc6 0xc4405182c912da 0x138c1408bd68827)))) (q (q (q (w 0x12ac37f80fd0952 0xa4c26d89d70f76 0x1ed405182f70f06 0x7f424e87ad0ec6) (w 0x178421582410592 0xb5420987c1165a 0x1efc11187b30432 0x248c0cd86e30da2)) (q (w 0xb560b387ab01d2 0x117c1d389571585 0x1c0a209c2230f66 0x3ac1e48425831e) (w 0x1f43a240eb87f2 0x1f607587b3031a 0x1c940c884410f65 0x62c11087b281d7))) (q (q (w 0x3ae0758221831a 0x3ae07584470e89 0x47c039807d0e2d 0xb742ce886314be) (w 0x3ac0c383110146 0x1f4110874480fb 0x65c4e187b280fb 0x1f439280eb0e8a)) (q (w 0x64405d87b281d7 0x61c03e872501d6 0x28c0918af680fb 0x64c18887250f66) (w 0x1f43818187031e 0x6540cc8b348147 0x1f438180a30e8a 0x1d140c687b280fb))))) (q (q (q (q (w 0x28c0c48b328147 0x1d405c40a38e8a 0xc9205dc0a3030e 0x3ae051818702c6) (w 0xdf402e830914bd 0x3c452f405d8146 0x2ec1c080b700ba 0x1ee202ec0a3030e)) (q (w 0x114c3d883cf080e 0xb5425d851d07ea 0xc4016821106ea 0x1ec03e87c1005e) (w 0x1e0c3d787b3074e 0xc60c383250146 0x10840a186ef0929 0x1d9402f84190f62))) (q (q (w 0x1eac4c187bf0062 0xfec17b816502be 0x3bc1df83cb064a 0x174056807d0f82) (w 0x61c05181a70f66 0x36c01687648063 0xc4608812700b6 0x17405181870702)) (q (w 0x28c58087648063 0x1740c38127005a 0x5ac0b38552805b 0x1b4047805f00b6) (w 0x1740518187005a 0x61c07580c0805b 0x3c452f802d0062 0x5ca016c0a3005a)))) (q (q (q (w 0xb8452f87830052 0x48c051818705ba 0xa601680a300ea 0xc92016c0df02b9) (w 0x61c3c18031824a 0xa405480410146 0x1043c180a280bb 0x61c0b340ad8052)) (q (w 0x14c1df877a8177 0x28c21e805d0176 0x47c52f832480bb 0x2ee051818701e2) (w 0x1cc05788630649 0x2b405d805d02e6 0xa605181870052 0xa438181930b45))) (q (q (w 0x17613d815c8053 0x1c92051c1a70145 0x28e0518029084a 0x1c9405181910f65) (w 0x110c37640298052 0xa42ac87aa8147 0x2ee0418790815b 0x1ebc05d80ad0f61)) (q (w 0x2b60d387030146 0x3ae0c0888507b5 0xa409889990252 0x1c0c05d80ad0446) (w 0x2b605187af034e 0x147205dc42108f5 0x10ec2cb87a106ea 0x13ca0b2c50b09ee)))))) (q (q (q (q (q (w 0xef44cd41678252 0x11f42cb80530ace 0x7040b2830f09ee 0x65603f84e082cb) (w 0x201a0cbc8730809 0x14fc1e641998a4a 0xb0c01082c08383 0x1eac2ac87b08043)) (q (w 0xb74170800c8443 0x22fc0c980108793 0x101e08388be8023 0x1fea212c0d10161) (w 0x95a222c74d031a 0x2ed42d981d904c6 0x86c212844d82f2 0x14d446e82fd05f2))) (q (q (w 0x4b43cd83db09e6 0x202c3ee88110f92 0xbe603e818d0eea 0xa7c183823504a9) (w 0x1934295446585d6 0xbbc256821508e2 0x16d4344863f08ca 0x5dc09d81e103be)) (q (w 0x10941aa82c7027e 0x170431388dd050e 0x1196074892307b6 0xa8c4b789b70a55) (w 0x16d42268689053e 0x13cc29a82150436 0x40c0808175094e 0x2374313892308ca)))) (q (q (q (w 0xa8e14383db01d2 0x1d243a387570032 0x15e417c873f0ea2 0x103c24d407d80fa) (w 0xd9c23c42f988aa 0xbe409883f50686 0xa4206440f8a3a 0x105c094840f01ee)) (q (w 0x2ca43c8440f8262 0xccc1b087af0f0e 0x103c3b280db07ea 0x105c1a8812900c6) (w 0x18e09880290a3a 0xd0202ec53f00b9 0x10d43d9841d0052 0x1d043b2406380c6))) (q (q (w 0x86421e8a3109b2 0x51c3b2440f86c2 0x28c41f780a7082a 0x10f41b083bd0bfa) (w 0x1a741ec44158432 0x2164120834b0c0a 0xd04074845f0856 0x121c0b887bf165a)) (q (w 0x1ecc01487ad0f6a 0x11560f387bb0446 0x1eea232c3a708bd 0xa7c16c4415882a) (w 0x18ac34e83d901fa 0x9041a581fd0c0a 0x1ed42158b2d0bc2 0x1efc11187b30f5a))))) (q (q (q (q (w 0x7f64d787ae81fb 0x1eec27a86711521 0x10843e081fd075a 0x117c1d3841d03ce) (w 0xa411187b30682 0xae015851285b3 0x107401584550f81 0x1eec22f83a70682)) (q (w 0x88c3d9802912ae 0x100457d81fd0f62 0x14a423680f908da 0x1ed421983e907ca) (w 0x100410c81530f5a 0x88c3d983410f82 0x7f607489230052 0x7f41d9802b0f75))) (q (q (w 0x1ecc014845f074e 0x8643e084470446 0x8640cf82d48057 0x1eea0cfc22307fe) (w 0x67c38183b91522 0x88c3d9802908be 0x99a0cfc219088e 0xed420f89230806)) (q (w 0x117c1a080e90a76 0xa43d687b515f6 0x23943bc41fd8f72 0x1ebc1d7808303d6) (w 0x79c30e81fd135e 0x2a6a041c7910052 0x1f04041844709de 0x9d420940838ac6)))) (q (q (q (w 0x13d42cb83130d76 0xa41d687bb0a8e 0x86422382230f66 0xb6457d853a83fb) (w 0xd441b187b90c3a 0x18740d642678f22 0x1edc26d84ef0f72 0x1ebc13388c30712)) (q (w 0x1c0c03a83a703fa 0xac3d8819f0106 0x1e443e08219088e 0xa422f82230f66) (w 0x3f2015c2230f66 0x33c1ff810b08de 0x9041a583310cce 0x1ed422f87bf10b2))) (q (q (w 0x10ac07489230f5a 0x1ecc3598b2d0682 0x291a041c2230052 0x20c3dc8471156a) (w 0x1a2433380cf08da 0x9041a58b8f0662 0x1ec421588591246 0x1acc1a080e908be)) (q (w 0x1eb43da87bf165a 0xac11187b30052 0x1ec420785a48107 0x117c1d3802b0d66) (w 0x33e11187b30052 0x11b455a845515f5 0x88c3d986b30f62 0x33c3dd80290056))))))) (q (q (q (q (q (q (w 0x11540fb87b681fb 0x264404185630f72 0xf7c4bd80e91246 0x199c5c7869d01fa) (w 0x10543d783a90662 0x117c35987b1019e 0xa41a0842b0f6a 0x1eb401582230f66)) (q (w 0xd9c27583888107 0xebc38180750106 0x33c3dd84150f5e 0x117c3d8841d074e) (w 0x86401486b30682 0xae01582230f66 0xf6a041c92301d1 0x3f616380cf8c4e))) (q (q (w 0x205201fc03f024d 0x237c1ef419f8dee 0x6b20fec68703ef 0x197c202421989ba) (w 0x656132819484cf 0xe7a13ac3f90bf1 0xb9a16ac08f077e 0x26e438942d980fe)) (q (w 0xe7e425895c8627 0x10221d9c1a102d5 0xb621dac919025e 0xb66388880d0326) (w 0xe2201c8d10809 0xdcc38d4039893a 0x1c1c38786fd0e26 0x6643ea44098e0a)))) (q (q (q (w 0x103e1f988808333 0x1f343888aa31059 0x1f22209c80d0ffe 0xb1c1438415987e) (w 0xb64496802903c2 0x3a42dd83e10b7e 0x115647f87d485b3 0x304446182d90ae9)) (q (w 0x28c0d081690766 0x1c41b280a70032 0x29c02d840e814f 0x45c1fd836505aa) (w 0x42407b83f107e6 0x2aec0a640a7800a 0x2e405b837d04e2 0x52402d807118ce))) (q (q (w 0x6452880b08173 0x2e60d080b90252 0x95415c839f0ff5 0x84c2df88ab11ba) (w 0x294403383e107b6 0xfe43c28019012a 0x24241d98377083a 0x1c5a16ac0710342)) (q (w 0xc3400682d504e2 0x2e40b48c110612 0x45c08e811b00e2 0x1408481a101ee) (w 0x2d3412b40b9814e 0xf6c33088dd072e 0x92c323411787c2 0x8ac033411b8b86))))) (q (q (q (q (w 0xb9a033cae306d2 0x3dc058411d8052 0xb561398ad48457 0x84c08e851b0825) (w 0x2b8c1c484d5074e 0x1c448084eb06d6 0xb640a48066823b 0x47447e847908ee)) (q (w 0x1c450e809514a2 0xfec16a84b5041e 0x9cc14883250622 0x6840e881cf05c2) (w 0x14a033c1a30032 0x5a40b982f50292 0xfec25f8071040a 0x3c4002851507e6))) (q (q (w 0x2d0c0388172823b 0x9b4006811d01e2 0x47664081a118ea 0x16c05b8a510455) (w 0x9b403781690252 0x47408a81190792 0x2e400c80671902 0x1408481a1014e)) (q (w 0x33c162406781ee 0x69413b8a1c80df 0x2e609684f2814f 0x1592067c2bd04a5) (w 0x6940d5874f025a 0x2e9c0884109830e 0x35c5c44115821e 0x14ea06bc171160a)))) (q (q (q (w 0xcb41948019043a 0x51c0b641198f86 0xdb42fe411d887a 0xcb44b24171867a) (w 0x99c05a41a38656 0x68a05ac329064e 0x1242041c7c30106 0xc9c19681e1032e)) (q (w 0x2d43ca41978fbe 0x65c0e289ae816b 0x20c05a87d90f2a 0x2662041c1190fc2) (w 0xdf446140b595fe 0x20e04187ac8233 0x2b34029828308a5 0x65e1fb81c5139e))) (q (q (w 0x65e0cb81c50409 0x5842cb831d08d5 0x5860e284ef1416 0x65c1f783f7076d) (w 0x744567416182c2 0x6020cbc291038a 0x920d1c0870282 0x3fc206420f825a)) (q (w 0x2e64358422b8e5e 0x27fc165823709ca 0x1d040a54253875a 0xdb4182414b8832) (w 0xaf6502817e8507 0xb2e041841f13f5 0x1c6a16ac1c508ed 0x6440c78817034e)))))) (q (q (q (q (q (w 0x71407c42f59932 0x13ac27c824e81f3 0x71422984eb1416 0xc142b7845a860b) (w 0xc160e28343078e 0xcc52689491621 0x3e4277841106c6 0x9bc1db4033838a)) (q (w 0xa44213819681f3 0x11dc0e88c36832f 0xc1407c81c5032e 0x6fc032841109d6) (w 0x714519830501f2 0x8141f781da80cb 0x3e60e283050016 0x4e40f681cf15ad))) (q (q (w 0x9bc2c183fd0a6e 0xc1403280f9037e 0xce01981c51466 0x20c012804f1769) (w 0x3e61fd873680cb 0x257a09cc47905f1 0x53c2804197952e 0x14fc0ac414f876e)) (q (w 0x68c5da838c837f 0x117c1a085bf0752 0x2a3a0edc08307c2 0xe541cc85af0752) (w 0xf8417386610206 0x65c55b41ed8106 0xb0c46a817e832f 0xc761df8674840b)))) (q (q (q (w 0x11e443d837d162d 0x37c06d83b10026 0x4ac38a401381c2 0x312c0c6818b1022) (w 0x100c44740db8eae 0x62e01280188257 0x20f414e834b0595 0x19e411d823f0412)) (q (w 0x8142f385e310b2 0x24c211dc17f0756 0x20c2d843278106 0xcae04185b48653) (w 0x10ca196c0830b6d 0x20c19843658106 0xda604186048663 0x193a1c4c0830bd5))) (q (q (w 0x20c2d543998106 0xea604185ae873f 0x15aa1d8c0830b31 0x20c5c743b78106) (w 0xf260418776878f 0x2f121f8c0830971 0x20c5da43f38106 0x104e04184ae8807)) (q (w 0x2f0a20fc0831745 0x20c5f744278106 0x51604181448867 0x13ea146c0830519) (w 0x20c45c44538106 0x31604180c488b7 0x15ca237c0830ab5 0x20c1b9447d8106))))) (q (q (q (q (w 0x136041804c86e7 0xe321a9c08306a5 0x20c1c9438d8106 0x1136041844c8727) (w 0x452151c0830545 0x1741aa40838106 0x2c033405d879a 0x4560c6844a80cf)) (q (w 0x250a225c3e313d5 0x23c516449586de 0x102438a44ab80f6 0xdbc54e839c8813) (w 0x7ca24ac3ef092a 0x23e04784ab0236 0x46e1b784950835 0x1841b789bf09a9))) (q (q (w 0x1c42030c11b00b6 0x279438981f308c6 0xccc17c83e10b7e 0x2e841d2820b1866) (w 0x16c0a4812906de 0x6403084790236 0x1c4c2cd870483e7 0x16fc0c089e5136a)) (q (w 0x4e2105c01907c2 0x10ec2cb43a580c2 0xbcc3e084db05ee 0x187409a87ab161e) (w 0x5240948afb0f72 0xf7c4bd83db0b82 0x4d600c80610236 0xcb42508cab08c5)))) (q (q (q (w 0x1f343b3858b03c2 0x20ca179c59b0fa2 0x9341e48bbf07f6 0x14d414384f30076) (w 0x1f3c3aa873503c2 0xbcc3be881b104a 0x6c09a810101fe 0x189c2e089910302)) (q (w 0x3a420685bf11ba 0xe2c1d283e107b6 0x640a48129008e 0x6e08d806103e6) (w 0x7841798289058d 0x2c43e687cf0112 0x26441ed8627084a 0xec226413581d2))) (q (q (w 0x206c3e7875504be 0x5e417985330efa 0x264409a81010206 0xf6c07488dd0b82) (w 0x6c01480db074a 0x11c1c5806103e6 0x46c0a481290032 0xdbc08d805b1326)) (q (w 0x11e09884168037 0xcbc144839f0711 0x129465e40618586 0xfe40a38a0881b7) (w 0x1cf402d8a43117a 0x79c4e7411b85ea 0x4c408d849a826b 0x22f401e80548237)))))))) (q (q (q (q (q (q (w 0x10f40a3871b0a3a 0xfe440b8a090326 0x1cf40c3811b0936 0x256c600405585ea) (w 0x2dc138826b0f1e 0x64c38d803d00ea 0xf60c388171412 0xbd439e88bd07f2)) (q (w 0xecc4d2802c8237 0x1dea016c0ef02e6 0x1d4016805306fa 0x205c50481930e36) (w 0x46c13783f907f6 0x15417a873d030e 0x84c46e82588237 0x11e424884d50d2e))) (q (q (w 0x640f0834508da 0xddc1c189eb105a 0x1d401687c100a6 0x205c50481930e36) (w 0xfd419983f907f6 0xbd439e818704de 0x99c39c402d80f6 0x23ec35a825283e7)) (q (w 0xc144168a930336 0x1f0441d81f30986 0x1c6c04880a70ff2 0x205c50488410326) (w 0x22f401383f907f6 0x15408d807b005a 0x1e3441182f50e7a 0x15615187d6805b)))) (q (q (q (w 0x46e0c6878d1046 0x20ea126c3cb13e1 0x64c38d824d0236 0xfe439e411b902e) (w 0x46e08d824d85ea 0x22f40208bdb01a9 0x1cf40c3803d016e 0x64c38d80750322)) (q (w 0x6201eca09102e 0xf208dc02d0236 0x1d40c380bd06fa 0x282440b81930e36) (w 0x20b45dc883a807b 0x2640138135014e 0x1c6c504803d0032 0x3a44c888350326))) (q (q (w 0x93440b87c10236 0x9e2013c02d1082 0xeb40468395098a 0x96c13b883b0032) (w 0x237435a865f004e 0x20d41ed819b080a 0x64c38d87f90236 0x9e12688170f82)) (q (w 0x9dc41d80550031 0x1563e0878d1046 0x10445e8bdb0061 0x15401e80c10122) (w 0x6340168187077e 0x64439e8a0900ea 0x93440b81930e36 0xb41fd8026805b))))) (q (q (q (q (w 0x93440b81910e7a 0x13ac1b8898a804f 0xd5c507402d877a 0xd3400a80c48063) (w 0x444087820903d6 0x12431285d71156 0x64445a82c3040a 0x504041403d81fe)) (q (w 0x226c10481eb002a 0x16fc455811102fe 0x5607f81910bae 0xfb407683310ba1) (w 0x444087834f018e 0xa3202ac29d0322 0x50400e834b00c2 0x1a140bf889b03d6))) (q (q (w 0x1542e985d90bc6 0x252c11f82c5053a 0xf400a86db0c4a 0x1caa00ac19101fe) (w 0x16ca02ac7f705a6 0x64c38a4061873e 0x1cc18a81728123 0x29e1d683ea8133)) (q (w 0xe32026c04d0359 0x22ac0d18a010806 0x10843c688230b7e 0x3160828406817b) (w 0x302030c21b00c1 0x1161df8903008a 0xa1c4b7810d058d 0x10f402940c78c4e)))) (q (q (q (w 0x86c226410d950e 0x13cc29a88dd05f6 0xa4151842507b6 0xc84505851e8237) (w 0x46c39b864509da 0x1c9c0a1859b0e6a 0xa4116826b0032 0x54c396871f0e62)) (q (w 0xb7c18480cc826b 0x13ca055c0ab168a 0xa4151811b05fe 0x9c417183248237) (w 0x1c9c0a1811a849b 0x4d405587370032 0x1b54396871f0e62 0xdcc39a40ab82a6))) (q (q (w 0x1cf439b84bd0006 0x14e439384b7019a 0xa40e882df0612 0x3144055871f0e62) (w 0x6422b81910646 0x1cf41e883de819b 0x93417b83110e4e 0x1cb40c380cd168a)) (q (w 0xc8c62880ab0daa 0x302066c4570322 0x4341df8967107e 0xc34039826b18ce) (w 0x61c05580cd03a6 0x314422b86d50646 0x248463340ab8322 0x217c1f38136819b)))))) (q (w 0xeb400f896102ee 0x123c27080db08b2 0x1b440f0849f0d72 0x7e07489910336) (w 0x2ae22b80ab07fd 0x57206dc3cf026d 0x2e6a09ac2af054e 0x13788da)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312459644815663473045342135779342),(1,1121525515335147634),(3,702640709861376022),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,8264798949741574537249),(9,8486488647446805201010),(10,20106601917395090568547027024315908121),(12,46),(13,14698537099),(15,20106865603577940033784898290257879073),(16,767611684168065468537604784168),(17,129207784661199),(18,43433863675930),(19,1134989578731487265),(20,442401),(21,942134),(22,16175161551),(24,13355924648407215857675),(25,15772475506),(28,128100688592944),(29,11585073224685896048666),(30,30226724410947848078901273),(31,55616823422429918951276679),(34,62568405175663714083414156),(35,120960977158258),(38,20605366676720917908702815054700265506),(41,121510666289266),(42,9150512885651294593079),(44,6494024117452704669832),(46,7748177509188844838934),(48,16616546738238034447419776886573776902),(49,14697775158),(50,963141228878316783730038145047),(51,10537328779),(53,139102986346610),(55,30790016876566),(59,7674638263316085088392),(62,9335133488363374272545),(64,113259361779727),(65,3122240456194974080037490165967386910644060166),(71,6125881982252308332617481857671215),(72,1080943082923106337),(74,13825605775),(75,13577312604388663763017),(76,76472675437228434505498769),(78,1558295504352829451),(79,1139540460714762354),(81,15101190301),(82,127008693747736),(83,66196436765371994835517454),(85,10201341985),(86,15100780598),(88,1745010702),(90,986403777316839558),(92,517946946456313885),(93,563003285842821152),(94,71284962740797043295105438308400103447),(95,16980025458),(98,1008890439305085024),(99,130870462990163178493845529),(102,1116987825881022609),(103,113643491678315715204800535),(104,34758794277445106273533967),(105,66799977621737040052887692),(106,8117414157133615882380),(107,1121528814206009575),(109,116004651491354),(110,132506990534801),(113,1062978720179241074),(115,75263233144817881511747599),(116,420),(117,2147696654),(121,116010557571221),(122,121508719665298),(124,136905304703000),(125,1121509562147856407),(126,30239925518358),(132,1008894836948598843),(134,510088122340647089627332706418),(137,544756487922148345432622899340),(138,6510305309),(139,69520835046726002199093262),(140,127008425763018),(141,2332756909094143012550364593618970),(142,8080520668986196787347),(149,481917598943272974),(151,14631010331),(152,14698569842),(153,2973983),(154,115461137539186),(155,108207236222316459504099375),(156,128658297282674),(162,222846737750257574251306500102),(165,990912328102019210),(166,66498963705985443386523794),(167,9150643533480057020530),(168,66498963705985443386458250),(172,134155586650226),(173,134155586912370),(174,134154512908402),(176,1058472921126355058),(178,16980517037),(179,698121168188039223),(184,1085496718316495055),(190,120410550648986),(191,157232310468630),(192,157232310468622),(193,157232310435854),(194,1099002567986659442),(197,5301862426),(202,508963386433069073),(203,139104396075234),(204,104581233990652157318070354),(205,413),(207,9298276029017134923869),(209,1288079526508888075),(211,15100780689),(214,517973337956999210),(215,123705863102487),(217,80273610948643),(222,91819019944070),(223,124256760275058),(224,16442662968),(225,124804368777350),(226,129208120270962),(228,14905419600110310195234),(229,92918531571846),(230,99515601338502),(234,136355884990579),(237,247617327665864945761863860247),(238,94909679841768682671276091),(242,9335173996571838972018),(243,15705333875),(244,10847144907794660253702),(245,193520556703776),(246,16949624535606124955602605064518221834),(247,15436406927),(249,623994323983093688972834996238),(251,381),(254,563012083009683516),(256,409860005374984217),(258,2066283061724913549334),(260,193520556802080),(261,1053921485359677466),(263,355816809309667357),(268,4612203994514123972650),(271,139104933027954),(272,119850391568398),(273,15100436534),(274,10994736874783114616842),(275,14905446625006609326090),(276,11544125578),(277,8264825944945488822298),(281,1414190210337841178),(284,94908794393493469892411451),(285,20106885878558996533859774743686889494),(287,206716307046456),(288,206716307144808),(290,129206173704365),(292,132506251952273),(294,1121499672650973329),(295,1062978720179257458),(311,14161174642),(314,15099944983),(316,1657386792527724592),(321,1058466322848104562),(325,11289920813158069854226),(326,34456525915544701768908806),(327,1711436585126035516),(328,12081062034),(329,1711436585663037500),(330,12013682803),(337,20605366691575290173057595742850654236),(338,127243722429311588778786836),(344,132505043869801),(346,16980254908),(348,193520556802128),(350,2213875024315052933142),(357,2515308503280075556285756197109812),(362,76171477279255116050219122),(363,32989308600346),(364,69521499751050090746601494),(365,66498594717059124198318225),(371,2147663886),(378,138546786869273),(380,15168397426),(385,1612416766616059942),(393,86446829827249105673650198),(398,129206508986507),(400,15436898419),(403,264949393471234821048244518918),(404,1787947744971800582),(405,1823976541990764550),(406,1841990940500246534),(408,220458792943688),(410,1558366973212639291),(411,896344759624742151614636867626),(412,1468216364308684806),(413,1468229558448218118),(416,6510313504),(419,1657386792527667271),(425,52174227224088951577941800193437548550),(426,30790016974870),(428,708169410360348741612343779360),(429,1486237360290619402),(430,1486246156383641610),(431,1486246157188947978),(434,37480390175752495332655132),(436,222657816199240),(441,309519165923802806174831992866),(454,14315123814493904920648),(456,1139547610761887858),(457,309517352276634317415055220770),(458,1504246261309063182),(459,1504246261309030414),(460,224307083640904),(461,16980541628),(463,1751918947952836614),(468,1769933346462318598),(469,436893146467745814),(472,1824007879146037254),(473,8117274542246364086412),(474,104581381564604746994245714),(475,1842004685469474822),(483,14942425704640249831496),(486,8121122872),(488,126035128894307208792604731),(489,10201333784),(490,9150287690829002579996),(491,1522266157712302098),(492,113652309244507547402813512),(493,432),(494,1040451924338589843),(495,416),(496,428),(497,119860928594035),(504,309515235143798960622326333474),(505,1823983689890152463),(510,124258908258418),(513,1751930493898776586),(514,424),(516,76171182126798499924533264),(517,1558296054712582170),(518,2147696662),(519,13892771982),(520,1062978720179503218),(521,247605841542286926641138581510),(522,123154966462497),(527,1751932692922064902),(531,30225322453892447301099559),(532,1032495794575179479080858001434),(536,1117015862554853409),(537,15052993577442286829597),(540,139104932814962),(546,1008926173768138785),(548,9298240005718076661856),(549,8523377660582100615283),(551,1288082823701569558),(552,12765628834750780792858),(553,307045703955184262902748815392),(554,108208010949533258513596454),(557,263428181326936634102202956220395304184451595774312454),(558,9298276019114752237646),(559,6510215200),(560,12766061198457352970266),(562,14026547232),(563,2066283055127843782678),(564,1139547610090455154),(567,123323420671525002857275424),(568,194620672491619),(569,194621209395299),(570,9150665990447714500687),(571,9298276030114096889970),(572,15705358563),(573,53332488618016),(574,30225359365397192252907546),(577,76171477031524700146016371),(580,1135044010798555251),(581,32989308665882),(589,14698102898),(595,481917599077490714),(598,481918149437308975),(600,891425031574052344718489354278),(601,1139547609687883890),(613,26391433527334),(616,25233924197),(619,1058470171944239258),(623,1585333595798110240),(624,463901001410535438),(627,8634112117636982063142),(632,43433863675926),(633,517946946456313882),(639,9298276037806315667512),(642,74962256289170577322721336),(643,129207717552242),(646,8121024568),(647,927827288299667478),(648,50031738748950),(649,1139547061341610099),(651,119856365101171),(652,981898528287678579),(653,463901001343385614),(654,120960977551474),(659,563012631691485213),(662,111834973357749775526150194),(664,8043708236829399711766),(665,11142887389280432676878),(666,517946396431958042),(667,1058473471284396146),(668,136904768397426),(669,58830449360938),(670,138555110105203),(676,63779392602162),(679,13724936101522781667380),(680,1139547609687761010),(682,66528238559257),(683,1117015863091527730),(684,50031738748942),(686,981897978665615392),(687,13892698247),(692,1139547610090799218),(694,481918149437284378),(701,53332488609809),(702,4612231016111619711055),(706,62871780058454819286024214),(707,108203325485551235583762470),(708,113812741693455),(709,108207494967626950399967279),(710,1008926173767876640),(711,1080987069696131104),(712,517946396499173398),(713,1053928081825996833),(717,4243233054552609906714),(729,14315123789751604543522),(733,3449143),(735,3514655),(736,3547451),(738,2312459644815663563120083932143648),(741,98968060395688),(746,3449113),(747,3514649),(752,68727597850680),(753,3383583),(762,139104395591825),(764,123705259122711),(766,132505044336838),(772,1288072925815160849),(779,14020088512500852293692),(782,128646484713515),(787,3547447),(795,4169401053257620783118),(800,80273610948709),(805,810742502202245148),(816,3514703),(821,3383643),(827,1053922586415644778),(830,2892057),(842,129207382008018),(845,1008905284121591904),(857,68725987041312),(864,1558296054712647739),(870,549957784193497929607120731413282958934050),(871,127008291553487),(874,123155504037921),(887,563016481593065532),(888,3514715),(891,9298276025712023183453),(893,85772108693537),(895,66528239034471),(929,123709823770769),(940,4612194984015663063088),(943,129758144053387),(948,80273610948666),(949,1085491219214500000),(953,981864992377716826),(957,121509995208846),(959,72544182955744959367077942),(962,1080987069696835665),(967,1135006073687965820),(972,8597178130634061840529),(980,563013732344275036),(990,259997331267128355574866067462),(1005,1288149350664634382),(1048,103365435662481),(1054,1585335794821455904),(1057,1008885488952279089),(1059,1612398074985766950),(1065,10551947470167238508569),(1066,94017909022854),(1067,113813010653326),(1068,3449209),(1069,123151745507355),(1072,126458467762203),(1075,13356465085309967097903),(1080,65889777961272512348520488),(1081,3481959),(1088,13893157006),(1090,3547423),(1091,11142297321521979711530),(1093,1288079525166710798),(1094,28455182449),(1095,11142315338119512449038),(1096,138555110105273),(1097,14020088512500382261301),(1099,8892375605098747134086),(1102,12416606354),(1108,103914385932346),(1111,563012083009732650),(1115,3416379),(1121,127007553347786),(1125,29922832695026112912244742),(1126,139102919450778),(1132,136904230830104),(1134,3547439),(1141,309519165923766777377276010522),(1148,86446830160536372779540512),(1149,66528037625912),(1151,13208413754460270542886),(1154,136903022723096),(1155,127008761307302),(1160,126454307012635),(1164,1135030266030686301),(1165,129206173802669),(1167,1288149350664634390),(1169,3449203),(1171,1035947767102824487),(1172,113813010628743),(1174,10552519474048621871126),(1180,1612398074918617126),(1181,11142315338119445266446),(1182,8264825958692135837751),(1183,15772295338),(1184,13651153631026661179442),(1187,11544125583),(1189,13872496542762679066649),(1194,10552519508133482332182),(1195,62128917176352),(1196,127008761307270),(1197,101716369547399),(1198,1080943079298834479),(1201,121509928059022),(1203,13892722823),(1204,1288072927291588630),(1207,11437499272096421175334),(1208,3481963),(1209,32644945066126123295170586),(1211,11585073225236054728730),(1213,3416427),(1215,9334899240155895947312),(1216,1288072927291637782),(1217,12685041810),(1219,14161666190),(1224,3449191),(1226,114363102093451),(1227,1288115261442097174),(1228,14698561690),(1229,1117025214578606288),(1232,1288072926284922897),(1236,132506990280809),(1238,127558852665510),(1239,15503999183),(1240,1058466322915647686),(1242,9664118799),(1245,11585037213481465954351),(1249,15101296785),(1250,1504246261309030447),(1252,1288061931168702478),(1255,127008760782983),(1257,1035951066040360999),(1266,1288055334098911249),(1269,127007687565462),(1270,12765709902292852490266),(1271,32039412249651836778266630),(1273,12322934001327489499150),(1280,12987052816778052313120),(1281,62128917282895),(1284,1135030261869674529),(1286,1085497266461343889),(1288,1504313881341321230),(1289,55616491349509745386070151),(1290,563013732679901244),(1294,8892123365033888587912),(1296,14020088509750865256508),(1297,129206508986510),(1299,139103321661585),(1301,139104932561077),(1303,132506722107595),(1305,15772434602),(1313,14094033031),(1314,132506722107537),(1316,131956025983003),(1318,129758144512172),(1320,113259361722383),(1321,15906595026),(1329,13208386729564038815782),(1330,9335092953771195097276),(1337,37783396502000237560561704),(1339,1058466322848104590),(1341,7674638256169058181256),(1342,14094483479),(1344,127007485812883),(1356,113260167282715),(1357,139104060407965),(1362,1117025214175772875),(1367,132506252443808),(1368,123155772538913),(1370,132506923581659),(1372,98967590600762),(1374,120410080518298),(1375,119856968712215),(1380,119860592492571),(1382,15503843470),(1385,9150566894760553275417),(1386,16175136944),(1395,1116991675178483832),(1396,9297861641219789971484),(1400,119857170497679),(1402,129206576603278),(1405,1053968764360220726),(1406,792721505079378056),(1408,6789108968389117878408),(1415,13355929156955920621615),(1422,132506654736553),(1424,136905372336297),(1427,124806650757288),(1428,113253321924623),(1429,98967590600871),(1431,1013430323420307610),(1432,1008926169741352987),(1437,76473745668179320563540140),(1438,11437499272096421175318),(1440,9298140911124588765262),(1441,16175136989),(1443,1053941280395296874),(1444,1080917242319331386),(1445,927840490828922958),(1446,1035941169227751463),(1458,132506654998697),(1460,14630174747),(1461,810742502202146832),(1462,1035926881885814886),(1464,1630433370859986986),(1468,132506722099345),(1470,1612345298024603689),(1471,108861315211279),(1472,98967925956720),(1473,1008919572671488015),(1477,1053968764360220730),(1478,91277847448039477437923375),(1482,222109000056931),(1494,139103993192618),(1503,11437526291494759424041),(1504,767614100285683728870908674075),(1507,128102769434758),(1510,14832754823),(1511,132506722214064),(1513,9150666051479267647654),(1517,103915124400275),(1518,10551947481162623344672),(1526,9298140877039728304144),(1528,113253590360079),(1530,10551893424772149936153),(1534,14631002247),(1537,76472675473257231524511897),(1538,8080601732130087682126),(1542,70126183868681498328629382),(1543,8855491110951476633678),(1546,9298212975316300472413),(1547,57495520299320238845096499909224529946),(1551,98967926169768),(1553,85768417001505),(1561,123155772473377),(1570,10552672637123050078222),(1573,1080949682677350433),(1575,981883686357368922),(1579,136354072559643),(1580,79168729899023),(1581,9298086840441269624910),(1587,101166680875153),(1591,981888633891168346),(1596,138553095847963),(1598,1135026959375114298),(1600,103915124400267),(1608,8117414155484147122321),(1613,1080987065535692849),(1614,8264992619920727711840),(1618,1116971880478416921),(1619,8855473062466562695215),(1624,1414199006430904349),(1626,1139531116342124698),(1627,455612715245090992391564951686),(1629,1139547061341700303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209581 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ac1cf84850b65 0x6dc14382150436 0x1f5c16985e08323 0x232c0c841d38faa) (w 0x9cc46184be8323 0x1dac1fb8b4306ee 0x104a129c3c1155e 0xbc416b82150436)) (q (w 0xb12133c3db0b82 0xcd40a642a793a6 0xf3c13781310ff6 0x16441f081350de2) (w 0xa9a09ac2ad0f92 0x4d419242a7838a 0x334169869b0612 0x3361e980ff102a))) (q (q (w 0x4d61928c671939 0x1cc2c880450219 0xb2416f83190d36 0x61c3e480cd026a) (w 0xa405583d301fe 0x8dc1748352808b 0x13244b4803104aa 0x26b423687eb1706)) (q (w 0xb144e981df092e 0x237431385c112e2 0xf841ed84050b7e 0x202c3e4821d0aae) (w 0x6440783d301fe 0xb24106820305c6 0x2c7423c403183e2 0xdcc13d881108ee)))) (q (q (q (w 0x74440587750aae 0x2042066c817101e 0x1dd40148b2106e6 0x43640b880f1016) (w 0x4342ab82870199 0xc419287c90622 0x640558029030e 0xa9c23b4031808a)) (q (w 0xb4c13d82870c4e 0x3fc40a855707b6 0x13841f981c8819b 0x14fc149850309c6) (w 0x127456a85771022 0x43640b880b0eea 0x56426d853f0525 0x4342464237949a))) (q (q (w 0x11b40e2880d13a6 0x3a43718991046e 0xa1413e88170336 0x7c40e7827b050e) (w 0x3f64e980fc821b 0x43407e84890065 0xf4c07f8019019a 0xbdc0e880290156)) (q (w 0x1f240c383250622 0x33601880450156 0x14dc037c9d300dd 0x83410187c90b22) (w 0x11401880cd0592 0x2ac1e9802901fe 0x62018c1a70032 0xdcc40b404580de))))) (q (q (q (q (w 0x2fe40780bf00df 0x1dd44078a2b00dd 0x16ca037c8111016 0x46c1f8841f042a) (w 0x33601482a3050e 0xe29c80030979 0x3341ed81df018d 0xb3c40a806f0006)) (q (w 0x1dd41e9802905a6 0xa5c00c88111016 0x2fa037c0ab0f92 0x1f24408880b0eea) (w 0x1bc2c880450066 0x1a6c07f83090f92 0x9dc138826b034e 0xf4c01481530062))) (q (q (w 0xa8a018c0190156 0x1d4439f802907aa 0x5840e282f8808b 0x189c16281e10ea6) (w 0x1d1c014804507b6 0xf4c014818901fe 0x640188ab10156 0xbd41b98746808b)) (q (w 0x1d4439f80290882 0x2ac40c487550032 0xc402280ab07a6 0xa41fb875b05a6) (w 0xc455881891386 0x2f3a022c0ab07a6 0x11462582770f32 0x61c0188ab11386)))) (q (q (q (w 0x1b5422186fa8063 0xea432840458062 0x77c19d805100df 0xe5c1ca88fb0952) (w 0x1c5416182c50196 0x3fc05886fd0e12 0x1984169850d031e 0x29441ed862707c2)) (q (w 0x2abc1fb83a7194a 0x1b54051804508d6 0xf4c00c80310df6 0xc601481870156) (w 0x1163ae83d50ead 0x72a055c3f90061 0x303a05fc10700ce 0x1b8c3308293138a))) (q (q (w 0x7cc0cd83e10a82 0xccc02c80190ebe 0xf8c28b83f50396 0xefc1bf837502fa) (w 0x2dc060807b074e 0x1660208075143a 0x205437b84750fed 0x19ea02cc3fb00b2)) (q (w 0x201c3ea82b907a2 0x31e40a86f71082 0xae43e486c10ff5 0x43620180b0819b) (w 0x1fec2f7809d0286 0x1dd40ce87c90fd6 0x6204ec3e10de2 0x50c058810304ce)))))) (q (q (q (q (q (w 0xd1c438418980f6 0x1374457822f1126 0x1ffc2088c150eb2 0x2024401842b0afa) (w 0x134437186b50312 0xe5c63e819b0da2 0x1bc4066809d1682 0x66c1f086790cc2)) (q (w 0x57423683cf018e 0x1ec02c856102b2 0xdfc1ba83cb02fa 0xfec05b83a7077e) (w 0x57c07a81630226 0x2c0414880bf024e 0x10417082f70622 0x7440f882711062))) (q (q (w 0x2ac0a9809b0216 0x1660c380290062 0x53408f8075016d 0x264007409d864a) (w 0x48c0a6409981de 0xc4419282dd0132 0xb74039878e8133 0x1e3a05bc32502de)) (q (w 0x9a05fc309061a 0x31e578805b020a 0x31c03980d50139 0xc9405b82dd0f1e) (w 0xc402c8099017e 0x16c04e40b7830e 0x1cc0b7815101aa 0xc9416e8c4f00b7)))) (q (q (q (w 0xc3402d409d98de 0x108409a82dd0d36 0xc405580b7013a 0x16e20e8059030e) (w 0x276039812302e5 0x3041e58bd30a09 0x1d41648173023e 0x274593895b1656)) (q (w 0x51c19282dd05ca 0x16c20e80590292 0x324203ac031030e 0xc419280750246) (w 0x152203ac41d030e 0xf3c1fd82870906 0x2dc0b38416816f 0xc345938ab905f2))) (q (q (w 0x1d417b83110612 0xc4014841d00b6 0x1bbc573405b80b2 0x2fc59382f907f6) (w 0xbdc1888309061a 0x1d602d80590062 0x1e3c21f81d50b29 0x2c9c57382f90bc2)) (q (w 0xb7417282c900b2 0xc40c38075064a 0x2dc21e809c816f 0x61c03a83250062) (w 0x1cc069815080eb 0x29ea039c00b001e 0x48c0a6812506fa 0x1ce19282dd00e6))))) (q (q (q (q (w 0x1d402c81870062 0x25dc0df8a20813b 0x19cc33585c10dc6 0x2ae40a18b270d82) (w 0x2b9c3778184816f 0x2dc1e783fb0ac2 0x260c05f8b270d36 0xc241868bdb18de)) (q (w 0x1d404e82f70622 0x2ac018802900b6 0x41c509405b80b2 0x14f43bd805280eb) (w 0x5a422380df056e 0x2cc1fd811d01aa 0x3c458080a9015e 0xdf44ca8052813b))) (q (q (w 0xa5429e82b68153 0xfec0a484470152 0x734036816902e6 0xb740788075013a) (w 0xdcc519867680db 0x54c01482f90546 0x19045938c1f1572 0x24007800d0366)) (q (w 0x50c06d83fc80eb 0x172c593878f0842 0x25644bf8b4a813b 0x794573801f16da) (w 0x313c0a1811b013a 0x1a6c32081b300ea 0x2c9c0068009001e 0x54c0368ab91702)))) (q (q (q (w 0x61c01480310156 0x64135825b00b2 0xf3c1fe401f80b6 0x50c210811b016e) (w 0x1d432081b3189e 0x2e0459380090d36 0x2f6c4c180bf1572 0xbdc18883091902)) (q (w 0x16c1358019003e 0x54c055802900b2 0x192c0c6869a803f 0xa1c137815c80b3) (w 0xc042b0848b04f6 0x1da02dc12d0af2 0x205c036c125056a 0xc94172802900b6))) (q (q (w 0x1f24018818704d6 0x1b4018405b831a 0x1d60c3826b064a 0x1fec098889102b9) (w 0xc0424582870a4e 0x16c44e80751412 0xa40c687c9025a 0x164135832505ca)) (q (w 0x61c055801f1062 0x7040ae405b8062 0x18203ac89d0592 0xfc45df854d0206) (w 0x57413d83cd00ba 0x178403a80c30ac2 0xb94164822d0052 0xc40c3826b064a))))))) (q (q (q (q (q (q (w 0x1861ed86270af2 0x1d657482870a91 0x1de09883b50889 0x1bc403083cf00ea) (w 0x1cfc014857907c2 0xc94172875b0ea2 0x61c3a3801904d6 0x2ac018883100b2)) (q (w 0x1d72030c05b003e 0x9ac192806100da 0xc44188059030e 0x16e02d801f0156) (w 0xc5a030c4bb1819 0x2ac00f805b00fa 0x1d62c9880e80db 0x1b404ec5f5062d))) (q (q (w 0x2ac00f805904e2 0xe4c00c406d80b6 0x1cfc3a882870153 0x2be014818d1846) (w 0x2ce3a780b90f91 0x2be0148075015e 0x5dc3308a111235 0x308c3a584f307c2)) (q (w 0x147c1d380b3031a 0xa417b8a0d015e 0x2ac504824704d6 0x16c036830f003e) (w 0x6341fd8044816f 0x1b4187801f0062 0xa405980b700b6 0x16c17b801f0156)))) (q (q (q (w 0x8440f78afc80db 0x13bc12740b38976 0x2dc2b68074816f 0xc5c02083fb0166) (w 0x1f2409682f700b2 0x7c03680190e9e 0xc6c18c81870062 0x147205cc05b0156)) (q (w 0x25cc20e891906a2 0x1d3c03a844911d6 0x1fea05fca091022 0x2fc48d852706ce) (w 0x6405c830f1412 0x7c3a787c9025a 0x1b402d82f70156 0x127c1fd875a8173))) (q (q (w 0x111417c846d091a 0xf7c0f0887307a2 0x38c3a98019111a 0x6343ab80310052) (w 0x107411c89188183 0xf6c0fe8a150b82 0x91c50480c100ea 0xbdc055830f047a)) (q (w 0x3060c687571846 0x15b4094849b025d 0x6405980b700ea 0x9c402082e107f6) (w 0x308c0608059062e 0x7c01881870172 0x1b402d82f70156 0x1661e5851e8083))))) (q (q (q (q (w 0x10413b805b048e 0x16c0208277013a 0x7dc1474041803e 0x24641e5851f09b6) (w 0x2ba02dc15d0262 0x16c1e5851f09d6 0xbdc15982a91412 0xc9418580ab003e)) (q (w 0x61c01882dd04ee 0xf44222405b8082 0x1140ae83df0262 0x1b6504818d1846) (w 0x10a40ae81310ff5 0x1f2409683df09e6 0xbdc014806d0e9e 0x1d5a036c0ab1412))) (q (q (w 0xfec0364075831a 0x1b618582b30552 0xb7400f8187064a 0x27602d80310082) (w 0x10203ac0751021 0x7c02d803100da 0x1de1e7807680db 0x56c057c1370ea5)) (q (w 0x26442c98077029e 0xf8407483730de2 0xa41fd80450eb6 0x308c00c805b00ea) (w 0x1040c687510e7e 0x7c0558a090062 0x53c05783fc8167 0x1bc44c8859300ee)))) (q (q (q (w 0x1d6c1f080e906e6 0x308c03a8029008a 0x28240c687510e7e 0x16c05982ab07f6) (w 0x10400f80190156 0xe0c04f40458062 0x11403ac07d00d6 0x7c02d804100da)) (q (w 0xc2c03a40458156 0x24a400981cc80db 0x6c1b68283029e 0x1fec03b807b1706) (w 0x149c37888dd04ae 0xc1f083db08fa 0x282418084f3017e 0x1d3c3e4812d00da))) (q (q (w 0x74401480451016 0x7c02d825b0082 0xe04e80190156 0x77c2d9841f0219) (w 0x95c10d821503b2 0x4e1ed88dd04aa 0x202c3e4870d00fe 0x96c14b80290eea)) (q (w 0xb7418483250032 0x2ac0018c33030e 0x4c382401f8062 0xa40c9870f0dfa) (w 0x157c65b4041852e 0x3c403d8a51081e 0x10416e81d10032 0xc9412d8019003e)))))) (q (q (q (q (q (w 0x2ac0018c330612 0x7e0c3803105ba 0x41c4ad803f0011 0x4140338010807f) (w 0x2ac0018c330062 0x49c10383248083 0x1e4007404585c2 0x2ff40208011008a)) (q (w 0x61c0b6817300ae 0x2ac0018c330062 0x994408400f803e 0x66c2e380a10326) (w 0xe842048a510f0a 0xe041c3852309aa 0x105202bc06906f6 0x38406f815d09e6))) (q (q (w 0x158402b816b0252 0x8a4049820707f6 0x64014800b17b6 0x2f1c01b831105ee) (w 0x30cc007830d007e 0xc400f80ab0006 0x40c0584037830e 0x1f24386826700fe)) (q (w 0x1c2c27983d080af 0x15c0c987050e36 0x66c1ef86d109a2 0x10c4038816b0252) (w 0x4464081f107f6 0xbdc00c8029006e 0x3c186803f0622 0x7c05580031866)))) (q (q (q (w 0x49a01bc1870062 0xfc02080370632 0xc40c3800f061a 0x7c05580031866) (w 0x5240a38010801f 0xdec55e40379866 0xc3401f80370766 0xc6198031030e)) (q (w 0x16e007801f0156 0x5cc01b8079007d 0x61c007805b02da 0x2ac0018c330062) (w 0x10f4619400f803e 0xde00780ab0006 0x1e1430b82b9102d 0x14ca02dc41d00a6))) (q (q (w 0x215404984d5011e 0x16c4b1811900f6 0xf6c33c86e311ba 0xe0c5e784310336) (w 0xbdc1fd83770032 0x10c2238045040e 0x30cc0188187178e 0xdc00780ab0006)) (q (w 0x265404940438082 0x5a41bb837d12c6 0xc64619800f070a 0xc0208043024e) (w 0x1160c380310156 0x13fc22e8a03102d 0x11402983cd0bc2 0xb2401b841d0a46))))) (q (q (q (q (w 0x10c41c1844706fa 0x49c619800f05ca 0xc0c380410086 0x1302022c0310156) (w 0xb9417080450a3e 0x10c1c1837d024e 0x3c0188041030e 0x1040218127063e)) (q (w 0x5a2021c031030e 0xc3401b824317fa 0x30cc0c3801f007e 0xc402180ab0006) (w 0xb242f08052808b 0x111c0138037179a 0x10c40838005001e 0xc34022832505ca))) (q (q (w 0x30cc00f8043007e 0x2ac0018031030e 0x3e0918324800b 0x9b45b581930d35) (w 0x34008402784e6 0x2cc402b40098012 0x4c2e0826103ba 0x1fc3e4877507b6)) (q (w 0x2fb2006c0190e1a 0x340ae81310326 0xa44014841d0b02 0x30cc018800501de) (w 0x15e400f80ab0006 0xe9c15c4037890a 0xbdc007403f8a3e 0x1b8c01f84db051e)))) (q (q (q (w 0x61c013819b0cf2 0x2ac0018031000a 0x107c133400f803e 0x24ec58781df0afe) (w 0x121c53982d5101e 0x23742a085790ac6 0x16cc202897107b6 0xfe3ba84850a9a)) (q (w 0x146c162821b0805 0x16cc01f880d13a6 0x4c313826104ba 0x1c343e4807f07b6) (w 0x153401b800f0eea 0x641e684850a82 0x158401480ef0522 0x30cc01880050af2))) (q (q (w 0x7c2b180ab0006 0x150401b800e807f 0xfc16685630ac2 0x3e014801f0af2) (w 0xa4c26d89a90481 0x66c36886e3001e 0xfc164832505ee 0x2ac001801f004e)) (q (w 0x92c163400f830e 0x4c1f8862702ea 0x202c3ba83db00ae 0xa1c386807f0f92) (w 0x3c40587c9001a 0xb3419282f701ea 0x158401f82c905a2 0x61c00280ef0af2)))))))) (q (q (q (q (q (q (q (w 0x30cc00f80270032 0x158c01880ab0006 0xb84004400d8052 0x61c1888165064a) (w 0x1c6a007c0271866 0x10c2013c8170326 0x3c013800d07f6 0xc400280ef003e)) (q (w 0x3605580031866 0x102007c3fb0061 0xa9201bc031020e 0x9f401fc54d05f6) (w 0x1f2400980e9059a 0x912020c7751016 0x126404a853306c6 0x237412b81d7006a))) (q (q (w 0x6412d8b7f07b6 0x1e145288116806b 0xd41998343067e 0x342608121006e) (w 0xc9400c825b001e 0x3bc004830d030e 0xc619801f000a 0x91201ac0310156)) (q (w 0x1fc020403786d6 0xdc20481930083 0x6412d85790052 0xc3419280350022) (w 0x39400f81870012 0x34619800501de 0xc018800f0862 0x10438640098156)))) (q (q (q (w 0x57406887048023 0x261c0c9817902ee 0xfa01ac07b14a2 0x1c140098427059a) (w 0x9540db825701d2 0x64c009c3db11ba 0x1b442688011006a 0xd6218825b0336)) (q (w 0x75c1dc80390421 0x237426882570026 0x2440cd83db0da2 0xb52008c0290022) (w 0x127425d82410a82 0xcc65340138af2 0xde120848d0a82 0xa3c01cc3c70391))) (q (q (w 0xdc25485031126 0x9641098a3308da 0x2644009821103ae 0x102436886e311ba) (w 0x3a412f870f0dfa 0x2440c9819b07b6 0x257419282f703e2 0x3bc14880350022)) (q (w 0xa400f85790ac2 0x39400784310242 0x2ac0018c33000a 0x61c01880090032) (w 0x10c40088c9b001a 0xa4400c80350242 0xc42b0800901de 0x3c00f85791866))))) (q (q (q (q (w 0xc00280e5001a 0x182008c0290156 0x1ec528855f159a 0xa4400c80350022) (w 0x3407780e50052 0x15e4619800f0ac2 0x4840558003003e 0x48c00480050062)) (q (w 0x1f22004c031000a 0x54c01480330546 0x204440587751866 0xc0048019001a) (w 0x4ac3e440118156 0x64421807f101e 0x65438640138e1a 0xa40098011101a))) (q (q (w 0x2ac00688110006 0x4c452940118032 0x230c3c282788027 0xde4192871104b6) (w 0x136c09182b50dfe 0x165429f819b0d6a 0x1400784310b2e 0x64c0068091030e)) (q (w 0x9c61983110022 0xc405580030012 0x30cc0048027088e 0xfd2001c0ab0006) (w 0x153401c4005930e 0x36188839a8013 0x16cc3038bbf0449 0x12c17e84030656)))) (q (q (q (w 0x40429a84f30076 0x113c4e4812d0206 0xf3c2a4400f850e 0xca432b835e8023) (w 0x4ec09f81ed0206 0x9404684f103b6 0x1df400c89af0fe2 0x79c3dc80031036)) (q (w 0x305200fc7cf090e 0xe743d483ef14a6 0x20d455284db0a82 0x20cc65d83bd1336) (w 0xb6a013c01f07f6 0x943aa82770252 0x107400c800f0e26 0x189c2e083a7075e))) (q (q (w 0xf6c22f8341110a 0x1df43e780270fe2 0x20cc3dc80031036 0x3c3aa402787f6) (w 0x170441a87cf001a 0x14fc2a088850c4e 0x9c41786ff07b6 0x206c3be801f104a)) (q (w 0xfec41987b90006 0xd0417c8c14801b 0x11e4006800f8006 0x108c1888754803f) (w 0xbe447c88011062 0x16fc20e806b168e 0x59400c83e10682 0x11e40068003003e)))))) (q (q (q (q (q (w 0x9e23c800e803f 0x20bc013857908a5 0xc40d8825003e 0x7e00683fb1066) (w 0x1ec1b0888b1001 0xe9c3f88acd1186 0x7c001845f12ae 0x9e1f085bf0f9e)) (q (w 0xa60b2806b168d 0x28bc206849314f9 0x4c4023851d0252 0x2d94014800f182a) (w 0x117c1a083a7083a 0x20bc00f800d0006 0x22c1db400d804e 0x30541bc8390801f))) (q (q (w 0x10741d386cf1186 0x178c33c820903d6 0x1ec0f380ff0306 0xc19e8881135e) (w 0x7e00687350f72 0x1cd400182010f9d 0x9e40087b9001a 0xbe414380ff058d)) (q (w 0x9c1ed86270f9e 0x7c23c882503c2 0x6400687350f72 0xf842df8bf4803f) (w 0x3439a87b90006 0x7e00c801f0fe2 0xf40a182870475 0x206c3be80ff002a)))) (q (q (q (w 0x20cc3dc82d30006 0x560068735003e 0xfa41a5858106c9 0x19e44a5823f0412) (w 0x179c2f182bd10b2 0x814233817f084e 0x9e07f82d30756 0x1ee400f85551065)) (q (w 0x174a014c00d0e6a 0x173c076810f0336 0xc3be8089083e 0x7c41982d30032) (w 0x3439a87b901fe 0x5c04140318276 0x44416284df0412 0x178c2ea85bb0cf2))) (q (q (w 0xc200bc2d30bce 0x20d4014854d0a96 0x9c09f80170306 0x7c4198019002a) (w 0x1ee407f877d1036 0xa6001800d0e6a 0x32d421f80f31921 0x5c18980290622)) (q (w 0x1df40138129027e 0x20cc00c80031036 0x544008755003e 0x3439a87b901fe) (w 0x32c16b40158f9e 0x174410a80ed06aa 0xd9419880090b02 0x8fc1a683e903fe))))) (q (q (q (q (w 0x44426f82091296 0x174c33c86d1021e 0x1df4200819b05a6 0x20cc00c80031036) (w 0x1ee40068735003e 0x214a004c015052e 0x3439a80030bc6 0x5e00488010f72)) (q (w 0x8fc1a785910595 0x44441e82091296 0x5c2e986790da2 0xc40d80091002) (w 0x7c41987b905a6 0x5414b800d0e6a 0x1cd43dc80ff0f9e 0x3fc3dc4009801a))) (q (q (w 0xd5200ac00d0e6a 0xda4365854f053a 0x7ac33e8110802f 0x143400b834b069e) (w 0x7c419801505a6 0xc3dc800d0e6a 0x24217842d1036 0x1cd400f88330aaa)) (q (w 0xc1a087b9001a 0x9e0018340802f 0x43c0aa815712ed 0x189430f85d7116e) (w 0x5c01387cf167a 0x20cc1698009002a 0x1ee40068735003e 0x4f420640098006)))) (q (q (q (w 0x13c028853a801b 0x5e21f874e802b 0x1cf200fc01f101d 0xcac30040278d66) (w 0x216c3fd402983d2 0x21c09f80b08063 0xb440f485ff0752 0x189c1438b3d058e)) (q (w 0x2684382403587b6 0x1fbc4ab8826806f 0x6dc0da82588073 0xf615082928077) (w 0x11cc01fc32d0d15 0x1d1408a87b08083 0x11ec1c7840a8087 0x10e02187b2808b))) (q (q (w 0x1463e581db0f55 0x67c21080bd0f81 0x16fc0c0840d008a 0x1443e4404587c2) (w 0xa2c1f9861a80af 0x1860de890680b7 0x19e14d80c900b5 0x265a034c1a714a1)) (q (w 0x1ae51385f9034e 0x4ba036c07b0ab1 0xebc22f4071834e 0x1074094804680eb) (w 0x3dc023c341081a 0x6203bc13113d6 0x40c0c140798ada 0xb9c007840c80fb))))))) (q (q (q (q (q (q (w 0x40c080832c801f 0x1a4287400f801e 0x1a61f085bf0306 0x20e21a83610a39) (w 0x50c20f87fd0b65 0x21e0438180811f 0xf8437881430089 0x2462fc8b3c808b)) (q (w 0x2bd200bc437002d 0x288c38840958776 0x20e40538814813b 0x2865a487c4813f) (w 0x2ad203ec08b00f9 0xfec393408b8642 0x2441008ad2814f 0x3a42dd83f9014a))) (q (q (w 0x182403587048123 0x24405285f90f8e 0x1ae1f085bf07f2 0xfe404881d30149) (w 0x1ac04887c48157 0x62035c2230156 0xfe4052855d17ea 0x62048c3e10b7e)) (q (w 0x1eac3dc80a58b8a 0x58404887b10f5e 0xa2035c48700d6 0x62014c1f5036a) (w 0x88c1fc85f900d2 0x4a452880ea80d3 0x4c421a84171386 0x1a603580690032)))) (q (q (q (w 0x143c09481a9165d 0xfdc034406b881a 0x12cc2a88b3a80d3 0x62048c21f0ad2) (w 0x3fc05340ab92aa 0xf842df80aa815f 0x2afc013872e8157 0x2ac013c0ff07f6)) (q (w 0x24603480530122 0x62058c4f10031 0xedc04340b386b2 0x1ff4404846f001e) (w 0x66c33c80450ee2 0x262007c3e10b7e 0x96c18881a51062 0x223c3ed8abf0e16))) (q (q (w 0x3c00c808d17ba 0xcc059800900ea 0x23741f085bf0206 0xfcc5ca400f87b6) (w 0x165c26d8019161e 0x1acc3a587f90622 0x1db43f881150ab2 0x121c00787e90fd6)) (q (w 0xcc029809100d2 0x2ac1ef897b0202 0x1f1c02b87c4801f 0x1a4055800f0ece) (w 0x11624380a4801f 0x1ecc02280330011 0x3c3d587af0f62 0x2f7400c400f80d2))))) (q (q (q (q (w 0x2afa022c3e10b7e 0x3fc482804507f6 0x76c05840538156 0x1d9c3e487c70f8a) (w 0x14e03480530f96 0x4ec3b8801d0069 0x25541638c571592 0x16fc173840d0a22)) (q (w 0xa1c07485bb07c2 0x1b342cd8020806b 0x1acc18381c7059a 0x1fdc3f687eb022a) (w 0xcac31c85ff008a 0x8c402584030752 0x156429a84f3036e 0x248c2dd84870286))) (q (q (w 0x40c080828701d2 0x150c31b83d88043 0x194c34f83990676 0x640468025076e) (w 0x1ff43fd87e91402 0x40c01088070ee2 0x19e40348487006a 0x14c007819b0da2)) (q (w 0xe7c1c68340801f 0x1f40d18057001a 0x1f243e387c51402 0x3c3e587670faa) (w 0xf8433c85bf00a6 0x1eba006c0690336 0x34007cb690316 0x1a54054880e801b)))) (q (q (q (w 0x32c41e7874f087a 0xa1c40587751282 0xc441e7852c8043 0x4a43a78017196a) (w 0x6404680251392 0x1f241438021102e 0xf6c2df89230b82 0x1a440a83e101d2)) (q (w 0x255c1344017801a 0x24ec44781d9046a 0x18540f6835f095a 0xedc20f813f0cb2) (w 0x64046803b004a 0xf6c03a88dd0043 0x4042008487050e 0x127406740358206))) (q (q (w 0x2840278a4504b2 0x150422d832d074e 0x28043b387cb08de 0x1f5c289858e808b) (w 0x645f88025008a 0x1b4433088dd0e0a 0xf841ed80750cf2 0x40c08080690336)) (q (w 0x3400b80350faa 0x86c01f40178162 0xe4c1f8852b08e2 0x1db43f687f908ba) (w 0xd60748923050e 0x166c10a83f30d99 0xf842df85350302 0x3a42dd8bbf1246)))))) (q (q (q (q (q (w 0x300c0ea403f850e 0xc440d0843f0b2a 0xd401f81291532 0x40c07f872b0032) (w 0x1fdc00684870202 0x5c3b687c50fda 0x20c46018b4a807f 0xd45288311087e)) (q (w 0x16cc2ff822d03d2 0x741cf83a90342 0x2a6416882cd00aa 0xb1c02481290276) (w 0xfc173840d06aa 0x1db414380e90b76 0x5c3fb87ed0f8a 0x62a00bc00d090e))) (q (q (w 0x5c006849b0252 0x165c17b8078806b 0xd04009841d18b6 0x1fac3e287f1180a) (w 0xfd40948343006a 0x3dc01981310936 0x4e006801700d2 0x4c01a80470fd5)) (q (w 0x4e0068069002e 0x100424382870041 0x16fc03e83db11ba 0x2364053807507c2) (w 0x34034810101fe 0xa416340178026 0x861438b3d0276 0x2d2a00bc0170161)))) (q (q (q (w 0xbdc192824d01ce 0x94463381a505de 0xb2400e802114a2 0x2cf416380491532) (w 0xa1c07d82e7081a 0x16ec2e080170f8a 0x4c24380e907b6 0x1cbc31b8736802f)) (q (w 0x294c1fd833301ae 0xcc07f813107ea 0x64046806901ee 0xb9c00b8013001a) (w 0xcda00ec019011a 0x35c10e817f0266 0x2664529801f0252 0xbe421c846d038a))) (q (q (w 0x3ec3e280190262 0x1a40098017003a 0x18c0158013801a 0x3112006c00d0026) (w 0x324429483110a82 0x10744d7809308da 0x315c05180310682 0x16fc49181810fb6)) (q (w 0x3a40058a8101b2 0xf3c225851907c2 0x3dc566807b13d6 0x70c030400b801a) (w 0x24fc0e789468027 0x26b40b889b10982 0x4c4e7802f03ce 0x2b34005801b07ba))))) (q (q (q (q (w 0x2e00680f7067a 0x4e173807b1599 0x117a005c00b001a 0x5e19e82e70b12) (w 0x1ec55f888b0e4d 0x7607f8acd07f6 0xf842df800d0026 0x1194367401f8016)) (q (w 0x3407f83f711b2 0x34009801f0016 0x400c400b8056 0x2b343d887b900f6) (w 0x3424380630066 0x1ec2000c7ab0016 0x24f402e401f8a22 0x403b8815018a))) (q (q (w 0x27ac07b80830036 0x86006800b0262 0x1dcc4e788670031 0x9bc1a8805f0ab2) (w 0x27ac00488c300f6 0x3dc01983a7159a 0xf7c00b845f12f6 0x5e00680210016)) (q (w 0x1ec1fc85590ff5 0x4c07f8acd07a6 0x340108001002e 0x1f5c4548a648027) (w 0x1acc2c6841d074e 0x3422b834108be 0x5e00980210f8e 0x2b34051807b0fb5)))) (q (q (q (w 0xf842df80170f92 0x4e00680210026 0x2b344f58a430169 0x2c006813107f6) (w 0x16fc00e400b8026 0x220403d83e105ce 0x4c000800b067a 0xf0c3bd4001801a)) (q (w 0xc000400b8e86 0x187445787c08003 0x3657d87b90f76 0x20b2004c009101d) (w 0x6d40f088190726 0x34143859b1782 0x237407485bb043a 0x10fc54d400d87b6))) (q (q (w 0x4c21d814a8027 0x6b426684db06a2 0x25ec10e87b715f6 0x6c000800d07be) (w 0x166c09488cc802f 0x24000800d002e 0x136c0098744802f 0x1edc59481ad1392)) (q (w 0x78401c401b843a 0xa1c2cd8bc113a6 0x16fc10e80170036 0x237407485bb07c2) (w 0x4004800d07b6 0xc1c195863e802f 0x22404280c90502 0x14444dd856d0466))))))))) (q (q (q (q (q (q (q (w 0x2da411081ad02a6 0x1edc3b180430f62 0xc1ed85c1043a 0x249c5e0401b8002) (w 0x6c143859b1376 0x342bc8003002e 0xf6c2dd88dd0b82 0x2410e800101d2)) (q (w 0x20641b9882c801b 0x4c5b88418802f 0x97c2094013887e 0x409c401b84c6) (w 0x15b200ec019001a 0x88428884a700ce 0x245b487b10ec6 0x8600e8019001a))) (q (q (w 0x31e43b887fd06e5 0x1232014c1431492 0x5c00d848108fe 0x132c0dc80e91322) (w 0x1acc4014017843a 0x21400b88111076 0x129c0c08103057e 0xf842df8029081a)) (q (w 0x2f04044801a802f 0x2e340f0851b0ffa 0x21840a1813f1492 0x237407485bb043a) (w 0x7ec209402987b6 0x54c0cc823f0902 0x18fc1e78235060e 0xfcc23483fd0996)))) (q (q (q (w 0x9f415f82bb010a 0x40408181b904f6 0x1034253856d0302 0x1bc400b85790052) (w 0x66c1f086d10b7e 0x87400084790042 0x7400c800d0012 0xf9c1eb400d8006)) (q (w 0x20b200bc52f0a56 0x2da200ec7ff0d66 0x27cc07c402180c6 0xec1db865906be) (w 0x5ec08180ff01f6 0xf6c46e83e10cc2 0x2d341634029827e 0x4404f402f89e2))) (q (q (w 0x232c16682a10fee 0x13844b7821503f2 0x5c23881e10a36 0xedc014868b0cd2) (w 0x4fc09d817b0076 0xf6c46e89230986 0x8c01781030802 0x16ec143800d0642)) (q (w 0x46000801901d2 0x2efc5a580e70fed 0xa7c19285b304d6 0x25bc0d588310592) (w 0x21417b82150806 0x1fb45a6872b0e12 0x60427985350eda 0x3fc008802513ca))))) (q (q (q (q (w 0x640068023005e 0x3a42dd83e10b7e 0x4614380010642 0x249c5e082131465) (w 0x3a42dd80190286 0x419083db11ba 0x2eb407d4029850e 0x16ca019c00d004e)) (q (w 0xd63f687f7177e 0x201c08a835d182d 0xe45df81908073 0x18e432b829f0066) (w 0x9441cf832912de 0x2140db8213042a 0x13cc29a81010206 0xa4012840d0302))) (q (q (w 0x3426182870022 0xf8437885bf0032 0x4607489230b76 0x6e176801b110d) (w 0x1a5201cc1290935 0xfe0988341083a 0x23c16683fb18ad 0xbb410a82630582)) (q (w 0x40c55f851b09c2 0x218407485bb02f6 0x50c3b88001124e 0xb1c044801a8087) (w 0x249c3fe804305ce 0x50c09f88611492 0xf6c46e80e90b76 0x6ec020401b8002)))) (q (q (q (w 0x123424f87f68083 0x1fbc3f98b4d120a 0x10e01280e91322 0x27400281e11271) (w 0x1ec04280410086 0x3dc080810301fe 0x6c4f2840d0302 0x342618011007e)) (q (w 0x26441f085bf0032 0x135a008c00101d2 0x4a40148bc10426 0xc841ed88dd001a) (w 0x16ec00c89d3050e 0x205201fc00101d2 0x100c01985b3177e 0xa7c10982150046))) (q (q (w 0x13cc29a87eb010a 0x3f401f80250302 0x34190828712de 0x3a42dd83e10b7e) (w 0x444e987751016 0x6a019c0010032 0x1ec511401b8072 0x6c01281810fd6)) (q (w 0x20440ca870d0066 0xf842df8011101a 0x460008019001a 0x1ebc03d8a231369) (w 0x1ec400c80250ab2 0xac010803380c6 0x360018011001a 0x24441c980131059)))))) (q (q (q (q (q (w 0x6d449381e11032 0xa1c09481431782 0x3a42dd821d0b36 0xf7c4bd83db11ba) (w 0x146c3ff40118002 0xae094817b0936 0x50c01582f91259 0xf842df821d08f2)) (q (w 0xe600c80110002 0x96c1998303112d 0x1ec26580050abe 0xafc388870901ee) (w 0x944f2840d0302 0x16fc10e8039094e 0x4074899107c2 0xbe456440398032))) (q (q (w 0xac1f085bf1302 0x410e80110286 0x283426d8584807f 0x50c015803f078a) (w 0x9dc0088001043a 0x4543598306807f 0x123c19980048087 0x7ec02187ff0fd2)) (q (w 0x185431c823504d2 0x21420184cb05f2 0x9f415f80f700f6 0x15b420681810372) (w 0x26c01f84a7004a 0x16fc4c880110072 0x11e427e83e101d2 0xe600c821d0002)))) (q (q (q (w 0x298c59482b11369 0x1f0201fc0191276 0x1964009835b08de 0x4fc5b483b70e8a) (w 0x1ed4094812d0286 0x8740cd86790ec6 0x1eba009c3df12f6 0x4c012820b01ba)) (q (w 0x264446e803f03c6 0x3a41ed853b09b6 0x6410e8afb035a 0x4e00080390f6e) (w 0xfe00980390041 0x32414d805b0301 0x129c2b6840d0b7e 0x4c01f804387c2))) (q (q (w 0x2400c80390ec6 0xf941a04013801a 0x724150854907ae 0x13844b7821503f2) (w 0x11fc23881e10a36 0xcac3458669002e 0x40c0bd803b076e 0x4ec09f8143050e)) (q (w 0x237407489230b76 0x8c493401787b6 0x5c00c802f058e 0x130c0a180e90b76) (w 0x5e14383210032 0x94013802301f5 0x641908197002e 0x9e000800d0026))))) (q (q (q (q (w 0xccc24787bd0921 0xd40118005003a 0x1ec128896f053e 0x86c10a81810806) (w 0x16fc2dd8991036e 0xf84074853509e6 0x6401282870642 0x9c081810101ee)) (q (w 0x5c0068321032e 0x5c20680010026 0x12c200bc0010026 0xb045be81c9059a) (w 0x1a6407485bb1322 0xcac02082ed042a 0x1ffc3fe802b0806 0x4fc24d89270ee2))) (q (q (w 0x40c08081290286 0x9401680fa804f 0x133c4cd402b8032 0x117c20e83a70a3a) (w 0xd02017c2f90682 0x124419980051682 0x2644012801d03c2 0x16fc0c0807b01d2)) (q (w 0x9dc02c401d87c2 0x742748cbb14a2 0x214020802b005e 0x130c1f085bf0302) (w 0x4081810101ee 0x4013801d8032 0x9e00c84c309fa 0x249c38582b10919)))) (q (q (q (w 0x10424d88611592 0xb9c4c8808900fe 0x13c4261800101d2 0x50c09f813b0252) (w 0x4c00b80270032 0x4c013840d001a 0x2da200bc017001a 0x11841d040278116)) (q (w 0x1ec01183c50f62 0x27940c087af0e06 0x16fc3788027004a 0xc840cb83e10f82) (w 0x5c01080278032 0x860098001001a 0x3400b80270065 0x4e01080130002))) (q (q (w 0x1ecc00480110031 0x16cc26d803c8023 0x8544b781f909a6 0x16ec270821305d6) (w 0x2e0c20183f10dc6 0x274c40b819b01d2 0x640cb802301fa 0x1dd4405813f0062)) (q (w 0xa1c0008321101a 0x3400980110f66 0x9dc4188134802f 0x1d3c38682c90342) (w 0xbdc18089e512de 0x122c11585bf0b76 0x274c40b83e101d2 0x4400b8019032e))))))) (q (q (q (q (q (q (w 0x1ecc0068321050e 0xc2008c0010026 0x4400981290936 0x12fc2b88324802f) (w 0x20c40848b7902b2 0x9ec17b870d04b6 0x15b44f28b8d0fd6 0x16fc46e8025094e)) (q (w 0xf841ed822b0032 0x1ecc00684790012 0x440008013101a 0xb43f54009802e) (w 0x5c0048019004a 0x26001800d0026 0x1f1c3b380510f89 0x4040378338801b))) (q (q (w 0x86402640118206 0xa2413f83268027 0x16ec17382c70112 0x1f5400980af01d2) (w 0x162c27385870946 0x26443e787670f96 0x1f343d581e101d2 0x4424740138002)) (q (w 0x137405d80970a12 0x22a44188072802f 0x504270825b002e 0x1f243b3817b025e) (w 0x26440cd86b50f9e 0x1c9c0d581e101d2 0x1f340ca870501fe 0x11e43d582f90f8e)))) (q (q (q (w 0x5e00480130002 0xddc47f85690fa9 0x1f5c00288570666 0x5c0c086b300f6) (w 0xbe43e3800d0716 0x16fc23c87c901ee 0x784074899107c2 0x43e681950e0a)) (q (w 0x1f4400c80130f56 0xa6414640058012 0xb140448085002f 0x8620682e7058e) (w 0x640f08013000a 0x3a42dd87ab0f9a 0xc00487d10002 0x123c19985fc800b))) (q (q (w 0x148428f849d06f2 0xbe40064013877a 0x3164299402788f2 0xf6c46e825b04ee) (w 0x4c013402b8002 0x78407489910f92 0xac00087cd0f56 0x7840108009000a)) (q (w 0x3a42dd87ab0f9a 0xb12009c0010012 0x4c00c4017802e 0x440a0820a8027) (w 0x1eac3b3838b16f2 0x840ed87c48043 0x143e487670f96 0x7842738349093a))))) (q (q (q (q (w 0x26442c587cd0f56 0x24000801301d2 0x4400a820a8043 0x1f3c3b3838b16f2) (w 0x139c1a4849d1716 0x162c3e687ab03c2 0x4600080e91322 0x185413484330af5)) (q (w 0x1940fd8145065a 0x146c2708015042e 0x443e28bf1004a 0x162c27383490042) (w 0x1f343b387cb03c2 0x3a44c887cf0f92 0x4c5c5800509fa 0x1eac08081030002))) (q (q (w 0x1c12008c0190012 0x2fc403f849d16f2 0xb9c00c80010b16 0x3a44c880130022) (w 0x1600180050012 0xfd419983fb08a9 0xc744b387688023 0x44098826f001a)) (q (w 0x1f340f081950e0a 0x1c9c07489910fa2 0x6407b87ab01fe 0x400480050f92) (w 0x22400b82c6801b 0x4600c804903c2 0x16ec006840d05ce 0x1eac00087cd01d2)))) (q (q (q (w 0xec4113400d8012 0x13843e3804f045e 0x4a40bd849b0a36 0x1d9c0818019003a) (w 0x1f243d580010f9a 0x3400284c30012 0xb9c2dd8010801b 0x43e680e9081a)) (q (w 0xc00680090f56 0x8bc1958226801b 0x5ec28d84e1009e 0x2fc2008c1010206) (w 0x440c0807b1446 0x1f343b381950e0a 0x16fc3e880050986 0x243d5800107c2))) (q (q (w 0x288c16c40138032 0x340028a770032 0x1034173807b0252 0x6200ac0010026) (w 0x4c173801517e2 0x27ba009c0030012 0x1f5c0c089ed010a 0x8c0cb80110f8e)) (q (w 0x1f343b3838b0032 0xc8400284c30f92 0x1bc42df8013001a 0x404081800107c2) (w 0x92006c0090f56 0x1f14008c0190022 0x43e68767001a 0x1426180090f56)))))) (q (q (q (q (q (w 0x127442383a2800b 0x1fc3828b79078a 0x1ec00c81e117e2 0x3a44c8800505ce) (w 0x243d580010f9a 0x9d4002c0030026 0x247a006c7ab0013 0x4a403d8a770146)) (q (w 0x14006840d05ce 0x42009c3e10b7e 0x43e687670986 0x4c3e280b10f56) (w 0x4e004840c8023 0xc8401182230052 0x5600880050002 0x103200bc00900c5))) (q (q (w 0x6400a80110036 0x5400b80630037 0x1ec40368094802b 0x5400880050012) (w 0x5c00d801e802f 0x88a00ac011002a 0x3a00bc0050012 0x1400b85070012)) (q (w 0x1ac00c400f802a 0x1c42984017800a 0x5c002801b881a 0x3e0088015001e) (w 0x22a00ac5070009 0x600a800f0002 0x6a007c02d001d 0x3c000800504ea)))) (q (q (q (w 0x2da40c540118022 0x4400787af0002 0x28c00240018006 0x1c03d800a801f) (w 0x10a003c00505ce 0x1ee43a28223025a 0x1c00680090ec6 0x640078001000a)) (q (w 0x2403540078006 0x260038019000a 0x2b43d7820f0e89 0x6400280090f56) (w 0x12004c003000e 0x9d4056400b834e 0xdc564400d800a 0x2c006817f0a62))) (q (q (w 0xf842df80070012 0x4bc009400b8006 0x270a006c0090016 0xf843788451083a) (w 0x343dc87b10f5e 0x4bc0038001000a 0x1eba007c0090016 0x3c00687b10efe)) (q (w 0x2c00380090002 0x140d7840c8003 0x60018000801f 0x4600082490009) (w 0x1eac3d880810ab1 0x94c008800d0027 0xc00280090002 0x1c00780128003))))) (w 0x4bc00081870362 0x280090016 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h95 h96 h97 h102 h107 h108 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u43 := (R u107 Z2170 107)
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
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2209581 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4128,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z997 82),Z2276,Z3505⟩,⟨(R u15 Z309 15),Z1242,(R u34 (R u18 Z2557 18) 34),Z3762⟩,⟨(R u15 Z524 15),Z1510,Z2871,(R Z3900 u87 87)⟩,⟨(R (R u15 Z748 15) u31 31),(R u102 (R u98 Z1944 98) 102),Z3196,Z4009⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4149,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,Z2332,Z3575⟩,⟨Z376,(R u18 Z1303 18),Z2653,Z3801⟩,⟨(R u108 Z606 108),(R u96 (R u95 Z1640 95) 96),(R (R Z2910 u119 119) u128 128),Z3921⟩,⟨(R u96 Z815 96),(R (R Z2008 u111 111) u119 119),(R u63 Z3266 63),(R Z4029 u87 87)⟩⟩,⟨⟨⟨Z184,Z4167,Z184,Z184⟩,(R u82 Z1113 82),(R u102 Z2369 102),Z3613⟩,⟨Z405,(R (R Z1363 u31 31) u59 59),(R (R Z2699 u100 100) u114 114),Z3833⟩,⟨(R u15 Z633 15),Z1791,Z2966,Z3942⟩,⟨(R u82 (R u65 Z864 65) 82),Z2045,Z3339,(R Z4049 u91 91)⟩⟩,⟨⟨(R u65 Z237 65),Z1188,Z2459,Z3686⟩,⟨(R u65 Z450 65),(R u96 Z1437 96),Z2762,Z3868⟩,⟨Z705,(R u102 Z1880 102),(R (R Z3017 u106 106) u114 114),(R Z3982 u87 87)⟩,⟨Z935,Z2109,Z3458,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4132,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),(R Z2299 u61 61),Z3525⟩,⟨(R u15 Z317 15),Z1251,Z2597,Z3773⟩,⟨(R (R Z559 u79 79) u91 91),(R u96 Z1538 96),Z2878,Z3906⟩,⟨(R u15 Z778 15),(R u102 Z1955 102),(R Z3201 u61 61),Z4013⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4155,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1070 u87 87) u93 93),Z2339,Z3582⟩,⟨Z385,(R u82 Z1319 82),Z2664,Z3808⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R (R Z2933 u59 59) u61 61),Z3926⟩,⟨(R u96 Z819 96),Z2016,(R u63 Z3272 63),(R Z4033 u87 87)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1121 82),(R Z2378 u106 106),Z3635⟩,⟨(R u1 Z420 1),Z1394,(R (R Z2722 u55 55) u61 61),Z3847⟩,⟨Z653,(R u34 Z1802 34),Z2972,Z3947⟩,⟨(R u18 (R Z900 u2 2) 18),(R u102 Z2052 102),Z3395,(R Z4056 u93 93)⟩⟩,⟨⟨Z247,(R Z1208 u32 32),(R u108 Z2479 108),Z3706⟩,⟨Z471,Z1453,Z2781,Z3876⟩,⟨Z718,(R u102 Z1887 102),(R (R Z3094 u44 44) u59 59),(R Z3986 u93 93)⟩,⟨Z940,(R u34 Z2134 34),Z3464,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4137,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1021,Z2320,Z3542⟩,⟨Z333,(R (R Z1282 u91 91) u93 93),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R Z590 u44 44),(R u96 Z1542 96),(R Z2883 u55 55),Z3912⟩,⟨(R u15 Z784 15),Z1969,(R (R Z3224 u125 125) u128 128),(R (R Z4017 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4159,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),Z2348,Z3593⟩,⟨Z395,(R u82 Z1331 82),Z2673,Z3817⟩,⟨Z624,(R (R u34 (R Z1729 u2 2) 34) u38 38),Z2946,Z3932⟩,⟨(R u96 Z823 96),Z2021,Z3321,(R Z4040 u91 91)⟩⟩,⟨⟨(R u1 Z212 1),Z1141,(R u63 Z2396 63),Z3644⟩,⟨Z429,Z1403,(R (R Z2747 u119 119) u125 125),Z3858⟩,⟨(R (R Z670 u79 79) u93 93),Z1852,Z2991,Z3953⟩,⟨(R u82 Z907 82),Z2070,Z3417,(R Z4061 u93 93)⟩⟩,⟨⟨(R u102 Z282 102),(R u96 Z1225 96),Z2511,Z3739⟩,⟨Z497,(R (R Z1470 u31 31) u61 61),Z2788,Z3883⟩,⟨Z722,Z1894,Z3112,Z3997⟩,⟨Z970,(R u108 (R u107 Z2200 107) 108),Z3472,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4141,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1032,(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨(R (R Z352 u79 79) u87 87),(R u18 Z1290 18),(R (R Z2645 u119 119) u123 123),Z3793⟩,⟨Z599,(R u96 (R u95 Z1633 95) 96),Z2904,Z3916⟩,⟨Z792,(R Z1984 u55 55),(R Z3229 u128 128),(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z146,Z4163,Z146,Z146⟩,(R u18 Z1094 18),Z2359,Z3598⟩,⟨Z401,Z1343,Z2691,Z3829⟩,⟨Z628,(R Z1768 u43 43),(R (R Z2961 u123 123) u125 125),Z3937⟩,⟨(R u18 (R u1 Z838 1) 18),Z2031,Z3328,(R Z4045 u91 91)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1155 u31 31) u55 55),Z2450,Z3670⟩,⟨(R u65 Z441 65),(R Z1415 u32 32),(R (R Z2752 u119 119) u125 125),Z3862⟩,⟨Z694,Z1872,Z3004,Z3958⟩,⟨Z922,(R Z2088 u43 43),Z3439,Z4079⟩⟩,⟨⟨(R u102 Z293 102),(R Z1231 u87 87),(R (R Z2537 u97 97) u114 114),Z3758⟩,⟨(R u15 Z513 15),Z1506,(R u102 Z2795 102),Z3895⟩,⟨(R u15 Z729 15),(R u102 (R u98 Z1937 98) 102),Z3177,Z4003⟩,⟨(R u18 Z981 18),(R u108 (R u107 Z2256 107) 108),Z3493,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4129,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z998 82),Z2281,Z3506⟩,⟨Z310,Z1245,(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨(R u15 Z529 15),(R Z1521 u32 32),Z2872,(R Z3901 u91 91)⟩,⟨(R (R u15 Z749 15) u31 31),(R u102 (R u98 Z1948 98) 102),(R Z3198 u61 61),Z4010⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4151,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1044,Z2333,Z3577⟩,⟨Z377,(R u18 Z1306 18),Z2654,Z3803⟩,⟨(R u108 Z607 108),(R u96 Z1646 96),(R Z2911 u128 128),(R Z3922 u87 87)⟩,⟨Z816,(R (R Z2009 u111 111) u119 119),(R u63 Z3267 63),(R Z4030 u87 87)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u82 Z1114 82),(R u102 Z2370 102),Z3620⟩,⟨Z406,(R (R Z1364 u31 31) u59 59),Z2700,Z3835⟩,⟨(R u15 Z634 15),(R u107 Z1792 107),Z2968,(R Z3943 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2046,Z3341,(R Z4051 u93 93)⟩⟩,⟨⟨(R u65 Z238 65),Z1189,(R Z2460 u44 44),Z3688⟩,⟨(R u65 Z452 65),(R u96 Z1438 96),Z2768,Z3873⟩,⟨Z714,(R u102 Z1881 102),Z3071,(R Z3983 u91 91)⟩,⟨Z936,(R (R Z2115 u97 97) u106 106),Z3460,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4133,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1010 82),(R Z2300 u61 61),Z3538⟩,⟨(R u15 Z318 15),Z1259,(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨Z565,(R u96 Z1539 96),Z2879,Z3908⟩,⟨(R u15 Z779 15),Z1958,Z3220,Z4014⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1071 u87 87) u93 93),Z2341,Z3586⟩,⟨Z387,(R u82 Z1323 82),Z2665,Z3809⟩,⟨(R u15 Z619 15),(R u34 (R u1 Z1668 1) 34),(R (R Z2934 u59 59) u61 61),Z3928⟩,⟨(R u96 Z820 96),Z2018,Z3317,(R (R Z4034 u91 91) u93 93)⟩⟩,⟨⟨(R u1 Z206 1),Z1130,(R u63 Z2385 63),Z3637⟩,⟨(R u1 Z423 1),Z1397,(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 Z1811 34),Z2977,Z3949⟩,⟨(R u82 Z901 82),(R u102 Z2053 102),Z3397,(R Z4057 u93 93)⟩⟩,⟨⟨Z261,(R u96 Z1222 96),(R (R Z2485 u111 111) u128 128),Z3733⟩,⟨Z472,Z1455,(R u102 Z2782 102),Z3880⟩,⟨Z719,(R u102 Z1888 102),(R (R Z3095 u44 44) u59 59),Z3991⟩,⟨Z941,(R u34 Z2135 34),Z3465,Z4105⟩⟩⟩,⟨⟨⟨⟨Z88,Z4138,Z88,Z88⟩,Z1023,(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨(R (R Z347 u79 79) u87 87),(R (R Z1283 u91 91) u93 93),Z2623,Z3789⟩,⟨Z593,Z1545,(R Z2884 u55 55),Z3913⟩,⟨(R u15 Z786 15),(R Z1979 u55 55),(R (R Z3225 u125 125) u128 128),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1083 18),(R Z2354 u38 38),Z3594⟩,⟨Z398,(R u82 Z1332 82),Z2678,Z3823⟩,⟨Z625,Z1746,Z2947,Z3934⟩,⟨Z830,Z2028,Z3323,(R Z4041 u91 91)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1151 u31 31) u55 55),(R u63 (R u15 Z2398 15) 63),Z3651⟩,⟨(R u65 Z434 65),Z1404,(R (R Z2748 u119 119) u125 125),Z3859⟩,⟨Z671,Z1866,Z2992,Z3955⟩,⟨(R u82 Z910 82),Z2074,Z3432,(R Z4062 u93 93)⟩⟩,⟨⟨Z287,(R u96 Z1226 96),Z2512,Z3741⟩,⟨(R (R Z509 u66 66) u106 106),(R (R Z1471 u31 31) u61 61),(R u102 Z2789 102),Z3884⟩,⟨Z723,Z1898,(R u108 Z3113 108),Z3998⟩,⟨(R u18 Z971 18),(R u108 (R u107 Z2205 107) 108),Z3488,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4143,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,(R (R Z2328 u111 111) u125 125),Z3560⟩,⟨Z353,(R u18 Z1293 18),(R (R Z2646 u119 119) u123 123),Z3794⟩,⟨(R u108 Z600 108),(R u96 (R u95 Z1634 95) 96),(R (R Z2906 u119 119) u128 128),Z3917⟩,⟨Z795,Z1988,(R u63 Z3235 63),(R Z4025 u87 87)⟩⟩,⟨⟨⟨Z159,Z4164,Z159,Z159⟩,(R u82 Z1103 82),(R u102 Z2363 102),Z3601⟩,⟨Z402,Z1344,(R (R Z2694 u100 100) u114 114),Z3830⟩,⟨(R u15 Z630 15),(R Z1770 u43 43),(R Z2963 u125 125),Z3938⟩,⟨(R u18 (R u1 Z840 1) 18),(R u102 Z2039 102),Z3333,(R Z4046 u91 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1182,(R Z2456 u44 44),Z3680⟩,⟨(R u65 Z443 65),(R Z1420 u32 32),Z2753,Z3863⟩,⟨Z700,(R Z1874 u38 38),(R (R Z3012 u106 106) u114 114),Z3959⟩,⟨Z924,(R u107 Z2102 107),Z3445,Z4083⟩⟩,⟨⟨Z300,Z1235,(R (R Z2538 u97 97) u114 114),Z3759⟩,⟨Z515,Z1507,(R u102 Z2799 102),Z3896⟩,⟨(R u15 Z735 15),(R u102 (R u98 Z1938 98) 102),Z3190,Z4006⟩,⟨(R u18 Z983 18),(R u108 (R u107 Z2259 107) 108),Z3495,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),Z2285,Z3517⟩,⟨(R u15 Z314 15),Z1247,(R u34 (R u18 Z2561 18) 34),Z3764⟩,⟨(R u107 Z542 107),(R Z1522 u32 32),Z2873,(R Z3902 u93 93)⟩,⟨(R (R u15 Z750 15) u31 31),(R u102 (R u98 Z1949 98) 102),(R Z3199 u61 61),Z4011⟩⟩,⟨⟨⟨Z113,Z4153,Z113,Z113⟩,Z1046,Z2335,Z3578⟩,⟨Z378,Z1311,Z2655,Z3805⟩,⟨(R u108 Z611 108),(R (R u96 Z1658 96) u128 128),Z2912,(R Z3923 u91 91)⟩,⟨(R u96 Z817 96),(R (R Z2010 u111 111) u119 119),(R u63 Z3269 63),(R Z4031 u87 87)⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),(R u82 Z1115 82),Z2371,Z3632⟩,⟨(R u1 Z411 1),(R (R Z1366 u31 31) u59 59),Z2710,Z3837⟩,⟨Z643,(R (R Z1795 u97 97) u100 100),Z2969,(R Z3944 u91 91)⟩,⟨(R u18 Z890 18),Z2047,Z3343,(R Z4053 u93 93)⟩⟩,⟨⟨(R u65 Z239 65),Z1192,(R u108 Z2472 108),Z3697⟩,⟨Z459,(R u96 Z1439 96),(R Z2778 u38 38),Z3874⟩,⟨Z716,(R u102 Z1882 102),(R (R Z3092 u44 44) u59 59),(R Z3984 u91 91)⟩,⟨Z937,(R u34 Z2122 34),Z3462,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4135,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),(R Z2302 u61 61),Z3539⟩,⟨(R u15 Z320 15),Z1260,(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨Z571,(R u96 Z1540 96),(R Z2880 u55 55),Z3909⟩,⟨(R u15 Z781 15),Z1959,Z3221,Z4015⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4157,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,Z2342,Z3589⟩,⟨Z389,(R u82 Z1328 82),Z2670,Z3810⟩,⟨(R u15 Z621 15),(R u34 (R u1 Z1669 1) 34),(R (R Z2935 u59 59) u61 61),Z3930⟩,⟨Z821,Z2019,Z3318,(R Z4036 u91 91)⟩⟩,⟨⟨(R u1 Z207 1),Z1132,(R u63 Z2390 63),Z3639⟩,⟨(R u1 Z424 1),Z1398,(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨(R (R Z667 u79 79) u93 93),(R u34 Z1812 34),Z2978,Z3951⟩,⟨(R u82 Z903 82),Z2057,Z3405,(R Z4059 u93 93)⟩⟩,⟨⟨Z275,(R u96 Z1223 96),Z2488,Z3735⟩,⟨(R Z484 u2 2),Z1464,Z2783,Z3881⟩,⟨Z720,Z1892,(R (R Z3096 u44 44) u59 59),Z3993⟩,⟨(R (R Z964 u87 87) u91 91),(R u34 Z2137 34),Z3467,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4139,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1025,(R Z2324 u111 111),Z3545⟩,⟨(R (R Z350 u79 79) u87 87),(R (R Z1287 u91 91) u93 93),(R (R Z2641 u119 119) u123 123),Z3791⟩,⟨Z594,Z1546,Z2898,Z3914⟩,⟨Z788,(R Z1982 u55 55),(R (R Z3226 u125 125) u128 128),(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z139,Z4161,Z139,Z139⟩,(R u18 Z1087 18),(R u102 Z2357 102),Z3595⟩,⟨Z399,(R u82 Z1334 82),Z2680,Z3826⟩,⟨Z626,Z1752,(R (R Z2959 u123 123) u125 125),Z3935⟩,⟨(R u18 (R u1 Z833 1) 18),Z2029,Z3325,(R Z4042 u91 91)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1153 u31 31) u55 55),(R u63 (R u15 Z2402 15) 63),Z3661⟩,⟨(R u65 Z437 65),Z1410,(R (R Z2750 u119 119) u125 125),Z3860⟩,⟨Z678,Z1867,Z2995,Z3956⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2083,Z3434,(R Z4063 u93 93)⟩⟩,⟨⟨(R u102 Z288 102),Z1227,Z2513,Z3745⟩,⟨(R (R Z510 u66 66) u106 106),(R (R Z1473 u31 31) u61 61),(R u102 Z2793 102),Z3885⟩,⟨(R u15 Z725 15),(R u102 (R u98 Z1932 98) 102),(R u108 Z3117 108),Z3999⟩,⟨(R u18 Z972 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3489,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4145,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,Z2329,Z3566⟩,⟨Z372,(R u18 Z1297 18),Z2647,Z3799⟩,⟨(R u108 Z601 108),(R u96 (R u95 Z1635 95) 96),(R (R Z2907 u119 119) u128 128),Z3918⟩,⟨(R Z803 u32 32),(R (R Z2005 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z172,Z4165,Z172,Z172⟩,(R u82 Z1107 82),(R u102 Z2364 102),Z3602⟩,⟨Z403,Z1349,(R (R Z2696 u100 100) u114 114),Z3831⟩,⟨(R u15 Z631 15),(R u107 Z1789 107),(R (R Z2964 u123 123) u125 125),Z3939⟩,⟨(R u82 (R u65 Z859 65) 82),(R u102 Z2040 102),Z3335,(R Z4047 u91 91)⟩⟩,⟨⟨(R u65 Z232 65),Z1185,(R Z2457 u44 44),Z3682⟩,⟨(R u65 Z446 65),(R u96 Z1432 96),Z2755,Z3864⟩,⟨Z702,(R Z1875 u38 38),(R (R Z3015 u106 106) u114 114),Z3960⟩,⟨Z926,(R u107 Z2103 107),Z3451,Z4085⟩⟩,⟨⟨Z303,Z1236,(R (R Z2539 u97 97) u114 114),Z3760⟩,⟨(R u15 Z517 15),Z1508,Z2859,Z3898⟩,⟨(R (R u15 Z745 15) u31 31),(R u102 (R u98 Z1942 98) 102),Z3194,Z4007⟩,⟨(R u18 Z985 18),(R u108 Z2268 108),Z3496,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),(R Z2297 u61 61),Z3524⟩,⟨(R u15 Z315 15),Z1248,Z2594,Z3765⟩,⟨(R u107 Z547 107),(R Z1526 u32 32),Z2877,Z3904⟩,⟨Z777,(R u102 (R u98 Z1950 98) 102),(R Z3200 u61 61),Z4012⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4154,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1048,Z2336,Z3579⟩,⟨Z382,(R u82 Z1316 82),Z2656,Z3806⟩,⟨Z612,(R u34 (R u1 Z1663 1) 34),Z2920,(R Z3924 u93 93)⟩,⟨Z818,Z2011,(R u63 Z3270 63),(R Z4032 u87 87)⟩⟩,⟨⟨Z194,(R u82 Z1120 82),(R u102 Z2375 102),Z3633⟩,⟨(R u1 Z414 1),(R (R Z1367 u31 31) u59 59),(R (R Z2721 u55 55) u61 61),Z3841⟩,⟨Z651,(R u34 Z1800 34),Z2971,(R Z3945 u93 93)⟩,⟨(R u18 Z891 18),(R u102 Z2051 102),Z3392,(R Z4055 u93 93)⟩⟩,⟨⟨Z244,(R Z1203 u32 32),(R u108 Z2474 108),Z3703⟩,⟨Z460,(R Z1444 u91 91),(R Z2779 u38 38),Z3875⟩,⟨Z717,(R u102 Z1886 102),(R Z3093 u59 59),(R Z3985 u93 93)⟩,⟨Z938,(R u34 Z2125 34),Z3463,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1012 82),Z2307,Z3540⟩,⟨Z330,Z1271,(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨(R Z588 u44 44),(R u96 Z1541 96),(R Z2881 u55 55),Z3910⟩,⟨(R u15 Z782 15),Z1962,Z3222,Z4016⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4158,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),Z2345,Z3591⟩,⟨Z391,(R u82 Z1329 82),Z2671,Z3813⟩,⟨(R u15 Z622 15),(R u34 Z1720 34),(R (R Z2938 u59 59) u61 61),Z3931⟩,⟨(R u96 Z822 96),Z2020,Z3319,(R Z4038 u91 91)⟩⟩,⟨⟨(R u1 Z211 1),Z1135,(R u63 (R u15 Z2392 15) 63),Z3641⟩,⟨(R u1 Z426 1),Z1402,Z2732,Z3854⟩,⟨(R (R Z668 u79 79) u93 93),(R u34 Z1815 34),Z2990,Z3952⟩,⟨(R u82 Z906 82),Z2064,Z3412,(R Z4060 u93 93)⟩⟩,⟨⟨Z281,Z1224,Z2499,Z3738⟩,⟨Z486,(R (R Z1469 u31 31) u61 61),(R u102 Z2787 102),Z3882⟩,⟨Z721,Z1893,(R u108 Z3111 108),Z3994⟩,⟨(R (R Z969 u87 87) u91 91),(R u108 (R u107 Z2198 107) 108),Z3469,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4140,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1027,(R (R Z2325 u111 111) u125 125),Z3551⟩,⟨(R (R Z351 u79 79) u87 87),Z1288,(R (R Z2642 u119 119) u123 123),Z3792⟩,⟨(R u108 Z595 108),(R Z1551 u93 93),Z2901,Z3915⟩,⟨Z790,(R Z1983 u55 55),(R (R Z3227 u125 125) u128 128),(R Z4022 u87 87)⟩⟩,⟨⟨⟨Z141,Z4162,Z141,Z141⟩,(R u18 Z1089 18),Z2358,Z3596⟩,⟨Z400,Z1337,Z2682,Z3828⟩,⟨Z627,Z1765,(R (R Z2960 u123 123) u125 125),Z3936⟩,⟨(R u18 (R u1 Z836 1) 18),Z2030,Z3327,(R Z4044 u91 91)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1154 u31 31) u55 55),Z2435,Z3665⟩,⟨(R u65 Z440 65),Z1414,(R Z2751 u125 125),Z3861⟩,⟨Z690,Z1868,Z2998,Z3957⟩,⟨Z917,(R Z2086 u43 43),Z3437,(R Z4064 u93 93)⟩⟩,⟨⟨(R u102 Z289 102),(R u96 Z1228 96),Z2525,Z3756⟩,⟨Z512,Z1500,Z2794,Z3886⟩,⟨(R u15 Z726 15),(R u102 (R u98 Z1936 98) 102),(R (R Z3119 u123 123) u128 128),Z4000⟩,⟨(R u18 Z974 18),(R u108 (R u107 Z2255 107) 108),Z3491,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4147,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1039,Z2330,Z3574⟩,⟨Z374,(R u18 Z1299 18),Z2652,Z3800⟩,⟨Z605,(R u96 (R u95 Z1637 95) 96),(R (R Z2909 u119 119) u128 128),Z3920⟩,⟨Z814,(R Z2006 u111 111),(R u63 Z3265 63),(R Z4028 u87 87)⟩⟩,⟨⟨⟨Z175,Z4166,Z175,Z175⟩,(R u82 Z1109 82),Z2365,Z3603⟩,⟨Z404,Z1355,(R (R Z2697 u100 100) u114 114),Z3832⟩,⟨(R u15 Z632 15),(R u107 Z1790 107),Z2965,Z3941⟩,⟨(R u82 (R u65 Z862 65) 82),(R u102 Z2041 102),Z3337,(R Z4048 u91 91)⟩⟩,⟨⟨(R u65 Z233 65),Z1186,(R Z2458 u44 44),Z3684⟩,⟨(R u65 Z449 65),(R u96 Z1433 96),Z2757,Z3866⟩,⟨Z703,(R Z1877 u38 38),(R (R Z3016 u106 106) u114 114),(R Z3981 u87 87)⟩,⟨Z934,(R u107 Z2106 107),Z3452,Z4091⟩⟩,⟨⟨(R u15 Z308 15),Z1239,(R u34 (R u18 Z2551 18) 34),Z3761⟩,⟨(R u15 Z518 15),Z1509,Z2870,Z3899⟩,⟨(R (R u15 Z747 15) u31 31),(R u102 (R u98 Z1943 98) 102),Z3195,Z4008⟩,⟨(R u18 Z986 18),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3500,Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
