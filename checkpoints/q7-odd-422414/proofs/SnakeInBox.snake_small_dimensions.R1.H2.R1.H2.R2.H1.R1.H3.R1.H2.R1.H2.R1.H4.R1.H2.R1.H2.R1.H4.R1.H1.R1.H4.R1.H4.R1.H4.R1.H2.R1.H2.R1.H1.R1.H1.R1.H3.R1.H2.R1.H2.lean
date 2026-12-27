import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1425571) (lf 548875) (lf 548875)) (lf 11879653513) (lf 1679501) (lf 139104664576181)) (node (node (lf 96217938927759) (lf 16107044931) (lf 96217938927759) (lf 96217938927759)) (lf 63225878454323) (lf 118211661586583) (lf 3178789)) (node (lf 118209782210711) (lf 94300641405253634983526424) (lf 1777825) (lf 3490139)) (node (lf 720663361889681550) (lf 1745101) (lf 129207784521898) (lf 100065222246416))) (node (node (node (lf 9597689991) (lf 16241279011) (lf 9597689991) (lf 9597689991)) (lf 6862972516324592599178) (lf 7583899665) (lf 136905574121656)) (node (node (lf 792721505079378056) (lf 128657222615126) (lf 792721505079378056) (lf 792721505079378056)) (lf 3825639475) (lf 136903762043093) (lf 3277107)) (node (lf 17044376608787) (lf 1414163272302936090) (lf 57731273482279) (lf 3342697)) (node (lf 10805813401) (lf 118211393151111) (lf 139104127639725) (lf 10939990040))) (node (node (node (lf 1812062219) (lf 16241770610) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 118211795902611) (lf 1056893)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 31339772796967) (lf 1794139) (lf 3408193)) (node (lf 85232590957988797898440714) (lf 8389107765) (lf 66528037642343) (lf 3506547)) (node (lf 1482915) (lf 14564270217) (lf 16175136944) (lf 10469269532))) (node (node (node (lf 86321394720907) (lf 113262180548666) (lf 86321394720907) (lf 86321394720907)) (lf 1450033) (lf 1745107) (lf 3383707)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 100617327796375) (lf 14698520733) (lf 3211601)) (node (lf 12684894365) (lf 4094107681) (lf 1080992019110232232) (lf 3441021)) (node (lf 6715398561535624495238) (lf 129207314800843) (lf 133605831098546) (lf 10940039198)))) (node (node (node (node (lf 1335431) (lf 13825064995) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 5302181903) (lf 136905641074869)) (node (node (lf 113811198697611) (lf 117661569302606) (lf 113811198697611) (lf 113811198697611)) (lf 63225878437907) (lf 972895731106496662) (lf 3309861)) (node (lf 7896026205551422750854) (lf 136901614280857) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 2214846493) (lf 56630687899719) (lf 62129722712109) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 16912449571) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 50033618231379) (lf 2072701)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 3825639445) (lf 14564384921) (lf 3506487)) (node (lf 32437539397651) (lf 12550824107) (lf 1612345848116297766) (lf 3244397)) (node (lf 319523) (lf 1035941177416278150) (lf 1135037413930401964) (lf 10201096216))) (node (node (node (lf 5033385995) (lf 12214362166) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 120410953375891) (lf 3162371)) (node (node (lf 15944596496403) (lf 133056342933606) (lf 15944596496403) (lf 15944596496403)) (lf 11437233557518980268054) (lf 1558295504352788506) (lf 3522881)) (node (lf 120407194820755) (lf 95509714816837451367415836) (lf 66528037642281) (lf 3342709)) (node (lf 98967590600866) (lf 50033081294923) (lf 64329148424243) (lf 10469531676))) (node (node (node (lf 918828892453707914) (lf 126456320278586) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583703081) (lf 2007253) (lf 3211543)) (node (lf 30238650327047) (lf 3825655861) (lf 2072781) (lf 3342675)) (node (lf 17044242358287) (lf 1441222253529727008) (lf 59930564976683) (lf 3383707)) (node (lf 3825541159) (lf 1053962173398221003) (lf 66528306159669) (lf 10603749406)))) (node (node (node (node (lf 89070240874630) (lf 14630469667) (lf 89070240874630) (lf 89070240874630)) (lf 10994520700901422022666) (lf 113813011087502) (lf 2039929)) (node (node (lf 6420178585566483398790) (lf 128656685744206) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133602945179827) (lf 66526426882133) (lf 3309863)) (node (lf 84628054252200188107210772) (lf 1116994424628641944) (lf 128658297348258) (lf 3408231)) (node (lf 2214830105) (lf 98530627489893313900199942) (lf 68727060930605) (lf 128652524994576))) (node (node (node (lf 13356032135) (lf 1425475) (lf 13356032135) (lf 13356032135)) (lf 7315234859) (lf 50033618214931) (lf 1711438235534524476)) (node (node (lf 5570256915) (lf 131956025983066) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 16711885013) (lf 3391803)) (node (lf 50031738724379) (lf 4094124085) (lf 128108608643239) (lf 3375473)) (node (lf 1368227) (lf 5973286983) (lf 62129722695729) (lf 10201374744))) (node (node (node (lf 13624254603) (lf 12214640694) (lf 13624254603) (lf 13624254603)) (lf 97318524510351) (lf 1089990970819895442) (lf 3285391)) (node (node (lf 99516339658901) (lf 133056611369066) (lf 99516339658901) (lf 99516339658901)) (lf 1396146124410372118) (lf 120410617757850) (lf 3227973)) (node (lf 6862900449933387776138) (lf 1532087) (lf 132506789404873) (lf 3424633)) (node (lf 56628540137479) (lf 58829174300683) (lf 1666395090623021106) (lf 10469810204))) (node (node (node (lf 17043571204103) (lf 136351925076026) (lf 17043571204103) (lf 17043571204103)) (lf 132503030849705) (lf 48934106587159) (lf 3391773)) (node (lf 84023517546404981246148614) (lf 8120639543) (lf 16980222109) (lf 3473751)) (node (lf 10551960966121102950414) (lf 581699) (lf 1630361895557480490) (lf 3506559)) (node (lf 7046832169) (lf 630859) (lf 68727597867061) (lf 10604027934)))) (node (node (node (node (lf 2617368583) (lf 15704342563) (lf 2617368583) (lf 2617368583)) (lf 129204227498123) (lf 7583948877) (lf 13872528070710125068344)) (node (node (lf 97317584773263) (lf 138552290541646) (lf 97317584773263) (lf 97317584773263)) (lf 133602945163411) (lf 66526426865689) (lf 3244331)) (node (lf 7969822190145161576596) (lf 33539064422427) (lf 860261) (lf 3539303)) (node (lf 10805829789) (lf 127008023060679) (lf 139104396091627) (lf 138548129792016))) (node (node (node (lf 900812294115631238) (lf 1425509) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 102158438002440724053245970) (lf 1056863)) (node (node (lf 10403111059) (lf 15435874405) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 14564270233) (lf 3522875)) (node (lf 50029859659787) (lf 33539064504349) (lf 1044962122311188646) (lf 3359091)) (node (lf 368681) (lf 14564270279) (lf 132507057856689) (lf 133051108442136))) (node (node (node (lf 13624369291) (lf 133053121708086) (lf 13624369291) (lf 13624369291)) (lf 11745452199) (lf 7852466261) (lf 3449251)) (node (node (lf 17044108140551) (lf 136355548954736) (lf 17044108140551) (lf 17044108140551)) (lf 12416639143) (lf 1794205) (lf 3211591)) (node (lf 1286173) (lf 1499295) (lf 136905372803273) (lf 3219847)) (node (lf 127005875314855) (lf 129206509478091) (lf 134156727894194) (lf 133051376877596))) (node (node (node (lf 9961593089371192508422) (lf 14630469699) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1080961229026328744) (lf 12617996333166656798742) (lf 3408159)) (node (lf 118209782161559) (lf 8120639541) (lf 6376087583) (lf 3359067)) (node (lf 88521357582479) (lf 630857) (lf 129758144512202) (lf 86871082516496)) (node (lf 12416524455) (lf 7315496973) (lf 139104933028083) (lf 133051511095326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255651) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 15906480269) (lf 134706483601589)) (node (node (lf 113810124972175) (lf 16241279043) (lf 113810124972175) (lf 113810124972175)) (lf 32439284424723) (lf 118761685926086) (lf 3195173)) (node (lf 118209782145159) (lf 136901614297269) (lf 1769632) (lf 3539291)) (node (lf 1318945) (lf 14228750536) (lf 1941613) (lf 102264245534736))) (node (node (node (lf 11208302727) (lf 16241680498) (lf 11208302727) (lf 11208302727)) (lf 8633913991695816810658) (lf 1513271052682756168) (lf 136905573990584)) (node (node (lf 792721505079361672) (lf 131955757547606) (lf 792721505079361672) (lf 792721505079361672)) (lf 4094074931) (lf 119311441764505) (lf 3309875)) (node (lf 17044376608779) (lf 1414162721943142426) (lf 57731273252903) (lf 3359083)) (node (lf 10805813393) (lf 127007486173319) (lf 139104396091597) (lf 11678187544))) (node (node (node (lf 2885804043) (lf 16644423800) (lf 2885804043) (lf 2885804043)) (lf 12685025453) (lf 133605361361107) (lf 8658034801)) (node (node (lf 14161436819) (lf 16912449637) (lf 14161436819) (lf 14161436819)) (lf 31339772796951) (lf 1558297154224275530) (lf 3440961)) (node (lf 87421711769739) (lf 4094009373) (lf 66527500755017) (lf 3539315)) (node (lf 1417385) (lf 15638012041) (lf 132506990739632) (lf 11678220316))) (node (node (node (lf 95117487743115) (lf 117660227125306) (lf 95117487743115) (lf 95117487743115)) (lf 3288702993) (lf 16443416787) (lf 3244301)) (node (lf 30238650327059) (lf 12282290327) (lf 16980336797) (lf 3244369)) (node (lf 1302559) (lf 4094042145) (lf 1117020816129196200) (lf 3473789)) (node (lf 8486322021408760414342) (lf 120410416439435) (lf 2007157) (lf 11678236702)))) (node (node (node (node (lf 1204363) (lf 13825761358) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 43435743043599) (lf 1117027414004367540)) (node (node (lf 113810124955783) (lf 119860592590926) (lf 113810124955783) (lf 113810124955783)) (lf 92484965266054652776169490) (lf 118761685827734) (lf 3326245)) (node (lf 1253401) (lf 136901614182553) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 18144022437905) (lf 56630687948871) (lf 68726792478797) (lf 119856431841296))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 63227757764691) (lf 68727329366077)) (node (node (lf 3422740499) (lf 14630559834) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 136903762043081) (lf 3522871)) (node (lf 50029725442067) (lf 12550758555) (lf 1612345848116068390) (lf 3309933)) (node (lf 352291) (lf 1035945575462789254) (lf 1135039063399170220) (lf 113259898847256))) (node (node (node (lf 5033517067) (lf 113261912113206) (lf 5033517067) (lf 5033517067)) (lf 15906218125) (lf 133605092909203) (lf 3187075)) (node (node (lf 46731190542357) (lf 136354877866086) (lf 46731190542357) (lf 46731190542357)) (lf 1396146674501828646) (lf 12765570287405265141786) (lf 3547567)) (node (lf 120407194820747) (lf 139100906021037) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 1368103) (lf 58829174317131) (lf 1666395641519816786) (lf 113260167282716))) (node (node (node (lf 918828892453732493) (lf 128655343566906) (lf 918828892453732493) (lf 918828892453732493)) (lf 7583703057) (lf 1745045) (lf 3375385)) (node (lf 47830836371463) (lf 31339772813337) (lf 1679517) (lf 3359063)) (node (lf 52228882915351) (lf 1441222253529661472) (lf 1630362445917470794) (lf 3408255)) (node (lf 7046766631) (lf 981897982156300426) (lf 68727329415253) (lf 113260301500446)))) (node (node (node (node (lf 1105927) (lf 14631067738) (lf 1105927) (lf 1105927)) (lf 10994736873683535806474) (lf 13893189774) (lf 66528306077785)) (node (node (lf 1187857) (lf 131955220676686) (lf 1187857) (lf 1187857)) (lf 133603213615283) (lf 48934106603545) (lf 3326247)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 133056343859362) (lf 3424615)) (node (lf 2214830097) (lf 118211393167559) (lf 110016382146554406048989228) (lf 131951059927056))) (node (node (node (lf 22541666230281) (lf 13825851470) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 63227757748243) (lf 1711438235534458940)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 14564368537) (lf 3440955)) (node (lf 32437673615379) (lf 4094124077) (lf 128108608413863) (lf 3408241)) (node (lf 1400995) (lf 7047028807) (lf 7584194609) (lf 126454038577176))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 11879702695) (lf 1744981) (lf 3293443)) (node (node (lf 954862087519248530) (lf 136355146301546) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416639155) (lf 1794261) (lf 3293509)) (node (lf 8043492070650799079562) (lf 1532079) (lf 132506789404841) (lf 3449251)) (node (lf 10846928731713944436742) (lf 58829979607051) (lf 134706483716307) (lf 126454307012636))) (node (node (node (lf 43432789811215) (lf 138550948364346) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849681) (lf 47834326425623) (lf 3490077)) (node (lf 118207768879251) (lf 66524279136297) (lf 1135026967093543068) (lf 3490135)) (node (lf 10551960965571011592206) (lf 614467) (lf 130307900334283) (lf 3539327)) (node (lf 7046897705) (lf 7315497035) (lf 112434528969722038816768052) (lf 126454441230366)))) (node (node (node (node (lf 4764852231) (lf 15704809578) (lf 4764852231) (lf 4764852231)) (lf 129205167055019) (lf 7583948873) (lf 13872528070709319761976)) (node (node (lf 720655664502898824) (lf 119861129461846) (lf 720655664502898824) (lf 720655664502898824)) (lf 133603213598867) (lf 66526426767385) (lf 3309867)) (node (lf 7969822186296669536392) (lf 32439015923739) (lf 893029) (lf 3211625)) (node (lf 10805829785) (lf 118210990497927) (lf 132507057873101) (lf 85772107743256))) (node (node (node (lf 900812294652502150) (lf 15436464230) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234829) (lf 102158438020455122562727954) (lf 25636634718)) (node (node (lf 12013723795) (lf 15704342629) (lf 12013723795) (lf 12013723795)) (lf 16443154581) (lf 16711884953) (lf 3277117)) (node (lf 50031738740763) (lf 68723570860085) (lf 127558852591782) (lf 3391859)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 16175169768) (lf 136349643374616))) (node (node (node (lf 13624500363) (lf 136351656640566) (lf 13624500363) (lf 13624500363)) (lf 11745452175) (lf 5973385237) (lf 3482023)) (node (node (lf 30238650343447) (lf 138554572243056) (lf 30238650343447) (lf 30238650343447)) (lf 12416639127) (lf 16980336853) (lf 3244363)) (node (lf 10478020867438799962132) (lf 1433759) (lf 136905372803241) (lf 3375485)) (node (lf 127004935774343) (lf 113813212455051) (lf 134156727763122) (lf 136349911810076))) (node (node (node (lf 87420906365067) (lf 827459) (lf 87420906365067) (lf 87420906365067)) (lf 1466419) (lf 12617996332616565440534) (lf 3440927)) (node (lf 118208171532435) (lf 8120639529) (lf 6376054863) (lf 3391835)) (node (lf 10805829783) (lf 11953940565911115726914) (lf 129758144512170) (lf 9663963152)) (node (lf 11342766217) (lf 1679563) (lf 136905641320661) (lf 136350046027806))))) (node (node (node (node (node (lf 1138823) (lf 12215148598) (lf 1138823) (lf 1138823)) (lf 12416524425) (lf 1695823) (lf 139104933028053)) (node (node (lf 113811198713999) (lf 16643981379) (lf 113811198713999) (lf 113811198713999)) (lf 63225878470707) (lf 972895731106496662) (lf 3227941)) (node (lf 6715326495144419672198) (lf 136901614297257) (lf 1859683) (lf 3318163)) (node (lf 18144022470681) (lf 1630279) (lf 68727060930667) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 16643981347) (lf 13355786375) (lf 13355786375)) (lf 8633859947400709554314) (lf 1513271052548505616) (lf 136904768684216)) (node (node (lf 1204243) (lf 133055269191766) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 14564384969) (lf 3359031)) (node (lf 32437673631771) (lf 12685107379) (lf 56631493189671) (lf 3391851)) (node (lf 10805780625) (lf 127008023044231) (lf 139104396091565) (lf 100065759117336))) (node (node (node (lf 5033287691) (lf 16912859260) (lf 5033287691) (lf 5033287691)) (lf 11879686285) (lf 133604958691475) (lf 1056889)) (node (node (lf 7748434236364146507923) (lf 128658296356966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772698647) (lf 1558297154224275482) (lf 3473729)) (node (lf 120407060603027) (lf 8389107757) (lf 66527500754985) (lf 3178869)) (node (lf 1482921) (lf 1044953874296258696) (lf 1990771) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 119859250413626) (lf 95118293082253) (lf 95118293082253)) (lf 7583703085) (lf 1777877) (lf 3244303)) (node (lf 47830836371475) (lf 828762948696850582) (lf 2072789) (lf 3162451)) (node (lf 18144022454295) (lf 1441184869865881632) (lf 1117024664621220008) (lf 3539325)) (node (lf 1384489) (lf 129206509461643) (lf 68727597867123) (lf 100066161770526)))) (node (node (node (node (lf 1335435) (lf 14362001443) (lf 1335435) (lf 1335435)) (lf 58827831877675) (lf 12322848423038629232654) (lf 1135041812513849524)) (node (node (lf 113811198697607) (lf 13825253454) (lf 113811198697607) (lf 113811198697607)) (lf 92487031301390908245950482) (lf 118211594469526) (lf 3162407)) (node (lf 31337759301653) (lf 833265998702641304) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 2214846489) (lf 47834057990151) (lf 68726792478765) (lf 9664503824))) (node (node (node (lf 11208417415) (lf 12215238710) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 63228026200147) (lf 1711438235534524524)) (node (node (lf 5570224147) (lf 126458467762266) (lf 5570224147) (lf 5570224147)) (lf 4094074901) (lf 119311441666201) (lf 3211577)) (node (lf 32437539397643) (lf 846779546229620890) (lf 1612345298024710182) (lf 3342701)) (node (lf 417827) (lf 1646665) (lf 1974385) (lf 117657945423896))) (node (node (node (lf 10403029131) (lf 117659958689846) (lf 10403029131) (lf 10403029131)) (lf 97318524510375) (lf 133605361344659) (lf 3195139)) (node (node (lf 10182981059645284720658) (lf 138553901154406) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1396146674501828630) (lf 14698569931) (lf 3178821)) (node (lf 120409073868947) (lf 1135011022429913244) (lf 108807751488355205353373736) (lf 3375481)) (node (lf 30239321546759) (lf 58829979639883) (lf 1666395641519816754) (lf 117658213859356))) (node (node (node (lf 1171471) (lf 131953878499386) (lf 1171471) (lf 1171471)) (lf 11216124826914660876304) (lf 1761367) (lf 3244315)) (node (lf 47832447049751) (lf 3825655849) (lf 2072733) (lf 3408215)) (node (lf 10551960966121102983190) (lf 1441222253261226016) (lf 1630362445917470762) (lf 3441023)) (node (lf 3825606697) (lf 1053962173263995018) (lf 68727329415221) (lf 117658348077086)))) (node (node (node (node (lf 1006706695) (lf 15435874339) (lf 1006706695) (lf 1006706695)) (lf 129204361732267) (lf 13893157006) (lf 13872528070710125199448)) (node (node (lf 26939175854093) (lf 133054732320846) (lf 26939175854093) (lf 26939175854093)) (lf 133602810945683) (lf 66526426882121) (lf 3424553)) (node (lf 101715631349911) (lf 33539064487979) (lf 133056612294818) (lf 3457383)) (node (lf 2214797329) (lf 127007486189767) (lf 110016824868412175078228012) (lf 133050571571216))) (node (node (node (lf 110511187435657) (lf 14362722390) (lf 110511187435657) (lf 110511187435657)) (lf 3288702989) (lf 63228026183699) (lf 16980549869)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 136903762026649) (lf 3473723)) (node (lf 50029859659795) (lf 4094124061) (lf 127558852821190) (lf 3457393)) (node (lf 1466531) (lf 729161) (lf 7584161841) (lf 128653061865496))) (node (node (node (lf 13624270987) (lf 128655075131446) (lf 13624270987) (lf 13624270987)) (lf 97318524477583) (lf 5973385299) (lf 3326211)) (node (node (lf 1237015) (lf 138554169589866) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 1794253) (lf 3342661)) (node (lf 8043618172539944263826) (lf 1532063) (lf 136904835915977) (lf 3539321)) (node (lf 10847144904496058220550) (lf 99739700883462732043010058) (lf 134706483716275) (lf 128653330300956))) (node (node (node (lf 43432789794827) (lf 13825065027) (lf 43432789794827) (lf 43432789794827)) (lf 132503030833297) (lf 12617996333166656897094) (lf 3522845)) (node (lf 118208171548823) (lf 66524279136281) (lf 6376087639) (lf 3539287)) (node (lf 88521357615247) (lf 680003) (lf 130307900137643) (lf 83572547584016)) (node (lf 89464347826477860678582280) (lf 5167996941) (lf 112434676543674628493180980) (lf 128653464518686)))) (node (node (node (node (lf 2617434119) (lf 16107044899) (lf 2617434119) (lf 2617434119)) (lf 129204361715851) (lf 7583948817) (lf 136905641238713)) (node (node (lf 792713258540826760) (lf 14362124374) (lf 792713258540826760) (lf 792713258540826760)) (lf 6863008549520194945170) (lf 12691900403601361141784) (lf 3211569)) (node (lf 7969822190145161576584) (lf 1414163272303001642) (lf 958565) (lf 3228009)) (node (lf 10805829777) (lf 127007083520135) (lf 132507057873069) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 15704899690) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 120410953392339) (lf 8658067577)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 9002857885867424759956) (lf 136903761928345) (lf 3350935)) (node (lf 50031738707987) (lf 68723570860061) (lf 127008761233574) (lf 3424627)) (node (lf 1384611) (lf 13490512009) (lf 132506990739632) (lf 138548666662936))) (node (node (node (lf 7453250302387237781643) (lf 138550679928886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11745419407) (lf 7852433429) (lf 3514795)) (node (node (lf 47830836387863) (lf 136355683172466) (lf 47830836387863) (lf 47830836387863)) (lf 12282388647) (lf 14698586269) (lf 3457359)) (node (lf 10478020867438799962124) (lf 102266796621982) (lf 132506789159081) (lf 3391869)) (node (lf 127005875364007) (lf 129207314784459) (lf 1099011914909499570) (lf 138548935098396))) (node (node (node (lf 113809185431691) (lf 15435874371) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 119311441748167) (lf 3490079)) (node (lf 118209782145171) (lf 8120639513) (lf 6376054815) (lf 3440987)) (node (lf 10805829775) (lf 1679561) (lf 129758144315562) (lf 10939924496)) (node (lf 15637749927) (lf 15906480331) (lf 136905641320629) (lf 138549069316126))))) (node (node (node (node (node (lf 1204359) (lf 12482723875) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 5302214727) (lf 139104933028021)) (node (node (lf 113810124955787) (lf 16912449603) (lf 113810124955787) (lf 113810124955787)) (lf 63225610002451) (lf 118761685926038) (lf 3260709)) (node (lf 7896026202252887867526) (lf 136901614297241) (lf 63229100089443) (lf 3514795)) (node (lf 18144022470673) (lf 56630151028807) (lf 62129722712141) (lf 113259361976336))) (node (node (node (lf 10134610055) (lf 16644333688) (lf 10134610055) (lf 10134610055)) (lf 8633913990596238000266) (lf 1728595) (lf 1121530463204868280)) (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 4094107701) (lf 16711885015) (lf 3424567)) (node (lf 50029859676187) (lf 103916399648939) (lf 1612345848116297798) (lf 3457387)) (node (lf 725166411895472272) (lf 963883583378350214) (lf 1080994218401956012) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 133605361377491) (lf 1056881)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 30239992635415) (lf 1558297154224209946) (lf 3506497)) (node (lf 120407060603019) (lf 8389107741) (lf 66528037642313) (lf 3277173)) (node (lf 1482925) (lf 1663051) (lf 64329148555347) (lf 102265050841116))) (node (node (node (lf 112710479126669) (lf 12483076154) (lf 112710479126669) (lf 112710479126669)) (lf 3288670225) (lf 16443449557) (lf 3227925)) (node (lf 47832446984211) (lf 1515577) (lf 1745053) (lf 3277139)) (node (lf 52229017165847) (lf 1441222253529727024) (lf 1925227) (lf 3359103)) (node (lf 3288670247) (lf 129207314768011) (lf 66528306159701) (lf 102265185058846)))) (node (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 58827831861259) (lf 13893189830) (lf 1135043461982617780)) (node (node (lf 113811198828687) (lf 126457662455886) (lf 113811198828687) (lf 113811198828687)) (lf 92487031319405306755432466) (lf 1777753) (lf 3211559)) (node (lf 48929945346069) (lf 1116994424628740248) (lf 133606435250403) (lf 3359079)) (node (lf 2214846481) (lf 56630151012359) (lf 68727060930637) (lf 126453501706256))) (node (node (node (lf 13355901063) (lf 12483674170) (lf 13355901063) (lf 13355901063)) (lf 3020251149) (lf 63228026216531) (lf 14020102025498824900668)) (node (node (lf 3422773267) (lf 128657491050586) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 136903762043033) (lf 3359035)) (node (lf 50029725442059) (lf 1548349) (lf 128108608643271) (lf 3285391)) (node (lf 811043) (lf 598087) (lf 7584194665) (lf 119856968712216))) (node (node (node (lf 11476770955) (lf 119858981978166) (lf 11476770955) (lf 11476770955)) (lf 11879702699) (lf 981902380739747986) (lf 3227907)) (node (node (lf 86321931657363) (lf 131957099724906) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501730326) (lf 14698504347) (lf 3195205)) (node (lf 120409073868939) (lf 1135011022429847708) (lf 136905372803303) (lf 3408249)) (node (lf 56628540153895) (lf 50033081278475) (lf 1666395641519685682) (lf 119857237147676))) (node (node (node (lf 17043571204107) (lf 133053390143546) (lf 17043571204107) (lf 17043571204107)) (lf 132503030849709) (lf 48934106587207) (lf 3375389)) (node (lf 47832446984199) (lf 3825655833) (lf 16980287645) (lf 3424599)) (node (lf 10551960966121102983182) (lf 11806492700915523780640) (lf 1630362445917274154) (lf 3473791)) (node (lf 3288670217) (lf 1679437) (lf 68727597867093) (lf 119857371365406)))) (node (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 129205167038635) (lf 113813011087502) (lf 13872528070710125199416)) (node (node (lf 88520417992841) (lf 136353267253326) (lf 88520417992841) (lf 88520417992841)) (lf 133603213631667) (lf 66526426882073) (lf 3162411)) (node (lf 101715631349897) (lf 33539064487963) (lf 827491) (lf 3506535)) (node (lf 88521357631633) (lf 113812943986823) (lf 110016824881924623227781164) (lf 136349106503696))) (node (node (node (lf 756688309946753158) (lf 14631157850) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315267629) (lf 102157552558725185994768402) (lf 139104597409980)) (node (node (lf 14161191059) (lf 138553095848026) (lf 14161191059) (lf 14161191059)) (lf 12685090997) (lf 16711885001) (lf 3506491)) (node (lf 32437673615371) (lf 8389107771) (lf 127558852821158) (lf 3482023)) (node (lf 1859747) (lf 860233) (lf 13577380161132188991536) (lf 131951596797976))) (node (node (node (lf 11476885643) (lf 131953610063926) (lf 11476885643) (lf 11476885643)) (lf 11879702671) (lf 7852433491) (lf 3350935)) (node (node (lf 17044108140563) (lf 133057014022256) (lf 17044108140563) (lf 17044108140563)) (lf 101717107957911) (lf 2072795) (lf 3162439)) (node (lf 8043618172539944263818) (lf 1499311) (lf 136904835915945) (lf 3187075)) (node (lf 127005338443943) (lf 120410416455883) (lf 134156727894226) (lf 131951865233436))) (node (node (node (lf 43432789794823) (lf 14362001475) (lf 43432789794823) (lf 43432789794823)) (lf 797232803100295312) (lf 12617996333166656897046) (lf 3359007)) (node (lf 118207768879239) (lf 3825639449) (lf 6376087631) (lf 3178841)) (node (lf 10805829787) (lf 811075) (lf 129207851638955) (lf 85771570872336)) (node (lf 11879653543) (lf 893005) (lf 112434676557187076642734132) (lf 131951999451166)))) (node (node (node (node (lf 4765048839) (lf 16107462768) (lf 4765048839) (lf 4765048839)) (lf 129205167022219) (lf 7583932433) (lf 136905574121688)) (node (node (lf 792721505079378060) (lf 126458199326806) (lf 792721505079378060) (lf 792721505079378060)) (lf 1482805) (lf 14564384981) (lf 3162419)) (node (lf 1269787) (lf 1414163272303001626) (lf 1892455) (lf 3309929)) (node (lf 88521223381137) (lf 127008023109831) (lf 139104127639757) (lf 10200834072))) (node (node (node (lf 1006739467) (lf 16107552880) (lf 1006739467) (lf 1006739467)) (lf 12684992683) (lf 133605092925651) (lf 8658067569)) (node (node (lf 12013756563) (lf 16241279077) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 9150562459341049888920) (lf 3375425)) (node (lf 50031738707979) (lf 4094074909) (lf 1908841) (lf 3473779)) (node (lf 1417379) (lf 15638143177) (lf 16175169712) (lf 86871887822876))) (node (node (node (lf 9887797121270329483274) (lf 12482797626) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 792729753094504590) (lf 14564368595) (lf 3547567)) (node (node (lf 47830433718279) (lf 138554706460786) (lf 47830433718279) (lf 47830433718279)) (lf 12282388631) (lf 16980336845) (lf 3490127)) (node (lf 10805813403) (lf 4094107697) (lf 136904835670185) (lf 3416479)) (node (lf 127005338427527) (lf 129206375243915) (lf 1099011914909499570) (lf 10603487262))) (node (node (node (lf 113809185431687) (lf 15704342595) (lf 113809185431687) (lf 113809185431687)) (lf 63225610018867) (lf 119311441748119) (lf 3522847)) (node (lf 118208171532423) (lf 66524279021593) (lf 6375989279) (lf 3473755)) (node (lf 10671546511) (lf 1745097) (lf 1062978719843958954) (lf 11678122000)) (node (lf 12416589993) (lf 1941709) (lf 139104664576213) (lf 1425443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfa471c4470905 0xddc29348e584d6 0x6bc29448e786e2 0x1da438748e98352) (w 0x23ae3b486768e1f 0x23be0b688ed8d7e 0x1afa478c0530825 0x4ec0b648f38ed2)) (q (w 0x23de029809091eb 0x1b2247cc0850825 0x23ee1b686c98cbe 0x19f41b6865d0d8d) (w 0x1d463a987508d8f 0x9c20a48fd8d86 0x2406135836c91ff 0xe0a481c50f0a69))) (q (q (w 0x150430a44ad895a 0x19843b3863a920b 0x24263b4874c920f 0x1d32485c7690ecd) (w 0x1da4357490d8e1e 0x1b4c38286888d5f 0x1c52487c37b0376 0x244e29689118cb6)) (q (w 0x18ec485c90b0e99 0x1a9248bc905122b 0x120420749099212 0x246e1c2840e9233) (w 0x159248ec39f081d 0x15420a491f83fa 0x248e1ec84129243 0x197c33f49258706)))) (q (q (q (w 0x24a603f8414924f 0x1654342874b0e51 0x24ae2e985788b2b 0x18ea496c0290829) (w 0x197c3b9492f8ee2 0x1f5a33fc67f0c76 0xcd43e74931866a 0x20c20a493386d2)) (q (w 0x24de07b848a926b 0x4249cc13b02dd 0x1a7a49dc1b50536 0x6ec14686810eae) (w 0x1a7e17882ca851b 0x183a49ec33706cd 0xcec317493f8572 0xa7219dc63d0be2))) (q (q (w 0x90431b49418562 0x1abc35f4943847e 0x251e2cc85ba928b 0x198e331874b0ccd) (w 0x176a333c4af0c49 0x16642bc49498bf2 0xdac47681709297 0x253e25c8502929b)) (q (w 0x187a4a8c4bb0a05 0x203c00849538ab2 0x255e330875a92ab 0x189a36ec7370db9) (w 0x1c1c36f49598976 0x196632c86a68dbf 0x1b02353c9570ced 0xdac4adc75d0ebe))))) (q (q (q (q (w 0x257e27a87ee92bb 0x25860a281470021 0x1ada4b1c7690df1 0x1d7c35849658cba) (w 0x1c024b3c6790d63 0x204c008496592ca 0x25a64b1875a9027 0x1b524b5c82b0021)) (q (w 0x1db431d496d8cae 0x25c6274838292df 0x140c4b9c4b90966 0x13a4272838292eb) (w 0x12b625184ac92ef 0x25e627b84fb1135 0x5560ab800b02a9 0x55e3fe84fd1151))) (q (q (w 0x25ee3f584fd1111 0x25ec27f84fb0fd9 0x1a963b486a492f7 0x1afa4bec8fd0c31) (w 0x2606167897f8d4a 0xb3c354c65d0d51 0x1d4c37749838cfa 0x11e44c2c67b0ddf)) (q (w 0x1bae3b486ea930f 0x196433d49898e9a 0x201640280109317 0x229a4c6c7370edd) (w 0xe0a4c7c84d05e2 0x14b43f9499189be 0x26563af875c9327 0x188a32ec65d0cf9)))) (q (q (q (w 0x1d643414997895e 0x2172356c1bb0d5a 0x1944350499992ea 0x722328c687051e) (w 0x1b341bd480f901e 0x20ae41581c89337 0x195e0dd86570d15 0x211a345c5f90c45)) (q (w 0x86c2be499d86aa 0x16562ca81ba933f 0x15ea4d0c5f90bb1 0x1d7c37d49a38a1e) (w 0x13144d3c6ed134b 0x26ae31e87fc9353 0x25da4d6c6450ff5 0x26c631289af8ab2))) (q (q (w 0x10524d9c39f0829 0x191445349b58726 0x26e62fc861e936f 0x26ee451854f113d) (w 0x1bc24dec5a30b7d 0x3cc08d49bf9222 0x1f8c27e88349383 0x103c02a80909387)) (q (w 0xfec1c149c5882a 0x5c24e4c40f138f 0x13fc3f14987930e 0x257c3f649cb9066) (w 0x13f427c889a92bf 0x10bc456495f92be 0xcdc19a87dc939b 0xdac4798766939f)))))) (q (q (q (q (q (w 0x274e1a389d18c76 0x275643483350fa5 0x275e3ec833510dd 0x27663e183471089) (w 0x276e3fd84f91169 0x225a4eec5410a55 0x229a4efc7fb09fe 0x5c24f0c7fb09fa)) (q (w 0x1ab418046c78d8e 0x200400843019182 0x202e40580108d5b 0x1fe44f1c5070fe9) (w 0x279e220848693cb 0x27a60fb81fd0b81 0x19f43b8c7070ee1 0x27ae33f81708cfb))) (q (q (w 0x1cd24f6c3bf0b81 0x9242be465b8cb6 0x1da43914249847e 0x1cd61d184148e47) (w 0xc3a4f7c53f0b81 0x1cf2187c311038a 0x1cf635983118ea6 0x16fa4f8c7690e71)) (q (w 0x160c2de49f38b06 0x27de1d0841493eb 0xda24fcc1ff04ed 0x1d6a4fdc63112b6) (w 0x27fe2b589fd8e46 0x186a39cc9570e71 0x3ec00849578e9a 0xbc20a40ff81fe)))) (q (q (q (w 0x280e4ca874e9403 0xc7a502c6170c5a 0x28261b48a07928a 0x1a04505c7570c91) (w 0x1fea506c1bb0006 0x1d7c39d4a0f8bca 0x284613085be8e77 0x234a509c5830b75)) (q (w 0x283c3fe4a1585e2 0x192c3248002941f 0x192e1f184128c93 0x173a399c9950e65) (w 0xbc43dd4a178bca 0x25141904a1985de 0x286e31c833706d2 0x1e7250ec2f11059))) (q (q (w 0x197c35c4a1f85ea 0x144e0db85128cbf 0x1602510c6af0eb5 0x18ba02cc05700b2) (w 0xf842094a238b06 0x14c02a8580944b 0x28a6178836c944f 0x186a4abc54112ad)) (q (w 0x16642bd4a2b8a82 0x18e419a8a08945b 0x28be14285d09413 0x103a4c8c4db1321) (w 0x25fc1664a318726 0x1cdc3934a3386d2 0x28de142831e946b 0xc72392c75f0e49))))) (q (q (q (q (w 0x15442dd4a398cbe 0x14e60e585389477 0x1b9251ec2610b81 0x1862372c6cd0eae) (w 0x179444c4a3f8bc6 0x22c04786ac9483 0x29161f084d09487 0x186a480c6391201)) (q (w 0x239441f4a47892e 0x28ae31c8a2a9493 0x140a525c5850c65 0x127c1c14a4d82fa) (w 0x293e24684870726 0x1294528c3930915 0x2956230838294a7 0x134252bca53149e))) (q (q (w 0x1d4c3894a59888e 0x29761c9838294b7 0x123252fc4d50705 0xe0a530c02d0062) (w 0x23c2094a6388ca 0x299e1dc848694cb 0x80c2b14a698752 0xe0a535c5bb0b7e)) (q (w 0xe0a536c49f094a 0xee41c14a6f896e 0x1216536848494e3 0x1212508c5831421) (w 0x1832242c3fb099a 0x29ce30f86250572 0x104a53ac4d314bd 0x125c30c4a7782fa)))) (q (q (q (w 0x29ee0bd850294f3 0x158253ec2b10619 0x29fe30f8623040e 0x27fe31c89ff0c65) (w 0x42208c0830821 0x129c28147a18f42 0x2a0e3ad86329503 0x282c36646618cc2)) (q (w 0x2832366c37b0006 0x22d213ec27d0506 0x42505c89709ee 0x13dc42541bd837a) (w 0x13dc3d74a85909e 0x13d44444a878f56 0x1e1a4bcc9791116 0x20d2544c78909f6))) (q (q (w 0x224a545c83309f6 0xc7a546c8a309f6 0x13d441b4a8f8cbe 0x13d43d74a91906a) (w 0xbbc3d14a938f5a 0x18e45254a95905a 0x2a662238486952f 0x175a49bc4ad126d)) (q (w 0x2a762218a9b88d2 0x20cc54fc3e1081d 0xe14287883b0716 0x157c255861e9543) (w 0x187c10386229547 0x299e533848c954b 0x2a9e166897f06d9 0x2aa64168843143a))))))) (q (q (q (q (q (q (w 0x243a328c6510375 0xbec22e83f90476 0x574318863305f2 0x19bc3ad836902b6) (w 0xfec26843f98d7e 0x13f406e816c9557 0x2abe3af8678955b 0x2ac631d890b0c31)) (q (w 0x26943b54ab38bca 0x2ade31d84c3156b 0x2ae61e483cf0d99 0x6241a3812707f1) (w 0x143c2eb43f98c8a 0x2af625384869577 0x2afe166898b02e1 0x2b06320834706d1))) (q (q (w 0x25f6322897d06d1 0x1be2561c3ff0b51 0x2b1e2618ac58cc2 0xea564c5850ad5) (w 0x814565c025077a 0x2b3e2a785c0959b 0x23d4557caaf0df5 0x1b32568c13b098e)) (q (w 0xe0a366c4310852 0x27ba259c4b90966 0xdb430d89ef84c2 0x12c45374ad385fa) (w 0xf3409384c694df 0x16ec1238ac295ab 0x1c1c4974ac38b82 0x1cdc37f4ad78e02)))) (q (q (q (w 0x1c9e2b884c30e4e 0x4940b64ad9879a 0x2b761cf848c95b7 0x2b7e20a80291389) (w 0x19f631d867d02dd 0x1c042e587070e81 0x1e8c17e861a95c3 0x2b962cf857895c7)) (q (w 0x9a42db4ae787b2 0x9ec2ed4ae98a92 0x1aa635486f295d7 0xb32575c5e315d5) (w 0x16644224aed9316 0x2bc62ce81c895df 0x188c5528a7f0562 0x18f4577883e95e7))) (q (q (w 0x26140b84aef8c86 0x154c29b4af588ee 0x1bca57cc1d915ef 0x11e43b8c63b0ee2) (w 0x2bf633f88f495f7 0x1daa57fc76b0c75 0x18ec3aec75d0ebe 0xdea581c62d1603)) (q (w 0x1d6c31746d58daa 0x2bda583c769160b 0x76e0e485ab03b6 0x1c5257bc0870825) (w 0x149c4c6c63b131a 0x2c2e41f85411613 0x1e8a586c2df149d 0x2c342ed4b0f81f2))))) (q (q (q (q (w 0x29fa586c38108d2 0x188a578caa515e2 0xa4c5784b119282 0x121c05d8af19622) (w 0x2c4e2fd84a10bb6 0x1504293890d0c35 0x18ca58ac83b107e 0x287455f4b1792b6)) (q (w 0x140c209818300da 0x35441687e309f2 0x293c05d801115ee 0x11a42ed827b14da) (w 0x20045868b131086 0x20ba57bc8370702 0xeac2074b0d866e 0x29b42414af795ee))) (q (q (w 0x12c45794b138702 0x20042fd85db15e7 0x1bce38386f29633 0x198258dc0ed15f5) (w 0x18ec4178767066e 0x18ca330c7e306aa 0x24ea3aec63b0eba 0x19844224b1d843e)) (q (w 0x2c6c50e8b150b32 0x20b423485d70a0a 0x20cc1c584f70b06 0xcdc5834b1f9076) (w 0xd44417863b0ece 0x160c2f185ff108a 0x2c1e41b883309ee 0x20ea590c76f0c75)))) (q (q (q (w 0xcdc5474b0b9616 0x18ec3f187730276 0x16644228a8f86b2 0x9ec14b882f1616) (w 0x2c1c2eb85db0a0a 0x210c1c584f7163e 0xea458988351632 0x20ec41b8af71066)) (q (w 0x2c8e0d28502960f 0x2c96247841d0efe 0x1c4c29386130c59 0x1db43b487530eb6) (w 0x2114593c63b0ece 0x1414592883f0b32 0x125c3d184690bae 0xe2c27b8583160e))) (q (q (w 0x2c4c41a8b191086 0x20dc57b88330752 0x66c2814af79076 0x2c4e32f8772960f) (w 0x18ca58cc63b0646 0x20bc19e831f1442 0x9ec05f8011029e 0x20044b087c3023e)) (q (w 0x136c23488450bb6 0x25862c18af709a2 0xea405d83e50021 0x20fa510c483090e) (w 0xd543f14af7922e 0x2ca62b98a9a964b 0x1b24560496192c2 0x1aae36586aa9657)))))) (q (q (q (q (q (w 0x2cb631d82cd0ee6 0x1f0a597c0e105ea 0xbc2434b31867a 0xe045368b338906) (w 0xa5c547882e966b 0x2a3e23485db04f6 0x258441b8b351522 0x104c015840e966f)) (q (w 0x2c7c57988429673 0x2cdc23485db1672 0x20dc59a88351002 0xc1c3114b1f92c2) (w 0x2bc45938842966f 0x141459c88330716 0x200423485d70bb6 0x2cd441a80070b06))) (q (q (w 0x2a3c247883b12c2 0x258459a8a91163e 0xd545864961906e 0x25dc4224a8f8fc6) (w 0x2586594896115e3 0x258258fc33d063d 0x143c54d496189a6 0x143c579496192c2)) (q (w 0x210c2fd85d70bb6 0x2586400896115de 0x2bbe59983a90905 0x120a579c0830fc5) (w 0x2ce41d54b27891e 0x2c741104b29881e 0x129c53f4b3580a6 0x1e8c06e8afa9677)))) (q (q (q (w 0x29fc59ec48f0976 0x2d061ff8382967f 0x3b40b6496192c2 0x2d1620e877e9687) (w 0x29525a3c1a50f45 0x149a4b0c96107fe 0xb4c3114b498a82 0x14dc0fc86249697)) (q (w 0xb4c2ec4b4d8aae 0x155c0ec8536969f 0x17f414885d896a3 0x2d56230844e96a7) (w 0x18b2368c6d106f5 0xc41d34b578e66 0x14f25acc5350a6e 0x247c29e4b5b8746))) (q (q (w 0x153c30f491f8a6a 0xe8c496853c96bb 0x24b61e38b288747 0x15f25afc9d906d1) (w 0x27ac3f14b6191e2 0x2d9627c89ea96c7 0x13540c187e3106e 0x104c281806d02fa)) (q (w 0x121c57780d507b2 0xc8a5b3c383094e 0x2bc2191c82f0276 0xf645944b698c7e) (w 0x2cfa5b6c38316d7 0x16bc31686610bc6 0xfec2bc85050a4e 0x1d9c3b4875b0716))))) (q (q (q (q (w 0x18ec3b687530e26 0x258441f8b691076 0x2dbe1aa882e967f 0x21125b8c4d5106d) (w 0x178c3184b7389d2 0x2a2c59f838296eb 0x2d9c41a8b6d1066 0xe0c5b9883f16d2)) (q (w 0x2d9e06e87a2967f 0xdea5b4c13b098d 0xbf43d146d38da6 0x123c2548b1516ef) (w 0x20043f180ff090e 0x18ea07fc83f0c86 0x3fc5b88b1589f2 0x149c38a87370ede))) (q (q (w 0x104c282838500a6 0xf642bc857d081e 0x20ec41f85410c86 0x2c54485861a80a7) (w 0x14142eb40ff85ea 0x241429385e31217 0x1da43a9874d0e26 0x150432187670eda)) (q (w 0x178415a860e96f3 0x2de431d4b7b8bae 0x20ec41f88430c86 0xdec4b6869296f3) (w 0x14a42f782ff03a6 0x1d3438989050c36 0x1d9c3b687690ea6 0x20c43f180ff162a)))) (q (q (q (w 0x150432188390ffe 0x18a45bd85051086 0x1c4e48a861a81ff 0x404416876785ea) (w 0xe1c1c7848d01fe 0x190c27b8b79070a 0x20ec41f88430a82 0x123c25487a316e2)) (q (w 0x2584029883315de 0x2cfc421838307de 0x20cc1c58b0880a7 0x150432184f516da) (w 0x141441d883f1086 0x20d459f862916f6 0x14e1c18b7100a6 0x3fe17e819106d1))) (q (q (w 0x2bc23b6c9150c29 0x17f42ed405380a6 0x8f40e48b35120b 0x2ce42dd85bf0ab6) (w 0x25b61ec857d0826 0x149c29681eb0a99 0x2bc62538aee83d7 0xca41ef823d0441)) (q (w 0x2c562f085790af6 0x1cdc3b786410c75 0x2c5428285270e2a 0x14fc57888350716) (w 0x20cc27b85bb0b7e 0x20ec4b0880112da 0x29aa38ac0530706 0x1c5638a805312c2)))))))) (q (q (q (q (q (q (q (w 0x9242dd855b0391 0x176c31b83fb0566 0x1c544228a6b0bf2 0x14c1c189611002) (w 0x1cde11e85be8e2b 0x2aac19580570442 0xcae1ee857d1002 0x20da372c6e506f5)) (q (w 0xe0c02987150656 0x2d84008405392c2 0x2ccc57780bb1442 0xcae40084a1090e) (w 0x20bc38ac3511059 0x25b625a86228edf 0x149c58ac53f0b75 0x1c063838700966b))) (q (q (w 0xf1c18f8965098d 0x72441782490262 0xacc1928aa50f86 0x18dc23284ef065e) (w 0x2cfe13d85fb1002 0x3b4093867702d9 0x66c35f87e30ed2 0x9840c1830d06da)) (q (w 0x139c2df85030f86 0x2114320882d05ce 0x188c1588b3f05a6 0x2a445378a7f154a) (w 0x2584260832b106a 0x14c2fd85db0702 0x19de0a784d08657 0xb6c51080111622)))) (q (q (q (w 0x121c59986230176 0x2d2c58842db8942 0x134419480bf08ca 0x2c9441747698afa) (w 0x187c29f8b089443 0xe2c545864108ca 0x20d43b483e11066 0xb6e41d880105b6)) (q (w 0x21123b4cb130c75 0xcac41b84db05b6 0x175c28285db12c2 0x15f216dc0530bf6) (w 0x23cc37c432b8e6e 0x1be607682cc89b7 0x14a39bcaf71075 0xca419148f388d2))) (q (q (w 0xc72191c27b0416 0xca4191882f151e 0x2882191c27b0416 0x1f0a510c1270262) (w 0xf1c2638a2109ce 0x1ae437d83230afa 0x1dcc3b586cb0ebe 0x23cc02985db0c76)) (q (w 0x1da418f432392c2 0x1f0c4178a210d73 0x18dc277832f064a 0x14c4b08323108a) (w 0xc8e47985db04f6 0x8841ac81c70539 0xca402b80bf02a2 0xf8426e857d09a2))))) (q (q (q (q (w 0xc8c269883682a3 0x127c577432380a6 0x282237dca8b064b 0x1e8c3e18a210322) (w 0x3d44178a1d09ce 0x1f8c527835506b2 0x54441b8a9109f2 0x176c13d83230df6)) (q (w 0xe044b0880111e6 0x54616d884300a6 0x15ec2bc805b07d5 0x20ec5a4883e8647) (w 0x1dae1f28b608ed3 0x200650e82fd161d 0x2112479c3e11651 0x210c0a8863d09ca))) (q (q (w 0x140a029c05305b6 0x2ad42624151891e 0x119428142db8c76 0x15e454d89c69413) (w 0x14e4b080530a1e 0x16ea547c39f0905 0x1cc4f54ab58a9e 0x2c26039816e95ef)) (q (w 0x1f0a587ca5500a5 0x1442588c4c51442 0x6c40f04511836e 0x14560db851483c3) (w 0x88a110c1b30441 0x6cc11342238366 0x8960d98224844f 0xa720f1c1b103c5)))) (q (q (q (w 0x6d44a0429d836a 0x290e0438a429283 0x152a109c1ab0425 0x14742fa454b8a32) (w 0xf561b983d48beb 0x17da2a6c5190a99 0x14742f945f78a3a 0xa3e0d6828e8be7)) (q (w 0x74a145c1ad0515 0x146c2cb41d38352 0x164e28d85928b2f 0x10da21dc3750875) (w 0xdd421c443786ea 0x8460d582108873 0xe420eac1a903a9 0x6bc285439186e2))) (q (q (w 0x14260d785088a17 0x23d2286c1af0a19 0x6b414648f589f2 0xc064128300851b) (w 0x1b3255cc3731571 0xdf44e446cd86ea 0x274e32089d29627 0xa0edc00903b5)) (q (w 0x195400146538ca6 0x193632680028cab 0x6ea001c64f0005 0x1a0c0dd464f8d02) (w 0x1a0e34281ba8d03 0x6ea342c6870375 0x1a540fa41bb8d12 0xdee367837a83eb)))))) (q (q (q (q (q (w 0x19c231dc7730c75 0x1d4c0fa46718ebe 0x19ce383867283eb 0x1c2233ac6cb0ce9) (w 0x1d5c36b46878eae 0x1a363ab868c8d13 0x193234ac7570d2d 0x1d64340464d8eb2)) (q (w 0xdee3ac837a8d03 0xa34bc74b0e39 0x1d2c34140038e96 0x1b2e3a586d08d07) (w 0x194a342c72f0d09 0x1c1436946538e0a 0x1a4e35e86928d9f 0x4232ac6bd0ca9))) (q (q (w 0x70400841b18362 0x6de0db80108383 0x420d9c1b30021 0x6fc00841b5836a) (w 0x1af63f08010837f 0x42368c8170021 0x207c00846d39046 0x1c1641380108daf)) (q (w 0x42383c81b0021 0x240e440118efa 0x3600681c88013 0x142a007c00f0391) (w 0xddc28441c986ee 0x142e1bb850c8a13 0x14220e4c5170391 0x145c28545098a2e)))) (q (q (q (w 0x1436320893c8a17 0x2b42384c4fd1685 0x13f458d471d89f2 0x1d2e4df85268e5f) (w 0x187c4218a6b0ed1 0x11d4293848f0a7e 0x14144b786ef14b6 0x14c21389610bb2)) (q (w 0xfec2bc47539076 0x25843a985d30eaf 0x1b3a3a9c053161e 0x2112248c4950922) (w 0x1d7e4bb87598c82 0x30c419838b0ea6 0x2a4441a844f16da 0x2c3c1c0883b00a6))) (q (q (w 0x1da651082da8ea7 0x109c3b9c4eb0f86 0x104a3bec053161e 0x1f8c1ec87e19486) (w 0x205e27b84f91066 0x206e24784a915c5 0x14c22588170ef9 0x20dc3a9875f161e)) (q (w 0x210a3a9cb0f09aa 0xfec52a477d8c8a 0x143c2bc8053102f 0xc7a3a9c75312c2) (w 0x158c2e0481f8d62 0x208e2d482470386 0x4c458f482794d6 0x26fe16b8940927b))))) (q (q (q (q (w 0x29563a985110bad 0x185a568c38308d2 0x1d342db862f06be 0x2bfc483865b132a) (w 0x11845684ae39642 0x240da4ad18706 0x4ec5564b0f801a 0x6840cc87a30fc6)) (q (w 0x13ac3e14b1b8306 0x2bfc358893d163f 0x5e45b287e2967f 0x60c1ed841300da) (w 0x140c06a80bb0d5a 0x2d0e2438b3315de 0xe0427b89c91065 0xfec20949c9906e))) (q (q (w 0x13e441987e31486 0x30c213877309ee 0x2d8619a83689697 0x2d2c2ec4b6585fa) (w 0x20dc56887530a22 0x4c43e14a5594aa 0x2b025a5c4eb098a 0x1f843f14b7985fa)) (q (w 0x113c06185d88fc3 0x2dfe1ff85be96fb 0x2dea3afc75f14a9 0x243a52ac38109d2) (w 0x116c11781ed076a 0xc842db86170c2a 0x196c3a8815b02ba 0x1d8c3b086750cbe)))) (q (q (q (w 0x15042c286310eca 0x1f0c41f833d0262 0x20c441c84eb1586 0x211441e83ef0ffe) (w 0x2b442888a54845f 0xbf41b6445b8ea6 0x29562d18a6a8ec7 0x150e2a18545121d)) (q (w 0x1d6c4838b431521 0x2b4428885e1106e 0xd1c3184b438ea6 0x13ac3e18b431703) (w 0x116c2fc88450bc6 0x15aa5a1cad10ebe 0x1b340dd83d30b1a 0x74429283890d9e))) (q (q (w 0x11e421481e905d6 0x38423b8b2d05a2 0x1bcc3558297105a 0x24bc31d882f0e4a) (w 0x2a443d18b3f15fe 0x123c25384bb106a 0x20e42f0827b1686 0x20ec28887ff1062)) (q (w 0x20f441b8ad107de 0x116c2fc88450ea6 0x2cc431842eb8ebe 0x241c35f445b89d6) (w 0x1f8c56084f90a4b 0x210c1aa8351143a 0x20ba598c977108a 0xa7c2b18b31045e))))))) (q (q (q (q (q (q (w 0x25dc3e1860f038a 0x1d4c41b838109d6 0x1d7c41d88430bc6 0x8be56885030306) (w 0xa7e2138773106d 0x2c922b1c6c906d5 0xa7e41b829f09f2 0x13e4419844b0fc1)) (q (w 0x258c5a584f71522 0xa7c417845b0eb6 0x2114213883707f6 0x1f8618c856e853f) (w 0x2b4411785f9053d 0x8be3af82eb0bc6 0x1f8c30c84f91229 0x210c1a88355143a))) (q (q (w 0x1d7c2f1822f091e 0x11f44e4429f906e 0x116c3ad89071522 0xa7c4178977108a) (w 0x1d7c17585e315a2 0xd64416429f845e 0x245607087e308b7 0x24bc379847701ba)) (q (w 0x20d454887a31393 0x123c14f84a70976 0x8be1758427045e 0x190c4228a55107d) (w 0xa7e56888430c7a 0xa7e14f85f90eb1 0x1a8a175caaf02dd 0xa7c11746a38ca6)))) (q (q (q (w 0xcdc18f422f8ebe 0x18644c48476853f 0x2626092831e8ebf 0xf5c5944b25866a) (w 0x8bc26a8ad09663 0x207e40f8678845f 0x1c22568c6ab0599 0x118454d4b3f824e)) (q (w 0x176423185e09537 0x1c0451084c69687 0x1f8a5a5c3cd125e 0xd540368b8382de) (w 0x24f41e3882f0826 0x197438086b1098e 0x2e16510892f15fe 0x103c5c3c05507d9))) (q (q (w 0x2e144194b89882a 0x211428181831696 0x176c13d883d106e 0x2a445478832970b) (w 0x1f0c5c28b8b89ee 0x139c2308469106e 0x2e1623284d309ca 0x16ec2e082470b51)) (q (w 0x2b2451a8b208b53 0x2e125c6c83d107e 0x2e161c1822f0ea6 0x104a5c7c3450cad) (w 0x27641b54b91878e 0x25a42634b9391ca 0x2e5619e81310c66 0x2b4a5cbc5fb16b9))))) (q (q (q (q (w 0x242a5ccc7a3092e 0x6745a2490b884e 0xd1c3194b9b8a06 0x2e7e4b1875b173b) (w 0x16145cd87e315aa 0x1c0a5cdc4eb0f86 0x288426389d90ac6 0x2e6c41f85bf04c2)) (q (w 0x18a41ff84eb0f86 0x158e2818183079a 0x1f0c4ec8ac515a9 0x158c5c24ac58c52) (w 0x1f8a2b1c753107a 0x1b40be8a210cfa 0xfec27584130f86 0xdb233ec5030306))) (q (q (w 0x2c5c1b54b9b8a4a 0x158c33e88329743 0x183c2ed4563970a 0x2e8e28285e08cfb) (w 0x1f8a399c7330c5d 0x2e544178355158a 0x2e1458f83cd02b2 0x1d4c41e883f0b0a)) (q (w 0x18cc353816e958b 0xd44417833d0312 0x2884330872f105a 0x1cbe1a88b0c8d4f) (w 0x1b41c286a7163d 0x2474209840f106a 0x28845cf84c68d4f 0x2a5654a8b9a961b)))) (q (q (q (w 0x2b1441983fb0d4d 0x158c2478b85045e 0x1d4c41e883f0b0a 0xf3448e88328d4f) (w 0x19fc0b64ac5878e 0x2e960c48b1e973f 0x14fc1b688fd0c35 0x2e9e2df85bb04c2)) (q (w 0xc7c072820d0519 0x23ac357816d0642 0x4ec19b836b0d7e 0xbc417c8351105e) (w 0x2e9c13082fb143a 0x1f8c5d283ff0b7e 0x2e9641a85c51072 0x98430d88fd0a19))) (q (q (w 0xffc56185bf0a7e 0xd541ac882f143a 0x1d4c41e8843174a 0x2e965c2848f0c52) (w 0x2e945d4c54f1585 0x2e9611786290ea6 0x2e9c2c18b0d163d 0x2b160c682fd158a)) (q (w 0x206a374c6550dd1 0x1afc3a6850d13de 0x1e8c253884305fa 0xd5441789070952) (w 0x210c3d18ac50fc6 0x20f45d284a70952 0x1a9c117848f0ea6 0x1ab22b1cb850ac6)))))) (q (q (q (q (q (w 0x1a9e006800f0012 0x9ec356c4270bb5 0x14fc0e5853a8ea7 0x2b1617d828c9037) (w 0x2dca586c2f51561 0x2ab22b1cb850ac6 0x16143ae4b1f824e 0x2dce41e883f0ebb)) (q (w 0x158e5c2856316e1 0x290c07d844b0919 0x20cc3f1839f082a 0x20dc54884f709f2) (w 0x8bc5c2856309aa 0x20fc5cb88428ac7 0x1394422863f0c7a 0x8bc2b1838308ca))) (q (q (w 0x2e16323856296e3 0x153c2dd85a30eb1 0x19144218b85107e 0x8be2b18b71045e) (w 0x27642b1cb010c61 0x21042f284e716e3 0xe0c2728845045e 0x1d543648b5e970b)) (q (w 0xbd428186170306 0x3d408087a3105a 0x2a4427c8a4f0fc6 0x139c2328b850df6) (w 0x1794269883708c2 0x1394422822f1082 0x20ec41f85410706 0x2d7e36483688df7)))) (q (q (q (w 0x13125c2c9690989 0x20041b44ba59442 0x10bc41a8aef149e 0x1d6c3648963174a) (w 0x11844ec86310eca 0x60c11788410bca 0x211427387c30a06 0x210c269883709ca)) (q (w 0x2b025d5c38308ca 0xbf45d6c62d12b6 0x66c53587a30b06 0x13e428187e30306) (w 0x1f0c23286fb1756 0x1794269883709ce 0x211411788411086 0x20da37dc38309ca))) (q (q (w 0x160c1914b8b9716 0x172c31685051757 0x1bf44b183110eb6 0x3843af4baf898a) (w 0x258c3ad8b808ebf 0x2e06510842f098a 0x2ec60bd8b9f0fc5 0x2e0441a848701aa)) (q (w 0x20dc28181831442 0x210c2f286fb1716 0x1394422846108ca 0xe0c26984e70f86) (w 0x2b1a37dc22f1082 0x1312563c585079a 0x10bc5108ac109b6 0x60c17387c3108a))))) (q (q (q (q (w 0x3545108bb089b7 0x60c26d8835090e 0x119431187c30a06 0x139c234846109ca) (w 0x21041c184d3106e 0x2cea26dc6fb045e 0x119426d8a911716 0xe0c234846109a6)) (q (w 0x1c0438b4b818df6 0xf341c585270986 0x2e2e29283688e2f 0x2ec613089f30c65) (w 0x2bc45278a7b0fc5 0x2d7426d8a9109f2 0x118423286fb1702 0xe0c269883708d2))) (q (q (w 0x4c45c2863089b7 0x1b241b746fb867a 0xeac20a436f8eca 0xfb453dc055000a) (w 0x13125c2cb291703 0x2ece318893d0b92 0x2bfc3ad86b1134a 0x2ed6098833d120e)) (q (w 0x18c25dbc8ed06d1 0x17945dcc34712ba 0x2ef612085aa9777 0x2f062bc8bbf8b02) (w 0x6943648b790f45 0x2eec31888e50eca 0x2de60c185e5068e 0x2bd23afc2f50ebd)))) (q (q (q (w 0x2f0e24b80dd0316 0x20b25e2c6550e41 0x1b3c395472f8e5e 0x1cc0b84bc78b26) (w 0x1a0438d854a9793 0x1c6e0398bc28a97 0x243a5e1c3351715 0x2f025e5c5910b1e)) (q (w 0x109c2434bc187c2 0x2f3e2f18622979b 0x149a5d9c1311765 0x257454b4bd18716) (w 0x49c262495d868e 0x2f4e1308bba952f 0x2de441f81830b7e 0x13ac4bb87c3108a))) (q (q (w 0x8bc42084db07fe 0x23943b187a297ab 0x1e8a3b1c1830342 0x68c0d0877f0e36) (w 0x239609382da8e37 0x2f562818bd51085 0x130a3b1c1a30ec5 0x2c5430a4ae195c2)) (q (w 0x1dba58ac6fd0ea2 0x1e8c2f28bb5161a 0x1dcc21788350952 0x136c24784eb0f86) (w 0x1db23b7c22f1082 0x17942cd85bb0a7e 0x1dbe3b788428edb 0x136a3b9cb150985))))))))) (q (q (q (q (q (q (q (q (w 0x20dc3b7884509d2 0xf1c3b9476f97aa 0x10e637284388ee7 0x20b2372c3cd156d) (w 0x2ade1ac882f050a 0x13c627784f10705 0x2c3608f806d0301 0x130a58ac4270985)) (q (w 0x18b25dac579078e 0x2f42284bd78b0a 0xe645ecc48b0906 0xdfc191851317b7) (w 0x2f7e2a8853497bb 0x14fc5094be18732 0x2f8e0bd84869427 0x2f825f2c3990a69))) (q (q (w 0xeec2dd4be18a1e 0x2fa621f848697cf 0xdb25f5c3990915 0x143c5bd4bed84c2) (w 0x11e400b840c97df 0x143c2bc4bf1871a 0x17fc21f85d697e7 0x2fde07c848a97eb)) (q (w 0x240a5fcc6010bb1 0x14a5fdc9610aa2 0x175a5fec3830886 0xf742bc4bff884e) (w 0xe142454c018b36 0x1a5e34b87289807 0x15445f983dd17f9 0x16ea394c90317f6)))) (q (q (q (w 0xe642414bfb8c6a 0x2fbc1bf805297fb 0x299c171853a980b 0x2f5a603c3990aa2) (w 0x51c52c4c098bca 0x9041be85aa828f 0x143c5f9858112c2 0x14f41dd853692c3)) (q (w 0x2fcc1fd83229817 0xe942454c0d8a1e 0x30461cd8382981f 0x251a609cbe70905) (w 0x16646098c15877e 0x305e2e986369827 0xc8a60cc6bf06d9 0xcf42b14c17982e))) (q (q (w 0x210c2f284d90f86 0x30764228c1b9082 0x210c5ea848f0ed9 0x1c6c3f1476d89b6) (w 0x1d7c22d471b8332 0x12e409d87a30fc6 0x17942818baf091e 0x13ac26d8837085e)) (q (w 0x10bc37d87c30e36 0x20d42028c1d106e 0x210c42288410bca 0x1bee21786e488b7) (w 0x20f460d8baf906e 0x2114420883508b6 0x306e1df85a888b7 0x143222dc45b105d))))) (q (q (q (q (w 0xdaa60ec26905f6 0xefc13085030306 0x18cc2c185bb0b7e 0x18ec57f86c9132a) (w 0x13643e1822f067a 0x307e417884508b6 0x308641d838b1615 0x17c42f78c1d1795)) (q (w 0x1b244ca86330c62 0x307c41f863b15fe 0x20e426c87c3067a 0x211442187ff1062) (w 0x116c11783ad105e 0x308e19b89d0983f 0x109c1dc871b0a05 0x210c60285511206))) (q (q (w 0x1982612c22f106a 0x1e8c2dd80dd0b06 0x123c25c83bf08f2 0x249c3778b1b0a06) (w 0x20ec1c5863b12de 0x20d442284f3184a 0x307c41b837d105e 0x198622d822f06fe)) (q (w 0x13cc58d8c1b0a05 0x20dc1be882f106a 0x116c117837f183e 0x1986330863b124e) (w 0x301458ac3c71629 0x79c32b4b1b92c2 0x16ac19d85b70452 0x14ac38683230b06)))) (q (q (q (w 0xe2c2a085050a16 0x159c58d883b1842 0x210c20287ff1072 0x17144178835108a) (w 0x20dc22d822f06fa 0x26944b78a5b183e 0x2c8432d8aff132a 0x131a114c661107e)) (q (w 0x2dcc1e685850fc2 0x20bc4228229107a 0x1c944d28c1f106e 0x8a6330883f15fe) (w 0xcee1f5800b089d 0x2eba22dc76d1081 0x136c22d883d09aa 0x2b0222dc841106a))) (q (q (w 0x60c1a88661943a 0x13645b8476d8a06 0x210450ec5e50fc3 0x1c525b8c8451086) (w 0x123c25c87a30ebe 0x10bc279871b0a06 0x179441a8b71106e 0xdfc1be88431082)) (q (w 0x116e422822908b6 0x2bea38ac0eb1571 0x20b438dc38b01c2 0x1ca639483511076) (w 0x1e8a57dc38b08e9 0x123c25c83b90e52 0x60c3304729845e 0x18ec36487290a06)))))) (q (q (q (q (q (w 0x198641a884306a2 0x1db4394c3bf1585 0x1f0c330863b0d92 0x8a4422884309b2) (w 0x20ea330c45b045e 0x12e461287a30e36 0x20d428184f3091e 0x1984117837f06fa)) (q (w 0x116c1148351105a 0x1cc07089ea8e37 0x6643bf87a30fc6 0x60c27981a30342) (w 0x20d41a8882d0e36 0x8bc1bf837d0452 0x27aa114c66108b6 0x1f8c039871b81ba))) (q (q (w 0x6840cc877f0f46 0x1ca428181830346 0x20d4330822909e6 0x116c117837f06fa) (w 0x130c09a87148453 0x136a22dc4c508f6 0x2112330c76f09aa 0x1db64208729943a)) (q (w 0x30243168bab1079 0x20dc21785cb0a0a 0x1014330837d0eda 0x26544b78311106a) (w 0x1794114883f15fe 0x198642188451082 0x3fa3b6cb771565 0x1e8c07fc7c313b2)))) (q (q (q (w 0x1b2442185030972 0x1364330822f0c76 0x1f0c0c98b92943b 0x3fc5a34b778efe) (w 0x210c26c8a1d16ee 0x8a441f863b0d92 0x2e3434381c8943b 0x20f41a283cd0c9e)) (q (w 0x20ec5e58b1b0c66 0x15042a485f10bde 0x1e8c17e861b1562 0x20c441c848f0972) (w 0x1d4442288430ffe 0x2bfc4ca89a512de 0x8bc1d685c5107e 0x20dc33082290a06))) (q (q (w 0x28742798763143a 0x20fc31d86c91086 0x8bc1bf837d0452 0x9a41b342298cc2) (w 0x17c42f78bcb05f6 0x2fba330c6330c62 0x1db23b1c961099a 0x140a3b6c48f0952)) (q (w 0x1dbe3b78961894a 0x27d250ec37f17b5 0x185c31682610a7e 0x1b243a8899506da) (w 0xbf431d896f15fe 0xdfc27981a10f46 0x60c2808bd506fa 0x21042f282290ede))))) (q (q (q (q (w 0x136a3b7c843108a 0x27642c184eb17ba 0x3024318862d107a 0x20fc57f876d132a) (w 0x21042f28b710ede 0x8a44228843080a 0x1dbc4b0822e8edf 0x149456049f58452)) (q (w 0x121c3e188011637 0x2114421844709b2 0x8a43b7822f094a 0xda2114c9f50306) (w 0x27ac36480db0e5e 0x16a2397c2fd0c76 0x2f32400c37d0aa2 0x1cc3974b4781aa))) (q (q (w 0x6643bf87a30fc6 0x8a427981a30342 0xdfc1be88451086 0x27d40c1876f045e) (w 0x1cbe21385ce8453 0x2e923b7cc150a05 0x10bc3b449f5934a 0x2dc44b0883496e3)) (q (w 0x13b426b87c3106e 0x2dde420822912ee 0x251c19185510a25 0x2d2c3e14b938b32) (w 0x8a426b883709da 0x10d406c8ab8974b 0x1314263816d085a 0x6943f187a3024e)))) (q (q (q (w 0x60c3ff8839033a 0x19743808b45968a 0x20f45c9883f125e 0xeb43e18837174a) (w 0x25dc27484ed09ae 0x2104114840516ee 0x12e45b3847696ef 0x2d2c41e4b67891e)) (q (w 0x20dc27687c30ede 0x8a45bb822f09ae 0x37c34981d28edf 0x11e438682ff05ea) (w 0xe2c285861b0a56 0x240c41d8c210a82 0x2ddc2e288430ace 0x25bc3a88a5b0dde))) (q (q (w 0x4bc36642ff907e 0x1b945f884c70832 0x1e8c17f883d079a 0x12e41dc83bf106a) (w 0x1b74281848f094a 0x2bfc59086ef134a 0xeb43ff883912de 0x135c41b84ed0f86)) (q (w 0x20fc1148b77045e 0x10a42fa412f8ede 0x1a1441e87470dca 0x292413182af128e) (w 0xdb41b4853f03e2 0x125c17e8ab10c36 0x66c0ce87a30efe 0x171431487ff1072))))))) (q (q (q (q (q (q (w 0x1b244b787510306 0x20dc5bb88430c76 0xbfe097822909ae 0x10c45cf8715098d) (w 0x1f8c47281270852 0x20e457f89a505fe 0x1f0c0c183ad0ffe 0x4bc26b883709da)) (q (w 0xbfe1148b77045e 0xbf41b4833516dd 0x60c421819b0f46 0x18ec36484ed0f86) (w 0x1312349c229025e 0x1f8c0938b9f168e 0x60c57f89a50d26 0x20dc27687c30a02))) (q (q (w 0x20d4114812f09ae 0x13741c1412f85fe 0xffc5de422989c2 0x84a17fc5790b02) (w 0xdaa270c6830d32 0xc40f0469384c2 0x1dbe1aa8ab68e2b 0x1c5629b87150a69)) (q (w 0x14dc5a6862505b2 0x2d2e2cd85ba956f 0x2dbe21980e508f5 0xe0a5bbc59b0af1) (w 0x12841c14ba58ab2 0x155429a4bab8956 0x2ef62aa8be4975f 0x2f5629a83b916b1)))) (q (q (q (w 0x12d625e84b50705 0x2d7425ec46914e5 0x15645394bdb8a9e 0x15545394bdd86fe) (w 0x2fc6306862297cb 0xda2602c59f0705 0xcdc1b54c1f866e 0x309613d82e49843)) (q (w 0x272572c3dd15c9 0x16cc3194c2780d2 0x241c3ad834713a6 0x2f74281883f0306) (w 0x136c26c87c3108a 0x30a6097883709aa 0x1a5632786950421 0x172a615c53f14e5))) (q (q (w 0x30a2616c96f0622 0x1b1a614c83709ae 0x135453746c780e6 0x4bc41b8c29185f) (w 0x14243b785d09853 0x17023b7c5670a3e 0x16743538c3183fe 0xc143124c338b76)) (q (w 0x16f40ff8624986b 0x9da61bc5990ab6 0x1c045da4c39847a 0x29cc2a78513125e) (w 0x2f7426d83810b36 0x30a4420842f025e 0xdfc1c084da976b 0x1f8c385876e9877))))) (q (q (q (q (w 0x106c203845b0d9e 0x130c3ff88311072 0x14142e585eb085e 0x130c1e384190af2) (w 0x2f9426d83ff085e 0x1bcc4b783110e02 0x2ed441f8c3b125e 0x2104614812f108a)) (q (w 0x17ac20d8ab8880f 0x160c2bc445b8c5a 0x14ac054801d08b6 0x20ec289838b08f6) (w 0x131426183c7080e 0x1d6c379870114b6 0x14fc483892f12de 0x20e45da8a73107e))) (q (q (w 0x211461d812f0ffe 0x101e6148841085e 0xfec22dc5130af1 0xeec26d854f0b36) (w 0x2ed629785788edf 0xeec26d83ff07f6 0x29cc61484c117b2 0x4bc20388351876)) (q (w 0x15840e2860c987b 0x1dbc61e8b3b187f 0x20d45398bd90776 0x4bc61484c1080e) (w 0x13b458844079876 0x30a44978701085e 0x25da3b7c4071082 0x2f642038b118776)))) (q (q (q (w 0x20d461d8c290982 0x2d143e1476f8ede 0x25dc1d6850309da 0x30a4497865d0e02) (w 0x1dbc4a3883f1082 0x28744bb4407880e 0x1b942e3862c8edf 0x21044838b8d0eb6)) (q (w 0x20fc2c28c29079a 0x29cc2a78407107a 0x171e4228c3b025e 0xe141c58bd91069) (w 0x15ac2c18b35168b 0x2bfc5c68a5b0e4a 0x171c41d850712de 0xf3442084c1108a))) (q (q (w 0x30ec6148407107a 0x30a437d88408b8f 0x20d237dc407107a 0x30a426086fb0ede) (w 0x1a5c2cb46fb8b8e 0xfdc2d7823103d6 0x149c2b58571076e 0x25bc57f8a5b0e4a)) (q (w 0x1bec41d8507168a 0xf3461d85c70c52 0x184441c8407107a 0x210461484c1025e) (w 0x171e2178afa880f 0x12ec3d1848f1391 0x4bc2538835085e 0x101e6148841080e)))))) (q (q (q (q (q (w 0x120a34bc7710b8d 0x1c52029c0530776 0x11342f046fb969a 0x2ade2878ab69393) (w 0x176a57dc0db02d9 0x149a59ac5fd0526 0x2ffc3724b459222 0x30ca5c6c83d0a22)) (q (w 0x2ffe30f86250bfa 0x175a614c5a50c6d 0x68c2794b7d96fa 0x2c6c3e14c3d8a06) (w 0x1dfc28181830346 0x12dc31182e7083a 0x4bc203822f108a 0x107461e877e9637))) (q (q (w 0x12dc1be8c3b0982 0x30f60978407045e 0x178c61e87e1106d 0x2ef23f0c8451636) (w 0x30cc2d44b1b8a1e 0x156430f86250bfa 0x12dc1be87e1107e 0x1f860978407045e)) (q (w 0x1f0c02984270ed1 0x187c26b883709da 0x101c11784b70bf2 0x193a029c7e1025e) (w 0xcfc0f3850b0d0e 0xdb429585270686 0x25bc35f8a5b06d2 0x14c41a838b120e)))) (q (q (q (w 0x14fc2e287ff1072 0x155441d862305ce 0x13b43e185030306 0x8bc25b85f90c3e) (w 0x159c3f0812f080e 0x155426b8837171a 0x12dc3f085f90c3e 0x14e0978407045e)) (q (w 0x246a097c3d9081d 0xcf45d94407878e 0x11d420384c28ed3 0x14d23f0c6eb12c6) (w 0xee459447ff873e 0x290c5c14839881e 0xf641c14a4380da 0x2ece1208220971b))) (q (q (w 0xe1441d85070a4d 0x1a72619c40f123a 0x122a136c26d0d02 0x29fa34ec3a111fe) (w 0xe0a47fc37f0c0a 0x9a432b446388c6 0x31061f082fe987b 0x46a621c9d91741)) (q (w 0xbe1d5802f004a 0x31161bf839317b1 0x2472623c395081d 0xf645bb4c4987c2) (w 0x312e2f2863096ef 0x30f236cc37b0db1 0x73c2944c3d84ca 0x17241664c4d8a8a))))) (q (q (q (q (w 0x31460768170989f 0x298a629c2a10519 0x2f342624c5587f6 0x31661dd840e98af) (w 0x121a62dc3e50825 0x175a62ec44b01fa 0x134262fc43f0bf6 0x16ea630c44d029a)) (q (w 0x318e2a7891d07fa 0x31961c185590b51 0x2ada633c44b090d 0xdf45b54ab78a9e) (w 0x31a605d894096d7 0x298a635c51116f9 0x2e1c20a4c6d982a 0x23d25c3c39f123a))) (q (q (w 0x14bc2d44c6f81da 0x31ce1c98b8898e3 0xff44114c7586fa 0x31de53584131047) (w 0x176a411c82314d5 0x16642df4c798bc6 0x31f629f85a898f7 0x28ca63fc3b70a4d)) (q (w 0x83c2b84c81850a 0x122c05e8a8e9907 0xefc48f4c85873e 0xc2c3124c878a6a) (w 0xe545d74c898aae 0x5bc0a487e2975f 0x290e036811f1486 0xd72645c1f703c1)))) (q (q (q (w 0xe5c20a4c8d860e 0x32462178476991f 0x15aa649c42f08e9 0x1f8a509c5271426) (w 0x1cda64ac8350e36 0x63464a4c978bca 0x105403680830fc6 0x12cc53683b90f46)) (q (w 0x20cc28184eb09b6 0x25f264cc1a300a6 0x112c2414c9b8bca 0x2e9c39b4c9d8726) (w 0x12fc17e85e5073e 0x21043d1848f1086 0xee426d83fd045e 0x20cc61d8413082a))) (q (q (w 0x2cf441a4c9f80a6 0x10541c28c9f094e 0x2bd259ec0531066 0x210a57ac0dd085e) (w 0x2bd441a84a70eda 0x1c6c41a476d891e 0x210411784a50e37 0x20dc59e806d0eda)) (q (w 0x10bc3af476d8f46 0x241c4ab4b3d8bca 0x327e421883f12af 0x1afc2ef84270fc1) (w 0x71413d836d0c1e 0x15cc13082771552 0x327c2dd85c10b3a 0x2cf442089031076)))))))) (q (q (q (q (q (q (q (w 0xd6441680e105ea 0x211441b8c99192a 0x1e8c42183bf091e 0x29bc53688350966) (w 0x105403684d91712 0x136c28183b9081e 0x14c4198c3b09d6 0x140c25987a3032a)) (q (w 0x177e2758c990efe 0x1dfe26189a708f5 0xcb24d3ca491529 0x16ec1f285751276) (w 0x21041a889a70b52 0x1c74417877f085e 0xeec1cb883501ba 0x10541e383850726))) (q (q (w 0x136c02988330826 0x1a744e2482f8f46 0x20bc036871b0726 0x6640d087e30f46) (w 0x60c280815f02c2 0x136426d88370bbe 0x3264029883309d6 0xe143b88c9282bf)) (q (w 0xf6428a4161882a 0x177e1be891f081e 0xe7c4218a6b192d 0x123c0298833094e) (w 0x324c4fa86ec8e37 0xe1438d8835085e 0x13cc1be8b1307fe 0x20cc61d8503091e)))) (q (q (q (w 0x1f0c422883700a6 0xe7c2ef477182be 0x210c02988330e6e 0x2b7c0bc8adc8bbf) (w 0x16fc29e84270132 0xff441185150ee6 0x1cde20a840f07b2 0x1c6c3b9c5831605)) (q (w 0x210c2f285df0e6e 0x20cc25384a514da 0x211441b85c500a6 0x2bca2efc48f0ee2) (w 0x12ec52481610eda 0x9842c188430b7e 0x18c41b586330bca 0x1f8435f875b13b2))) (q (q (w 0x123c2ef8835085e 0x211441b80531066 0x5863b8818302be 0x30246198c2b1085) (w 0x296c4ca8579107a 0x211441f896f15fe 0x24742e2851307fe 0x5840af84f307f6)) (q (w 0x177e02988331876 0x20cc48e85c508b5 0x2634619445b80a6 0x16ec29f845b107a) (w 0x13cc1fd83ff0bbe 0x14c4198c3b02be 0x177e4b2832088b7 0x2de44218bb514e5))))) (q (q (q (q (w 0xffc2e2883f16e6 0xfec1be8b29081e 0x20cc61d816109e6 0x21143b889d900a6) (w 0x1c6e0af845b0f86 0x2f6c2df8bd31085 0xfec22d8b290e36 0x584279837d07fe)) (q (w 0x20cc61d87710306 0x17140af87c300a6 0x13545364161908a 0x1c6e394884288b7) (w 0x1ca60b084d514de 0x1cde20784cd0905 0x14c419876d8726 0x2dca3b8c4d509b6))) (q (q (w 0x144c62087e1868e 0x20cc2e2815f0f86 0x20be422816100a6 0x17144178be50e35) (w 0x30ec39484d509b6 0x5e45b1471b82c2 0x103c242806d01aa 0x14c4198393082a)) (q (w 0x121626a84db0306 0x2e62417c5c517b9 0x1d840cd86c90ea2 0x26431688f70eca) (w 0x144c2e085830b02 0x104c1ca83bb17ce 0x17141f08b39081e 0x185247bc5e50306)))) (q (q (q (w 0x1d4429385cb08de 0x141c4b78a5b0622 0x2004561883b0a7e 0x210c2f288f7107a) (w 0x1c6c2428835105e 0x1ca428184d509b6 0x2114029883302c2 0x57c61d84f282c3)) (q (w 0x584420822f06fa 0x18ec36480fe88df 0x12dc25c88430f46 0x584420822f02be) (w 0x3fc3b8846e81ff 0x174c52184d0890b 0xeec31d861f124e 0xf845e0840f0826))) (q (q (w 0x3fc281818306fa 0x14c419822f08de 0x21143f081611082 0x2c2a26dc15f0f86) (w 0x1d8c5e085051542 0x2104237822f06fa 0x14c4198c3b02c2 0x136c4218485106a)) (q (w 0x57c3e188450fc2 0x15645ff8c64890b 0x98462144db86fa 0xeec5f385c10b06) (w 0x1c6e0c18845081e 0x2004394c51116f5 0x136c38d83e1099a 0x11bc117815f090a)))))) (q (q (q (q (q (w 0x3fc28181611082 0x3fe02988331876 0x111c0afc3930905 0x11dc5b3891482c3) (w 0xf1c26186fd0dde 0x20d43d1840f085e 0x25dc25284b90772 0x123c07f80531066)) (q (w 0x25da237c8371082 0x30545c44485896e 0x20d226dc37d0772 0x25dc41b8c4516e2) (w 0x11bc27687c31082 0x11be07f80531066 0x16ec38dc6350c3d 0x25dc3b8c5590ec7))) (q (q (w 0x12dc17e88428fc3 0x1c4c11784b90f46 0x2e24481883b0a82 0x20fc1be80531066) (w 0x210c1dc83bf091e 0x20ee237822f096e 0x104c036817d1705 0x60c51084c7078e)) (q (w 0x20cc27687c30a06 0x249c38080ff00a6 0x20ec41b863b125e 0x131c17587e29077) (w 0x1b40c18a2102fa 0xeec2078415078e 0x1f0c2818837128e 0x8bc41d84db09da)))) (q (q (q (w 0x3fc029883308de 0x144431a8b7c85d7 0x2e241c9839517ce 0x8bc1be883b05d6) (w 0x14c4198c3b08de 0x14e07f84d701fe 0x189a07fc6070c45 0x11a41c142eb8c0e)) (q (w 0x1d663ac805288df 0xc8241dc4850a05 0xffc2dd48f78cbe 0x12143ac49158706) (w 0x20fa4c6c0530efa 0x26344bb86470ee2 0x14c3be875900a6 0x17c42f78bca80a7))) (q (q (w 0x263609884c48eb3 0x6c24d3c50f123d 0x122a4fac02d017a 0x12a42454a218742) (w 0x2a5622684d09487 0x1602550c2fd10b5 0x14942864aa98a1e 0x2b7e1a3885c95bb)) (q (w 0x2f2a579c33d0c65 0x1952585c5470a92 0xda259ec133026e 0x18c25b1c2f90682) (w 0x2d9e1a083690556 0x2dc627584e70705 0x2dce19882f706d1 0x2de6007800d1009))))) (q (q (q (q (w 0x13ac2748adf0f89 0x23ee47d876495bf 0x322a5c1c2530a75 0x176a12ac02904aa) (w 0x95c2df4b99817e 0x2de60048b78976b 0x119e233845f0bad 0x117c2274bd38a1e)) (q (w 0x2f9612785be88bf 0x26a25ffc25b0825 0x1f924d4cc93085e 0x28441b54c2b86b6) (w 0x119452f4c338c66 0x261e06e89869877 0x1052621cb4b14dd 0xff41f54c8b811e))) (q (q (w 0x12ca64ac5810af6 0x8045654c9789d6 0x78a565c09b013e 0x143c5df41e383fa) (w 0xefc1c14bbf97e6 0x143c5e98bd51933 0x201449d89c8993f 0xa4c2fe85d89943)) (q (w 0x242e4858ac89947 0x329609384f902dd 0x187a494c3a11251 0xa142e644bd897a) (w 0x29cc61f8a7e994f 0x1b6e34186da987f 0x32a624189f50915 0x28ca655c26f0b7d)))) (q (q (q (w 0xcd4519c63905de 0x2a9e1778aa6995b 0x6d24c0c98106d9 0xad414e4caf8176) (w 0x1232658c5e10bae 0x111c2f04a6994d2 0x175c15a85e09967 0xa742f04cb5888e)) (q (w 0x2a9a65ac447196a 0x2aac5314aa78c72 0x309e0e38c26996f 0x7824c0c2ef1301) (w 0x32e629a853d03fa 0x32ee19a819306d5 0x32da65ec08b0e69 0x15e265fc48714ce))) (q (q (w 0x14ea5d9c5811766 0x3ec3d04cc1877e 0xe7c29e4cc38f5a 0x331e1cc8382998b) (w 0x173a664c5070b95 0x1ccc2db4ccb850a 0x1894311853f0bc6 0xdc436c83908e67)) (q (w 0x24364868a2a8db3 0xb2a2e7c73b0b9d 0x11f420a4ccd850a 0xddc28b8a0c999f) (w 0xefc1dd848a99a3 0x2a9415b830c99a7 0xcdc5194cd58c46 0xa4015853c9467))))))) (q (q (q (q (q (q (w 0x121c1cc8cb68053 0x2c0834cb7891a 0x280c3174107800a 0x16a41dd84149407) (w 0x33662a7853699af 0x65431c80e11301 0x336e1ca8cc09303 0xdee1bd86e10845)) (q (w 0x108e45985e5116d 0x32b2370c39512ed 0x18e45234cad850a 0x33761dd83aa948f) (w 0x140a66fc4690c45 0xd6c4af4ce18966 0x23f45154a919522 0x18e417e849706da))) (q (q (w 0x4ac064815a91fb 0x4ae28385cc8193 0x2c3a671c5590b75 0xac4194857b0b42) (w 0x33963118aa51282 0x16042668bab16f9 0x17e42eb85d90652 0x250464c862099cf)) (q (w 0x30c6728ce71933 0x33962fc85d90bae 0xacc2bf83270539 0xc9e2cf863707f6) (w 0x2c3c2d0834b0c6d 0x188c55289410562 0x15fc2338ce48aff 0x17642eb80c3064e)))) (q (q (q (w 0x17042d543278bf2 0x188418681c303fe 0x15ec25a8383077e 0xc9c64c83291946) (w 0x119c2ec85d70186 0x15ec1fe85808aff 0x339620e87829933 0x14f42b04ce790c2)) (q (w 0x11f412782590b7e 0xf741ef8b7d0442 0x71c31083ff0af2 0xca414e8941038a) (w 0x30c2bf837d1932 0xca623385d90bae 0x11da233c9cb00a5 0x4943e5457f81da))) (q (q (w 0x1f5a674c8610fd6 0x33ae43687f7024a 0x32e2676c59d0af5 0x33be1f58005074e) (w 0x33bc1f283a30369 0xe0c62f844306a6 0x160464c8ced14fe 0xac45878941042e)) (q (w 0x30c1948aa50c46 0x2afa1d1c5d90bae 0xd4c2334abf81da 0x25045be8bc106aa) (w 0x317e2ec85d70186 0x33be320864711b5 0x334c18681150a05 0x32641d1837f18be))))) (q (q (q (q (w 0x250410b8ced064e 0x2a9431182b1161e 0x175c06183290c3e 0x28e431d43298bb2) (w 0x194c34d43a3866e 0x243694a398422 0x3435e4c5f801a 0x292a678c00f0012)) (q (w 0xdbe1a3819306de 0x1de2501ca030c2d 0x2d0c49f4cf3883a 0x143c29e4cf58bb2) (w 0x33e6287853699ef 0x32aa305c4690c15 0x16842bd4cfb8b4a 0x339c4364cfd842a))) (q (q (w 0x33fe2cc85bc99cf 0x72632b870d0391 0x29a2680ca6d0a05 0x2a941864a698896) (w 0x110622083829a07 0x1e52520ca411129 0x18da682c7990bca 0x141c4294d078bf2)) (q (w 0xf3c1e486cc9a13 0x169e1ff85a68d9b 0x160264ac21b1929 0x178c3564d0b8436) (w 0xdf41bf84f28d5b 0x169e2d386369a1b 0x343e2438b330209 0x33b2688c24119e1)))) (q (q (q (w 0x18fc3164d13842a 0x345e0c185029a2b 0x144a68cc5410b6d 0x153c2de45d58baa) (w 0x346e4d785c08b7b 0x170431a81ff0c4d 0x25dc25b855b0b76 0x347613885c08c4f)) (q (w 0x187a618cc310c49 0x166431b4d1f8c0e 0x33c44d78d1e9a43 0x168c53746278c4e) (w 0x189e4d786270b76 0xea268fc3cd098d 0xea62288bd9000e 0xb4c3118bab08bd))) (q (q (w 0xff419485d90186 0x2d3c194445f8ae6 0xee44814b4f8a1e 0x12a43ce4d23877e) (w 0xa643f28ab105ea 0x1fbc1ef84f70d7a 0x190c2cf8ae517e6 0x2f4c24787fb16f6)) (q (w 0x143c2f085d70bc6 0xa740058bb287bf 0x33c4572c1d903ae 0x175c2f085fd163a) (w 0x75c3f14d258a1e 0x2d346784d2799e2 0x34ae2ab85369a53 0x34b61ec83ff17e5)))))) (q (q (q (q (w 0x14da697c50f1535 0x2c74678855315ca 0x2fcc2c08bbf0482 0x2a6c1c14ae58a1e) (w 0x143c1ca8d2d1a63 0x46c50f86169a5b 0xfac48383df0e9a 0x34b43f584c109ee)) (q (w 0x190c28785d70bc6 0x32dc3f743df8ff6 0x8241d387f707be 0x302c29f8553040e) (w 0x33c411081d70a6e 0xf7e02d8d2d0a1e 0xeec1d38cb71819 0xf7c0e182150e2a))) (q (q (w 0x2fc05a80bb0fca 0x1c06182950532 0x2d62ba8d2d0a1e 0xf7e69685751819) (w 0xf7c50fc3dd1a61 0x143c05a86bd073a 0x143c50f40b580b6 0x2d449d839d181a)) (q (w 0x2d602d85751a5a 0xf7e1d38007089d 0x287e1d2844b0d79 0x32de1c183dd07bd) (w 0xe74191844d0d79 0x2d0c50f8cb706fa 0x15d402d80b50bc2 0x1af205acd2d0a1e)))) (q (q (q (w 0xcec699c44d07ce 0xad42d08d268677 0xcec2eb85e116f6 0xdfc1cc839d1816) (w 0x2d464c857b1a5a 0x2d464c8d310a1e 0x180c57240b58a1e 0x2d0c21f8bf50bae)) (q (w 0x2d04572c50f0702 0x2fcc6968005074e 0x30145bd4d27816a 0x143c1d28a1f15ca) (w 0x2dea572c0b517e6 0x143c1c183df0b3e 0x34b46938ae51a5e 0x76a1efc0b517e6))) (q (w 0x110c2eb86030bfe 0x27467941db8702 0x1fdc2b282030bff 0x76c1c18c010806) (w 0x2d641d38029004a 0x2fcc1208d2d0fd6 0xf7c28780b50b02 0x53))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(20,5030639291597622221954321896161310),(23,569517707961641409315949715604),(41,1425502),(44,129207784136843),(90,614091710400100362843527036958),(100,85837090770293658317168659),(127,1139547609419415733),(131,963870386017198219),(149,13651113095330943262770),(151,129206509478086),(163,8966104026352293486731),(168,1310809),(170,981886983952629915),(171,1135024764445753439),(175,972895731106570441),(176,8966104026902922125513),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(228,282281160255261575416230772770),(233,1324087979945549830),(234,1324114368224616454),(240,819750800968704134),(241,1049465169229701254),(245,7302553858654636807934968194465862),(250,127243279689435022388150280),(264,1342104577746755594),(265,1342130966025822218),(272,837765199746654346),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(276,14698479773),(279,16309092526),(292,129206173802669),(298,100067437764751),(310,277328793864097631546246447120),(318,16616688732438838669006218255830958086),(325,11289668611578937106450),(326,282280554095039643588122443794),(327,11289920815357093109778),(334,837769598330101906),(335,1414199006430904346),(365,576512435457507354),(373,9335174025162094215349),(383,1135039063265132746),(384,614054529363309102598229131288),(391,136351858475160),(392,3449203),(401,8707921672962785788108),(402,8486470664938361307336),(403,9335174031210683580598),(404,9187577560622870315190),(405,1085497268340605101),(413,330793511060488973926719101793335759650846),(439,316950433158366384143919718417),(445,33853612676369613555564610),(456,12027664488512367419398),(465,4722929484504072863786),(468,4908912642396202648349303235002568),(490,12175256455500821782538),(495,5030639291597622239968720405643294),(508,68457777383735339923533166140278956061),(515,13892149319),(520,932356186828955793),(529,9298249004114326233178),(539,12470404365078758055954),(540,2312442308819152052944432278290450),(541,12470512453668838203410),(544,968389932053233811),(557,14698619095),(559,616567893005300971421197557963),(561,134704336044232),(563,13825851550),(567,16443343048),(578,16980582617),(584,122408203798455938494070850),(598,119311441690777),(601,14564294809),(602,136903761952921),(606,1135044011537268952),(621,9335137988668561154249),(624,262473513392650549699564290058),(632,16980181149),(644,194620672491619),(645,194621209395299),(646,1441220604195176496),(648,15705358563),(649,16242229475),(650,16242262243),(658,21542994014),(668,1044962122311188519),(673,20106703344301110340738612848971055138),(677,2271889873848535090615370251567138),(678,13282196226605859799080),(689,576529479565557820),(703,103366625961301253300871199),(713,13429734148749316948012),(714,2515288693821595256373964144181282),(715,13429788193594314162220),(723,9335151511563211866284),(724,1135039612953886924),(734,1121528814205984944),(739,846785747288966696202599587919),(743,1878064824006098994),(746,134705611301043),(751,1562782060006162458),(761,13724918087124272185396),(762,13724936101522781667380),(763,13724936103172250435636),(767,435802651637834530272611786782),(773,136355885498548),(787,9335174030106943537182),(797,28992077918),(804,14351864145614343323654),(805,120410415939723),(806,14499438098204019736582),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,3449143),(813,3481969),(814,3514655),(815,3547451),(816,517282369436115811950656172815412319715362),(817,2269453),(819,1121523864993988761),(824,3416349),(825,3514653),(826,3547421),(827,986403780672577675),(830,76171477315273469722001586),(831,19261292638),(832,14499591230488700059682),(833,14647165183078376472610),(834,14794739135668052885538),(835,3187043),(836,3187015),(837,1139547611231617208),(838,3186983),(841,1441249196128043040),(842,247605539200120032794440384522),(843,316947410474823938545774420047),(846,118761685901447),(847,1396182408629731366),(849,11326598117525976858630),(850,3383607),(851,98967724851368),(852,2810167),(853,3547447),(854,133602609111123),(855,3383611),(856,3416379),(860,4722789854223926706202),(862,711649014735487006),(867,2596381185873150654672487250575377),(868,3547457),(869,14647165200672710262850),(870,2028466291749516073564784185065478),(871,14942313105852063088706),(872,1035908187906162790),(873,1089951383434608754),(874,15052993570294320398402),(875,1080944184179867760),(876,247614002861602096447494873094),(877,12212194965348715659298),(878,3481935),(879,3514703),(880,139103724757191),(882,4722848419712927940687),(884,12507189738243388162054),(885,3383639),(887,3449175),(889,3514711),(892,11437373169657520209951),(893,75264192600716640590938286),(896,3514715),(898,1116972981198831736),(899,1053922586415644778),(900,10551929453568162258970),(903,3383655),(905,4722911475605470642232),(906,8560329705972183711912),(907,2170475350252355934763081817276495),(909,1139547610829095128),(910,3357640720225304567830),(913,3383659),(914,3416427),(915,32342381659918175750930474),(916,76171477315285565692346578),(919,1666447868389384242),(921,5050854837021547851609516750110768),(922,127007485706375),(923,986407080080040134),(924,3121523),(925,3416435),(926,3039547),(933,1544791853705740358),(936,3449209),(937,134156726722611),(939,129758144512205),(940,20771641895413477735266988153133924386),(942,4722929494952654913596),(943,2596448045819238029366478682644505),(945,1139547611097530584),(947,38690090808160015501156377),(948,63145348290971402350547985950191345693),(949,129758144356491),(950,986407080080040137),(951,9335142499415081287895),(952,1139547611097399497),(953,1067423488820543582),(958,16644423809),(959,28413114460223453268590614),(976,684627416971264024),(1008,139104932995288),(1023,1044962122311327951),(1024,1135039612953878729),(1026,819735405792378934),(1029,927821796849270862),(1031,963869287847886934),(1033,981864992377716826),(1035,14161633480),(1037,127006881423399),(1039,1292566082363998234),(1041,76171477306278366437531848),(1043,76171477306278366437540040),(1045,1135006073687965820),(1047,9298280541962477576307),(1052,1035947225669820618),(1053,16980582560),(1137,1094495120471548102),(1138,4722789871267900284957),(1139,196819561537603),(1140,196819561537571),(1141,3383583),(1142,2629919),(1143,11843233051280771596310),(1144,113813010866315),(1145,8671005662968670707912),(1146,10551947470165694996502),(1147,1950091627960025114),(1148,113813010899089),(1149,1715941830530826272),(1150,299615645461923308780518637593),(1151,9335174029561080512725),(1152,11806425166162566578193),(1153,1094503917638443206),(1154,1121529911972372658),(1155,27717009502),(1156,3088695),(1157,896342341883292443312474710090),(1158,108505556931442195259129912),(1159,2028448957264014187371642338213922),(1160,3481959),(1161,1914086473058533414),(1162,132506722140360),(1163,38690090862213657397018712),(1164,968389932254576791),(1165,13893189703),(1166,127008023109834),(1167,9150666051479267770566),(1168,113813078196363),(1169,129206509478030),(1170,1058462474557784206),(1171,3547423),(1172,118211392708743),(1173,9039999100585275711690),(1174,1035945575932559435),(1175,28723642462),(1176,1080949679992578107),(1177,792347517355773034457127649312),(1178,113812742332561),(1179,968386083359498375),(1180,86441664500191847218667534),(1181,1094477525801844870),(1182,11585118278274758623261),(1183,1135043461982617785),(1184,837771247731761298),(1185,139104596893867),(1186,2629947),(1187,139104396075240),(1188,1139547611231568050),(1189,1139543212648317130),(1190,316941062027643773381307973646),(1191,13490192537),(1192,16711418009),(1193,1121530463808848073),(1194,963850593868234838),(1195,38690090848697360352739384),(1196,1121530463204606105),(1197,3121473),(1198,316950433158366405584396484637),(1199,119861130018911),(1200,14430052512),(1201,3383643),(1202,2842939),(1203,2580767),(1204,3121499),(1205,1134987379708313724),(1206,1121530461929537689),(1207,28186771550),(1208,16980279496),(1209,16980320409),(1210,16979853465),(1211,2072776),(1212,119861130412127),(1213,117661569892447),(1214,4464634531777025081376),(1215,2629943),(1216,28715198197040638696038417),(1217,1292563883072208918),(1218,2810143),(1219,232759326963731751916523429902),(1220,11584825526706189361181),(1221,2547999),(1222,12765570287405265018909),(1223,1117010367546572857),(1224,16980336840),(1225,108207347069405839422177310),(1226,3416445),(1227,1121530462063755417),(1228,819743103380324406),(1229,14315123807345938333762),(1230,100066228912182),(1231,1062978718233223343),(1232,1139547611231699122),(1233,1094504467595583658),(1234,3416411),(1235,74962367014719950362837190),(1236,34760085711682396609888282),(1237,1134993976173994014),(1238,136350046101534),(1239,139104932995305),(1240,1139547611097399480),(1241,127008023109774),(1242,118211393167502),(1243,136353804197974),(1244,1139547611231748312),(1245,9187528005075795230806),(1246,139104395829424),(1247,837771247530205330),(1248,65289927187888124550340744),(1249,117659422408799),(1250,7637843854910089724038),(1251,14228742344),(1252,1094498968963268755),(1253,113261375897695),(1254,8486484121853924925523),(1255,138548934582331),(1256,576512433376854048),(1257,563001633689305117),(1258,1035930179346415677),(1259,1089973374874959933),(1260,138550143320125),(1261,1117012564959494239),(1262,13208413754460270542886),(1263,1117005967889727583),(1264,1117010365936238687),(1265,8633787858466026315806),(1266,8929278060856559296542),(1267,972895731307430035),(1268,16174620839),(1269,4722789838828884639758),(1270,132505715417264),(1271,16174096433),(1272,3383667),(1273,16174678125),(1274,116009685147786),(1275,118211392684167),(1276,833263249520951440),(1277,4722929496598767927328),(1278,3121515),(1279,37782916841616125547069500),(1280,113809588076679),(1281,316950433453554850310979551288),(1282,38690238458685894813351992),(1283,1445688469694595098),(1284,1745056),(1285,1117012568180719711),(1286,2028404384168011861222355525255174),(1287,9298275992726473170974),(1288,16174129201),(1289,896376796195283413657660768326),(1290,1117021357562339383),(1291,13651153631026661179442),(1292,136349642858551),(1293,37782437010074333683646490),(1294,8929264583050610270409),(1295,601708682491827879064307318814),(1296,972895730904776839),(1297,14020592919508079771708),(1298,129207314800782),(1299,129207784038539),(1300,11806492734450561318944),(1301,113643491664804369251631160),(1302,1139543212648317098),(1303,13651108582383788974135),(1304,118211393175753),(1305,309513723986524442334851178518),(1306,3481963),(1307,11585073225236054728730),(1308,163425616233561760373040824326),(1309,132506990731465),(1310,16175136817),(1311,13873054995715153657912),(1312,9298248997517256466510),(1313,118210788794518),(1314,1058466323049865370),(1315,113643491624267574021652505),(1316,131953073455153),(1317,14020102025498623565884),(1318,14496817295),(1319,968389382498779286),(1320,972895730905194646),(1321,118211393167510),(1322,9335169526511208865992),(1323,118211393192086),(1324,1094495120404332698),(1325,3449191),(1326,968390482010407111),(1327,14698578120),(1328,118211594215559),(1329,14564294856),(1330,113813010899103),(1331,118211594494102),(1332,73450730012249808406995078),(1333,1117025214578606280),(1334,14564384972),(1335,16711885004),(1336,119311240364231),(1337,9298280542513307254996),(1338,1794248),(1339,113813010784415),(1340,113643749955257344492765209),(1341,8486466158039729242251),(1342,833265998635532440),(1343,9187577558973267247304),(1344,16711868576),(1345,1855553423610314812),(1346,981897980679020598),(1347,981897978665754648),(1348,963883579619401744),(1349,117661570023519),(1350,1080981572138434655),(1351,1040450275608510671),(1352,14631485535),(1353,981902376712265752),(1354,1094495119531524243),(1355,12765570287405264789533),(1356,1094495120471548054),(1357,16309305557),(1358,133605831172309),(1359,129207314800838),(1360,1116992766971658265),(1361,1121530462063894697),(1362,136905573990569),(1363,28714017582901922745229334),(1364,1094503917571096746),(1365,120410617782426),(1366,10551929440923711389721),(1367,2842911),(1368,4722911482202540408888),(1369,38690238458685344117882936),(1370,136905372827879),(1371,75264598474127207284015278),(1372,2028466290842674116885172300431366),(1373,1099011915513651410),(1374,136903627784342),(1375,232759023588511171590498803726),(1376,1441220603993653277),(1377,138554640253160),(1378,2454453842596057850413397265711122),(1379,2596457948433337590067419230625852),(1380,13356005721448725102666),(1381,7342524800849396482188),(1382,109413823348873),(1383,136905372786864),(1384,1950089428668399638),(1385,931027632500082307864784535577),(1386,104576031423285595509874717),(1387,23287824478),(1388,32342381659918175750971434),(1389,86441664356061815668711446),(1390,4722929484504072912944),(1391,112712156160054),(1392,35063091961365645899743306),(1393,316950433453554853060027416670),(1394,41210997076767721279143293120773439518),(1395,1139539913509298381),(1396,13577380165530571079721),(1397,133604756594739),(1398,1292563883072307222),(1399,8486475169637500305608),(1400,9187514494833246453960),(1401,14020102025498287628317),(1402,2332709864653637165266163386753038),(1403,38689094571355955815170065),(1404,1085494518957400233),(1405,86441664338047417159204889),(1406,38689094625413994817773590),(1407,27918336094),(1408,25569525854),(1409,576529479565672542),(1410,15200693646216236204092),(1411,14496817305),(1412,86441664446133808216096785),(1413,20771641885508748347590385332159676450),(1414,720663361620238351),(1415,810746350761476242),(1416,16980451527),(1417,116562125758662),(1418,1558361483170791515),(1419,1445725857519599676),(1420,4722789853673566847002),(1421,9187573052624927908041),(1422,8966176068551625236614),(1423,86441553801698162977775641),(1424,28455207006),(1425,14496768145),(1426,1414162721943052317),(1427,118211594469465),(1428,1035945575932575944),(1429,1950127361886519325),(1430,4722789852024635015190),(1431,38690090763120168722120729),(1432,8486488679886425268424),(1433,118761685926023),(1434,1121529911972421813),(1435,1121530462130856089),(1436,13893189767),(1437,9187577558973267239112),(1438,123615100291544634567647238),(1439,86441553801710807428620317),(1440,15906537672),(1441,133605831123122),(1442,1914087023150121030),(1443,118761684885527),(1444,13208413754460270772294),(1445,132506923630797),(1446,1121523315976634537),(1447,9187577560622870356153),(1448,1121523315976364201),(1449,1121529913046130869),(1450,119861130453138),(1451,1661898639633449068),(1452,8560329705974331457736),(1453,1040455772629418119),(1454,1121530463808970968),(1455,1950129011422593056),(1456,11806492700365767835677),(1457,11806492736654013800480),(1458,96718788480621196274278425),(1459,14020966718277151006752),(1460,12765570287404728147999),(1461,1058472370632253645),(1462,8671005660219757420744),(1463,103367400751573946060759059),(1464,1638557),(1465,11806492700365566509081),(1466,1711502557166149692),(1467,1085496717980852429),(1468,819754099772031030),(1469,9298276039463033012434),(1470,9003105606939157643476),(1471,16174915760),(1472,579425459663930110101102878920),(1473,1044962120431968431),(1474,70730646931632093518201032),(1475,8634116677871190270156),(1476,1053962173465329862),(1477,576512433376919584),(1478,1058462474557808840),(1479,123617277192007761833295906),(1480,13892698187),(1481,626470808782878213465056051401),(1482,316950432973840415854866948125),(1483,9187573055923462799573),(1484,1099011913835307155),(1485,576512433108418592),(1486,1711438235534458909),(1487,4722789838828884672534),(1488,4722929492200721350688),(1489,133604757094499),(1490,1121528814004502732),(1491,72846488071511477347352608),(1492,1135044011470176487),(1493,136903762043084),(1494,38690238436163495139737629),(1495,1121523315976560841),(1496,14020610933906588794929),(1497,8670987639222433071242),(1498,132506990272655),(1499,1292603465826500640),(1500,4722929496597962424349),(1501,38690238458685341030416413),(1502,1121523315976626377),(1503,76171292834334579537576138),(1504,76171182131347190535807180),(1505,4722789853673969418269),(1506,13318846477486608433158),(1507,2271899778577775247328590166507564),(1508,86441664446133808216064017),(1509,20771479616325677961960456857401491490),(1510,118761685434451),(1511,136903694680181),(1512,13208337187768711700559),(1513,1094503917571219669),(1514,8560329705974532849870),(1515,14020102025498824941675),(1516,8929206035155875692742),(1517,9298280542513911357656),(1518,9298280542513911234761),(1519,1085494518957547718),(1520,8966203116541158547657),(1521,972895731106193567),(1522,132506990272683),(1523,132506990485703),(1524,1094493471136981142),(1525,1040450275608436886),(1526,1441249196128010272),(1527,76171477315286115515269330),(1528,76171514204260216671240372),(1529,1094504467595583690),(1530,1139544311555875029),(1531,972895730301067417),(1532,1139544311555596466),(1533,139104664559848),(1534,1040450275608510665),(1535,113813010899115),(1536,1085496717980950733),(1537,118761685434439),(1539,8892371093253520957623),(1540,114852675792889122835538027),(1541,127008761258150),(1542,8966180598543021719758),(1543,1040450275608019079),(1544,968390481809039495),(1545,9335137998014275797193),(1546,1139543212648243401),(1547,5132051339918259620950751416254652),(1548,1855553418979311648),(1549,9298244509317235048649),(1550,11806479223655571611689),(1551,11806492736649853075488),(1552,11806492736649853009952),(1553,4722929484504072847392),(1554,828762947891413043),(1555,505134246415729269340753707144),(1556,1139544862318100653),(1557,100067302621214),(1558,4722888963654916227154),(1559,16711901401),(1560,1121528813937426601),(1561,114859759865034833039687712),(1562,1121523865061089449),(1563,9335174030111171870889),(1564,797232803033186448),(1565,14698619080),(1566,15089945614031377539106),(1567,623997044361407791259610415304),(1568,9298240006267967594703),(1569,1121528814138884313),(1570,8929206035155875651785),(1571,127007486197961),(1572,1058472920723677391),(1573,14020102025499160502332),(1574,13208413748962376736809),(1575,93696068076206599713513494),(1576,86441664482175249685929998),(1577,282280554205729115229634494482),(1578,14564286664),(1579,104580053358461655704100890),(1580,128106997825737),(1581,129206508961931),(1582,1094493471136735379),(1583,8929034874177625145458),(1584,1094495119531794579),(1585,9187564043225576104141),(1586,9298280541963685626060),(1587,1094493471136465043),(1588,837771247731761303),(1589,73753441168080973772538068),(1590,1139543212648243404),(1591,86441553801713007995387935),(1592,76171219020334487643455687),(1593,8634058129426230116553),(1594,1053962174002225353),(1595,623996742093032377856529334414),(1596,133604757094517),(1597,139104396075184),(1598,1135039612953657449),(1599,1612345298024734790),(1600,316947408888246302976126484502),(1601,13355924648406880313355),(1602,1040450275608486035),(1603,9150666051479267909830),(1604,1121523315305160857),(1605,113812742463647),(1606,9187316319954551423129),(1607,113812943519879),(1608,103367400751576146292432918),(1609,103367400751576146292432966),(1610,71032730812578761746538634),(1611,14563909785),(1612,129207784546474),(1613,37783396492985339107278880),(1614,8966090515553747280019),(1615,73450914551754191149842636),(1616,601707171482019217629267410998),(1617,1121529913046163637),(1618,10551947455322220896270),(1619,13651113095330338922551),(1620,972895730300936330),(1621,132506990272685),(1622,284754923200816826941062717462),(1623,98416425255046),(1624,8966135548799832473746),(1625,1094498968963571890),(1626,73450582456316567458594962),(1627,581896503817847971900982624455),(1628,8523413684433464967302),(1629,11806492700365230940177),(1630,127007485845639),(1631,986406529988247702),(1632,1040450824424702118),(1633,48060409819999336426815512),(1634,1040455773166624934),(1635,1040449725651321031),(1636,13651113095330943262802),(1637,13651113095329265180727),(1638,11437499272096421175334),(1639,977399330801049742),(1640,245127845437653925773738852358),(1641,128107534688406),(1642,9187577545776375971992),(1643,76171219020321291960393870),(1644,1121528813870399654),(1645,1040450824827379878),(1646,1049465171377447046),(1647,136903694917816),(1648,13691519129),(1649,136905372827849),(1650,837748703112060986),(1651,1080977172750008378),(1652,7600896314770914394139),(1653,8855274911783164182555),(1654,1085496717980573866),(1655,16913399937),(1656,810742502202261534),(1657,711647913545687070),(1658,9298276039463032791218),(1659,1094503917571063974),(1660,1094503917638443174),(1661,139104395583661),(1662,1139539913509036205),(1663,1139543212648366256),(1664,14430077088),(1665,75264635254997872939532440),(1666,9298248963432396005392),(1667,1139547611231781052),(1668,8486321992267675230262),(1669,1058470170803527855),(1670,138553096478876),(1671,65289927304997658451706002),(1672,8744567432890773913630),(1673,1085496717980590253),(1674,1711436585663078508),(1675,1769505),(1676,111225898316026438285582384),(1677,139104932995248),(1678,132506721837225),(1679,12765628835850292420634),(1680,1139544862318485692),(1681,1094503917571219657),(1682,2776773570728467866103904227680831840124452894),(1684,616563963369103319538423021598),(1685,1121523315976249510),(1686,1094503917571137735),(1688,133605831049416),(1689,601709891565221448482181660702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa452c805715c9 0x143c05a858107be 0x10742e087f68053 0x1f8a0edc09d0ef2) (w 0x143c05a8581043a 0x175c31a8b7a874f 0x125c3af43df889a 0x2dc08d879d15cb)) (q (w 0xa6c2f0842713ea 0x7640eb87e51766 0x1fdc678864303f2 0x2fcc12085990c02) (w 0x30162f1850f0b02 0x1f940ee83511765 0x46c3ce84970ebe 0x18f421389f5016e))) (q (q (w 0x30143fe8b7b127e 0x1af41ef8b7d0bc6 0x302c3f6897b074e 0xee41cc839d077a) (w 0x2d45f9802906fe 0xa6696850f0ff6 0x2fcc2c082411a51 0xdf41dc839d0676)) (q (w 0x17f42fd8d2d0a1e 0x155c68840b58052 0x32dc5ac8c9917e6 0x143c50f80b50706) (w 0xa42fe85fb1a5a 0x14dc0188d24816b 0x2fcc1208cf10aae 0x1af21d3c0290a1e)))) (q (q (q (w 0x14dc38a80310532 0x32641fd83a687bf 0xa42fe85fb0706 0x18fc3b943a78a1e) (w 0x344c10a87f70af6 0x34a428781c307be 0xee42aa839912f6 0x17f405a85e1074e)) (q (w 0xa4696850f0bc6 0xa4419440b58ffa 0xf7e28783a78bb2 0x188c5d98bd3196d) (w 0x30c14e82d306ae 0x1d7e28785d70bb2 0xf7c3af82970651 0x287c06186bd073a))) (q (q (w 0x143c05a85d70bb2 0x268a05ac0291a5a 0x2d4467885a11286 0x17e419385d90522) (w 0x117c2eb439d8a1e 0x8642bd858107ce 0x143c014839d016a 0x302c16a862487bf)) (q (w 0x17ec1c183b90aaa 0x33c410c8c9907be 0xe7405a829116a2 0x1bea1efc50f0052) (w 0xee42aa845f86a6 0xa7458e8c990706 0x1428785fb0bfa 0xa41ce80b50016))))) (q (q (q (q (w 0x143c1ef832907be 0x7ec0ed43df8052 0x9040278cf103ee 0xe6419d404f8fd6) (w 0x34b42c08c990706 0xa41ce80b5000a 0x143c1ef8b430bc2 0x289c696804e83b7)) (q (w 0x155c29b805b17e6 0x2d40ed821919e2 0xf7c2ec85fd073a 0xe0a014c50f0052) (w 0x2efa027c59b0aa2 0x1804027856506fa 0x17645a185fd016b 0x2fcc65c8cf10522))) (q (q (w 0x1402d821d0432 0x240c287853d03fa 0x77c35e41db8052 0x175c2ec82210186) (w 0x8820fdc5fd1946 0x30c14986bd03be 0x2d210cc5d70bb2 0x33c40fd82190c06)) (q (w 0x14f40fe82410aea 0x76c01489030a1e 0x7741a88220816b 0x1d4417886168527) (w 0x1fbc4af84c30dfa 0x77c35e8d330896 0x18f414987e50fc6 0x18045bd87fd084e)))) (q (q (q (w 0x8643fd85e30c06 0x143c29e81c703f6 0x76c01489030a7e 0x2d605a8bf3078e) (w 0x2d467882150fc5 0x240c287853d03fa 0x1d242fa40b58052 0x16dc13085fe83b7)) (q (w 0x1fac27b89070e62 0x289c1f280510fde 0x1f8c0ef86bd1a66 0x190c1e186010bae) (w 0x1fec3fb856519e2 0x14fc1ce85990b42 0xa4481853d03fa 0x2d42bd85830b02))) (q (q (w 0xd4c14e40518a1e 0x17643f181c703ba 0x7f42b2837f0c1e 0x71c01489030a7a) (w 0x15ec0288c990b56 0x34c2028c50f016a 0xa448180510aaa 0x14628780b51932)) (q (w 0x240c0288a9b009d 0x143c05a857b0052 0x33c414a8b4280a3 0x14f40fe8ced009e) (w 0x2d42bd80291206 0x269a0fdc0510a1e 0xe0a10cc37f0bf6 0x8645bd833b8aaa)))))) (q (q (q (q (q (w 0xa542eb8cf10b42 0x240c29e81fd0186 0x2d464c857b0052 0x1460fd80510a1e) (w 0x86667885a10c1d 0x8640e386010b55 0x17645a183830aaa 0x15ec64c81fb00a2)) (q (w 0x240c29e81fd016a 0x122a014c50f0052 0x71c1a7405185c6 0x244c59040b5869a) (w 0x10bc3bf41fb8a0e 0x21c424b87a68433 0x216c24b87a4869b 0xe7639c862e869f))) (q (q (w 0xf7e24183bb15dd 0x1fe229ec0f90fd9 0xdf466b45ff8052 0x1d7e0c28afa8df7) (w 0x1dce24183bb0c49 0x244e1a883590fcd 0xaf249fc4eb19c1 0x18c4063827b0bc6)) (q (w 0x1ac44ca815b063e 0x213215ec33d0ce2 0x101427d8a8508b6 0x287e2368a90934f) (w 0x2da2513c6411841 0x3c5874afb89f2 0x2c7631e8c4a961f 0x15fa525c63f1495)))) (q (q (q (w 0x13d4648457f89fa 0x2b5627b8ad496a3 0x2c2254bc4f9152d 0x13e449c4b0989fe) (w 0x171e27b85c696b3 0x2c7a5b4c4fd16dd 0x18f45b14b1f830a 0x2dbe27e8c5096c7)) (q (w 0x1dca602c1af19a1 0xe0458947738956 0x10e61ba84389627 0x28e234bc4f70d2d) (w 0x6446564a398356 0x245e32189169843 0x2b62559c63d1565 0xdf45984ad989ee))) (q (q (w 0x2eee31e8bba9663 0x27ea4aec63f12b9 0x146c5e549fb8c82 0x1dfe27a877e9797) (w 0x2d9a585c5191615 0x146c3ac4b678c82 0x2bd627c8af48eb3 0x261a2a1c5190a85)) (q (w 0xa4c172498789fa 0xb96323836e8527 0x2b8a1b7c4fb0e2d 0x19145d347178c7a) (w 0x1cce31f873295c7 0x324a569c64515a5 0x12ac6224ba789ea 0x30263218c089897))))) (q (q (q (q (w 0x2e4a372c4f70dc9 0x13d44d44b9386fa 0x308e3208c229353 0xb921d1c6410745) (w 0x13d410c42e584d6 0xc33280788433 0x2d0c30785d880f3 0x199613985c08c1f)) (q (w 0x27ea628c3e111f1 0x324e4398c91868e 0x78a651c5070a51 0x142a018c0310a66) (w 0xe2c46645338e1a 0x26545254cad9132 0x334602d8412996f 0x335e29b8c0b0ac9))) (q (q (w 0x34463c7841d111d 0x349644b841d0f2d 0x349e466854111c1 0x15ec2bc805b0441) (w 0x34b634781d29a53 0x1af2045c08b191d 0x16da697c08d0112 0x32642d54b5796ae)) (q (w 0x150446e45ab8af6 0x179445448c99192 0xf342b84d31914a 0x34d62d285be9a67) (w 0x34de54b89690c61 0x1a269cc3c30075 0x21404e44038806 0x14f629e879c9a77)))) (q (q (q (w 0x29b2305c60b1851 0x126436c4d3d89d6 0x34fe21086ce8933 0x6da6a0c41d1131) (w 0x350e004800d001e 0x235a6a2c00f0361 0x1a526a3c8db0bca 0x1a1435d4d49845a)) (q (w 0xd3e1a7884c8d77 0x158261fc469187d 0x9442094c5998b2 0x35362a086169a97) (w 0x2cca6a7c4470bad 0x48432a4d51888e 0xf9c33b41238246 0x354e5ba86228cef))) (q (q (w 0x121c24683b914c5 0x106620c86d494c7 0x17326aac49716a1 0x1a046964d578e76) (w 0x18f45808b1c9ab3 0x131435686309ab7 0x24bc48387010eb6 0x35764f9862e8d5b)) (q (w 0x1faa6afc5530b81 0xa43fa4d618716 0xb326b2c7f91ac7 0xe742e64d67850a) (w 0xe763208337050a 0x15e02b805b14b1 0x1e746b4ca650f45 0x129462a8d6b89f2))))))) (q (q (q (q (q (q (w 0x35b63d78a871526 0x13f43ce8c8b0f45 0x35be3d684fb0f56 0x103c53684cd151d) (w 0x1eb43d7839f09aa 0x1e8a6b8c4fd09f2 0x35d63ce8d7386b6 0x29343ce4d719ae2)) (q (w 0x2e82526c7ad09fa 0x1dd42c2834704d6 0x1bec0c1819d0f6e 0xf843da8a4d0a06) (w 0xe0c26c879b0c72 0x135c3de84d509a6 0x35a43d684fd0f3a 0x29363d684fd0f3a))) (q (q (w 0xe0c52683b91add 0x103a526c4d509a6 0x29b439b4ba1899a 0x134c1c18a4d0726) (w 0x9ac4ae473789aa 0x104c1fd8a5692bb 0x298a526c17d02f6 0xfec40b83e51986)) (q (w 0x129c52685029ad3 0x1ebc27c879d1526 0x35ac3d74a4d8e6e 0x330c5294d6b8e6e) (w 0x1a746b583e51ad2 0x13e43ce8a93143e 0x330e39b8d6d0f5e 0x6743db895d0ee9)))) (q (q (q (w 0x35ac28188230306 0x18a46b8879b1a1a 0x29346b68cc30f6a 0x1cdc3d784f90f3a) (w 0x25760cc85029047 0x13e43ce8d6d1046 0x122a411c7370f5e 0x1294281841502f2)) (q (w 0x1ef44bb8a4d8726 0x2a4c27c879d1046 0x35d239bc7370f5e 0x1cde39b87ab09fe) (w 0x3c00680090e0d 0x3c00481b29047 0x34004880a9527 0x4943e74cc3801e))) (q (q (w 0x35ae0b78b591ad3 0x18da6b4c13b1ad1 0xf3438e4d6d8c3a 0x3b406d87ac9adf) (w 0x4c409d87be9ae3 0x13dc27c87ea9aeb 0x35e609387c69aef 0x35c43d280dd1099)) (q (w 0x35f64d28ad49af7 0x3400780090da1 0x317e0078c5e8da3 0x238a6bfc447197d) (w 0xf7a6c0c3bb077e 0x14bc05d81b507c6 0x2a6c6a888e30bb6 0x36041c18c5508d2))))) (q (q (q (q (w 0x111c5558d7f14b2 0x361631f8b209b07 0x1d7a6c3c0ed059d 0x6341b44d89824a) (w 0x11c1094d8b85de 0x6ea6c6c31d063e 0x363e28e81e90556 0x1418483030209)) (q (w 0x2abc54b4d918016 0x332e2178cca9b27 0x2c5a6cac19b12a1 0x2b7258bc50d0c82) (w 0x191446c4add8c82 0x6343f94d978c8e 0xbc45cd4d998f66 0xd1c3208d369737))) (q (q (w 0xc241858cc29a6f 0xa5e14b85da9b37 0x131a6cec19b129d 0x60c51345df8bbe) (w 0xee42e0850304c2 0x24e26cfc40f0776 0x1afc3f6895f11d6 0x13646cf81991136)) (q (w 0x140c0c1841300da 0x18ca49cc40f0772 0x1b245134d9f8c82 0x1f3419e8d9f0eca) (w 0x9845f385831272 0x17041dc85030306 0x24e620783830776 0x2e3a2c9c72b0b25)))) (q (q (q (w 0x31044bd472b8682 0x30f43a44b8f92be 0x7222f9c2ab0be6 0x2d6a0e4c5e50be2) (w 0x6e40ea4b5b83be 0xa14666801d1b1a 0x368635786a51ace 0x2c5a6d1c01d03a9)) (q (w 0x36962c28b17866e 0x16da3acc3b10eb1 0x28926d3c6170c56 0x1fc39a4da980da) (w 0x186c1d8866080ff 0x1b244ca87511692 0x18ec57f896f1222 0x36ae2a083371b0a))) (q (q (w 0x206042808112f5 0x183a6d6ca350ad9 0x2244aa4daf838e 0xf8c4fa4db1811a) (w 0x36d609b86489b67 0x25ea6dbc2611845 0x2c744534db98826 0x12ec3114dbb914a)) (q (w 0x143c0eb8d2a9b7b 0x34ae12d8a2483af 0x49444d84d90f99 0x197c1908dbf8276) (w 0x15dc12d8db90c76 0x1fb419b86410bb2 0x257a2bbc8a10416 0x158a695c97b1a56)))))) (q (q (q (q (q (w 0x34ac2f183370c82 0xe8a2bbc8a10aee 0x22941428d2b0416 0x15de450884d0aee) (w 0x147c45189bb0b81 0x16146d68d849a57 0x370e29784149b83 0x27cc2b64dc58b82)) (q (w 0x82c1278b21146a 0x23dc31d4dc78a0a 0x37046e388a291ef 0x371e282820b0c82) (w 0x104c39a805b12a9 0x25ec4af844d04b6 0x159c2888dc70e6b 0x372e1278d2a9b93))) (q (q (w 0x15dc2ec8dc90bb5 0x9bc4074dc990c6 0x27ec0c487cc9b9b 0x89c005844f09b2) (w 0x2d0c2f0860f038e 0x373e43183370c52 0x16142b689fd0c5d 0x93c12d8dc51146)) (q (w 0x14142888dc712f6 0xcdc320898f1b9e 0x37242f185670416 0x371643187ed0aee) (w 0x241c3ad824f1ab9 0x31926e3c3370c82 0x25ec4af8dcf9662 0x2ffa6e3c6291b8e)))) (q (q (q (w 0x241c2b7897b078e 0x1614317875b0e46 0xcdc3208dc71146 0x2e8a5ffc5670416) (w 0x1c8c483856d0e6a 0x372c2c2862f0eb6 0x19046e285fb17fe 0x218c2bb820b066e)) (q (w 0x18ea39acdc90bc6 0x263c6b3836902ce 0x213445283370c82 0x16145f288a282cf) (w 0x28d4283856d0b06 0x82c19b831d0d6a 0x34ac12685368d6b 0x292a5d1c89f1376))) (q (q (w 0xcdc18e86af0eb6 0x2e8a5f2c8630416 0x1afc0b38be50d6a 0x1acc357865f0cb2) (w 0x229428a8285063a 0x82c2bb85670e6a 0x1fb44318337109a 0x29ac5f3841482cf)) (q (w 0xdfc49c4577976a 0x98428646b39652 0x18bc3b286c90b82 0x17645a185e3009e) (w 0x19044d1850f0b06 0x15cc35946b5866e 0xe0a359cb6b0aee 0x253c3e6846109d6))))) (q (q (q (q (w 0xda43d681830312 0x25ec48386bf1b16 0x190419b87ed0d66 0x1cd635a85d90bb6) (w 0xf84317895f1601 0x1acc2bb85810b06 0x158a2bbc3370c82 0xcdc2bb856392f6)) (q (w 0x1ad439a85e30c82 0x1ace6d785aa8aef 0x255235ac6411b55 0x36c46dc4735811a) (w 0x25ec4af83e1089a 0x160c5018c791273 0x25ec4af83e10afa 0x143c44f85410d6a))) (q (q (w 0x15dc45186b30a0a 0x227443b88a7131e 0x1904314884d101a 0xf642be4577866e) (w 0x167440746b38b36 0x188c55283090b7e 0x9846c587ad0976 0x24e44838add0d7e)) (q (w 0x190419b87ed0bb6 0x140c0c189fa8d6b 0x2f963598a6f1747 0x2b743ad82611ab9) (w 0x178c5f2897b120e 0x1ad619b86410d6a 0x203c5f2c59d1955 0x188c31285fd0ab6)))) (q (q (q (w 0xb9c17787ad0976 0x19440746b58d6a 0x2a9401a83090146 0x12ec3e68a7f0c46) (w 0x1e243d681830312 0x9841358d8b06d2 0x24e44838add0d7e 0xcdc3f688a30bb6)) (q (w 0x12dc5d140658c82 0x178c2fd856316da 0x19619b864100ca 0x1a6429482c11b19) (w 0x16442bd86830a0a 0x197c488862f0b06 0x241c31d8b210eb6 0xba417683370c82))) (q (q (w 0x2db41dd8a9e8147 0x14fc051897b12be 0x188c31285e30bf6 0xb9c17787ad0976) (w 0x227c35a88a300ca 0x196450880d113a 0x2ebc3ad897b120d 0x2d0c2f183830c5e)) (q (w 0x143c2c183291932 0x21342bb80651346 0x19645083370c82 0x3682051c6ab1999) (w 0x11c32986910d36 0xc7418f801d01c6 0x1a9435782cb1ace 0x28c3b24563850a)))))))) (q (q (q (q (q (q (q (w 0x280c317839d0a42 0x18a4453898f1a62 0x213445283370c82 0x359c0b5831e8147) (w 0x1a94357890702d7 0x229414283370c82 0xcdc3208a83073b 0xf844af45218b06)) (q (w 0x1d6c483857792f6 0x12d431185e30c5e 0x148417382ef0f5a 0x15ec2c085830146) (w 0x213444f85131932 0x28e3f683370c82 0x60c4a883371b75 0x1d6c6c583690f5a))) (q (q (w 0x203443b85630d7e 0x22943f683370c82 0x14145c74521909a 0x158e4f889070b9a) (w 0x1a642e6873d1b19 0x16442bd86830a0a 0x158c3ad862f0b06 0x188c2a789bb0bc6)) (q (w 0xbbc3d684bb0c4a 0xb9c4c782ed05d2 0x2274051851f0a42 0xcdc3208629101a) (w 0x213445282851142 0x2ed46e1406580ca 0x315447c40a38b76 0x63c3c488010a06)))) (q (q (q (w 0x160c55a45218306 0x10541f187348ac7 0x2cc41c183b91072 0x2d0c22685e31746) (w 0x25ec4af85e10bb2 0x1a0e2b38511066e 0x60c0c4893f0f99 0x362c1b486b58f5a)) (q (w 0x1cf648387358d7e 0x1fb419b86410d06 0x13342af8c588d07 0x257c5988c650706) (w 0x37342df493992f6 0x160c2c288a30ab6 0x24e4483875b0c5e 0x178c2fe84bb0c4a))) (q (q (w 0x17843d685d91686 0x1a0c173898f05de 0x1904314884d0a22 0x1cf2341c567066e) (w 0x297a39ec3370c82 0x288c05144438886 0x110c2ed85e10bc6 0x14841b486c1132a)) (q (w 0x28e32086291002 0x23e403f83e312a9 0x11346d2826b0f12 0x60c0a844438bb6) (w 0x1b243a883690c32 0x178c31787650ec2 0x228c2c286410886 0x54619b85670146))))) (q (q (q (q (w 0x2542221ccb70d81 0x24e63d685218306 0x19042218d8b06d2 0x28c4518151114e) (w 0xcdc39e897b12be 0x28e42685670fda 0x1ccc1358b230f11 0x12ec31289bb0b0a)) (q (w 0xb9c4c782ef0f5a 0x1a0c28f80a302a3 0x28e0328337109a 0xcdc320839d0e69) (w 0x17ac3738436873b 0x4ec2e685d10d0a 0x1ae439d820d0266 0xcdc3208aff0746))) (q (q (w 0x2cc42698c64886f 0x9ac4ad8cba8d07 0x6843c487cd1496 0x1a0c4518503034a) (w 0x10dc4bd895f0976 0xbb417482ef0f5a 0x227c283839d131e 0x1904314880d113a)) (q (w 0xa142b387ed066e 0x17021cec84d114a 0x5941b4443784a6 0x241c35c8b2d0d7e) (w 0x1a94357816a8d07 0x24e46dd416b850a 0x1afc3ad8d8b06d2 0xcdc320868302d6)))) (q (q (q (w 0x213445282850fda 0x28c1ce851f02a2 0xcdc426816700ca 0x63435a406590c6) (w 0x257c09d86b88147 0x113a0a8c7ed1136 0x131a0b3c5e11686 0x1920b5c6330ad2)) (q (w 0x15442e0406586b6 0x1a0e0a28a44873b 0x97a35ac0e90c91 0x1b40e586e78416) (w 0x1abc0b882c9063a 0x28cc35f88eb0d4a 0x1eb46bd82ef1b16 0xb2619b8641109a))) (q (q (w 0xb9c4c784bb1aa5 0x1abc35f875b06d2 0x1cce3e68125063e 0x1afc3578dbf063d) (w 0x19413d826106d6 0x1cd643183370c82 0x9ec0a884d90e65 0x1fb419b864100ca)) (q (w 0x5463f680a310c6 0x1eb40c687350591 0x19413d886302a2 0x33fa032c35b0fda) (w 0x2abc56a41518aa6 0x323c1c142c99612 0x1cd612e84148e67 0x1cf603284ed1151)))))) (q (q (q (q (q (w 0x228a49cc1a512e9 0x191432388a712a6 0x226c4af898d15ae 0x109c4bb84d70972) (w 0x257c483495b8bb6 0x19141b486bf09ae 0x256c2fc88a7131e 0x1f3419a80651152)) (q (w 0x10e24adc8630e7a 0x3244c683f50196 0x19c44d2815d02b6 0x257c47a871d0cf2) (w 0x25dc26b83ad1136 0x4944ad87ad1af6 0x171439e87cd066a 0x1944548863113a))) (q (q (w 0x115c2fb40cb8fda 0x17de346864e87eb 0x9ec14280cb1149 0x3622065c84d10c6) (w 0x1cba346c125103e 0x494503472f8bc6 0x1564175880e8e7b 0x25dc25d826f04e2)) (q (w 0x191c173898f1146 0xbae130836b06ca 0x38c074803f0c91 0x203e0928adb02de) (w 0x193a40fc4d712bd 0x19740ae8235101e 0xba418f86b70ce6 0x21dc1b5836905da)))) (q (q (q (w 0x494426880d113a 0x19ce2ac85c0846b 0x191c4538d1b1145 0x1cf417582350c8a) (w 0x207c3f684ed0f9a 0xcd427687cc846b 0xcd43464235846a 0x8d43d684ed0f9a)) (q (w 0x213443180cb103e 0x28c3f680651152 0x28da032c35b0fda 0x16fa065c6bf0d5e) (w 0x8d62ac89ed0e36 0x2c22175c6431a99 0xecc2a6467f8cfe 0x18921d9c5290a5a))) (q (q (w 0x27b45a0454d8aaa 0x19441a468d8b7e 0x1cf60998db480cb 0x38c35a47ad8c9e) (w 0x203653785028d6b 0x203e06a82e70599 0x174240fc4eb1019 0x14241fac5cd07ea)) (q (w 0x193c32b86870e92 0xc9e28783268d0f 0x6ec28485e90b99 0x30c14e489d8e16) (w 0x263e6bd87ec92b7 0x76e32b845903b5 0x16fa346c4650d19 0x91c2be49bb84e6))))) (q (q (q (q (w 0xd5c41a4a03847a 0x20c2094a0780ca 0xae415b86369447 0x291628385d09467) (w 0x2fe251eca3d06d9 0x2a0e2878a5f8522 0x185c30d84590be9 0x165e1f985968beb)) (q (w 0x169a56ec26118f5 0x1c841d945a78c0e 0x2ed60d1881e971f 0x25da4e4c2991391) (w 0x17943ee4bff9726 0xbc43e24c798fb2 0xa3e351828e991f 0xe001866d0281))) (q (q (w 0x5065bc855b10ad 0x19b61b8837508f5 0xa3e0d680af051d 0xbb4351c26706d9) (w 0x3b457687089957 0xd2635d834895db 0x193a35dc3470f95 0x1dc0014cb785d2)) (q (w 0x157c3124cff80ea 0x2a5a6aec3831a57 0x2a843d24da1885e 0x3843ce4aa19432) (w 0x2fb26d2c46d1af6 0x345494dab85ce 0x181c18486229527 0x36c65c685789b5f)))) (q (q (q (w 0x36d63cb82f10f01 0x36e63eb834711b5 0x36ee3eb81271161 0xdd443c86e510fd) (w 0x370e13d86b89b7f 0x371644581310f95 0x371e28e85190c29 0x1fec3f282f11715)) (q (w 0x372e2a786249b93 0x373644d80ed109d 0x54e002800702a5 0x238215ac2b5161d) (w 0x211a6e8c7db068e 0x19a40784dd38276 0x346068811881e3 0x109208cc6bf17d9))) (q (q (w 0x1ae2212c6cb0dc6 0x17f43114669850a 0xe2c29646e38612 0x3756021865297db) (w 0x375e44885851125 0x225a647cc8f0fb5 0x1b5a6ecc84b05e2 0x376e0068009001e)) (q (w 0x207445e8881121d 0x3776036809e921f 0x2ad2121c2431a69 0x5942624d358b46) (w 0x2a4a6efc42f16a2 0x80e1018de1847a 0x378e587800f02cd 0x21a44368d4d10e1))))))) (q (q (q (q (q (q (w 0x379e58781669bcb 0x37a64398b590ff9 0x1dda6f5c41d0f31 0x379a6f6c783024a) (w 0x204a6f3c00f1a86 0x37be007800d0012 0x18ca6f8c30301fd 0x34a26f9c8991bae)) (q (w 0x261447a4df58b32 0x37a445b4df796a2 0x21cc09d88b69bd3 0x24741fe85be9bf3) (w 0x1f420a4dfb970e 0x18e031809c9bfb 0x235a6ffcc870915 0x37fa700c8db1566))) (q (q (w 0x36cc48e4dff873e 0x321c48f8a8f143a 0x236248fccd7073e 0x87c2c04a8f9c02) (w 0x340048d44843f 0x1f1c093886499af 0x2b6c47a87ce9a8b 0x38062c28b029b67)) (q (w 0x34e2701ca4b1161 0x92c2014d398412 0x100e0478d2e8497 0x3692697c1a91b1d) (w 0x190c68c4d8f857e 0x182e0e3860a9a33 0x352234ac1ab0d29 0x146c5e34d498356)))) (q (q (q (w 0x7260d781c8978f 0x24fa55fc4fd157d 0x6b413e4da5833e 0x19fe27f867e84fb) (w 0x198227ac4f51bbd 0x13dc68f46618c8e 0x72628e81c89a3f 0x2a4a5cdc6451735)) (q (w 0x35843f94ddf8482 0x140c50484be9ac3 0x38161a68862897f 0x349a703c1310fb9) (w 0x1f5a704c7131566 0x33820c2c7f7030a 0x19b443b4ce189aa 0x1c4c70488c89c17))) (q (q (w 0x38362f287bc9c13 0x22646568073130d 0x22a43fe87990f7a 0x2a3e7048a8e930f) (w 0x1b620c2c1850f6d 0x236236cc529003e 0x192c3834d259a4a 0x346420e85851bae)) (q (w 0x34fe20f8d3e9c13 0x26326a5cd4b0af9 0x1abc4b1831f0ea6 0x13545368aee8ea7) (w 0x2f2c68a4e0f888e 0x37fc0fe891e9a2b 0x262248fc7ff198a 0x2ff41c14989867a))))) (q (q (q (q (w 0x37fe2138aee97fb 0x149a688cd11118d 0x35a43f74c039806 0x6cc2d54e119aea) (w 0x384e1ab80528b57 0x222a70ac07d18b5 0x14f270bc86115fa 0x375229ec0d5173e)) (q (w 0x192a6eac1bb002e 0x138c3ed464b8112 0x23c602d88f09c33 0x1a8a522c42f1489) (w 0x29541c146a385f6 0x28b411f860a9c37 0x28b4307423f9bea 0x6dc0d981c1036a))) (q (q (w 0xdf41fe8a6a8383 0x29e2305cb89081e 0x8ac1464a7985fa 0x37d61ad8052851b) (w 0x30605f80c10bc1 0x387670d8cd3128d 0x22863fa84fd1141 0x222a70fc3571385)) (q (w 0x35de6bb87ef09fe 0x388647088fd0f79 0x3042711c3571395 0x29b4599848b087a) (w 0x1fcc27f888e887b 0x30460c687aa9667 0x38963fb84ff1125 0x210442289d91935)))) (q (q (q (w 0x149c24c861a93b3 0x1afc361870f0ea2 0x1504480841f0842 0x1fca20fc2fd0c72) (w 0x1ff2210c8ad09f2 0x223a24cc8b709f2 0x25da713c8ad09ee 0x13dc4494e2986fa)) (q (w 0x13dc3c54e2b9162 0x290427b84229c5b 0x290664987c68847 0x202e35e84ff1015) (w 0x29b426b862516f5 0x111c6c18aab153a 0x1ff427f88989927 0x29044e789fa9c5f))) (q (q (w 0x1af427c88129483 0x22c427c87f69027 0x20dc27c87e29c63 0x38ce490840e8fc7) (w 0x248448c4e358726 0x2243f149198902 0xd5c3f149218826 0x255427e86bc9c6f)) (q (w 0x227c27e87f28d7b 0x228c27e87f6913f 0x294c2208a4e92ab 0xe142138b268883) (w 0x1d445a48cc90c2a 0x1d6c3b0870f13e2 0x293e2a085070c72 0x2c9e45784f90fe9)))))) (q (q (q (q (q (w 0x2252527ca4f1811 0x13fc4484e3989fe 0x38e43fc4e3b8fea 0x293e2f28a4e9c73) (w 0x18e431687391991 0x290617e8a408e73 0x31125abc63916ad 0x13e43fc4e3d894a)) (q (w 0x15dc60d4e3f9166 0x2cc428188391876 0x1db41c1457792be 0x1db628084d509a6) (w 0x1db63b6845b0a05 0x24644094b319c3e 0xffc41349198906 0x306e305839314d6))) (q (q (w 0x702598cb311c6d 0x9d40314e1f87ca 0x2cc2031c07d001a 0xd1c4be407d86b2) (w 0x22dc27b889884eb 0x316e0438c5a9663 0x321465481b71989 0x1f47114c85873e)) (q (w 0x218427f87e680fb 0x1f271bc3371c47 0x10743c5407d86b2 0x20cc27b88369c83) (w 0x38b671687869c87 0x39163e584f70f9d 0x218e43184fd0fcd 0x1f43f284ff1095)))) (q (q (q (w 0x320631c8c8089ff 0x272e71183531395 0x13fa29cc53f0a71 0xf5c5364e4785e2) (w 0x1f9427e884c9c93 0x13f43fc4e4b80fa 0x39360ab8d310bca 0x1e263c484fd0ef1)) (q (w 0x16fa727c3531385 0x26cc5c383fd04aa 0x213a12ac91d198a 0x394603e87e509f2) (w 0x29b2729c3d914d9 0x1a746424e558b36 0x395e48e83e51ca6 0x13e643284f90fcd))) (q (q (w 0x394272cca6d12bd 0x95448f4e5b85e2 0xbc472542558a2a 0x397e12b89c29cbb) (w 0x32124c7cd8f131d 0xf6e48e8b8707b6 0x1a7448e83e51909 0x161439c8b329cc3)) (q (w 0x389421385e30aaa 0x2f743b986230c4a 0x38bc71c8e4713be 0x14e430b4e6385ce) (w 0x1d843558751059e 0x122c60480d50eca 0x18e440083991c4a 0x38bc2f28e3b09fe))))) (q (q (q (q (w 0x135c1ef85a88a73 0x185a604c4d514da 0x33244f8874d18fa 0x293c7128c09084e) (w 0x38bc2f284d50c72 0x14e471d8b3309ae 0x29b4269838309ae 0xd4c711453989aa)) (q (w 0x2741308279162e 0x69c18681c700d2 0x38bc26c84d500fa 0x414002802709ae) (w 0x1ce42f18623022a 0x161459984270892 0xf7c66983c30abe 0x2f745398e250aaa))) (q (q (w 0x1f4281853913be 0x398c28a8e2f1c72 0x29b426983831c76 0xbfa13cc4d709aa) (w 0x189426685550a26 0x391c4ef8bdd0ee6 0x13541c18a6d09ae 0x14e6173827909a6)) (q (w 0x27a4129802303c1 0x15442e0853b078a 0xb3c40d86168047 0x1d0c4f886ab0e9a) (w 0x8c17f85050b96 0x122c21384cd01aa 0x1f431c83990906 0x23ec316473989ae)))) (q (q (q (w 0x2f9c2e0858304c2 0x60c31c848307be 0x185c29f8a3c9037 0x1d943b086c90ea2) (w 0x13342bc85830c5a 0x140c0c186391036 0x135c71785e50e72 0x135453684d30706)) (q (w 0x359c4e5476189fe 0xbfc2668a6301aa 0x1aac26a84ff09ae 0x38942a086170eaa) (w 0x1ce459985130ec2 0xe0c53684ff0c72 0x14e413c84d309aa 0x38e426b8e2f0bca))) (q (q (w 0x144c26682fe8a73 0x2f74539855507be 0x29b426b853913be 0x9e426984d50706) (w 0x45468742798eda 0x32cc5bd80bb0ee6 0x25845368a6300fa 0x134c26a838309ae)) (q (w 0x391c58b4539888e 0x199c33b89df1c46 0x2e4687880b022a 0x160c2b9826114b2) (w 0x298c03e8be70b82 0x25846c08d511c5e 0xe6429c851109ae 0x13541c18a6d11c6))))))))) (q (q (q (q (q (q (q (q (w 0x1ce613c844709a6 0x1d341668aeb0c2d 0x2d2438c870f0d56 0x13fc31c8e470a82) (w 0xd4c71b89fa89ff 0x187c17385e308ce 0x389427f89df0ee6 0x60c29c85050e72)) (q (w 0x38bc53180d512c2 0x2ccc1c28d8109ae 0xe0c53688e30732 0x9e422384d309aa) (w 0x29b40b0838289ff 0x135413c84ff02c3 0x15dc4aa427989a6 0x18b40e5858519b6))) (q (q (w 0x1d3c3558995059e 0xbd445086190eaa 0xee439b898f153e 0x18e424785010966) (w 0x135c0ab8e4b00fa 0x134c26a838312f6 0x13f43df44ff84f2 0x14e613c84d90f9a)) (q (w 0x140c0c18e5d1921 0x393427f853902ae 0x397227fc27909ae 0x13f4032457784f2) (w 0xf1c5648e4f13ca 0x157c0ab807d18b2 0x155444f8bdd12aa 0x29cc1dd8a9f1142)))) (q (q (q (w 0x13fc4f08a6f09ae 0x25ec26984d50706 0x2bcc43144fd84f2 0x13f43918e4f0eb6) (w 0x22842c285390c72 0x25ec53983bb153e 0x27845378bdd12aa 0x134c26a838309fe)) (q (w 0x13f626b827902ae 0x14441dd8ba116f5 0x135426b88010b52 0x397c2e044ff89a6) (w 0x13fc54f8a250776 0x134c26a838312f6 0x27fa2d4c27909fa 0x13345bd8505068e))) (q (q (w 0x25ec1ca840f078e 0x14e426984d50706 0x16a44aa858509fa 0x1ce626b827902ae) (w 0xe5c35e864b1385 0x134c26a838312f6 0x1134207839784f2 0x1ce42888b7b099a)) (q (w 0x25ec26b84d31142 0x218a325c27909fa 0x18e41cb8af318c2 0x14e426b827902ae) (w 0x2e64268439789fa 0x15f447886bd089a 0x185c2f183970b06 0x1c4438789950e9a))))) (q (q (q (q (w 0xe1444f8b490a82 0x2a7c59c8bbf0a0a 0x255432583e11782 0x135426b86390b52) (w 0x27842bb84fd12f6 0x814186439784f2 0x189430f82b9022e 0x1f41ca8555078a)) (q (w 0x178c5d645778a06 0x18e4312861f05ce 0x60c29c84d702ae 0x13541cb8a6f0a06) (w 0x2043c445a984f2 0x178c5ab826b1386 0x103c20a84cd0bae 0x13f453785770a22))) (q (q (w 0x16142d483bb0a7e 0x22844bd8c6512aa 0xe0c1cb84d702ae 0x20613c84d309aa) (w 0x13f617385e31921 0x2a7c1dd86250c3e 0x29bc28181830102 0x55c1c18539072e)) (q (w 0x1354269827912f6 0xfec5c3408189ae 0x9e660d8157923a 0xe5e0408d7712be) (w 0x38c448f8a4f0841 0x276c5938515072e 0x38f44bb84991c7e 0x14e6040895f1aee)))) (q (q (q (w 0xfec1ff891d14d5 0x13e41a987e28b53 0x1af63558d670c97 0x3542c1862d0eca) (w 0x39845318e5b14d6 0x16a41c18a6d08c2 0x1794728895f0c72 0x35dc4ed89770932)) (q (w 0xfec17f47398102 0x1af43aa474f92ee 0x394431c8e5b0c2e 0x118453180d50102) (w 0x144c2a0874f0706 0x12642f28e570842 0x1ce471889db12ee 0x257c6bb8e3d0a72))) (q (q (w 0x25da29cc0811c7e 0x13a463946bd8726 0x257c1cb873992ee 0x1ca21cbc0811aee) (w 0x3154589891d08fa 0x14e46bb846514da 0x1d3e040897712be 0x28123aac0810fc5)) (q (w 0x2243aa47618c72 0x112c40b81b50826 0x1d842f185d70bb2 0x25dc24c85851cb6) (w 0x10842a08511164e 0x14e43a7869d07b6 0xe5c718895f1aee 0x257c63a808113b6)))))) (q (q (q (q (q (w 0x32ba1cbc0811aee 0x121c2ed85731242 0xe0c21f84691536 0x398434e85a914d6) (w 0x35dc29c83970a02 0xbfa3a7c08112be 0x2a6c5bd876d902e 0x18cc3ac8a2a8f13)) (q (w 0x23a44738b49189a 0x1b0c38789950ea2 0x27ec1b486bf0d82 0x1f8c1a984f9139e) (w 0x38c42a087890a0a 0x39845b884210e9e 0x18e40c185011cb6 0x257c29c89db1ca2))) (q (q (w 0x25dc24c8d77072e 0x16a468044998102 0xbd44868b488e9f 0x39645898737070a) (w 0x39444af848f0952 0x140c0408d7713b6 0x1e24282850f0842 0x25dc24c874f1c62)) (q (w 0x35dc1cb853912be 0x1a7448c43978102 0x12941c98c9d14a6 0x35dc4af8539072e) (w 0xa1432543978102 0x149c388873b0256 0x178c2348bd9070a 0x141c72882e70c46)))) (q (q (q (w 0x129c25e853f1c7e 0x2044bb895f072e 0x3543878c028933 0x273c1b48c810d7e) (w 0x12643f1835309f2 0x140c0c18e510c72 0x108471f850716e2 0x25dc25e853f164e)) (q (w 0xe5c253869d07b6 0x1086040895f1aee 0x178224ccc3f14fd 0x204c2258487195e) (w 0xfec20987e30112 0x14442108a9b0706 0x129c6bb869d07b6 0x1086040895f072e))) (q (q (w 0xfec1ff8d4b0b7d 0x2141398c2689f3 0x34e400581a7061a 0x121c3118115020a) (w 0x13e41c1846108d2 0x1f425e855b0eaa 0x1a745b889770a06 0xe5c2538d770842)) (q (w 0x176a29cc08112be 0x11a4243862318d2 0x13e41a98383087e 0x108403e85390eaa) (w 0x257c6bb8397094e 0x96c3f144f98102 0xfec1ff84130afa 0x13e453f84690706))))) (q (q (q (q (w 0x129c6bb84211cc2 0x10861cb808112be 0x68408a868b1a19 0x13e434e810489f3) (w 0x10846228c9d14a6 0x129c6bb807d0a06 0x206040895f072e 0x9d6598842304e9)) (q (w 0x8ba1cbc35b1c85 0x1dd2210c08106b6 0x395457145398326 0x11f4481464b891e) (w 0x127c247827517de 0x2a142548a8705ea 0x14fc7138a0b00fa 0x1b0c3a8861b1456))) (q (q (w 0x123c31c81911582 0x2a142548a8705ea 0x9d65988a0b00fa 0x1c4603e89a71095) (w 0x16143a7c4f7115d 0x21d23aace2b1bae 0x20623acc6391b7e 0x38aa3f1cb0b1496)) (q (w 0xffc3ac87e315c6 0x18cc4be85f10bde 0x186c1a386c1132a 0x64456086c30ea2) (w 0x2cc453684eb1c8a 0xbd431c848f12ee 0x12a439b845b1416 0x192c71547e38e22)))) (q (q (q (w 0xbd40c887e304ea 0x25dc25487371416 0x116c53684eb1c8a 0x1d3c44842758e22) (w 0x72c67c8e268c97 0x142c2b281f5189a 0x2f2c38581e50066 0x2c2c30d849b1a7e)) (q (w 0xbc431c88751012 0x1d44135807d150a 0x1d5471585850a36 0x282c2f885ef0b8a) (w 0x13220f2ce2b083a 0x371450d84390ad2 0x222c44888610192 0x1afc4b189fb0a3a))) (q (q (w 0x1b044ca86330ce2 0x39141a386391582 0x4a409686488193 0x8bc1378def057a) (w 0x6ec01981f5039a 0x204445788650b1a 0x266c36780c909ee 0x1b0c3ac807d150a)) (q (w 0x18cc3aa89fb0a3a 0x18e456086c1132a 0x2d41308e45068e 0x29ac2df83550aa6) (w 0x38b4187846d0b76 0x17c42f785e5033a 0x162c3aa85830846 0x1b044ca86330c96))))))) (q (q (q (q (q (q (w 0x1cdc24d86391582 0x27ec30980810336 0x2cc45b88e45068e 0xbc4281818312ee) (w 0x282c13a807d150a 0x160c3aa8ae314ea 0x2b0436089950c66 0x2dc40c18e45068e)) (q (w 0x2a1417886390a06 0x25dc5988a0b00fa 0x792019ca7504ea 0x18cc2c18c0d14d6) (w 0x1b04361870f132a 0x27ec39b8e2d0d7e 0x60c0cd819d1582 0xbc404086390a06))) (q (q (w 0xd1c505807d150a 0x25dc5988b711c8a 0xce0198a7504ea 0xd1c01984231745) (w 0x25dc5988b711c8a 0x29d45428a0b05e2 0x23f2019c07d04ea 0x13ec44c40b584d6)) (q (w 0xcc53a89788193 0x736532822e8067 0x7960c881950eed 0x60c0cd8aa11581) (w 0x2020fac08100fa 0xb94468427586b6 0x31e42f28d051a8e 0x16142a08760857b)))) (q (q (q (w 0xd1c6dc87d50fa6 0x14a215ec2bd13f6 0x1afc20f870f03a2 0x23344808d270a0e) (w 0x217446a879911b6 0x247c15e88df1186 0x11b420282790e6e 0x6740cc81830a2a)) (q (w 0x1f4040819b1542 0x2b2a20fc4210066 0x104604084110106 0x100420881e50579) (w 0x2a84422873709e6 0x2dc40408a6500fa 0x12a412a827918aa 0x1f420f85031412))) (q (q (w 0x29aa13cc4210066 0x2654319858304aa 0x7d417286c111b2 0x1f6c3cb8a19068e) (w 0x18e40cc819b033a 0x216c21080330102 0x9e446988e100fa 0xaf61aa887084ab)) (q (w 0x140c62a8a651085 0xcc040827904aa 0x3ec633425592ee 0x14e43cd42798102) (w 0x2045f1850285cb 0x1e6464887768823 0x1184208441f9a0a 0x108e01985a90706))))) (q (q (q (q (w 0x3984289876d0821 0x954210842312ee 0xffc6d844238066 0x29b421085130066) (w 0xcc729891d093e 0x16aa019c2550846 0x29d401941bf837e 0x9561aa80648067)) (q (w 0x20403e8033143e 0x10861aa80808067 0x122a019ca750065 0x1294040839902f6) (w 0xe5e1cb80808847 0xe5a21cc17d0829 0x9540198081149a 0x132650f808100fa))) (q (q (w 0x236c6dc8d470c61 0x13dc7048d4089ef 0x1b0436289950cb6 0x334a27bc63906da) (w 0x15a6040853982f6 0x10f420f844909ed 0x34945248c9314ce 0x5dc0bd817d1a22)) (q (w 0x6640c1837d06b6 0x2040cd8aa1033a 0x15a4561851100fa 0x2040cd830f09ae) (w 0xcc264842300fa 0x18cc2f289d6861f 0x6640c186391482 0x2114040819b0e6e)))) (q (q (q (w 0x238458b8870887b 0xdb43608995087a 0xbfc2c185c104c2 0x35fc26685130af2) (w 0xd6c0bb817b14ce 0x135c31c856906aa 0x2040cd8aa10306 0xc3c019842300fa)) (q (w 0x6dc0df430f8992 0x12941878502837f 0xd6c545430f8066 0xda187c30f0102) (w 0x108e2e083c50402 0x1f2a064c0c91151 0x1a221ec7cd09f6 0x91604d80a1048a))) (q (q (w 0x13de45284fb1129 0x20420a817914a5 0x140c019830f0726 0x13220bcc033094a) (w 0x15a6019830f09fe 0x134413b844d0379 0x2f9c2e081750b3a 0x289462d8a650776)) (q (w 0x13240ce83e1153e 0xcc040830f0116 0xe5421c408b8ad2 0x6f618780330102) (w 0x2dec0be84cd0825 0x134626b837f0102 0x24ec55380e100c9 0x15a60c1807d04f6)))))) (q (q (q (q (q (w 0xcc0de851109a1 0x1f4a268c4c9061e 0xd1c6dc87cd016a 0x1ddc04081990306) (w 0x2040ce8199068e 0x5d454a81b6816b 0x28945e08c5b1672 0xcc1be808107c2)) (q (w 0x22c26884c9061e 0x3882045c4c909ae 0x5d646688db04d6 0x1bea268c3471495) (w 0xc3c019808102fa 0x291a2d4c4c909ae 0x34c46a387511192 0xda44fd86c30bca))) (q (q (w 0x2a840c18639016a 0x2d603e80810336 0x22a22d5c17d1449 0x60c20f80b502ea) (w 0x66c550819d0332 0x7d205ac07d0102 0x234c46c83470886 0x16a405a88e10fb6)) (q (w 0x135c39b81bd0b56 0x6640bc830f0992 0x22e04580810336 0xe5465e8c8b1971) (w 0xc3c019808100fa 0x2114564883c816b 0x135c1e38505107e 0x7941b686bf0e46)))) (q (q (q (w 0x13fc52484d90e6e 0x322c54f80b5081e 0xcc1ca84150106 0x18e403e8aa1061e) (w 0x20205ac0810992 0x2d605a80331b3a 0x20e454f84cd0e51 0xc3c019837f0772)) (q (w 0x140c26480b502f2 0x2d626484d70116 0x322c04181e513b1 0x20424783b9082a) (w 0x140c05a830f0066 0x22e26484d90116 0x1f6c0708c210579 0x22c453885b11ba))) (q (q (w 0x5e4040807d1542 0x1cdc26484d9016a 0x2d626b84c88117 0xcc05a8d9d0115) (w 0x35fc54540338102 0x2040bb817b06b6 0x331c471408b872e 0xb9c2f189fa816b)) (q (w 0x212a0bac6250c3e 0x5de03e884d09f6 0x10fc31189410bb9 0xfec0e641798bf6) (w 0x343403e817909e6 0x144413c80810332 0xcc045869d07b6 0x2ddc52b41798a02))))) (q (q (q (q (w 0x316c0df81b702f6 0x20434e842102f2 0x5e628082790116 0x36e44ca8bd70fa9) (w 0xdb44fd86c1068e 0x2040cc81830c72 0x1f40bc8254837b 0x5820bcca1f0102)) (q (w 0x21720b0c4d309aa 0x15a42f182e7037a 0xeec2f085d70c4a 0x105428883e3099a) (w 0x1ccc2bb84131492 0x1f453a8c6502fa 0x135413a85ab033a 0x2040cd873709a6))) (q (q (w 0x5e40b080330a02 0x29f42ec41618116 0x103a0bcc623154a 0x15dc1dd85110ae6) (w 0x33540bc863712ee 0x2040cd85010c3e 0x58401985f900fa 0x14e453a408b8116)) (q (w 0x14041cb84d7097a 0x73c4c041618102 0x202444788891796 0x265420e863310ea) (w 0x17ac2f686c104d6 0x15544fd8369151a 0xd1c17783ad17ba 0x3240bb84f714ea)))) (q (q (q (w 0x12f40b0843d1512 0x6740cc81830c72 0x2040cd87370a02 0x22c019839709ae) (w 0x104440b8a768193 0xcc04080c91896 0x1f412a85010116 0x10e203eca1f0102)) (q (w 0x22c25e8a750776 0x1f426b80810a02 0x21ca03ec0330192 0x1f1c435886d09a2) (w 0x140c2538a908103 0x140a045c03300fa 0xcc03e80c9985e 0x10fc57840338116))) (q (q (w 0xc8a03ec4a7172e 0x794172408b8b32 0x1e9c0c887c682c3 0x190c31e88da82ef) (w 0x226468f88b6837b 0x381c45b41bf91aa 0x7961fd83e8839b 0x13140face03115d)) (q (w 0xcc4ca89a5037e 0x9d60198dc884ab 0x9e601580270915 0x26544e786411865) (w 0xaf647586bf0cf2 0xb9631e863f11b1 0xc3e0c781890eed 0x2bf44f580730f15)))))))) (q (q (q (q (q (q (w 0x1b943fa43978066 0x385a1edc7ef0fd6 0x13121f4c033072e 0x37aa208c0330276) (w 0x1b1a20fc5030346 0x1e0c13580db05de 0x60c0d081a30f4e 0x2abc20844218066)) (q (w 0xfa41ed443991ea 0x120c06a8641084e 0x2b0c5b883bb19a6 0x10e21edc1830346) (w 0x120c21ec0d5084e 0xeec66987fd116e 0x2b0c0c183db16e2 0xcdc52543db8a06))) (q (q (w 0x1e0c06a8af68887 0x60c0d18cd30c82 0x21cc3f385031586 0x3392264c03316e2) (w 0xcdc13a44f78346 0x3545e6825489f7 0x14c139878a84ab 0x22dc6b482bd1612)) (q (w 0x1f3a15ec0330fde 0x177a27fc7af0322 0x14e601983cd1aea 0x15a63f781890f9d) (w 0x1e6a2b9c1890fa9 0x1d9c3e24577831a 0x16a601987db0f36 0x15bc68f83191495)))) (q (q (q (w 0x241c51a87010eb6 0x161431f8d85125e 0xcdc0fa43198066 0x2044b48ad483eb) (w 0x26322b7c86b0f8e 0x16ae577842715ae 0x17760198dc30d59 0x143c1ff8a9b09e5)) (q (w 0x4c42ee45df981a 0x18e60198df48c27 0x27ec35f85e30ea5 0xcc320833d183e) (w 0xcc7098dd88c97 0x153c6ff8d368d5b 0x1ab431186250bc6 0x37140c4864b05ce))) (q (q (w 0x226444587eb0f96 0xcdc6ba85dc8c97 0x307a356c6390c82 0x213c31d82f10d92) (w 0x1b1601988b50c82 0x1f427982bd16fd 0x62402983570d8a 0x192c35687ef0f9e)) (q (w 0x1f601986391a1a 0x9cc561803104bd 0x3543cc83570916 0x2c24105805300da) (w 0x62429c8b591ade 0x249c3ee87fd139e 0xcc46a8d1f0e06 0x192c03e88b7039a))))) (q (q (q (q (w 0xd7203ecd0d0c72 0x93c3118d430606 0x16fc2ad85d3047a 0x2d2c53585790afa) (w 0x118427983ff07f6 0x343403e85df15de 0x2bea03ec6390626 0xf6a15ecb59155e)) (q (w 0x36c47743db8626 0x119a29cc0331b16 0x1eac29c884b06ae 0x190428181830342) (w 0x222c3f5813b066e 0x36dc339464b9132 0xcc32084fb16e2 0x1b1619b85dc89f7))) (q (q (w 0x60c27d813b0c82 0xe5a27dc50306ae 0x1ebc427864101b6 0x60c1ab84fb0fde) (w 0x119c28181a30342 0x2ec48288e0872f 0x2174687882b1736 0xcc130835704e2)) (q (w 0x71461a867c88cf 0x119c1ae827705be 0xf7c5f385c10b3a 0x10442138a670906) (w 0x4ec5848679134a 0xe5c45b87fd0f32 0x139c5f083130c96 0x140c0d181a10306)))) (q (q (q (w 0x1f431c83db16e2 0xb7e0198c2280fb 0x347a1cbc5fd16b9 0xcc70943db955e) (w 0x13ee1738d5288cf 0x2dfa325c3ff14d5 0x6fa33ec3fb1406 0x156c61a46c795ae)) (q (w 0x1ca619b8df28e23 0x290a18cc3cd0631 0x3d427384eb198e 0x307c1ac8aa1191e) (w 0x1b14098863b0d92 0x3d6019807d05ca 0x1cce3eb83190fa9 0x1fd207acd1701e9))) (q (q (w 0x1ca407a87f70632 0x1f41728aff132a 0xcc56340f58066 0x3d409d86c48e6f) (w 0x198207ac07d05ca 0xcdc3a7cb71075a 0x206445d88cf11a6 0x1ca43998373079a)) (q (w 0x26944ca81310986 0x18ec57f86c50d92 0x2dec213803305ca 0x1f407a85111536) (w 0x3d458081f481eb 0x3d6019807d05ca 0x1f2a309c33d0c25 0x184c36489950e9e)))))) (q (q (q (q (q (w 0x21d4446863b15fe 0x225c01983371012 0x2f1a362c2e51126 0xbc4286823707ee) (w 0x17bc3fb835910ae 0x18cc31883ad0276 0x1f5c19b8b710bba 0x184c07a85671102)) (q (w 0x2bfc4ca863b0d92 0x1d3e019807d05ca 0x14ac3e281d11809 0x17c41c383590a4e) (w 0x4fc09e8d750b22 0x18cc31886610a82 0xcdc60e87d30bba 0x177c3e887c10f92))) (q (q (w 0x1b2430980f50d8a 0x296c57f89950c76 0x1d3c03e82e512de 0xeb45e5413d8066) (w 0x4fe43e881516e2 0xe1c386850b1691 0x23a447386610cae 0x146c60e813f0a82)) (q (w 0x17c42f78c0d0b22 0x171431986310b06 0x265431d86c90ace 0xcc4b78a5b15fe) (w 0x2fbc58a8bbe827f 0xcdc09f43878066 0x1f417280f50d8a 0x1fea07ac13d0e9e)))) (q (q (q (w 0xcdc2ee813b12ba 0xb9430980f50fb6 0x73c16740f580fa 0x106c330413d85e6) (w 0x18ec57f86c9132a 0x222c40888ab10f2 0x22c41728033066e 0x3d607a807d116a)) (q (w 0x139c275833b0c3d 0xcdc31885e3027f 0x184c4ca87290e66 0xcc07a807d15fe) (w 0x2c6c5b885de85e7 0x2dd2179c0f505e6 0xcee6868a7f066e 0x307c2eec183103d))) (q (q (w 0x18c42f1862305ce 0x2bfc4ca863b0d92 0x265419d83370066 0x29fa19dc03315fe) (w 0x2bfc4ca86310bc6 0x3d4179833a8be3 0x174c29a42f380fa 0x2ff419dc5550732)) (q (w 0x13ac2e9c13f16e2 0x1ca605d89be8d8b 0x1cce24387730bc2 0x175a179c64105e5) (w 0x1eba3a7c61f0a5e 0x6943f7884f1b12 0x14c3c5835b06ae 0xcc0c18a2704d6))))) (q (q (q (q (w 0x11a43a784828eab 0x1d523acc4610e9f 0x7d43b286c9124e 0x22c43e785df0a06) (w 0x3d403e87590d8a 0x34342f841f585e6 0xcdc03e88b10c7e 0xcc07a82f303ea)) (q (w 0x140c0d18e4081eb 0x1f4458888b01ea 0x73436340f585e6 0x3d446d86470bbe) (w 0x23520fac03300fa 0x2bfc37289a5070e 0xcec09f42f38066 0x2dc45fe842705e6))) (q (q (w 0x22640fa84e709d6 0x3d446d8647116e 0x16ac3ee413f80fa 0x236c32388b71a1a) (w 0xcc07a813f00fa 0x7d60d18502827f 0x107c44c42f38f32 0x3d403e813f11b6)) (q (w 0x3d60de88e080fb 0x307a09fc1890aed 0x1f3c17e81910a4a 0x12a435688b50f5e) (w 0xcc03e84a70c82 0x2b2219dc07d1a7a 0x1d4451f4387879a 0xda435f86c30ea6)))) (q (w 0x273c32282fd0322 0xcc0e687dd116e 0x12a469e88e10f7a 0xcec03e848f094e) (w 0xfb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1825580289944514897476308764278790),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(17,8892371093802672767158),(20,1094503917570736158),(23,569517707961641409315949715604),(24,128106460790951),(25,95),(39,8892398125847945208020),(40,972895730301067431),(41,1425502),(43,1094495120404078731),(44,129207784136843),(49,72845418394568225165762696),(50,117660227911766),(60,193138594659002634868287946758),(62,9298253507720262565947),(63,127007485730951),(64,114857251103395487123996730),(69,76473450479738995181469900),(81,117653515804703),(90,73450766923757856256327884),(96,133605830647955),(100,16711901344),(101,11843327642267988451354),(104,65288783476248604570755222),(120,118477903405421912725274630),(122,1135043461646393468),(127,1139547609419415733),(131,963870386017198219),(140,1855580361846095904),(145,123615100178952994481725446),(149,13651113095330943262770),(151,129206509478086),(158,11437526317883373985814),(159,85772107784223),(160,75264229273503114548084790),(163,8966104026352293486731),(168,9335137998015349260457),(169,981871590655615111),(170,981886983952629915),(171,1053969321029198031),(175,972895731106570441),(176,85772108693537),(179,8966135553199758000274),(181,63145347830456800377844448818769518618),(186,9187523502576551559200),(187,837755302798901281),(188,75264635376617605148623000),(194,8855148809893817745441),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(221,14905419600110310195234),(222,138554572284025),(223,104581381609640746623664154),(224,74962367019223544285446278),(228,37783396502000237560561704),(230,9298140883638609731611),(233,1324087979945549830),(234,1324114368224616454),(235,9187573052624927580329),(237,2515308503280075520234416035397666),(240,819750800968704134),(241,1049465169229701254),(242,128657491869899),(245,7302553858654636807934968194465862),(250,14496800913),(253,38689869460746878073749542),(257,128105185681579),(264,1342104577746755594),(265,1342130966025822218),(268,4243161012353010024470),(271,1058470170803527819),(272,837765199746654346),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(276,14698479773),(279,16309092526),(282,1139547611097276592),(287,626472622208528154501192302766),(289,139104395698349),(290,61661120461090940959932552),(292,129206173802669),(293,130302598029450),(298,567632863574350308616118905658887463190551),(310,277328793864097631546246447120),(314,74960116142588953004081182),(316,118761685377159),(318,2028404386284037923462673126735878),(325,11289668611578937106450),(326,2312442299146564760276648040136722),(327,282270278373146871828672757766),(329,571983915489858026226276548746),(331,1099011913835569335),(334,837769598330101906),(335,1414199006430904346),(346,134702188298408),(350,3357640720225304567822),(356,264946674384197307520698761233),(365,576512435457507354),(367,68723436552224),(370,136355549028477),(373,13872496542763753201720),(377,1135025863890272272),(383,1135039063265132746),(384,614054529363309102598229131288),(391,85771570913311),(392,3449203),(396,4612194984015260409915),(401,8707921672962785788108),(402,8486470664938361307336),(403,9335174031210683621558),(404,9187577560622870315190),(405,1085497268340605101),(420,2515266397298923014271456770277404),(422,9150422813659485626426),(423,9150548930945954291766),(439,264950604278852041168223092815),(445,33853612676369613555564610),(451,109412398870107956041179215),(456,12027664488512367419398),(459,9187573055923462799541),(462,132506654941360),(465,563001634427650090),(467,9187577560622870315189),(468,4908912642396202648349303235002568),(473,891425031574052344718489354278),(490,12175256455500821782538),(493,1292591923034972186),(495,8597218685024632193230),(500,4422075381112613579960434238414870),(506,921139219441970303187357696050),(508,68457777383735339923533166140278956061),(513,932341339932188702),(515,13892149319),(520,1558295504352665631),(524,123314603015258981706301506),(528,3772926850426921886609963504558111),(529,596757224602989713222991478918),(530,33853612676368513775452176),(539,132506721837223),(540,3357676749022323531798),(541,12470512453668838203410),(542,7785206092680902475807),(544,968387733029568659),(545,1711436585461702715),(557,14698619095),(559,75264192600716640590979254),(561,134704336044232),(563,183),(567,16443343048),(578,16980582617),(584,122408203798455938494070850),(588,76171514204273412018995400),(598,119311441690777),(601,14564294809),(602,136903761952921),(606,1135044011537268952),(607,1117010368755138712),(612,41875570507360558361796960412368494650),(616,1711436585461702685),(621,9335137988668561154249),(624,262473513392650549699564290058),(632,16980181149),(634,856757874586221213928269291551),(635,6862913961279206580282),(636,616567589851414269790728167575),(637,114857140314786375599095865),(638,1103483621920210973),(639,981870490875019297),(644,194620672491619),(645,194621209395299),(646,1441220604195176496),(648,15705358563),(649,16242229475),(650,16242262243),(656,16711360545),(665,224308023345251),(668,38687840084672552508801049),(670,3712072192162342348069982219485208),(673,2454431560583041301546289728946210),(677,2271889873848535090615370251567138),(678,1121523315305423032),(689,136905372786797),(692,981871590655082529),(695,5111761502068101268229460528152607),(697,1053928081825472543),(703,12617969311018801094687),(713,14905473674646081077292),(714,2515288693821595256373964144181282),(715,13429788193594314154028),(723,76473745650166568704188588),(724,614073271366409850493879386140),(734,1121528814205984944),(739,103367400792108542938767439),(743,1878064824006098994),(745,616567590331029623407180873885),(746,134705611301043),(750,16711393313),(751,76171292811814381505069212),(761,2434178864865948503441732438204450),(762,7627107077052457967525339045756980),(763,10884029392041627942946),(767,1058472916629209118),(773,74962293200719308108980422),(775,9298276039463032750258),(777,8965694149300729634845),(787,9335174030106943537182),(796,159),(797,28992077918),(804,14351864145614343323654),(805,1117025214175748296),(806,14499438098204019736582),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,3449143),(813,3481969),(814,3514655),(815,3547451),(816,63144820480378256494269469948987801634),(817,2269453),(818,132506721837201),(819,1121523864993988761),(820,38689869402176441069002778),(822,1540282755446235158),(824,3416349),(825,136905372541104),(826,3547421),(827,1058466323049701515),(830,132506923409581),(831,4722722284834474115089),(832,14499591230488700059682),(833,8670956118424497135763),(834,14794739135668052885538),(835,4125806661722910743014263376384913609589063714),(836,3187015),(837,1139547611231617208),(838,16175014064),(841,1441249196128043040),(842,30225285546889652440727562),(843,38689869442725882091987023),(846,118761685901447),(847,1396182408629731366),(849,11806492734449621663761),(850,3383607),(851,98967724851368),(852,2810167),(853,3547447),(855,3383611),(856,3416379),(857,1085496716705767594),(858,117570471175457090184601610),(860,4722789854223926706202),(861,927827293534535741),(862,139102651015367),(868,3547457),(869,14647165200672710262850),(870,2028466291749516073564784185065478),(871,14942313105852063088706),(872,1035926881885814886),(873,1089951383434608754),(874,15052993570294320398402),(875,1080944184179867760),(876,487301631484064890391735115939970007236679),(877,12212194965348715659298),(878,3481935),(879,3514703),(880,139103724757191),(881,1121529912375025817),(882,576519582283087951),(883,792729752825872427),(884,12507189738243388162054),(885,3383639),(887,3449175),(889,3514711),(892,11437373169657520209951),(893,9298244509316563935374),(896,3514715),(898,1116972981198831736),(899,1053922586415644778),(900,10551929453568162258970),(903,3383655),(904,1121528812863414441),(905,4722911475605470642232),(906,8560329705972183711912),(907,37783396497502685851615326),(909,1139547610829095128),(910,3357640720225304567830),(913,3383659),(914,3416427),(915,32342381659918175750930474),(916,102266997989527),(917,15089999657227509891106),(919,1666466566462398514),(921,616567590146562182669951115450),(922,113812742463655),(923,316950433158366403387655315516),(924,1139539363216679119),(925,3416435),(926,117570471193471488694116358),(933,1544791853705740358),(935,75264598429080764576080082),(936,3449209),(937,8377239354493023089999500712058906),(939,129758144512205),(942,4722929494952654913596),(943,86441664338046867269173273),(945,1139547611097530584),(948,63145348290971402350547985950191345693),(949,129758144356491),(951,9335142499415081287895),(952,1139547611097399497),(953,1121514518809747640),(958,16644423809),(959,3357699279667662995478),(964,76171477315288864562888904),(976,684627416971264024),(982,16616688732437931716369072554770653190),(1008,139104932995288),(1023,1044962122311327951),(1024,1135039612953878729),(1026,819735405792378934),(1030,16711778464),(1031,1396217599444312114),(1035,14161633480),(1039,16711418013),(1041,1053941280395296874),(1043,76171477306278366437540040),(1045,1135006073687965820),(1047,9298280541962477576307),(1052,1035947225669820618),(1053,16980582560),(1102,549957784193497929607120731413282958934050),(1137,1094495120471548102),(1138,4722789871267900284957),(1141,3383583),(1142,2629919),(1144,13892935819),(1145,8671005662968670707912),(1146,10551947470165694996502),(1147,4722789854223926640666),(1148,113813010899089),(1151,9335174029561080512725),(1153,1094503917638443206),(1155,27717009502),(1156,3088695),(1157,896342341883292443312474710090),(1159,594245071879327059109264850984),(1160,3481959),(1161,12281397278),(1162,132506722140360),(1163,4464634545523806421080),(1165,13893189703),(1166,127008023109834),(1169,129206509478030),(1170,1058462474557784206),(1171,3547423),(1172,118211392708743),(1173,9039999100585275711690),(1174,1035945575932559435),(1175,28723642462),(1176,1080949679992578107),(1177,792347517355773034457127649312),(1178,113812742332561),(1179,968386083359498375),(1180,16979796113),(1182,11585118278274758623261),(1183,10738704537),(1184,837771247731761298),(1185,139104596893867),(1186,2629947),(1187,139104396075240),(1188,1139547611231568050),(1189,1139543212648317130),(1190,316941062027643773381307973646),(1191,13490192537),(1192,16711418009),(1193,1121530463808848073),(1195,38690090848697360352739384),(1196,1121530463204606105),(1197,950361788171845811),(1198,14496817309),(1200,14430052512),(1201,3383643),(1202,2842939),(1203,2580767),(1205,1134987379708313724),(1206,1121530461929537689),(1207,28186771550),(1208,16980279496),(1209,16980320409),(1210,16979853465),(1211,2072776),(1215,2629943),(1217,1292563883072208918),(1218,2810143),(1219,41875347351334292204376094934687219744),(1220,11585118260681968443421),(1221,2547999),(1222,12765570287405265018909),(1223,7896026205551489114135),(1224,16980336840),(1225,108207347069405839422177310),(1226,3416445),(1227,1121530462063755417),(1228,819743103380324406),(1229,14315123807345938333762),(1230,100066228912182),(1231,1062978718233223343),(1232,1139547611231699122),(1233,1094504467595583658),(1234,3416411),(1236,4243161012903638253594),(1237,1134993976173994014),(1238,136350046101534),(1239,139104932995305),(1240,1139547611097399480),(1241,127008023109774),(1242,118211393167502),(1243,136353804197974),(1244,1139547611231748312),(1245,132506990272657),(1246,139104395829424),(1248,65289927187888124550340744),(1250,7637843854910089724038),(1251,14228742344),(1252,1094498968963309715),(1254,8486484121853924925523),(1255,138548934582331),(1256,576512433376854048),(1257,563001633689305117),(1258,1035930179346415677),(1259,1089973374874959933),(1262,13208413754460270542886),(1265,8633787858466026315806),(1266,8929278060856559296542),(1267,972895731307430035),(1268,16174620839),(1269,4722789838828884639758),(1270,132505715417264),(1271,16174096433),(1273,16174678125),(1274,116009685147786),(1275,118211392684167),(1276,833263249520951440),(1277,563013729122713632),(1278,3121515),(1280,113809588076679),(1283,14362820694),(1286,2028404384168011861222355525255174),(1287,9298275992726473170974),(1288,16174129201),(1289,896376796195283413657660768326),(1290,1117021357562339383),(1291,13651153631026661179442),(1294,8929264583050610270409),(1296,972895730904776839),(1297,113813010768017),(1298,129207314800782),(1299,1441220604195110944),(1300,11806492734450561318944),(1302,1139543212648317098),(1303,13651108582383788974135),(1304,118211393175753),(1305,139104060121269),(1306,3481963),(1307,11585073225236054728730),(1308,19949416044135956002979846),(1309,132506990731465),(1314,111829881547431942942285874),(1316,131953073455153),(1317,1711436585461702716),(1320,972895730905194646),(1321,118211393167510),(1322,9335169526511208865992),(1323,118211393192086),(1324,1094495120404332698),(1325,3449191),(1326,968390482010407111),(1327,1139544311555612853),(1328,118211594215559),(1329,118211594518678),(1330,113813010899103),(1331,118211594494102),(1332,73450730012249808406995078),(1333,1117025214578606280),(1334,14564384972),(1335,16711885004),(1336,119311240364231),(1338,1794248),(1340,13872528070710125060121),(1341,8486466158039729242251),(1343,9187577558973267247304),(1344,16711868576),(1345,9335147005214604058805),(1351,41875712504042078660114793304267882552),(1353,98967590625448),(1355,1558295504352436253),(1356,1094495120471548054),(1357,16309305557),(1358,133605831172309),(1360,136351656902713),(1361,1121530462063894697),(1362,136905573990569),(1364,1094503917571096746),(1365,120410617782426),(1366,10551929440923711389721),(1367,2842911),(1368,4722911482202540408888),(1369,4612231017210527285304),(1370,136905372827879),(1371,75264598474127207284015278),(1372,2028466290842674116885172300431366),(1373,1099011915513651410),(1374,136903627784342),(1375,26296202859679909463449614),(1376,1441220603993653277),(1377,138554640253160),(1378,2454453842596057850413397265711122),(1380,13356005721448725102666),(1381,7342524800849396482188),(1382,109413823348873),(1383,136905372786864),(1384,1950089428668399638),(1385,113650834045416353091026969),(1386,12765628834200219279389),(1388,3948044634570608992298),(1389,86441664356061815668711446),(1390,139104396075057),(1391,112712156160054),(1392,35063091961365645899743306),(1394,316949224343168704206558650393),(1395,1139539913509298381),(1396,13577380165530571079721),(1398,26296202859679909463449626),(1399,8486475169637500305608),(1400,9187514494833246453960),(1401,14020102025498287628317),(1402,284753715345052483775252078606),(1403,38689094571355955815170065),(1404,1085494518957400233),(1405,1558295503815794719),(1406,38689094625413994817773590),(1407,27918336094),(1408,25569525854),(1409,576529479565672542),(1410,15200693646216236204092),(1411,14496817305),(1412,10551893412126692425745),(1413,2535600816102142132265419658395682),(1414,720663361620238351),(1415,98968060395688),(1416,16980451527),(1417,13893214406),(1420,4722789853673566847002),(1421,9187573052624927908041),(1422,1711436585998639164),(1423,10551947485558790660121),(1424,28455207006),(1425,14496768145),(1426,1414162721943052317),(1428,1035945575932575944),(1429,1950127361886519325),(1430,4722789852024635015190),(1431,38690090763120168722120729),(1434,1121529911972421813),(1435,1121530462130856089),(1436,13893189767),(1437,9187577558973267239112),(1438,123615100291544634567647238),(1439,86441553801710807428620317),(1440,15906537672),(1441,133605831123122),(1442,1914087023150121030),(1443,118761684885527),(1444,13208413754460270772294),(1445,132506923630797),(1446,1121523315976634537),(1447,9187577560622870356153),(1448,12618090910408166268950),(1449,1121529913046130869),(1450,119861130453138),(1452,10551947470165694996494),(1453,1040455772629491847),(1454,1121530463808970968),(1455,1950129011422593056),(1456,11806492700365767835677),(1457,1441220608355901472),(1458,96718788480621196274278425),(1459,1711543788650274848),(1460,12618090908207934595091),(1461,1058472370632253645),(1462,8671005660219757420744),(1463,10551929453568162258958),(1464,1638557),(1465,11806492700365566509081),(1467,1085496717980852429),(1468,819754099772031030),(1469,9298276039463033012434),(1470,9003105606939157643476),(1471,16174915760),(1472,579425459663930110101102878920),(1473,1044962120431968431),(1474,70730646931632093518201032),(1475,8634116677871190270156),(1476,1053962173465329862),(1477,576512433376919584),(1478,1058462474557808840),(1479,1010267275345448851108805279782),(1480,13892698187),(1481,76473487400253688167121097),(1482,316950432973840415854866948125),(1485,544987235649716256),(1486,1711438235534458909),(1487,4722789838828884672534),(1490,1121528814004502732),(1491,12618090910408166268998),(1492,1135044011470176487),(1493,136903762043084),(1495,1121523315976560841),(1496,14020610933906588794929),(1497,8670987639222433071242),(1498,16711393425),(1499,1292603465826500640),(1500,4722929496597962424349),(1501,4612231017207439818781),(1502,1121523315976626377),(1503,76171292834334579537576138),(1505,4722789853673969418269),(1506,13318846477486608433158),(1508,86441664446133808216064017),(1511,136903694680181),(1512,13208337187768711700559),(1513,1094503917571219669),(1514,8560329705974532849870),(1516,8929206035155875692742),(1517,9298280542513911357656),(1518,9298280542513911234761),(1519,1085494518957547718),(1521,972895731106193567),(1522,132506923163821),(1523,132506990485703),(1524,1094493471136981142),(1525,1040450275608436886),(1526,13208332681419566997542),(1527,76171477315286115515269330),(1528,76171514204260216671240372),(1529,1094504467595583690),(1530,1139544311555875029),(1531,972895730301067417),(1532,1139544311555596466),(1533,139104664559848),(1534,8523368657785053659340),(1535,9335142504913780293838),(1536,1085496717980950733),(1539,8892371093253520957623),(1541,127008761258150),(1542,8966180598543021719758),(1543,1040450275608019079),(1544,927825091356794911),(1545,9335137998014275797193),(1546,1139543212648243401),(1547,5132051339918259620950751416254652),(1548,1855553418979311648),(1551,11806492736649853075488),(1554,828762947891413043),(1556,1139544862318100653),(1557,100067302621214),(1558,4722888963654916227154),(1559,16711901401),(1560,1121528813937426601),(1563,9335174030111171870889),(1564,797232803033186448),(1565,14698619080),(1566,15089945614031377539106),(1568,9298240006267967594703),(1569,1121528814138884313),(1570,8929206035155875651785),(1571,127007486197961),(1572,1058472920723677391),(1573,9187568539678377894089),(1574,13208413748962376736809),(1575,93696068076206599713513494),(1576,1058466322848276625),(1577,282280554205729115229634494482),(1578,14564286664),(1579,104580053358461655704100890),(1580,8855486620551492485288),(1582,1094493471136735379),(1583,1089970077414260850),(1585,9187564043225576104141),(1587,1094493471136465043),(1589,73753441168080973772538068),(1590,1139543212648243404),(1591,86441553801713007995387935),(1592,76171219020334487643455687),(1595,623996742093032377856529334414),(1597,139104396075184),(1599,1612345298024734790),(1601,13355924648406880313355),(1602,8523368657784717525126),(1603,9150666051479267909830),(1604,1121523315305160857),(1605,113812742463647),(1606,9187316319954551423129),(1607,1116992773615460380),(1610,71032730812578761746538634),(1611,14563909785),(1612,129207784546474),(1613,37783396492985339107278880),(1614,8966090515553747280019),(1615,73450914551754191149842636),(1616,601707171482019217629267410998),(1617,13208386729564038815782),(1618,10551947455322220896270),(1619,13651113095330338922551),(1620,972895730300936330),(1621,11806492698165737947153),(1622,9298194954321929101383),(1623,98416425255046),(1624,8966135548799832473746),(1625,1094498968963571890),(1626,73450582456316567458594962),(1627,117269494108169190139822114),(1628,8523413684433464967302),(1629,11806492700365230940177),(1631,986406529988247702),(1632,1040450824424702118),(1633,927840490828922958),(1634,1040455773166624934),(1637,111829918476942290041921591),(1638,11437499272096421175334),(1639,977399330801049742),(1640,113810930253963),(1641,128107534688406),(1642,9187577545776375971992),(1643,98967590600871),(1644,1121528813870399654),(1646,1049465171377447046),(1647,136903694917816),(1648,14698152089),(1649,136905372827849),(1651,1080977172750008378),(1652,7600896314770914394139),(1653,8855274911783164182555),(1654,1085496717980573866),(1655,16913399937),(1656,810742502202261534),(1657,711647913545687070),(1658,9298276039463032791218),(1659,1094503917571063974),(1660,1094503917638443174),(1661,139104395583661),(1662,1139539913509036205),(1663,14955417426364607916704153666395979791),(1664,14430077088),(1665,75264635254997872939532440),(1667,1139547611231781052),(1668,8486321992267675230262),(1669,1058470170803527855),(1670,138553096478876),(1671,65289927304997658451706002),(1673,1085496717980590253),(1674,63140865388220204789723465664258441250),(1675,1769505),(1676,13577348635934797389872),(1677,139104932995248),(1678,132506721837225),(1679,1558304301049831450),(1680,1139544862318485692),(1681,1094503917571219657),(1684,8707921672960638042284),(1685,1121515067961442473),(1686,1765440743427858438),(1687,1819518574713471015),(1689,13355924648408021327914),(1690,1139547611097522381),(1691,4612208486017445126173),(1693,7637744776267170939016),(1694,14564384925),(1697,124806650757288),(1698,8043618171433854951451),(1700,30225396254380090508771338),(1701,8707921662516351344815),(1702,113643749955257346237980728),(1703,1099011914909573335),(1704,1094495120471548039),(1705,114857140314817162126532668),(1706,103367622207080622914215958),(1707,1878064824006230066),(1708,247604330274300416515931127814),(1709,563016481593081916),(1710,9187451442788792991913),(1711,132506654736553),(1712,8486430102296889712670),(1713,1094501713648107550),(1714,1040418382992457758),(1715,11437499272096421175318),(1716,981870484633411611),(1717,708167594684214036332414230542),(1718,9335174027362258354361),(1719,32342123337929553864810518),(1720,963853886832238615),(1721,10671554584),(1722,711654509138894875),(1724,6862891406993494630427),(1725,963870386016215063),(1726,15385066492666975608861),(1727,1094495120403939478),(1728,1094502817254269129),(1729,1094502817254269082),(1731,11437373169657520111647),(1732,86441664356074460052430873),(1733,11806492700915456532505),(1734,94911671576630870917136428),(1735,711652309847171095),(1736,9187311814154826997899),(1737,1292583126337576989),(1738,16711409817),(1739,16644964481),(1740,1035914785915191329),(1741,9187406391946964574286),(1742,13490184345),(1743,208915598770236),(1744,12765664862997775114269),(1745,1324114368224616471),(1746,10537345169),(1747,62481180045575623294736281731837919280),(1748,129207314800655),(1749,1441253597463445536),(1750,1914089222441812010),(1751,1139547609419391129),(1753,708167594684214036332414230550),(1754,1116992772810154000),(1756,1135039057962598461),(1757,8855419025868774957083),(1758,136905573728409),(1760,4612194984015730294826),(1762,8043708243427744768027),(1763,1693423836756484184),(1764,614073271440088721703009779742),(1765,1121528813870317752),(1766,8043744286519219970071),(1767,5111783787106199810167836115632335),(1768,1135043456009175101),(1769,6863008500583537827867),(1770,16616688715104353277841031299877453839),(1772,1117005969499996217),(1773,1080962878159519856),(1774,792721505079361551),(1775,130304208887976),(1776,98967926169768),(1777,73450582451812417672675496),(1778,7626800101776549144912080545464376),(1779,8966099522201434030248),(1780,708177872841491411418101317646),(1782,6862891436128740794384),(1784,1139547609419407541),(1787,284753715345052498618726211606),(1788,9298140900131283918875),(1789,72846414748459278966317232),(1790,113812742217867),(1792,4722929496602325114974),(1794,9150548933144977547322),(1797,1540348726613663766),(1798,9297843626821280489496),(1799,8966153568148090634440),(1800,981871590654828571),(1802,129206508986507),(1804,1139547059864403996),(1805,9335169526511208923336),(1806,626472622171607642006491922582),(1807,614091710621479308325842731142),(1812,2072781),(1817,13893157003),(1818,118211393167499),(1822,1089990971021189321),(1828,986407629835854027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc372898d0fa9 0xcee0198aff134a 0x107e29d80510045 0x315a292c5510732) (w 0xfa457f80d5134a 0xc4c4458dc50fd6 0xbf45e143e98066 0xcc44b87cb0f56)) (q (w 0x121c06a8db28aef 0xcec68f84270fea 0x197457f89a51aea 0x1f3a19dc033125e) (w 0xcec45a87af16ca 0x15dc019863b0d92 0x35a458445779a2e 0xcec32e87ef0f16))) (q (q (w 0x345c1f48033125e 0x13b431c85771646 0x191444b433b80fa 0x15de32288b487d3) (w 0xf7a2d5c35b0ef9 0x24da21eccd3087a 0x17422581b50736 0x93c12b85d70bb2)) (q (w 0x170403581a70c6a 0x1df467d86650b76 0x5544d68511087a 0x140c2d585250306) (w 0x25dc19d85771b2e 0xc4c03e84e909da 0xcc483405d83ca 0x32c405d85e080d7)))) (q (q (q (w 0x260c0b64155890e 0x9cc1ce41b58066 0xcee1788ac483cb 0x37241b482fd0a79) (w 0x2bf43df87fb066a 0x1314213848701aa 0x2bfc31d89a50d92 0x18e40198d7508da)) (q (w 0x25dc2a8843c8737 0xe6c6cb89ad128e 0x17602e807d0c72 0x1721cdc7490be9) (w 0xcea02ec07d09da 0x8ac0ad83690552 0x274433886c90156 0x18ec5cf86b911ee))) (q (q (w 0x35a4019833515fe 0x13b43e786390fde 0x17445588b50aee 0x193a02ec07d0b8a) (w 0x166453542a985f2 0x17668b805c8677 0x13e42ec82d702f1 0x155466985111076)) (q (w 0x17e430f868b12ee 0x149603e805d087b 0x2d7a29ec5f9169d 0x1fdc38183350c8e) (w 0x35d421c84c50f7e 0x2edc56d45ab8066 0x22c43f783350c8e 0x60c0bd85ab0f9e))))) (q (q (q (q (w 0x1564669883b01aa 0xb9c2fc861f12ee 0x13b421380330d16 0x1a2c292853d07be) (w 0x1f402e85f90c3e 0x5545fe851080bb 0x305c609838282ab 0x35d418f45258b32)) (q (w 0x16ae25289768a7b 0x1d4a02ec07d00ba 0x274203ec0330262 0x191447045f18066) (w 0x2b5448945f58c82 0x2e6c35f884712c6 0xcc5bf82611582 0x21c43d386ad85fa))) (q (q (w 0x218443588730f8e 0x2dfc13085f08d8b 0x13cc28181830bea 0x234c56a87fa8d8f) (w 0x2e6c4b188970fb6 0x2a841b68adf0d7e 0xd445bf82610066 0x17436286c706aa)) (q (w 0x140c0c184f30bea 0x1e0c09382c88d8b 0x218443587c70fce 0x1b1e6be8afe8593) (w 0x17c456f8b9b1ba1 0x17d41a88b7f04c2 0x69416487538066 0x140c0c186c50336)))) (q (q (q (w 0x2bba164c05d09e6 0x118454d848318e2 0xb2668682c90702 0x21c43d381770d59) (w 0x218443588730f8e 0x16a40c8879c8d5b 0xd443a9853f027e 0x1ab42fa83551586)) (q (w 0x123c23284a909e6 0xe1a164c05d0592 0x109c3918b7b0a0a 0xd1c04087370eb6) (w 0x21ac43987c710da 0x2e2a040c5f510c2 0xd4c11745a98066 0x343402e80810d5b))) (q (q (w 0x6443df40818592 0x2262362c13f0f3a 0x1b1c3fe46bb8d76 0x1b1e019834711aa) (w 0xcc57f8255173d 0x1f743ae87d484ab 0x9d412a8dbb024e 0x2c0426842558066)) (q (w 0x6243fe87f50fee 0x178c48547238066 0x2bfc70086e50e4a 0x1f2c3ea87d7079a) (w 0xcc2fa87230fba 0xe1c4fe84d08e47 0x21ac43987c710da 0x2cb43e2475390c2)))))) (q (q (q (q (q (w 0x95435d86c7191e 0x95601985f506aa 0xa5c12a83550e45 0x141406a827b0ea6) (w 0x2a6c24f8a630bb6 0x2041c0846108d2 0x1f9a040c05d0592 0x2bbc213863911ca)) (q (w 0x1f1c2ef8d0d0a02 0x2caa12ac03300ba 0x211c164c63b05e2 0x37740b746bb8066) (w 0x19fc49382610f06 0x1f9c093863b13a2 0xd1c43086bb06b2 0x140a35dc0330f8e))) (q (q (w 0x1aec0bb86c78952 0x17443984f30802 0xc9623083248803 0x17443882550801) (w 0x2042ef83250bea 0x267c11742559a1a 0x343427983ff07f6 0x2042ef832504aa)) (q (w 0x6243ee40819a1a 0xd44164884e84ab 0x22dc2fa8033116a 0x2043e7805d10ca) (w 0x64436387ae8593 0x2043e782c90306 0x3d617280f48103 0x178c31182e71581)))) (q (q (q (w 0x258c364875b0c62 0x19041a384c30e06 0x21ac43987c7079a 0xb26019886510c2) (w 0x22da172c2ef0f5d 0x1ab416444018c82 0x109c281818300ba 0x34342538ba915e2)) (q (w 0x15bc3f342c98102 0x8bc1a9835b10c2 0xb261648d0d00ba 0x17416486ad10c9) (w 0x93c11742c99a1a 0x2bc440b857d16fe 0x177c19284f307fe 0x8be0408d0d0592))) (q (q (w 0xffc117892b14fd 0x2bc4192881709e6 0x20425382c90bbe 0x20041c140819a1a) (w 0x204117c4e709d6 0x15be1a988648593 0xf6e01983db02dd 0x21aa2efc03300a5)) (q (w 0xd4c356c8610dca 0x2dec21385f500ba 0x14c16485111536 0xd6c26442c98066) (w 0x20402e8861094e 0xcc02983530592 0x21941a988368593 0xb2602e82c90993))))) (q (q (q (q (w 0xe1c3168ae90391 0x258c32d8a350eb6 0x1cdc26183450dfe 0x7260198585079a) (w 0x139c2758d3d17f9 0x21b443881c9084e 0x147c430886b10e6 0xd4c2ef41c98bea)) (q (w 0x196e1a98052870f 0xb2402983530391 0x726019805d0102 0x139c27584a70ba5) (w 0x17426480810392 0xd4c07a86ac8393 0x144454d8b7b084e 0x14c02e82c90392))) (q (q (w 0x3d602e84c90066 0x187c4a082d719a5 0x18b42f185d90c46 0x112c26189630eb6) (w 0x129c5b88733084e 0xf342c2863f0066 0x2184435887310da 0x3d402e865b0a22)) (q (w 0xcc04082c90392 0x20dc02e856f01eb 0x36c5e440f581ea 0x24bc3d387830cba) (w 0x211c0c181a10346 0xd6c1ab85030fce 0x20401988611a7a 0x17443988710c7a)))) (q (q (q (w 0x267a0e4c03300a6 0x722164c3ff07f6 0x726019805306a6 0xb5e2308469052d) (w 0x19cc31281831b55 0x207a264c5590a06 0x1f9c264886d0842 0x1b2402984a706b6)) (q (w 0x211c43086410c76 0x2dc402e88730066 0x16744fc44c98102 0x338c33986250346) (w 0x1322273c5590a06 0x13260e480330cb6 0x207a273c35709cd 0x2184273886d09ee))) (q (q (w 0x132404080f516e2 0xd4402e81c9094e 0x191437240818992 0x21ac432843d10e2) (w 0x13a42728155084e 0x3540da40f58b56 0xe64605848b0396 0x1cc3c141558a1e)) (q (w 0x98413980d5129a 0x149463d8e1d065e 0x1f9c438864510c2 0xe6a0e4c03306b6) (w 0xcfc3a881cf0cae 0x14e433d81b50686 0xbc4322875f01b6 0x339a0dac0330312))))))) (q (q (q (q (q (q (w 0x15040da87a71646 0x55443481c910da 0xd6c3f381270312 0x219440386290b8a) (w 0x14c43882f110ce 0x14e01987c7108e 0x92c04e88eb0231 0x364413c81270ebe)) (q (w 0x4140d387e71a0e 0x1e9c0bd8cd5061a 0x112c323818309f2 0xf0c1ef886d1076) (w 0x187c173855919a6 0x17e458d868b1546 0x13a4423886500a6 0x1f1c2d5897709ca))) (q (q (w 0x20443080f509da 0x14e1c3803300ba 0x140a02ec03312dd 0xcc5cd40f5833a) (w 0x5561a988328233 0x1de20dac3531059 0x17020e4c7bf0326 0xcc16d427999a6)) (q (w 0x14e233805285b7 0xea20e4c30f0391 0xc3e0298aef064a 0xc965b88d3d1439) (w 0x98403681cb04bd 0x1aac1b68171059e 0xe6e01986c9124e 0x5c20b6c03302d9)))) (q (q (q (w 0xcc23a41718066 0x5be019816e8753 0x131a0b9c03302e5 0xcc262443d8066) (w 0x130e01984c288eb 0x11ea23cc03308f1 0xcc23b447b8066 0x131601984ca88ef)) (q (w 0x27aa206c0330819 0xcc4e944c78066 0x132e0198ab28993 0x2cb2273c03315b5) (w 0xcc59744f78066 0x14960198ab089f3 0x18ea2b7c0330e2d 0xcc57f45d38066))) (q (q (w 0x196e019892e8c77 0x2b82356c0331641 0xcc57246bb8066 0x1c5e0198b188d8f) (w 0x1da2391c033173d 0xcc5ca47338066 0x1c9e01987268e6f 0x26321d1c0330745)) (q (w 0xcc0fd47538066 0x1d560198c2c83f7 0x1d7a3acc033122d 0xcc581475d8066) (w 0x1d860198d6a8ebf 0x1ae23b3c0331ab5 0xcc6c446b98066 0x1db60198dc08ed3))))) (q (q (q (q (w 0x23da0b5c03302d5 0xcc336477d8066 0x1f8e0198af68cdb 0x2a3a334c0330cd1) (w 0xcc4ab480b8066 0x206e0198e009027 0x1c4a41bc0331b65 0xcc70547138066)) (q (w 0xce0198afc907b 0x16fc59483fd1701 0x1c0c493816c907f 0xfec52b843d01aa) (w 0x2ad45944845878e 0x12dc38d484d87fe 0x1c6e4bb8ce30ab2 0x237a187ca75061d))) (q (q (w 0x11e238dc71b0c82 0xd6c4c348638de6 0x35ec4c787e4913f 0x229e32088a89143) (w 0x32b4466874b0751 0x22a61aa81a68e97 0x2172455c6410ff9 0x19043de48c98c82)) (q (w 0x239e32088cc91cb 0x23a65be85fd1bc5 0x18942fe81ff1bcd 0x338c2ac82470c3e) (w 0x190444c48ef8ce6 0xcae2ce832a91ef 0x374464830711c9 0x9bc2ef48fb81da)))) (q (q (q (w 0x23a628888e911fb 0x187c2dd85fb1681 0x1c6456888c89203 0xb9c47d827b05a6) (w 0x141431185db0a4e 0x1c6654d85fb08c2 0x23a42be824f0bbd 0xe0c1ff83fb16fe)) (q (w 0x229c47b838b0e32 0x23a645588e70e36 0x1054464806d157d 0xe14173827b05a6) (w 0x17ec38c86230bb6 0x2ca41fd881709e6 0x60c45388ab11d2 0x156c29f8b710a06))) (q (q (w 0x1c6c480854f11ce 0x190446a42d38c72 0x1c6c47782d28e33 0x123c139889e85a7) (w 0x1f740c885df0c82 0x2ad434688390c82 0x29bc5b888e507fe 0xb4c25b84bb18aa)) (q (w 0x15641c9842285a7 0x129c5b881a30342 0x103c40b84828847 0x22ac0938844913f) (w 0x1f742ef818306b6 0x129c281869d0846 0xb4c200871b0102 0x3cc63348458c82)))))) (q (q (q (q (q (w 0x23e404481a712d6 0x177c422841314ca 0x140c34e84230c82 0xb4c38d8081094e) (w 0xb4e4c2847a8103 0x7fc12386411055 0xf120ffc67319c6 0x7fa015c02b0042)) (q (w 0x156430f86250bfa 0x1c6c0408a75096e 0x25dc53788ee8103 0x187a0ffc4e909ae) (w 0x17e40ff84a7135e 0x108e38d808103ff 0x1d4a415c00b1a1d 0x269423a484592ca))) (q (q (w 0x20ac1f648e98cf2 0xeae20a84130756 0x20ae0b688f51af1 0x5c2477cb7f09e5) (w 0xd6c3fc490180e6 0x241e5a384c4920b 0xc32192c4d90649 0x23b40b7490b8572)) (q (w 0x140a486c1251976 0x3f44f3468d8d1a 0x1b4e1f186d29227 0x118a48bc1031441) (w 0x118e31286230ab2 0x24661c1860918bd 0x5ba2b0ccd30ac1 0x18145ae491f824a)))) (q (q (q (w 0x2ad41238ace9243 0x444053816c848f 0xd6c42040a781ae 0x197432d492b8ff2) (w 0x198249bc173125f 0x174c03586c90eb6 0x1fe249dc641066e 0x1f645b8818f1b3a)) (q (w 0x24aa4a0c7950326 0x25046d287d90312 0x25064ca863a9257 0x24ac3dc818d1209) (w 0x10bc16d49059082 0x253621784c49257 0x13124aac2710bbd 0x141c1b74957955e))) (q (q (w 0xd4183811c86df 0x1edc42b8793034a 0x2c7c59f8b0901aa 0x2d7208ec97702da) (w 0x29ba4afc54f1886 0x322c2ef496589d6 0x129c1fd884c92d3 0x33bc2fa8a6f096e)) (q (w 0x141c2bc88d4909b 0x2334289853f0e96 0x100455a85bb085e 0x2042e28c3b07fe) (w 0x129c45384b7091e 0x213467785f514de 0x19042fa84b718aa 0x2641288c388e97))))) (q (q (q (q (w 0x21361f08a250b02 0x2042e2874b0979 0x8624b7c5f519de 0x1054472838501ba) (w 0x67404c81a51156 0x29d420085030102 0x33bc2fa896f0ab2 0x23ec017419d8e96)) (q (w 0x2dc428188ab034e 0x8641fd838308d6 0xf1c53a8401070a 0x229c4b785591652) (w 0x1d2c04085c517b6 0x2322017ccef0bea 0x2c1c47280e106b2 0x10041c28219005e))) (q (q (w 0x2f6c5948a75078e 0x15643a580810b8a 0x33bc2fa88a712de 0x9dc61c8cec805f) (w 0x1d2c5ed8513011e 0x17d467780810b8a 0x23241a887c688d7 0x23ee5b78761194a)) (q (w 0x1054036846b1156 0x140c0c1819d005e 0x29ec1f68b710ab6 0x130c381892707f6) (w 0x17145ed8b29078e 0x29d42008081085e 0x17d4453896f0ab2 0x10020cec74b19de)))) (q (q (q (w 0x5f4455446b91f6 0x140c0c1806d08d6 0x25bc2ac8a7516e2 0x11ae3a58cef0bea) (w 0x337401780250139 0x16fc125846b082a 0x130c3818927033a 0x10041e38a7b085e)) (q (w 0x15645b88a751652 0x2042e28bdb12de 0x229c3a585f519de 0xbe1fd83ea804b) (w 0x3b4472819b1155 0x1904439409d81c2 0x144c1ff8578833b 0x2042e2874b17b6))) (q (q (w 0x2392125c5f519de 0x11ec08788c9166e 0x197c377815b146e 0x26a438186fd0cea) (w 0x273c3ee81cd0ea6 0x1004217874b0c82 0x43e2fa8cef0102 0x43c0ce8c950bbd)) (q (w 0xbc125838308d2 0xe2c28985030306 0x23dc2e28bdb11ce 0x229c3a58d0d004a) (w 0x92e2fa8cef0102 0x67408785e31995 0xf1c376873b043e 0x60c04e821908f6)))))))) (q (q (q (q (q (q (q (w 0x33bc0408401085e 0xffc3ab409d8bea 0x67408784690706 0x92c04e88c906a2) (w 0x144c28181831a1a 0x17145ed88e70716 0x17d4677874b0102 0x276453802511ee)) (q (w 0x171404e8bdd14e9 0x17d4677874b0102 0x2745ee8b70813b 0x33bc3a580810b8a) (w 0xdbc38c409d8bea 0x156453a8401085e 0x23dc4538ac30a7e 0x17145ed88e7004a))) (q (q (w 0x17d4677874b0102 0x11845f14025813a 0x2763a580250a06 0xc3c34e864112d5) (w 0x2042e28bdd17b6 0x942fa874b19de 0x244c1818063021f 0x227c56684bd0ab6)) (q (w 0x2740d38bdb061e 0x140c2308487022a 0x2f745b884690c46 0x1d2c04085c5004a) (w 0x34ea031ccef0bea 0x36442ef806904e6 0x69c031830d038e 0x188c08a8acd013a)))) (q (q (q (w 0xe042308469090e 0x12f42ad8b710a06 0x2f745ed830f113e 0x17d404085c5004a) (w 0x69a031c74b19de 0x71c18489f9011e 0x9bc04840698132 0x1a4186800f160e)) (q (w 0x27040d340698132 0xaec0e38277011e 0x27604c86230c1a 0x6761838359034d) (w 0xe4087809d00d2 0xe0c1fd84130132 0x2dc453a806311de 0x2f6c187869d0a06))) (q (q (w 0x945ee84bd0ab6 0x17d43a580810b8a 0x4545f8403999de 0x69c13b8487038e) (w 0x2c043808908a2 0xfec20980990072 0x156c031838311de 0x2f6c53a84bd061e)) (q (w 0x945ee850316e2 0x17d404085c50e96 0x387c5c4402599de 0x38f464e8a310726) (w 0x1a7426b84e912ee 0x38f44bb4039804a 0xe401284d703fe 0x15432386d68073))))) (q (q (q (q (w 0x2f434e8415081e 0xe435e84830916 0xe601285ab004a 0xaf4031c64510e1) (w 0x90c31b85d5065a 0x30e413b8153145a 0x5f412b89ad0122 0x15741e3806d00aa)) (q (w 0x16ec20784150c16 0x13b45f38a3b0b7e 0x15dc281818312ee 0x1a60128d9709ae) (w 0x1eea040c64511b9 0x31c08680d50236 0xd940ad847b05ce 0x1bf436486750dde))) (q (q (w 0xcd409887530e06 0x60c27686450fb6 0xef41c285770a06 0x2e241dd85c104c2) (w 0x944bb84e909ae 0x21e1898a071b2e 0x10bc3228b7d11b9 0x13941898a07010e)) (q (w 0x2e241ca85110aee 0x944bb84e909ae 0x21c1c38062810f 0x1a42cc86350072) (w 0x892034cd97004a 0x8f4478822706a6 0x89c0448cd0810f 0xfb4594409d8446)))) (q (q (q (w 0x170447885a30ab2 0x235a063cacf0b7e 0xc2c0d3410d8c8e 0x54e30f8068821f) (w 0x191c451842f1161 0x11ec00e8bc4843f 0x2444379852d03d6 0x1c9c39f874107a6)) (q (w 0x233c46385070b96 0x207444088bd1162 0x178c10f86471146 0x2944dc810d02a6) (w 0x2ca466e81b3075a 0x2e241f683851672 0x13a4105861111e2 0xe40348087018e))) (q (q (w 0x1b845c44087804a 0x942748087018f 0x46c30e8942810f 0x36bc069855f1526) (w 0x1c01580270042 0x96c0be89c5034e 0xae0348025082a 0xc32069cc8d034d)) (q (w 0x85c069819b06b2 0xc2c45440d38386 0x34e0698a930442 0x8541ad810f1525) (w 0x187c312860701a6 0x1a44bb802b0776 0x1394276850311e2 0xc24549402b804a)))))) (q (q (q (q (q (w 0xac04340d38616 0xe0c55a8b6a8057 0x15645c2408799c6 0x16fc56785c10b46) (w 0x16e46b6410f98f6 0x1f840344153821e 0x2c445c4417d804a 0x9427480690c4a)) (q (w 0x25dc2a68512842b 0xac10a85a10af6 0xae01280690d16 0x25da10ac6471bb5) (w 0x1a401582151a56 0x1a407f817d004a 0xeec4b4402b804a 0x181c18481a70c3e))) (q (q (w 0xe0c015850300d2 0x9427684e509d2 0xf1c53285de81ff 0x3841c2810d0432) (w 0x1edc0d383c51372 0xc2c102820710ae 0xe0c07f8ddb060a 0xe432388a31162)) (q (w 0x13a4272850300d2 0xac012817d09da 0x10f41e38c5881ff 0x36ec59f8679134a) (w 0x215c186819b0fee 0x6743eb88b10306 0x13b4034861f0aaa 0x70c0e3802b0a06)))) (q (q (q (w 0xe0c01c88a301fe 0x9427284e90c8e 0x23a459f420582fa 0xc340cd87f71b76) (w 0x1f5c458818310ae 0x17e4086821f033a 0x70c32388a3040a 0x13b401580ff038e)) (q (w 0x1a401c80250a06 0xa14436402b82fa 0x3fe3b8899080d3 0xae01584d70049) (w 0x234a0bec4b71b2d 0x95c2ef419d8c8a 0x5f420a89ed0387 0x1eea015c02b0772))) (q (q (w 0x25dc01242058c8a 0x19143ed402b8056 0x856323886c840f 0x22c210bc6470fad) (w 0x191c3fb42198c8e 0x89632387b68447 0x105211ec6471145 0x9cc2ef42438132)) (q (w 0x16fc5f382428497 0xeec33285de8487 0x13a42cc8b890577 0x135c26d85030486) (w 0x90e012802b12ee 0x1a2c59a82971a05 0x109c10f810d0bf2 0x2ab433c89a508ea))))) (q (q (q (q (w 0x8646cb8025047a 0x155462c4297844a 0x4342fc89b9154a 0x10e438e821f078e) (w 0x8f414b80dd042a 0x89411181270072 0x20ec59180f50306 0xe0c10b821902fa)) (q (w 0x13a427682431b2e 0xac01284d709ca 0x14ec12985de8057 0x20638d80808073) (w 0x8563228a6f1195 0x89611c82310641 0xe0c53683bf17a9 0x1bb44d284c28487))) (q (q (w 0x15dc1e685c7085e 0x29b410a89b709ae 0xac1f4848f004a 0x14541214215833a) (w 0x942748c6d042a 0x29bc04084650056 0x232a040c02509d2 0xe44f642158c8a)) (q (w 0x944bb83b9077e 0x14445fd8b7c8073 0x16ac60a83bf0072 0x1194040897709ae) (w 0x12c44b84039804a 0x9401c817d1b2e 0x20632388c68073 0x5f601586471125)))) (q (q (q (w 0x7aa121c28505a1 0x175c38f80810a0a 0x1b3c1c685f91576 0x10a436683c9021a) (w 0x10f44678427043e 0x269452d8ad508ea 0x62408e86790cf6 0x8f431c82231b76)) (q (w 0x20746cb86110072 0x25dc1d688bd1102 0x85c26b82190c8e 0x109208ec02509da) (w 0x24c4d2843d0792 0x4540b681a70cf2 0x109c2168a6301aa 0xeb427488bd1102))) (q (q (w 0xeec312810d0432 0x60c01c84e517b2 0x25dc01580531076 0x88c6dd8d97023a) (w 0x94276864709ae 0x141c19188ce83d7 0x11d437e83110b96 0x13a41118dbb03d6)) (q (w 0x20408684ed0432 0x18d42f18a1d0a26 0x14c5ec83bb0c3e 0x25dc27284d70056) (w 0xe46cb811d0c8e 0x187a040c639004a 0x104324410d87be 0x7ae26b8bfe823b))))))) (q (q (q (q (q (q (w 0x2e4c09383db0339 0x135c4bb857700a6 0x19143cb87db00e6 0x26b401581a1034a) (w 0x20428181830c72 0x2f6210bc0250072 0x25dc02981a70576 0xac26b84e509da)) (q (w 0xe404085030c72 0x1e5a10bc217004a 0x68410342198c8a 0x5c465280dd040a) (w 0x2f4410a421f8306 0x22c606853f0a0a 0xac2cc81eb128e 0x87c33d8a5b09d2))) (q (q (w 0x85c4db84d70aee 0x9401c80810a06 0x81a0f5c639135a 0x26940f5819d15aa) (w 0x13b42bb821f0cf2 0x140c31c89ad09ae 0x85c4db80250072 0x35bc1a9806283d7)) (q (w 0x135c06e819d0aee 0x694139820518f6 0x7ac03985df0432 0x140c0c18217136e) (w 0x20401c8025135a 0x30dc28a40638c72 0x6762ad89b9169a 0x7ae09d895716b1)))) (q (q (q (w 0xe404087e100c5 0x1f840124063804a 0x5f401583e90072 0x91c661402580c6) (w 0xae5ae8607033a 0x350c2d18baf0705 0x181c0158247156a 0xae5ae8921033a)) (q (w 0x15aa01cc06b1831 0x296c3928527080e 0x317c283805d0c76 0x2c3c41186d11342) (w 0x160c2d285991a86 0x1d8c2ad853f004a 0x322c0c7862680c7 0x1734160838506da))) (q (q (w 0x296c18885290a4e 0x504035805d0d7e 0x9431185e306ae 0x268462f85070a7e) (w 0x2438386a7161e 0x3c5498d43145a 0x2062d6855b001a 0x2041738d170071)) (q (w 0x1b4435382730022 0x94007800d0012 0x16fc13087630ab6 0x23f42df400980c6) (w 0x260318009001b 0x131a007c42f08e9 0x189c36283ab00da 0x298c06a8639004a))))) (q (q (q (q (w 0x3fc2788461021e 0x181c3118303038e 0x15642d183830b72 0x1d8c0048daf0b32) (w 0x26440a9869d1466 0x243038623056e 0x11ea004c7630ab2 0xac0044063885e)) (q (w 0x20dc41588648013 0x330c67d88328103 0x3fe00487111be2 0x35423984891111) (w 0xb9c29384f7070a 0x296c30f86230a7e 0x17442f1842700ba 0xc4444782850b9a))) (q (q (w 0xac07f884b00ba 0x2182087c0250012 0x2444a810f02aa 0x30a41a5829c821f) (w 0x17646d78d9b0186 0x1a2c2fc81790bae 0x43a07fc00901fe 0x144407f88950a0e)) (q (w 0xac004888f0ace 0x16c26b802e81ff 0x43e51685990af2 0x2600480ff1122) (w 0xac00481ff0a25 0xae0c685388013 0x11da07fc3890a4d 0x10420a0c49701ba)))) (q (q (q (w 0x54e2e887410e02 0x11ea0aac18d1559 0x6243e541798de6 0x8162e7863a82fb) (w 0x11ea103c42f0dc9 0x85626281730816 0x1fb210bc1270eb9 0x28e0518a0706aa)) (q (w 0x197410cc0250cb5 0x1ac35f421f82da 0x8f6476816c8447 0x189214bc52f0c3d) (w 0x1ab214ec61f1216 0x1ac58242b7946a 0x25d215dc5850c7e 0x12e459142bd8336))) (q (q (w 0xc1609387228607 0x4aa185c2a30ca1 0x71c2d3412b8bc6 0x1941a988348647) (w 0xcb61ce897680cb 0x24fa1a5c1f10a95 0xb041d943658342 0xe264d587fa86df)) (q (w 0x10bc1cec3cd0989 0xeae427884b10aa 0x24ca1dec9410c65 0x83450643c9804a) (w 0x5bc1908043002e 0x1ac432d865d0e46 0x1d3456943d38c76 0x106c20c43db8d7e)))))) (q (q (q (q (q (w 0x100601285f087d3 0x218c32d4407866a 0xab450644198716 0x4440f780150466) (w 0x5c4089836d014e 0x29e19b83bc802b 0xaa2088c5e50ebd 0xdac1b4826304ce)) (q (w 0x10541dc8c548227 0x129c18741ef8826 0x8408b80368553 0x14ec20a81f9012e) (w 0xe542818625078a 0x2d82010c4b70aaa 0x541b440378312 0x3f408186d6802b))) (q (q (w 0x3f6012863a812f 0x40e04281ef0a05 0x21c208bc2b70ae1 0x9401c41ef85e2) (w 0x1f3c57d87c6855b 0x15a41e442b78f7e 0x49c21e43bd90ca 0x1b244d283bd056e)) (q (w 0x177a15bc5d30c76 0x6243ed41038206 0x22c409d886c878b 0x109619b82ba8793) (w 0x85a21cc2850e2d 0x259c4c444519b26 0x11ce31f865a88d7 0x38423c86a91acd)))) (q (q (q (w 0x31b40044489892e 0x359c4bf8c1e8963 0xddc2b5887e8a5f 0x2dc44eb453986e6) (w 0xe4c2e986c906d2 0xd4c0428905082a 0xd5c42c82f1004a 0x2144d9454b91ba)) (q (w 0x23d409d89068a9b 0x23fc21288de8abb 0x28941eb88d10706 0x29fc2f1855d1166) (w 0x104c1e385ad120a 0x22ca2afc4150726 0x1ee41eb80db0066 0x249c2af84af1756))) (q (q (w 0x104c31d85d3134a 0x214482854b0a9a 0x21bc1ab8859004a 0xf5e1ad87f906a6) (w 0x23c41208575044d 0xe7c0f1822784be 0x104c20a85c10b7e 0xf5c46b82731252)) (q (w 0x78e042835706a6 0x2344271844311bd 0x49445987d9144a 0x21643fc870918de) (w 0xf5e482835706b6 0x1afc6c584bb0f71 0xd5c42c833700d6 0x152e31c87f91082))))) (q (q (q (q (w 0x307a043c59b010d 0x13b446f455f8446 0x17c443789d7066e 0x22922bbc025120a) (w 0x78e0f1808507ae 0xf5e1778da50f71 0xc5c32786b509ed 0x1f641eb83690662)) (q (w 0x22fc4418125026e 0x18e43fc89051042 0xf5e012806b0d7e 0xc7c2d1c3310375) (w 0x3a403a827d0ca6 0x249c391816f01c6 0xf5c01285d30cbe 0x1d6c49381e3112a))) (q (q (w 0x22fc441806b0ba6 0x18e43fc89051042 0x1e541ab8859004a 0x9a413582651082) (w 0x89a0f1c86f0aee 0x16fc20984150062 0xd5c13980850b82 0x89e4978b588063)) (q (w 0x78c46b80310bbd 0x15de3d6816e87af 0x3a417482ed0666 0x131c01c85f1124e) (w 0x1b4a01cc0250ba6 0x32fc4fb84130892 0x5bc45288b3023e 0x249c06a80ed16b2)))) (q (q (q (w 0x1fe448285d3098e 0x193a2d3c0250c72 0x5a435a831f0662 0x13dc39e8cb68b73) (w 0x197c13e85b90e46 0x17c22dcc0250ba6 0x32ac2dc82630666 0x1c4012806b0d7e)) (q (w 0x22fc44185a700de 0x18e43fc89051042 0x3a439e816e8b4f 0x193c2e984c7124e) (w 0xdb41b482630662 0x1fe441088bf1106 0x944828cab0c72 0x3a413185768b8f))) (q (q (w 0x174c2638039124e 0x208445f888305d2 0x9431c87f9120a 0x944828cab0b8e) (w 0x1b4111835710b2 0x177c1ab88590b4e 0xf5c3ca802510de 0xf9410e85808447)) (q (w 0x344c64c891887af 0x189431185130ab6 0x23742a58bdd1b96 0x216401282e705e2) (w 0x237c2af88df06ae 0x31ec12d8025120a 0x1574452455f84ae 0x2644459855d98de))))))))) (q (q (q (q (q (q (q (q (w 0x18e43fc890508ca 0x15f41e3835710b2 0x1afc4b188eb0b32 0x15de2cc857d138e) (w 0x2f9c63d85511705 0x98451445a78b32 0x14c42a7825f11ba 0x144c2d38577128e)) (q (w 0x21640128905145a 0x93c63d453186ae 0x354a127c55f0a62 0xb9c17888dd0a96) (w 0x241435f875b183e 0x237c0358337004a 0x941ab8859049e 0x16e2127c5df11ae))) (q (q (w 0xccc176807500ee 0x1afc1b5836d0072 0x1f6201cc02500d6 0x4ec09288b309ba) (w 0x35424388a489bb 0x118426e816d0e12 0x216401285d3124e 0x137648286390ff2)) (q (w 0x1fe401c826116fd 0x22fc41089050c72 0x119426e45319106 0x24141e6855c89bb) (w 0xda2a5c6390ff2 0x138c46e87d905e2 0x22cc05388df046a 0x16fc4f685830a96)))) (q (q (q (w 0x98429884dd0706 0x21041ab88590072 0x196c35f89270e02 0x93c468806b0ba6) (w 0x78c46b8223112a 0x208445f8883004a 0x21bc31c87f9120a 0x88e06d803283c7)) (q (w 0x189205bc0b70235 0x46e310860514e2 0x8d607682d316dd 0x2222127c26f161d) (w 0x2254448888f148a 0xe2c03142d39116 0x1376431821880c7 0x1fcc4f28d5701f9))) (q (q (w 0x86c2bd45318ff2 0x1f7448f87fc8437 0xd5c42d454b90e6 0x11e607084788abb) (w 0x17205fc0bf0365 0x11ac27341b38dde 0x157e1cf8e3288d7 0x34722bbcc110fd5)) (q (w 0x37f44e2457b8ab6 0x148629086c48b4f 0x307a2e3c5f90bad 0x69408145cf8c82) (w 0x175632286a28207 0x13822ebc37d0c95 0x30c24344e18356 0x17d60c4890c8bb3))))) (q (q (q (q (w 0x12221a5c5190695 0x1904297448985ea 0x1600285a68a5f 0x369a2d3c63f1035) (w 0x6f4405460d8c86 0xade01282b6837b 0x204a30ec02506d5 0x2ec2ec46218c86)) (q (w 0x44631e81108bb3 0x6f2053c641014d 0x58c15b41bd8c22 0xc0208b6e856f) (w 0x19161ff8d068c6f 0x26ca323c2f10fc9 0x2504318464b80da 0x1a8e39485da8ceb))) (q (q (w 0x5ba080c10117d1 0x16ea23ac475155e 0x32642cd85bf0406 0x1ebc06d884e8407) (w 0x6fe6fc81be8d4f 0x1aa63d382fd10e1 0x218235ec2f50a49 0x1b463f5888b0276)) (q (w 0x1782369c13b0739 0x5ba2ecc44b0bb2 0x1fea370c7611a8a 0x7bc42347078c8e) (w 0x215c17888d883df 0x1c666ba877c8e23 0x22d438dc2f10b9d 0x218411187aa8e3b)))) (q (q (q (w 0x1c7e3f5888b1096 0x1c9e3fb826b0ef1 0x21ca062c0f30189 0x1ca64e787c7068e) (w 0xea2127c271049d 0x27d405b43a98716 0x2de1f083e5089e 0xf962bc8ddf0b01)) (q (w 0x2d2c4af802108dd 0x119448a446f8a9e 0x214c07087b288cb 0x51a1d4c3a908ee) (w 0x29bc312414787ce 0x16841248d068e7f 0xe9e2fe83a68493 0x8dc327474b87ca))) (q (q (w 0xda40f6863316ce 0xcdc0ba475386d6 0x1d8611584e082eb 0x1d8e18f831d008e) (w 0x1dc63df83350a79 0x29723cac4eb1a01 0x1ee6209841507f6 0x14442ef85d90805)) (q (w 0x69c07984408bb3 0x21412b868d16fe 0x17c2220c5df0806 0x72422087d98e4e) (w 0x177c0428025068e 0x2dc43df89770ffa 0xe2621183888883 0x1344211c99501f9)))))) (q (q (q (q (q (w 0x1efc4bb87fd0fee 0x11945ed47e196e2 0xd1c3b3480b8a9e 0x18cc50883669027) (w 0x3f403589950d7e 0xd1c3f0881b804a 0x2dc44bb87fd0f7e 0x25dc0148ba90e0e)) (q (w 0xa62338d630fc2 0x1c643ad89a502d5 0x5ae6ba806b0c76 0x1fd4035875b09a1) (w 0x1fdc31f8b710f7e 0x1fea3f0c9770ffa 0x1ff43fc88219026 0x2dc43df802912ee))) (q (q (w 0x25dc1a387fc9047 0x177a419cb710f7e 0x1f9c26183c7133e 0x1fbc31d89a50e66) (w 0x1efc2e9865f14ea 0x18cc2c187f916e2 0x1f84035875b1066 0x1ff43fb863f0052)) (q (w 0x203c243483592ee 0x172403284a70c46 0x178c41a8427085e 0x1aac41188330c62) (w 0x1fbc03585d30eb6 0xa43fc87e514ea 0x1ff43fb863f08ce 0x1d9c3fc480f92ee)))) (q (q (q (w 0x203c014880b0ff6 0x1ff41a389770ffa 0xa65b887bf12ee 0x1efc4bb88210ff9) (w 0x19d2405c7f916e2 0xd1c407c0250bc6 0x25dc3fe8b710f7e 0xc1e1838dbc9043)) (q (w 0x1fb434b88390fd5 0x1fbc24784a718aa 0x1fe401487f314ea 0x86c2ef480b9016) (w 0x134431987f50b06 0x1ccc3f38513068e 0x1d6c3fc84730e02 0x18fc2e9865f00d6))) (q (q (w 0x1ff453a87ef0fee 0xa45b887bf12ee 0x94405850289a3 0x13243ad8bb08ff3) (w 0x25dc3fe834700d6 0x13440128b710f7e 0x206a268c7f90306 0x25dc3fe82e7068e)) (q (w 0x33c23fccb710f7e 0x17f42ad83830cfa 0x1fe431186250bf6 0x2ee22fec50109a2) (w 0x188c2f18b7f04c2 0xe245b887bf0ffa 0x14040c185c512ee 0xa42888a9b0706))))) (q (q (q (q (w 0x1ee233ec5fd09a2 0x13f45be80530bb2 0x17f42888a9b0cfa 0x1ff453a81830a02) (w 0xa45b887bf12ee 0x2d1435644fd89a2 0x14fc6b085d98a0a 0x31ac5a58b6d0af2)) (q (w 0x29d41c083ff07f6 0x17144bb83890fe6 0x13f454087ed09a2 0x13f627e880d0052) (w 0x13f42f183470ce9 0xe245b887bf0ffa 0x13f626885c512ee 0x2dc43df8b9d0ff9))) (q (q (w 0x160c26885c50712 0x25dc01484fd14d6 0x25dc2e283891282 0x110420a438989a2) (w 0x1e242828b49070a 0x29d40298b3b0ff6 0x1ab448880290fe6 0x25dc3fe87f70c7e)) (q (w 0x110626888210712 0xca227ec3870fcd 0x277429687fb0a0a 0x10f46ba84fc8af3) (w 0x29d43f78b29078e 0xa4239870116e2 0xe244bb87fd0fee 0xb5c1c144fd8882)))) (q (q (q (w 0xb2630987e70592 0x89421e804b04f9 0x35d438c853d15e6 0x7441a987e7067a) (w 0xb243f28579039e 0x1fb427e8d610bbe 0x1fbc3f887e90882 0x1c045b887bf14ea)) (q (w 0x1d6c01487f308e6 0x24442e9865f00d6 0x1ff43fb863f0d5a 0x2084268838912ee) (w 0x1fda014c3890fc2 0x141c5a4422586b6 0x35d43e3427d8716 0xb266b48865024e))) (q (q (w 0x2a9216bc55512ed 0xcd43e544418bf2 0x13f625d8dca89a3 0x19744258b090f01) (w 0x15e6391865b01da 0x1e021edc49707b5 0x63c3c545fd831e 0x19d66e9884e8c7f)) (q (w 0x1f620a8c27102a1 0x29e43d7467d804a 0x1e26012889b116a 0x1f5c3ed87590fa5) (w 0x1fdc0c487d68f73 0x233c52288c68fb3 0x1f8645188d71162 0x22bc44d827d1159))))))) (q (q (q (q (q (q (w 0x125c3ce427d916a 0x15464247f98ff6 0x15634e891d082a 0x1e5a36cc6d90a4d) (w 0x6440c987bb1272 0x206e0038a689017 0x15aa410c2fd0f35 0x14a2411c3f107ee)) (q (w 0x21a294c1f303d2 0x19cc1c140878702 0x10fc25184868703 0x20ce1cc80228947) (w 0x137c1fd891d00a5 0x20d65c3805289bf 0x111c5308c0703c1 0x14ec4f48253106a))) (q (q (w 0x31b41cc855113da 0x21a20f0c4df0706 0x215226fc86b0a0e 0xebc5a448359a12) (w 0x20de01285d2875f 0x177a42cc6df0819 0x940d94863811a 0xc0e1818a748367)) (q (w 0x22e2cc87570115 0x1fda3abca6f0d15 0x1f92437c793031e 0xd943ba45fd8bfa) (w 0x724441c18d031e 0x2f4c69183829113 0x226e09d84c4912b 0x1fd231fc63f0fdd)))) (q (q (q (w 0x227e3f987ef148a 0x11da452c0271401 0x218c4fb48a78de6 0x22a62548d1690c7) (w 0x1b14455c1030391 0x1efc455813e9167 0x8242b2413f8f96 0x17bc31642098786)) (q (w 0x1afc1b3872b0daa 0x16dc2a3806b0eb6 0x34521e1c06b0e62 0x22722a3c2f905f6) (w 0x35342a48b0b0546 0x16442f286430c2e 0xc442c786cf0a8e 0x1743b381110eb6))) (q (q (w 0x1f243e087d100d6 0x151e2f285a70c86 0x1f3426a84ad17f9 0x109c216842b0f9e) (w 0x114c38685090eaa 0xa9c2c88b0b0cae 0x1f043e887670222 0x17942d386430f92)) (q (w 0x186430a81f31042 0x7ce2f287590c86 0x1ee40f9806b0e99 0x1f6c2f286430b5a) (w 0x1ca410d87c283e7 0x151c22a87550a0a 0x4443a68583076a 0x1f540f9806b0ece))))) (q (q (q (q (w 0x179431486430b4e 0x21241e941f38fb6 0x6ac05582c310a2 0x1ae439182670542) (w 0xcdc16f85a90efa 0x1ec0c0421b8c82 0x9ac3c8407b8286 0x335c6a18cd88287)) (q (w 0x55c6918c54854f 0x14c1cf840f00aa 0x121c351862282af 0xe0c1dac43f0bf6) (w 0x16fc6a582208857 0x1acc1ec859b0656 0x10b62ad8c308657 0x26ca03dc19700f5))) (q (q (w 0xa5c241408f811e 0x2eac3a78382832f 0x6bc6998818852f 0x161405344538356) (w 0x156e1ad87fa8a8f 0x169e438854711a5 0x1cf22adc55b1085 0x16de0b8816d00e2)) (q (w 0x1eb230ac1a30f29 0xd4c0f1462d96e6 0x1906012806a83c7 0x4d439180ad0989) (w 0xfb2351c65b0e02 0xfdc2ca406180c2 0x1c8c18b82cc87ef 0x16562e986ab01b6)))) (q (q (q (w 0xb3a0f1c1e31081 0x259c48f42cf85ea 0x125c23c45d39312 0x10c4072821488f3) (w 0xe840468416842b 0xc5c27b408d87c2 0xe8601287230b52 0x5b220bc37d14a9)) (q (w 0x38343ac46378c6e 0x2dea359c7bb12ee 0x1ef22ecc6290bb2 0x78c2ec86cf92ee) (w 0x11f43d985410d66 0xf64097891d070a 0x127c53684a5091e 0x1eac25387bb0c86))) (q (q (w 0x17662338aa0825f 0x129c3dd848f0c42 0x1acc53587b68d67 0x29b425284a707fa) (w 0x11f45bd474f8f66 0x144424f87ab081e 0x11f63a784a70b56 0x179c48883af0db1)) (q (w 0x190c2a087590d5a 0xfbc247846d0f62 0x78c25387bb14da 0x127e2c18110875f) (w 0x1eec52a8a6b0f7a 0x1b641d787b68db3 0x1ecc23e81e30a0e 0x1ed453684a7094a)))))) (q (q (q (q (q (w 0xebc1fd891c875f 0x1eda1d7ca6d0f56 0xf6448e85d7025e 0x29b425387ab075e) (w 0xebe35987b2825f 0x129c1d785d70f6d 0x204c0f143af94da 0xffc3de879b181a)) (q (w 0xebc4bb8b7114ea 0x129c3dd812f080a 0x1e8a1d7c4a514da 0x18543ba447d86a6) (w 0x1ace55085a88baf 0x1c0c2df86c90d25 0x1cdc098843d0b06 0xcf43b34693866e))) (q (q (w 0x2dc40ab879b03c6 0x1e9c25387bb094a 0x16ac3de845b08fa 0xaee2f282ba8b57) (w 0x17bc36a8c3d1a31 0x1d6420d87310556 0x1e7c2c2806b0e26 0xfbc24787b10f52)) (q (w 0xebc09787b514da 0x129c3dd85410c86 0x129436785ab0f66 0xcdc31844a58f6e) (w 0x1794035875b0bdf 0x105c3de86438c7a 0x17ba367c7bb03c6 0x1ac3ad85ef8c7a)))) (q (q (q (w 0x129c3dd87a70c7a 0x178c6a780528db3 0x144420287bd0db2 0x16ac25287a70d9e) (w 0x129c53683af025e 0x129c2d58a6d082e 0x1eea097c47d094a 0x18f4035875b0bde)) (q (w 0x11f43d387bb0f7a 0x2ec0bd8104875f 0x2a646a88d010bb6 0x105e09784d5088e) (w 0xcf4579807d0eb5 0x29ac5b885830f36 0x1ebc23e87a70c7a 0x17940f185e3082e))) (q (q (w 0x1f63dd87bd075e 0x129664e8e350f41 0x105c029869d00fa 0xebc2f185e503c6) (w 0x1f63dd87bd025e 0x209c0808e15034d 0x2dc453a83ff09e6 0x31743d08e3514d6)) (q (w 0x1f409789170a06 0x1f43b381e280fb 0x1e9c3de83370f76 0x36042e1407d88fa) (w 0x78c2f8805304c2 0x29c3b381830b06 0x4bc03e830f0a06 0x1ef419b87bb0c7a))))) (q (q (q (q (w 0x1e7203ec47d0f4e 0x24c0d3410182f6 0x24e0b1805309b2 0x24c3ba86650f45) (w 0x140c0298a990202 0x4bc187855917ba 0x12945ee409380fa 0x2b04093823c8203)) (q (w 0x3540c1817b0f3a 0x11a455e862305ce 0x8f6097850308c2 0x2643d18a65034d) (w 0xe0c47783fb0826 0x2dc43d7879b047a 0x140c34e810114ea 0x1ef4097807d0126))) (q (q (w 0x24e1cf805480fb 0x107a04cc8e302ad 0x2645ec8a750aa2 0x2eea04cc48308c2) (w 0x16fa080c18304c2 0x2f6c3dd8101093e 0x29d43cd815703c6 0x140c04c839916e2)) (q (w 0x1f6097807d0f7a 0x129204cc4d702ad 0x25dc26b80530d3a 0xc12080c12f00fa) (w 0x60c0bd879d004a 0x1e6c3d7850301aa 0x1f409784d709da 0xa942f3854282f7)))) (q (q (q (w 0x17443dd88230462 0xc4430f85270ad6 0x1bf42f18911146a 0x130c35d8ad90dfe) (w 0xf340bd8487084e 0x1eac5c987b50a0e 0x2f6462283850776 0x1ecc0f187a90f3e)) (q (w 0x4bc26b87af12ee 0x1f4272810100fa 0x8c626b807c82f7 0x5ec097876f00f9) (w 0x26e203ec1010462 0x134c05a410185ae 0x1e6a0bdc55f00a6 0x9401b823189da))) (q (q (w 0x1e6a11ecd730f3a 0x8c2182c615024a 0x176411e4231866a 0x1dd41828668847b) (w 0xdac233826b0f4a 0x1e7403e87b70462 0x9403586bf1ae6 0x8c427686c48463)) (q (w 0xb7a118c1e31ae6 0x1e92182c26b031e 0x1e6c092866908ce 0xcdc18287750c2a) (w 0x1f43db82310f7a 0x78c6b9879d004a 0x63c2eb42318f4e 0xdae6b9879d0d8a)))))))) (q (q (q (q (q (q (q (w 0x303c3d780d50065 0x29d40ab43af9aa2 0x4043de81750aaa 0x4bc118836b0f4e) (w 0xd5c01286b282eb 0x1e9c1b583fb866e 0x3214029417582ea 0x1ef427484d702f6)) (q (w 0x8c41b583af02ea 0x946b9879d0f4e 0x1e9a0bac7a3025e 0x1ef20bdc6bf047a) (w 0xdac3d3817b07f6 0x13ec2e7417b8bbe 0x3274082423d866e 0x11044bb83570ac2))) (q (q (w 0x1a7411e87bd1372 0x4bc35f875b02f6 0x1e9c6b9802500fa 0x177c0ba836b0462) (w 0xebe270832082f7 0x56c330845d0be5 0x289c2e78631024a 0x13643de879b0e52)) (q (w 0xc3c02983ad09ae 0x1afc337875b02f6 0x17141b581750c82 0x1ea43cf87a70462) (w 0x1f43db812f0f62 0xe1c6b9879d004a 0x4be67b81e280fb 0x41c03d4175870a)))) (q (q (q (w 0x5ee32281e280f7 0x2b2a118cbab0855 0x78a187c41500ce 0x1cc425436b9966) (w 0x1cc44b43fb8f02 0x135c06344178f2e 0x107e06d807c818f 0x78a215c6fb18ed)) (q (w 0xa0418f445d8bc2 0x30340f143398672 0x127e076806488fb 0x35c2252c94903c5) (w 0x31fc365441f883e 0x84451c8699071e 0x17452d83cd022e 0xd9420f4211804a))) (q (q (w 0x13ee40d81e2871f 0x31a2afc7270559 0x1f642f840c789d2 0x1586012886d1262) (w 0xa9a2d5c2730d19 0xa21cbc247072e 0x12e63628d170972 0x14942a4862b0785)) (q (w 0x1d441b183610c1a 0x94035873100ba 0x1afc3ad841b0cc2 0x1f243e8813f00d6) (w 0x940c487d90f82 0x24e4259825507de 0x345c24784b9078a 0x4fe29086c50392))))) (q (q (q (q (w 0x16fa1e1c94f0051 0x345c25983ff0496 0x4fe0e4813f0d8a 0x254066866300bd) (w 0x2d9c2148237007e 0x17c40ae815b0c66 0x19bc35f8347152e 0x18ec4d2806b0eb6)) (q (w 0x196c32e8b1f194a 0x94093872301ca 0x17e2bd85de807f 0x1dd2035c18f0f1d) (w 0x1e7204ac779031a 0x25604a8195031e 0x9421785e50ea9 0x49e09d829e819b))) (q (q (w 0x56e012858f0ebd 0x65609c83cf0989 0x21a210ac1350429 0x2aea14fc86d1692) (w 0x1d8a1e2cbef0c06 0xffe0f6828505d2 0xe9a20dc9a303c5 0x111c0f143a78a1e)) (q (w 0xa4614881e2888f 0x78a14ac29503c5 0x176c0f144b98c02 0x143e28781e28af7) (w 0xdb228ac5c50a29 0x941b3436d804a 0x175e2fc81e286cf 0x186a2ecc0250c31)))) (q (q (q (w 0x9430b45db804a 0x10fe21f81e28bc3 0x78a222c44503c5 0x112c0f1444d889a) (w 0x17be012862e8897 0x78a2f8c0250c61 0xa6c0f145f38bf6 0xa6614c81e28537)) (q (w 0x131a1b4c02506d1 0x29640f144c7804a 0x144e2e285128bf3 0x78a2fdca9d03c5) (w 0x9427b460196f6 0x13e601284f889ef 0x2f62301cbef03c5 0x2fd40f1460d8b8a))) (q (q (w 0x186648181e28c2f 0x172292c0250a49 0x94356405d804a 0x18be01286e48c37) (w 0x1c5a318c0250d8d 0x2a6c0f14633804a 0x18f65a181e28c77 0x78a322c0250e65)) (q (w 0x2fcc0f1465b956e 0x19be2e28a1c8cc7 0x78a34cc8e303c5 0x9434b469d96fa) (w 0x1ab62e28c4a8d2f 0x78a359c02516e5 0xca40f146bb996a 0x1b1e5df81e28653)))))) (q (q (q (q (q (w 0x78a365c0251975 0x171425e46cf9942 0x1b6664f81e2897b 0x1d520fdc02503f5) (w 0x33d40f146e5804a 0x1bf64d081e28df7 0x78a307c60f03c5 0x353c0f146ff9aa2)) (q (w 0x1c5e68381e28e07 0x78a391cbf903c5 0x15c0f147339962 0x1ae601286b880af) (w 0x78a39bc0251b15 0x35fc0f1474f9b06 0x1a2e34581e28eab 0x78a3afca8303c5))) (q (q (w 0x2d4c0f1476f94be 0x59e0b381e28eeb 0x78a193c32703c5 0x9433f47799552) (w 0x75e0eb81e28cff 0x371a13ac02504e9 0x943be478f804a 0x1e460128caa8efb)) (q (w 0x37923cbc0250fc5 0x9433447a1804a 0x6f62e281bc8cd3 0x78a3d1cabb03c5) (w 0x9438947ad9c1e 0x1ee60128af28e27 0x8fa3e1c9c903c5 0x94019423f8b8a)))) (q (q (q (w 0x7060e081e28067 0xaa060c0c103c5 0x14c0f1402b804a 0xe6e012839a80a7) (w 0xb6a05ac0b503c5 0x9430942db804a 0x171424c461383c6 0x108601284208933)) (q (w 0x78a3e6c0251255 0x171c0f147e39bce 0x204e4dc81e28b8f 0xda0ffc1ff03c5) (w 0x942fa4037804a 0x10e601284388beb 0x88a1e9c02507a5 0x945b04223804a))) (q (q (w 0x5601280149037 0x44a413ccf903c5 0x9420c4113804a 0x81e01282068833) (w 0x24da08bc025022d 0x17141694841804a 0x14c62e2853085a7 0x1f82102c0250409)) (q (w 0x942bc47e18b8a 0x92612481e28af3 0x5aa2d4c0250b51 0x9435e416b804a) (w 0x89e01282268d7b 0x1c7a220c44103c5 0x51c0f1471f804a 0x1d4e0128752828f))))) (q (q (q (q (w 0x78a38cc0250e31 0x55c0f1474b8e96 0x7860f081e282af 0x78a3abc75703c5) (w 0xa5c0f14843912a 0xed61da81e2852f 0x78a44aca9903c5 0x9431644a38946)) (q (w 0x165601285948c5b 0xc92351c0250d45 0x9434943258b8a 0x26604c81e28b8b) (w 0x8f2080c10103c5 0x8c40f14025804a 0x8f61cb81e28463 0x78a1cbc6e303c5))) (q (q (w 0xe9c0f143c5878a 0xe9e498886c83c7 0x16a2349c5071a65 0x211449e46e385de) (w 0x1afc3528d66908b 0x186c2838dac913b 0x1b4e21386d29157 0x22fe43581fb10d1)) (q (w 0x13da464c5411945 0x4c43e648d1850a 0x23761aa87e491af 0x1f455081910b51) (w 0x1f1419a84a70952 0x1e0246fc387108e 0x64c3d288e39272 0x235c4ce48e58322)))) (q (q (q (w 0x1bcc5a889731142 0x213c032848f0432 0x235e26b87c511be 0x1bcc5a88c2f109d) (w 0x237c032848f0432 0x213c322899c91cf 0x29bc25d88a109aa 0x19043ad87c511ce)) (q (w 0x20dc32f82190e02 0x191646f88d710ba 0x1d6c3e283471639 0x2174322885b0c82) (w 0x170c42b464591ae 0xcf44ce45c38b06 0x2a841b2864491af 0x237e24786110996))) (q (q (w 0x191446f896510b5 0x239e276885c91bf 0x2d42322c64511be 0x13b43e248df8366) (w 0x191430948e591ca 0x21741aa88470a06 0x6443d28303109e 0x60c47281890fca)) (q (w 0x6463e281930f02 0x36745b841939b4a 0x64e0c981910bfa 0x15ea1cbc4bb072d) (w 0x14344ce45fd84f6 0x6343f288e510ba 0x367a474c1930f4a 0x9841b186610b86))))))) (q (q (w 0x200c4288aa111d2 0x64c472885d1092 0x190435f875b10b6 0x2dc41d683bf096e) (w 0x520c8cd170322 0x125c55681391542 0x200c428810b01ba 0x5642d81911092)) (q (w 0x2ae42068b0d0879 0x10a421880d501be 0xea41c584190fca 0x1e944018851002a) (w 0x1974320866b0d7e 0x86438086f30dbe 0xdf90a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1825580289944514897476308764278790),(2,932353986195079307),(4,1139547611097399374),(6,16175169709),(7,1558308699096408090),(8,657604719695413264),(10,53174921293864661409547310506170376217),(16,136904701501641),(17,8892371093802672767158),(18,114859759901112008570265632),(20,13423067166),(21,270246216292581401),(23,119860593516682),(24,1085481322133446801),(25,409860003831472150),(27,1441184320109928477),(28,2028436574840827119644608366379039),(31,37782289562233528018788381),(39,8892398125847945208020),(40,972895730301067431),(41,119861197521010),(42,1040450275608486086),(43,986406527370879090),(44,129207784136843),(46,420),(47,16712081577),(48,70730204146717879035895949),(49,103367400792108542871592982),(50,14362787926),(52,8855274888140710928435),(53,1035907085977788447),(60,193138594659002634868287946758),(61,64684246680384153739993227),(62,14429650968),(63,127007485730951),(64,86446239720617418101612566),(67,9187564045424532250829),(69,9335137998015014060238),(70,8670956121173276352647),(71,1040449725315539103),(73,127008090284239),(74,86871620321313),(75,8855405529915917942896),(76,139103724822642),(78,1053956124741828779),(81,14362001441),(83,8389492795),(90,69823546729544850863652978),(91,319901318402528953920729856787854046470280),(95,806238351946498182),(96,124255217016946),(98,64987511238522682488291475),(99,139103926280399),(100,16711901344),(101,11843327642267988451354),(102,4612231017210795745367),(104,65288783476248604570755222),(105,1121498023584948377),(111,337598326982244506706727783013589623308342),(120,118477903405421912725274630),(122,14496817297),(126,416),(127,13208337187768711700553),(128,1139547610426310770),(129,13892788369),(131,963870386017198219),(134,75264635318065312367788238),(135,1139543212648317134),(136,68727597850732),(137,960738189015586722443776229393),(139,58830449360938),(140,66524144861216),(141,9335174025161289031864),(142,117570471080877648846643206),(145,123615100178952994481725446),(147,11585118278274758623263),(149,13651694059682874056754),(151,1058472919313989746),(158,11437526317883373985814),(159,10604478497),(160,12618117929806504124441),(161,1053921485226065969),(163,8670956121169920614514),(168,9335137998015349252265),(169,34760233285631685872205855),(170,1288077324264357913),(171,127008224501874),(173,68727262289997),(175,972895731106570441),(176,85772108693537),(179,8338910223695174844530),(181,47758325821937633181794363),(182,1288047087694594070),(183,1288047087694594062),(184,1288047087694561294),(185,1288046537603203086),(186,1058472917166080071),(187,837755302798901281),(188,1932092074401251350),(189,1139547608681250930),(190,927827290380050463),(194,8855148809893817745441),(200,12214255649),(202,12765556771658379026443),(203,75264635322574959376261330),(206,9335174030110903435433),(216,91819019944070),(217,343),(218,12550848566),(219,124804368777350),(221,14905419600110310195234),(222,76171182108771461058199608),(223,856730678146176996345218301983),(224,74962293205176722878677106),(225,1450127),(228,86871888756769),(230,9298140883638609731611),(233,1324087979945549830),(234,1324114368224616454),(235,9187537021625127215218),(237,2515308503280075520234416035397666),(240,76473450461719648668385394),(241,1121525515335147634),(242,1085494517279613073),(245,27506087995559712257204238),(247,1116994974383554617),(249,9150287690829002579996),(250,14496800913),(253,517972787932479526),(255,139104932995186),(257,1085496717980836020),(258,63779392602162),(259,517972787127312463),(260,136355549880457),(264,9774940824157369249809953751065190916739494461450),(265,1342130966025822218),(266,856757880895007686586643243027),(267,10551947467966604615705),(268,428),(269,450647957179610338971116322833),(271,17594266632214),(272,837765199746654346),(273,3357573164031870754841),(274,131953140301854),(275,409860003831472142),(276,14698479773),(279,1135039612953878685),(280,9187446934790850691186),(282,26297162157928485549760526),(286,9187564043225642893426),(287,626472622171607639805522198643),(289,11437499272096353927190),(290,61661120461090940959932552),(291,136905372786861),(292,9335174026810422042738),(293,16174686353),(295,1085466478256726191),(298,1134992876326101023),(310,277328793864097631546246447120),(314,9150404802557564420126),(316,1085485721186599062),(318,59487983428382150590640564383324520527),(325,11289668611578937106450),(326,2312442299146564760276648040136722),(327,282270278373146871828672757766),(328,100617462112370),(329,571983915489858026226276548746),(330,99517816004722),(331,75264155635162102235725938),(332,100617327632498),(333,102816350888050),(334,9187523502580377649304),(335,886437612163849164542370693178),(339,9187564043223227007144),(340,1121522765482541256),(342,3758489632),(346,134702188298408),(347,8043618171434928898079),(349,4612231017211802509372),(350,16979845273),(356,8043618172539943247899),(359,11437526291493953937430),(361,7505070978810781986970028349177906),(363,139104932929767),(365,6107578394),(367,68723436552224),(370,981868287690743863),(373,13872496542763753201720),(377,1135025863890272272),(383,1135039063265132746),(384,614054529363309102598229131288),(385,14698094737),(386,563012079787958289),(387,136905573720217),(389,2312442301262406305528384630046738),(391,62569475050789542951002254),(392,3449203),(396,4612194984015260409915),(401,9335174029561348718773),(402,127008022700147),(403,9335174026812368273522),(404,9187577556224219463794),(405,8892389103253648261258),(406,139104396042416),(412,11585073224685896048666),(413,9335169526511544615112),(420,2515266397298923014271456770277404),(421,277330306866150144393750085666),(422,9150422813659485626426),(423,9150548930945954291766),(434,1286297),(435,175925887434800),(436,175925887434784),(437,1017933926738837618),(438,175925618933792),(439,59822521210098784730594229708680224808),(445,33853612676369613555564610),(448,1121528812595151024),(451,187),(452,132504574214174),(455,86315354021911),(456,12027664488512367419398),(459,136901345615986),(461,1072108970797892674968132771862),(462,12765628834200420999194),(464,2176968032515577339926),(465,68723436568618),(467,1080966175620202557),(469,7018293144695921571928420030791706),(471,52174349017582079009859652012376014858),(473,891425031574052344718489354278),(474,9187451444438664429682),(478,96722109187342873920225336),(481,87971534675998),(482,76171477279255118063509618),(484,8855419042361449373723),(489,1193225992035504769351963476334033625973735442),(490,12175256455500821782538),(491,1058470171138973835),(493,15201202550773159034905),(495,8597218685024632193230),(498,1058470170803470504),(500,15053052125886106165314),(506,921139219441970303187357696050),(507,307042076882518938999410982946),(508,68457777383735339923533166140278956061),(509,7600878292668978028559),(511,6368961373795883989433495803322417),(512,4026925088),(513,932341339932188702),(515,32438814507037),(518,1504245711217672206),(520,1558295504352665631),(523,9150512881256066441231),(524,463919145969901590),(525,1062978720179241074),(527,83566574952471),(528,460562359671187540424050270239),(529,381),(530,563013732679901243),(533,76171477306278366437564558),(534,136905372663977),(539,132506721837223),(540,517946396431958042),(541,12470512453668838203410),(542,190221619118106),(543,118211795902578),(544,1139547609419292786),(545,1711436585461702715),(546,117112149532786),(547,120410953375858),(549,118211661160562),(550,120410684416114),(552,3357676746823233151001),(553,1630431714076123171),(557,14698619095),(558,124258908258418),(559,75264192600716640590979254),(561,9187564034978970435768),(562,132506722181320),(563,183),(565,37781108803955435071840278),(567,1121528814138876111),(569,28723617905),(570,3357676734178849406990),(571,1540279456911474710),(572,12618117929805699014681),(573,1540278906820018198),(574,8707921675711564857458),(578,16980582617),(580,36574249186331140179812377),(584,122408203798455938494070850),(588,76171514195260714266460275),(591,963870379506655255),(593,968391028141899890),(594,1139547609016713330),(598,119311441690777),(600,9335174030111171772494),(601,14564294809),(602,136903761952921),(604,139104664068210),(606,1135044010866049139),(607,1117010368755138712),(609,190221619183690),(610,1558295504352788506),(611,17594266599438),(612,68722698223645),(613,563016481593032760),(616,927827290380279867),(621,9335137988668561154249),(622,48384350666774),(623,8634112156672665083962),(624,32040223802813787805122570),(627,10551803340134145040406),(632,16980181149),(634,856757874586221213928269291551),(635,30790016974870),(636,544983387359035417),(637,8486470661086043594866),(638,1121528813870055577),(639,981870490875019297),(644,194620672491619),(645,194621209395299),(646,1441220604195176496),(647,129208120270962),(648,15705358563),(649,15436898419),(650,15705333875),(656,136899802136609),(658,66528238829624),(660,1612345298024603689),(663,37783174879837282938126358),(664,70730646661362233630933022),(665,224308023345251),(668,199027308986435),(670,94906506713487256108621874),(673,2454431560583041301546289728946210),(675,68727060914235),(677,708177871660773688811612012558),(678,1040449725315539089),(685,16643981342),(686,136351186878518),(687,8855148803290304872478),(688,8855274911783164182576),(689,136905372786797),(692,981871590655082529),(695,4612231017761558331496),(697,1053928081825472543),(699,927828394858102817),(700,62266394973562410019053594),(701,134154512908402),(703,12617969311018801094687),(713,14905473674646081077292),(714,18438295717155610491609113),(715,13429788193594314154028),(721,122105197404644304371384354),(723,9150639005135713271921),(724,4026990624),(725,132502896509073),(731,7890565457472423925014783756255249),(732,1115127104275570395223909618900013957127421958),(734,1121528814205984944),(738,72842392727668087144579101),(739,1139547610090717298),(743,1441220604195176480),(745,37781108803955435071840270),(746,1441218403963764753),(747,139104933027954),(748,1693419988130136120),(749,1693419987324829752),(750,16711393313),(751,174),(752,1693419988130267192),(759,1711436585663037500),(760,208915598835772),(761,136905641074802),(762,2176931990524217401358),(763,10884029392041627942946),(764,986406529451376754),(765,124259512524914),(766,134154512384051),(767,1058472916629209118),(768,9298276030116244635762),(769,76171477279255118197964914),(773,74962293200719308108980422),(774,8043753311868605218931),(775,9298276030114096889970),(777,563012631691485213),(778,14429692049),(779,1139534964968824946),(780,1058473471284658290),(781,424),(782,175925887369248),(784,544997684231733304),(787,9335174030106943537182),(790,3568255355678995814374085643310471410817900550),(791,58829979664463),(792,4464634531228745654297),(793,32438948806682),(795,26125345419253054536899987026500122338348176130054),(796,159),(797,15168348274),(798,124259109585010),(799,981871589849776161),(800,413),(801,68727597850683),(802,119309226369078),(803,819742001720664094),(804,14351864145614343323654),(805,127008023109647),(806,14499438098204019736582),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,3449143),(813,75264524660127114651353202),(814,3514655),(815,3547451),(817,1062978720179503218),(818,132506721837201),(819,1121523864993988761),(820,517946946456313882),(822,188022327369750),(823,8523377665534265466995),(824,3416349),(825,136905372541104),(826,8043618185727237677083),(827,1058466323049701515),(830,8855148803290573307934),(831,355801964828901393),(832,14499591230488700059682),(833,8670956118424497135763),(834,14794739135668052885538),(835,4125806661722910743014263376384913609589063714),(836,3187015),(837,1139547609419415666),(838,16174678176),(841,109412029908202684592807978),(842,30225285546889652440727562),(843,4243215057748501389391),(844,986407080079966322),(846,9003029041347177382002),(847,1396182408629731366),(849,409868250168680467),(850,3383607),(851,8043600154838469697559),(852,1116994972370288697),(853,3547447),(854,9187460451637516640371),(855,3383611),(856,3416379),(857,1441184319908610073),(858,117570471175457090184601610),(860,32989308665882),(861,68312389450507019835555954),(862,544999332492271641),(866,86871888822305),(867,76171182131349938308202610),(868,3547457),(869,1441184319573041169),(870,2028466291749516073564784185065478),(871,559615093345517799776568885302),(872,8043708259925788049435),(873,104579868404599722252656671),(874,15052993570294320398402),(875,1080944184179867760),(876,71032915275520298536501362),(877,12212194965348715659298),(878,3481935),(879,3514703),(880,86446239720617418101612558),(881,32989040082969),(882,63779392733266),(883,792729752825872427),(884,12507189738243388162054),(885,3383639),(887,3449175),(889,3514711),(892,11437373169657520209951),(893,9298276030114432434290),(894,1139547610090455154),(895,986407080079450226),(896,3514715),(897,1099002568590942322),(898,1116972981198831736),(899,1116992773749678110),(900,10551929453568162258970),(903,3383655),(904,1117024661197946937),(905,66527433523256),(906,8560329705972183711912),(907,1139547610761625714),(908,5829873738865894187050),(909,11806479223651947700256),(910,792356586586802898517040226336),(911,539804123671144490682269941792),(913,1139534962686836850),(914,3416427),(915,1080950781651591198),(916,138550948626493),(917,15089999657227509891106),(919,1666466566462398514),(921,8338874179505261527154),(922,113812742463655),(923,1441184869798633497),(924,1139539363216679119),(925,3416435),(926,117570471193471488694116358),(927,136904768585912),(933,9187537018878160076914),(935,1049459124130234482),(936,3449209),(937,960756330244797695200460029984),(938,986406526230118514),(939,1139547608614109298),(940,544999334170386520),(942,10551785325185745502233),(943,9335110974215340597362),(944,32040223802816536584192010),(945,6368939089060312379133258705018920),(947,68727597850684),(948,10551803352778528759833),(949,129758144356491),(950,563012083009732650),(951,1139534962821079154),(952,94906506713487256041439262),(953,1121514518809747640),(954,1121520564311597170),(956,1058472919582457970),(958,32989308600346),(959,3357699279667662995478),(964,113648177610738079072419930),(967,206716307021912),(968,1441182120080048145),(970,14429716637),(971,355801964828868625),(976,931005871798895159290219675704),(977,1099007517198532722),(982,8486488680436113932402),(988,1711436585125765149),(993,1017933924591100018),(998,63228026216474),(1004,1080950782457413665),(1008,7505085835300621971024521898885170),(1009,8043744285425212391538),(1020,9150296712869919252510),(1023,1044962122311327951),(1024,1135039612953878729),(1026,819735405792378934),(1029,1139547053219913757),(1030,16711778464),(1031,16442695740),(1033,1139547610493419634),(1035,14161633480),(1037,1441184320109936669),(1039,16711418013),(1040,702645112874147868),(1041,199018786078797),(1043,1058473471284396146),(1045,86445058993852977741291542),(1047,9298280541962477576307),(1049,8892371093803612315830),(1050,8634112154473641828406),(1051,432),(1052,1035947225669820618),(1053,16980582560),(1054,188030850195478),(1055,596757829582484924594896044208),(1056,17044175241230),(1057,1058472920589369458),(1058,4612095891077415190557),(1062,71032730817082910458577057),(1068,1932087675817869326),(1073,14430101639),(1079,1080950781652107297),(1089,86321326727199),(1092,86871082541087),(1098,986407080079573106),(1101,12765556771658043711519),(1102,11843327641718031310870),(1103,7505070978810781734718419558088734),(1104,963870386419859479),(1106,13892771975),(1107,1932092624492707862),(1108,14429659169),(1109,517973337956999210),(1113,113810057953313),(1119,70730646787462470421659686),(1124,108203325485551235583762470),(1128,517946396499173398),(1131,6715330983894599516189),(1134,102816551452702),(1135,517963990832963606),(1137,1139510771550961680),(1139,100066095235126),(1141,3383583),(1142,2629919),(1145,8671005662968670707912),(1146,10551947470165694996502),(1148,113813010899089),(1151,9335174029561080512725),(1152,10551893412126692392977),(1156,3088695),(1159,594245071879327059109264850984),(1160,3481959),(1165,13893189703),(1166,127008023109834),(1167,10551803340134145040398),(1169,129206509478030),(1170,1058462474557784206),(1171,3547423),(1174,1035945575932559435),(1176,1080949679992578107),(1178,113812742332561),(1180,16979796113),(1181,309521583996802971465259900962),(1183,10738704537),(1186,2629947),(1189,1139543212648317130),(1190,12765664862997775466522),(1192,16711418009),(1193,1121530463808848073),(1194,16174686377),(1195,1292583126337929242),(1196,1121530463204606105),(1197,950361788171845811),(1198,14496817309),(1200,14430052512),(1201,3383643),(1203,2580767),(1205,1134987379708313724),(1206,1121530461929537689),(1208,16980279496),(1210,16979853465),(1211,2072776),(1220,11585118260681968443421),(1221,2547999),(1224,16980336840),(1225,108207347069405839422177310),(1226,3416445),(1227,1121530462063755417),(1228,819743103380324406),(1229,14315123807345938333762),(1234,3416411),(1240,1139547611097399480),(1241,127008023109774),(1242,118211393167502),(1245,132506990272657),(1246,139104395829424),(1250,7637843854910089724038),(1254,8486484121853924925523),(1258,1035930179346415677),(1262,13208413754460270542886),(1265,8633787858466026315806),(1268,16174620839),(1271,16174096433),(1273,16174678125),(1277,563013729122713632),(1283,14362820694),(1287,9298275992726473170974),(1289,896376796195283413657660768326),(1290,1117021357562339383),(1291,13651153631026661179442),(1297,113813010768017),(1298,129207314800782),(1299,1441220604195110944),(1302,1139543212648317098),(1303,13651108582383788974135),(1304,118211393175753),(1306,3481963),(1307,11585073225236054728730),(1309,132506990731465),(1314,111829881547431942942285874),(1316,131953073455153),(1317,1711436585461702716),(1320,972895730905194646),(1321,118211393167510),(1325,3449191),(1331,118211594494102),(1334,14564384972),(1335,16711885004),(1338,1794248),(1343,9187577558973267247304),(1344,16711868576),(1355,1558295504352436253),(1360,136351656902713),(1362,136905573990569),(1365,120410617782426),(1372,2028466290842674116885172300431366),(1374,136903627784342),(1377,138554640253160),(1380,13356005721448725102666),(1383,136905372786864),(1386,12765628834200219279389),(1390,139104396075057),(1395,1139539913509298381),(1398,26296202859679909463449626),(1402,284753715345052483775252078606),(1404,1085494518957400233),(1405,1558295503815794719),(1412,10551893412126692425745),(1415,98968060395688),(1417,13893214406),(1422,1711436585998639164),(1425,14496768145),(1426,1414162721943052317),(1428,1035945575932575944),(1437,9187577558973267239112),(1438,123615100291544634567647238),(1439,86441553801710807428620317),(1440,15906537672),(1443,118761684885527),(1444,13208413754460270772294),(1446,1121523315976634537),(1448,12618090910408166268950),(1450,119861130453138),(1452,10551947470165694996494),(1453,1040455772629491847),(1454,1121530463808970968),(1457,1441220608355901472),(1460,12618090908207934595091),(1463,10551929453568162258958),(1464,1638557),(1467,1085496717980852429),(1468,819754099772031030),(1471,16174915760),(1476,1053962173465329862),(1478,1058462474557808840),(1479,1010267275345448851108805279782),(1480,13892698187),(1490,1121528814004502732),(1491,12618090910408166268998),(1492,1135044011470176487),(1493,136903762043084),(1495,1121523315976560841),(1497,8670987639222433071242),(1498,16711393425),(1502,1121523315976626377),(1511,136903694680181),(1514,8560329705974532849870),(1519,1085494518957547718),(1522,132506923163821),(1523,132506990485703),(1525,1040450275608436886),(1526,13208332681419566997542),(1531,972895730301067417),(1536,1085496717980950733),(1541,127008761258150),(1546,1139543212648243401),(1554,828762947891413043),(1557,100067302621214),(1566,15089945614031377539106),(1568,9298240006267967594703),(1569,1121528814138884313),(1571,127007486197961),(1572,1058472920723677391),(1574,13208413748962376736809),(1575,93696068076206599713513494),(1576,1058466322848276625),(1577,282280554205729115229634494482),(1578,14564286664),(1585,9187564043225576104141),(1590,1139543212648243404),(1591,86441553801713007995387935),(1597,139104396075184),(1601,13355924648406880313355),(1603,9150666051479267909830),(1604,1121523315305160857),(1607,1116992773615460380),(1611,14563909785),(1612,129207784546474),(1613,37783396492985339107278880),(1617,13208386729564038815782),(1619,13651113095330338922551),(1620,972895730300936330),(1623,98416425255046),(1628,8523413684433464967302),(1631,986406529988247702),(1632,1040450824424702118),(1634,1040455773166624934),(1637,111829918476942290041921591),(1638,11437499272096421175334),(1639,977399330801049742),(1641,128107534688406),(1643,98967590600871),(1647,136903694917816),(1648,14698152089),(1649,136905372827849),(1652,7600896314770914394139),(1653,8855274911783164182555),(1656,810742502202261534),(1657,711647913545687070),(1661,139104395583661),(1662,1139539913509036205),(1663,14955417426364607916704153666395979791),(1669,1058470170803527855),(1670,138553096478876),(1671,65289927304997658451706002),(1673,1085496717980590253),(1676,13577348635934797389872),(1677,139104932995248),(1679,1558304301049831450),(1680,1139544862318485692),(1684,8707921672960638042284),(1686,1765440743427858438),(1687,1819518574713471015),(1690,1139547611097522381),(1691,4612208486017445126173),(1694,14564384925),(1697,124806650757288),(1700,30225396254380090508771338),(1701,8707921662516351344815),(1706,103367622207080622914215958),(1708,247604330274300416515931127814),(1710,9187451442788792991913),(1711,132506654736553),(1712,8486430102296889712670),(1714,1040418382992457758),(1715,11437499272096421175318),(1716,981870484633411611),(1731,11437373169657520111647),(1734,94911671576630870917136428),(1735,711652309847171095),(1738,16711409817),(1740,1035914785915191329),(1742,13490184345),(1743,208915598770236),(1744,12765664862997775114269),(1745,1324114368224616471),(1746,10537345169),(1748,129207314800655),(1754,1116992772810154000),(1756,1135039057962598461),(1757,8855419025868774957083),(1758,136905573728409),(1765,1121528813870317752),(1766,8043744286519219970071),(1767,5111783787106199810167836115632335),(1770,16616688715104353277841031299877453839),(1772,1117005969499996217),(1776,98967926169768),(1780,708177872841491411418101317646),(1782,6862891436128740794384),(1787,284753715345052498618726211606),(1788,9298140900131283918875),(1789,72846414748459278966317232),(1794,9150548933144977547322),(1800,981871590654828571),(1804,1139547059864403996),(1805,9335169526511208923336),(1812,2072781),(1828,986407629835854027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b43f288a1098d 0x37c4258415126a 0x1941a781911086 0x1f9445080328327) (w 0x200442b43638322 0x288c42580df0632 0xd3c1b1807b07da 0x21740c9885500ca)) (q (w 0xee426c884f09da 0x7d432284bf075a 0x369430a881f09d6 0x5446e407b8346) (w 0x19ac35f80650f4a 0x213c10c865d0c82 0x369430a881f09b2 0x5603d88470346))) (q (q (w 0x217403dc3370b51 0x13b406fc8470322 0x211a0c9caa1036a 0x30ac416431986a6) (w 0x257464b8192869f 0x140a1b1c199103e 0xc6441643a98c8a 0xea40d18781060a)) (q (w 0x215c1b187e510ba 0x342c42343a989da 0xc6657d8318877f 0xc621f6c84f078e) (w 0xc6641682190e02 0xf3411383bf10a9 0xefe0c8884b07f6 0x194036849315e9)))) (q (q (q (w 0x1014518841306f6 0xfb418c83f1077e 0x214410c8701105a 0x144c3f281911092) (w 0x213c1d687a50b5a 0xd8c0d08b7109b2 0x191428183a9002a 0xd9419288a08633)) (q (w 0x64400a87811202 0x197442583190fca 0x64a192c3630432 0x140c5b881a10042) (w 0xc6619283190c8a 0xc9636089950bdd 0x1e041b183050fc9 0x211c4738857002a))) (q (q (w 0x10b42ac829c802b 0x14041b28b7106c7 0x64a00ac015103e 0x560da801506ca) (w 0x1f6a006c5a50019 0x2f9c5ef41939016 0xdee488861a836b 0xea66c38ccd0fcd)) (q (w 0x21841dfc3350b51 0xcd406543ed8f96 0x1f5443581311036 0xdbc1fa4131915e) (w 0x1a1432b87470e42 0x10021b7c2e905da 0x368c16543f184c2 0xee466042cb859a))))) (q (q (q (q (w 0x10a61ac81908773 0x130c3cf8ab90f55 0x3bc07085190bce 0x1c4c292870101ce) (w 0x124e217821911be 0x26c083804d0301 0x20c249404d848a 0x12fc1d682bf009a)) (q (w 0xf04281848f0c22 0x140c4068aa10326 0x28c0b086c50306 0x29b43628429057e) (w 0x5844bb84ff01ea 0x13b436284d709d2 0x1346ce8970809b 0x132041c1c909ca))) (q (q (w 0x1d52026c0831272 0x1aec1b580c10176 0x111c5558a6c8107 0x343c46b89fa8177) (w 0x1cfc40682e7022a 0x135c3e2885d0c02 0x17ec55580bb002a 0x178c22381910e9e)) (q (w 0x20c1b5829b0e06 0x2d440286770a22 0x1d545558bab0dfe 0x20c1b5829b088e) (w 0x1b3c22d86fe8177 0x1802060c083029e 0x111c31d80bb09ae 0x178c2fe40bb8182)))) (q (q (q (w 0x1ee426b885c8183 0x139c2c18679132a 0x211c3f287c50afa 0x19dc0a5814700ae) (w 0x64426780b9100a 0x116c44a80d50dfe 0x26542f840b9888e 0x211c273833d0cf2)) (q (w 0x1f1442e882d06a6 0x1f942f1801509ae 0x6dc65780fb0af6 0x64405c85f907ce) (w 0x35437f80bb088e 0x29d205cc45b112a 0x1a6405d85110732 0x254a05cc0b908b6))) (q (q (w 0x2ee4c885d7182a 0x135c42e8c531311 0x99c35886bf006e 0x17d433c88eb04c6) (w 0xc0c3c083fb1612 0x2284202819110a2 0x2e403280e502c6 0x211c00a87c5024a)) (q (w 0x3fe1db80fe820f 0x17208ac5e50c61 0xae4153414b8622 0x9c41378dcb16ba) (w 0x5860ce829c829f 0xd9a0c0c2f106d1 0x292a0c9c8370d92 0x1614455419d8846)))))) (q (q (q (q (q (w 0x23d409d8956836f 0x5e60bc8218848b 0x422137ca490c39 0x42623380bd114a) (w 0x9c645b824510e5 0x131a14dc0890829 0x2142018011031e 0x2f406a806d004e)) (q (w 0x460848481082a 0x9c0828b230121 0x119c05e8011082a 0x46084848108fe) (w 0x42400884810009 0x42424080110536 0x2d52008c359000b 0x11ec0324027899a))) (q (q (w 0x109c06a83850902 0x5fc20a82190de6 0x57c002c0050022 0x24600284828023) (w 0x10ea05ec0e1059d 0x5e422a80b10dd2 0x10403b838b0832 0x139a058c4c7043e)) (q (w 0x624076803711da 0x11dc21384a4820b 0x86427b86f304f6 0x14ec3f9410981c2) (w 0x72c1c285230a7e 0xbd405e84790e26 0x1bcc41b86ab0f3a 0x1c9c30e40bd8432)))) (q (q (q (w 0x1fb43fc80bc82bf 0x3b441e40bd8c22 0x27cc29c417f90ee 0xa6e2b380fd0e4a) (w 0x1fa410c807310b1 0x1e141b9837106b6 0x1fa214dc29b04e6 0xa6c2ef42cf86aa)) (q (w 0x2eac049429b90ea 0x158c29c43b798c6 0xf062b380fd0e4a 0x1c4c247809302fd) (w 0x221417885bb0a7e 0x86437987e90782 0x3f439285390b06 0xf061aa85670536))) (q (q (w 0x3b41f3c35b0fd1 0x17443a086f30cda 0x100e1ba8377050a 0x1cdc0aa83170df1) (w 0xd943e4415585de 0x108e0aa87a9020a 0xb9c17884fd1109 0x1aac0aa87a90846)) (q (w 0x19b437a86c9124e 0x217c31c87e901da 0x12a404941558782 0x21e4724840e8853) (w 0x1ea40c680db048a 0x217c1ba83730852 0x21dc049839f0782 0x1fa2122c29b02aa))))) (q (q (q (q (w 0x55443b8245011e 0x217a047c29b0bbe 0x68c2d5415586a6 0x7ac26c8878848b) (w 0x1cc0c5835310be 0xd943d482450f0a 0xeba0f5c37506e6 0xdc19a826305d2)) (q (w 0x1ac435f86cb0f22 0x49448f867911d6 0x1cc0c3835310be 0x21e2000c00110f6) (w 0x6943d4845114ea 0x1e1413981e50d1a 0xdd40f587c90002 0xffc5134001811e))) (q (q (w 0xdb20f5c3370b9e 0x28ba122c2f115ba 0x221214dc37506ee 0x108c17382f11b96) (w 0x1bd436489270d56 0x24c43b80ed0cda 0x143c5bb8842875f 0x21dc62488788783)) (q (w 0xf04142840302a6 0x21fc1ba8377075e 0x5540008875011e 0xdd41b9889a8003) (w 0x52e0a5829a82a7 0xb3c000c0011061 0xa6e31d838282ab 0x6d469481c70406)))) (q (q (q (w 0x21fc1ad81550a1e 0x55600087e9011e 0x2c3c2a989e9104d 0x16742cc850f0c1e) (w 0x1c5431d804e836b 0x210c32d81b5038a 0xafc1ad81550b36 0x21fc28780010fd2)) (q (w 0x217a047c14b011e 0x43f4808f06aa 0xf8451882288003 0x217c6378878811f) (w 0x8d40368353144a 0x21e20aac37506e2 0xd4c42f8153144a 0x63c3c241b58fd2))) (q (q (w 0x26940aa81b5010a 0x20f437a86ed124e 0x21dc1ad87e901da 0x6d6332878482ab) (w 0x103429380730a7e 0x20f437886dd1222 0xddc1b9837101da 0xf9c000887d10ee)) (q (w 0x6d20aac15510ea 0x23c43a840d00e6 0x54c01b88790f92 0x86441b87010d92) (w 0xdcc1b8861b0dba 0xd4c42f835b0fd2 0x149a047c53f02aa 0xddc1b8808f06f6))))))) (q (q (q (q (q (q (w 0xf9a047c00110fa 0x23c418415582a6 0x6d62f98382811f 0xb1429f86671079) (w 0x17452d852d0a4e 0xbc417788850f52 0x443e837706e2 0x23e04781b305ce)) (q (w 0x186c52d8a351425 0xddc1b9837100ba 0x23c43f800110fa 0x60c40f85208003) (w 0x7160a5885e811f 0x20c211ac4a70125 0x1c040a942c586a6 0x71616281c482a7))) (q (q (w 0x20c40bfc17f07cd 0x204c0538886859f 0x14fc2d782cf094e 0x296c5a48527110a) (w 0xddc1b8805d0dde 0x4440887d0296 0x52e418835310be 0x1fa401b84e30f91)) (q (w 0xb3e41882f106b6 0xcbc04785b30801 0xb3c442871706b6 0x1b2451a85390b06) (w 0xb1442f88370c36 0xb1600088811062 0x86442f81530fd1 0x5fa0a9c35306b6)))) (q (q (q (w 0x1bcc0aa88790106 0x217c28782190e02 0x20c40a581c506a6 0x54c43c414b857e) (w 0x28d45648887058a 0x7140a5887f0c36 0x4440837706e6 0xd5c42440019062)) (q (w 0x31ea000c8310002 0x2be43af8a2d1bc2 0x1bec149414b8a1e 0x18ea0a9c1c70522) (w 0x77c2ef41558a1e 0x26cc029417f825e 0x143c65c812f04ba 0x10541f541c582fe))) (q (q (w 0x1ccc0aa844e83bf 0x1de464c81df0016 0x4bc1a9825904ba 0x7140bf850f1972) (w 0x143c16e845c838b 0xb7431e4259825e 0x9760e2812f0a1e 0x96412e8051089d)) (q (w 0x4bc2878c991086 0x1b1a028c00b038a 0x18f4027856506fa 0xf9414887750ede) (w 0x143c028805b0cc6 0x714097861903fa 0x11d43a88788809f 0x2dc37082c90cf6))))) (q (q (q (q (w 0xb640c184ed0bfe 0x183c213850306b2 0x77c0e3845d00da 0x8842f1829907d6) (w 0xd4434e81b11766 0x15941048ca906fa 0x18640fe850f190e 0x4bc0e281dd02fe)) (q (w 0x205c22e4051809e 0x143c2aa874b05ba 0x54c307405b83fa 0x14417182dd0296) (w 0x1864097850f00b6 0x6c2028c04f038a 0x271202dc63d0532 0xd6431a84f303ea))) (q (q (w 0xfac42180550d3a 0x14420d87791932 0x7140ee804f00b6 0x13e287812f02fe) (w 0xad439f85a10c05 0x302c20d81d905aa 0x1462878c990706 0x1ccc31a845f0c05)) (q (w 0x2c0b3844f00a2 0xeec1cc83eb0d3a 0x1de420d8383072a 0x13c2878c991086) (w 0x1a72028c50f0c76 0x15631d863500a6 0x143c02a83950535 0x2e3202ac04f0b3e)))) (q (q (q (w 0x198c02dc47d072a 0x156027805509ca 0x18ec331805b009d 0x5545a0805b8a1e) (w 0xd440058220816f 0x93415a871502ce 0x1b1c2e0869d03ee 0xdf460583bb0732)) (q (w 0x15d402a804f0a1e 0x554028805b0482 0x4e40b7404f816e 0x23b41b4405180ea) (w 0x63c156405582da 0x23b41b6405b84d6 0x185c1c140b782de 0x54e1f085f88297))) (q (q (w 0x5561c1884317d5 0xe942468447009d 0x236438d886c82cf 0x121a0bfc8db10ae) (w 0x210c0aa81b1887e 0x1d5405f836a82ab 0x55464c804f00ae 0x183202bc50f02ce)) (q (w 0xd9a05fc37f0982 0x162c315890f03ce 0x48c00141558b1a 0x266c36a873d015e) (w 0x12c20583cb02e6 0x17ac0aa88ab0ad6 0x7c283881d117a 0x131a091c001054a)))))) (q (q (q (q (q (w 0x236c271804d0812 0x1b942e888930246 0x122c21380d5000a 0x149c05f88b10906) (w 0x14fc1dd82e71946 0x29fc30f8623075a 0x1c9446388cf0a0e 0x17452d80fd0e76)) (q (w 0x1fdc41b89270d92 0xf1425c87a2800b 0x131408e86f6809b 0x455c849d081a) (w 0x6bc5f68814817f 0x262c0b6411d8352 0xe940974123859a 0x164a016c167005a))) (q (q (w 0xfcc022823b0ca6 0x5746cf80ad002e 0x26540b68a97087a 0x1b0447589630ce2) (w 0x16a20aac0010d7e 0xe9c015415d874e 0x7b46ea891e82cf 0x158432e82810456)) (q (w 0x87c35c877d02ba 0x1fdc45e881d0432 0x1f641d387d710da 0x3b410f416d8002) (w 0x61c181879282e7 0x7163eb87f7030a 0x87c0ae82c30d71 0x215c0e3c3a710da)))) (q (q (q (w 0x53408f85df06ae 0x5240a281c50fee 0x25e04b8cbe828b 0x1fdc26c8ceb02cd) (w 0x13640e241498f6e 0x3ec0798148829b 0x17c207dc1450eaa 0x26542bd81498bc6)) (q (w 0x139c235867904f6 0xc320b3c33d01da 0x188c55282951b3a 0xd6c13741d98af6) (w 0x178c2f887650d92 0x59c3fb80f503b2 0x29d43eb88db067a 0x2aac26c84d714de))) (q (q (w 0x228c436844d028a 0x53207ac85701f6 0x3d607a80fb8c72 0x236c19b80fb0b51) (w 0xafc436871109ae 0x15ec19b880e81f7 0x53646d844d0532 0x3d642b80f501f5)) (q (w 0x3d426b814d10d9 0x102426e40f5870e 0x53626b88da81f7 0x59e3eb81c508d5) (w 0x1c0058caf197d 0x194a003c1450186 0x1be41688d2f03a2 0x1fda061c00101da))))) (q (q (q (q (w 0x3b443684d902ce 0x228c23388570fee 0x9ec2ef835b029a 0x33ac0b64007800e) (w 0x1e1c38006829b 0x2c920b3c507119d 0x71427386790d62 0x21b426c87f70fae)) (q (w 0x215c14280ed070e 0x3d41c3886d08ce 0x25a0e2c8a30fee 0x71422481450016) (w 0x23643b982288017 0x13dc3eb82e705ea 0x1fdc3db80db0ed2 0x215c14282190cba))) (q (q (w 0x314067814c812f 0x514052800b012e 0x1c07a838710da 0x1e31c81c50892) (w 0x302005c89d1035 0x50435e84f9084e 0x7d445188d9091e 0x1bcc3c98615103e)) (q (w 0x21b411182190316 0x1fdc00388b1070e 0x12a424340978c72 0x30645180f30896) (w 0x25e04b893f0f6d 0xcdc17e80dd00a9 0x34f446d88d91146 0x21b40c684ed103e)))) (q (q (q (w 0x25c42b83510792 0x140c00386390fee 0xaa04bc93f0f6e 0xd4c43683c9066e) (w 0x215c2ef84ed11b6 0x18e43fb800708ce 0xae04b81a10f6e 0x237a04bc4ed11b5)) (q (w 0x123c25488a301da 0x18e43fb80071162 0x140c015846710ae 0x207c46c40c58342) (w 0x215c27688db022a 0x10bc06287b708ce 0x22c401587951146 0xa1409140cf800e))) (q (q (w 0xbbc1c3886d0792 0x107c06781830f6e 0xac2338857018a 0xae00386390fee) (w 0x2942ef835302d9 0x18e43fb80071b76 0x1e4432840c58056 0x23ac15183430d7e)) (q (w 0x2cfc082812300aa 0x207442b871101da 0x1e4c2338187117a 0x13a401f88da819f) (w 0x1f5c45884b307de 0x29449c80ce81bb 0x1fdc6dd87d71162 0x18e406280c1000e)))))))) (q (q (q (q (q (q (q (w 0xde41fc40a58056 0x29446d803f0c82 0x22c445e881d11b2 0x3043eb87f7000e) (w 0xac31c80c5027e 0x337c27940a58002 0xfc2d483ef05ce 0xb9c0768054807f)) (q (w 0x33e183862310ae 0x22c446d8db9007d 0xe9a01fc0dd0fae 0x175c06785df06a6) (w 0x3746dd80a5007e 0xac06280c1027e 0xfe00386390fee 0x119c42b841f043d))) (q (q (w 0x1fdc6dd803f030a 0x1e31c802b000e 0x194a015c0010921 0x432a403f8002) (w 0x30600086d4814b 0x1932067c0010c91 0x459e40dd8002 0x456000854281eb)) (q (w 0x1cf20a0c0010d69 0x400141458002 0x5b6000828e8007 0x24ea0c2c00119fd) (w 0x41e941878002 0x71600085b88317 0xfa201cc0010071 0x403c41d98002)))) (q (q (q (w 0x776000862c80f3 0x18da0efc0010b6d 0x410841f78002 0x600080b083fb) (w 0x177a058c8eb02dd 0xc4c50340898112 0xc61a980308413 0x104a108c1630591)) (q (w 0x1df2044c3e30112 0x9ac6da4221824a 0x1b2411dc40106d2 0x1c6c4694241906e) (w 0x93646a885510d6 0x20a4461818b11a9 0x9761bd8ca284b3 0x9be2cd876b0655))) (q (q (w 0x13dc10c85c9114d 0xa3e17a80e10d7a 0xa461788c4f0bb1 0x226424780fb098d) (w 0x3ee25d87bd031a 0x1ef2149c19b19c1 0x2da40c2429986ca 0x320a0c2c0630716)) (q (w 0x504112429b87a2 0x22f443683310c9e 0x11c18f4225903a 0x36943db42a5863a) (w 0x1fdc3ec886f031a 0x1ae4161821e856b 0x32e065861c858b 0xccc488831106dd))))) (q (q (q (q (w 0x186c02e82ad0a0e 0x233c08c82df0802 0x281a164c81d117a 0xa1457682cf9366) (w 0x138216ac3c910da 0x1bc0a042d98086 0xb8e067864e85bb 0xf92011c3950045)) (q (w 0x216410c42f59a86 0x1a442b43078716 0xc365f285de80d3 0xc4e51b89450301) (w 0x3c218fc04500f1 0x23d403b80f181ba 0x9b2195c05116b2 0x1a7c198833303ce))) (q (q (w 0x1a0a1a8c1810232 0x12841da43538892 0xae4158857a86ab 0xd662f185ee8573) (w 0x7ce3ee81f30fad 0x22a436286150129 0xc0c0e4435b8c72 0x123c04941c98d8a)) (q (w 0x27c100803a86cf 0x9543fe403b8136 0x80670886688137 0x6263e381890fcd) (w 0x1b5a12ac5a711c1 0xd8446840c5818a 0x97c2ef43618cd2 0x460088a5286e3)))) (q (q (q (w 0x177a1b9c0850bbd 0x445b840318062 0x177c1ab819086eb 0x122c667848c86ef) (w 0x87c5a382da86f3 0xe66076803286f7 0x2d207ac07701e9 0x2d65d5829706fe)) (q (w 0x7ee00c801b03f5 0x11e0238049022d 0x22d214bc3370dc5 0x72c0ba43a596a2) (w 0x29429980fe82eb 0xa4423b40ff8d9a 0xa463a886590dde 0x6d21d7c04702dd))) (q (q (w 0xbbc08441b587b2 0xed601f86908213 0x10bc43243bb83aa 0xf162e685cb050a) (w 0x359c1e5c35f07fd 0x34618480d087a3 0xa4637782910749 0x1b0c38d8245116d)) (q (w 0x3b46fb8291116a 0x242466642098412 0x90a148c53f0bb6 0xf4401c424381da) (w 0x1a43f043a581da 0x2192034c0fd0e76 0x1fbc45b878b060a 0x190435f81ea87a7)))))) (q (q (q (q (q (w 0x21ca0f5c0fd0d62 0xf8e45b885d18de 0xf9642a8207109d 0x544278da10f89) (w 0x5e40b287cc87cf 0x1c241d54165885e 0x22d4178810482f3 0x9d2082c84f0f9e)) (q (w 0x151c42b43ab866e 0x212a1f4c84710aa 0xb2a083c0ed020e 0xeac3fe43eb8bee) (w 0x142c052870c8757 0xfbe2ac8b70814b 0x16a21f9c78f1181 0x1b4c24343f98e52))) (q (q (w 0x281a1ffc64510aa 0x98419644038c2a 0xcb61ab88470232 0xd2a204c5df10e2) (w 0x132c2f083450936 0x1e9c35485a9055a 0x1794320874d100e 0x1ca458e434b90e2)) (q (w 0x21cc5b1834b06ca 0x3f436489950812 0x16b428f8871106e 0x102649c841e8697) (w 0xfea205c85b082e 0x9142cc840d9376 0xd441b287d0881f 0xffc142841f164a)))) (q (q (q (w 0x103c2298179140e 0x1cc09d84050b5a 0x102c2ef80d506ae 0x197435585df06ae) (w 0x1afc35889a50e4a 0x89c07e8219106e 0xd2c20286410066 0x238419b8a3682f3)) (q (w 0x21443b0435190b6 0x16a414081ed07ff 0x14f420082010e32 0x103e07e86b10e52) (w 0x3c2209c38f0029 0xa242b383e505fa 0x103c10085a9035a 0xcc20987290a7a))) (q (q (w 0x1ac4113807700ea 0xd5c1a8816301fa 0x5e407e86b10bbe 0x13d20bcc34b0276) (w 0x140c4d286f3091e 0xd6c05180fd0432 0x5b20bcc1790306 0x131c10f84f700ee)) (q (w 0x1aa41ab8847083e 0x2b545b187c706ca 0x3f44d2832d10e6 0x197402888370d92) (w 0x177c43588710432 0xda196c179009e 0xfec3e289391542 0x31bc04c8a068697))))) (q (q (q (q (w 0xd4600a834a8133 0x347c12640998132 0x89c2ef83570132 0x1974364832d0276) (w 0x3f410c8837134a 0x2660bc804f080a 0x26409f84ed045d 0x2660b18179009e)) (q (w 0x5e61de83650d4d 0x634117c3650f5d 0xe82196c1630ad2 0xd5c42782f102f2) (w 0xcb441b86c90bbe 0x58c04c8865116a 0x5e619b83128133 0x3540768057140d))) (q (q (w 0x103e51d897687cb 0x26cc5038b911299 0x3f411389a500da 0x24e43c144138276) (w 0x305462a891c8837 0x166420744238126 0x79c10781c4881f 0x10e466680e90666)) (q (w 0xcc11383130232 0x225c448884b1bb2 0x223440488610da2 0x31c41b86ab02c6) (w 0x83e04c8467081e 0x225c425871b1131 0x132c439440f90c2 0x89a214c87103de)))) (q (q (q (w 0x123c214843b8c96 0xd941a644298126 0x2a5c2bf8c6f0f8e 0x10a4503842f07ce) (w 0x197437986c9081e 0x3f410c8837134a 0x83e04c820f08ce 0x44c2ea83330b45)) (q (w 0xb3a089c0cf007e 0x784419434d80da 0x3b427784f1140e 0x212c6ec83ed0742) (w 0x264430820f08ce 0x1c4151816c83c3 0x131c10f84f700de 0x136c01140718b52))) (q (q (w 0x2c4c5c4402389e2 0x105412b8dfa87cf 0x95e049839f0782 0x1f8c0e082950e45) (w 0x54468983d716b6 0xd7406382570a1e 0x83c0f0846702c6 0x119c6ec85a882a3)) (q (w 0x2644308899066e 0x83c0ab41e182a2 0x844394805482af 0xf6c375847880ab) (w 0xe1402a83650f4e 0x7bc076804f07ce 0x5441078871108e 0xa562338a0703c2))))))) (q (q (q (q (q (q (w 0x357a097c735025d 0x18f402687e3049e 0x4bc1ca8383088a 0xf5c0e08b771a26) (w 0x152026c50f16b6 0xbc407683db0532 0x23841f1885d11d6 0x215400a816a825f)) (q (w 0x58c0978399066e 0xa542338a0702a2 0x83c0f08157009a 0x136233816306ba) (w 0x281c24b822f0209 0x26444584230412 0x119c42788b510ca 0x72c148412f809a))) (q (q (w 0x24c66287ff091e 0xd941ed87ae8127 0x281c08286f90d4a 0x222c09785150126) (w 0xa1445a82f10132 0x1344328467109e 0x326c1b38dcc8127 0x24c45b83370a5e)) (q (w 0xbc443280991116 0x13445a8467109e 0x281c01181048127 0x222c0b1835d04ae) (w 0x13423388650132 0x1ec45b40238126 0x119c42782f10046 0x8e0268865116a)))) (q (q (q (w 0x58c2bb836502f9 0x1ee1b287a6809b 0x222404c80310099 0x193a011c02302c6) (w 0xcc402182690282 0xe411380330666 0x236414286b90c66 0x4ec460882510b6)) (q (w 0x26613481c48127 0x107c6aa84031055 0x1782097c9390f4e 0x4bc43985e50b6a) (w 0x1974379874d0f06 0x86408c864100b6 0x21c442381ef10da 0x5e404b893082a3))) (q (q (w 0x54409d88570626 0x26204bc02308ce 0x1dec3c681190666 0xd2a0abc3fb0482) (w 0x5ae49c841f0632 0x20a446180990231 0x266199833710ba 0x264334876710b9)) (q (w 0x1d403b815702d6 0x20dc11380330d92 0x4ec04980970cfe 0x24e011846702a2) (w 0x5e426884ed1131 0x24c44b884b0626 0x8c23381510276 0x1a9c49c878a8127))))) (q (q (q (q (w 0x1c6c6b3805b116e 0x1aac233884f05e2 0x22d445888370d92 0x24e011809310ca) (w 0x89a04bc4ed0fb5 0x21b438882d500da 0x119c049802310ae 0x2d6416e88f48133)) (q (w 0x193c3438743124e 0xd3405b4151850a 0xcc40a882ed15da 0x147c13580cb0666) (w 0x1dfa05bc2850276 0xe14503842f01da 0x23e420a89b3078e 0x177c02d8783010a))) (q (q (w 0x119c04c884703de 0x26604984130126 0x1eba065c05b1161 0x12240d188b712ea) (w 0x37341c281050a5e 0x2144d98415140e 0xbc42ef80cb0f16 0x26443288b5109e)) (q (w 0x24e011809308ce 0x8c04cc1630569 0x3b41b040cb8126 0xfc1c68ba6820b) (w 0x654284870b0056 0x81c066815b042a 0x249c37987010bca 0x24e441b821910e6)))) (q (q (q (w 0x218443887830f4e 0x3362178867100e 0x54631f8da50f5d 0x4ec1b0415b8ad2) (w 0x3b40c6818f019a 0x2342066c35b0146 0x33443288b505e2 0x32c233819101da)) (q (w 0x24c1ad80a30a3e 0x1e0c08187a68197 0xf1c48d8164819b 0x10bc10c8701098a) (w 0x33409d835b0146 0x24c0c7818d0196 0x1e0c6d287a68197 0x634065815a819b))) (q (q (w 0xb3a049c1630126 0x89c019806d01da 0x71c276817e8197 0x119c41b88570d92) (w 0xed20adc0230792 0xc2c27b82cb01d2 0xf3413282690d46 0x7bc43581190302)) (q (w 0x1b244338871108e 0x20dc49380510d56 0x59607e872508a6 0x5ae2d3840b11c1) (w 0x347c42a84090499 0x19fc03b816b02ae 0x59409d82270066 0x20dc49386c900a2)))))) (q (q (q (q (q (w 0x22da0abc2190e02 0xbc438d83bd09da 0x58c43288b5109e 0x59623388370d92) (w 0x103c02d89390f0d 0x5940ab8dd90e3e 0x13c23388370d92 0x24c28f816302b6)) (q (w 0x56e049804e82af 0x1a8c503830b0df1 0x23e404283c71366 0x1aac13282690f06) (w 0x4642d4805b0bbe 0x211c0f7886d106e 0x8c433880710e2 0x24e23381570126))) (q (q (w 0x62a0b2c0cb10b5 0x1f14019833501ca 0x2144401801510aa 0x4ec17882f905f6) (w 0x541df87c48067 0x10ec50380330196 0x55c0ad809302ca 0x15343c5403388ce)) (q (w 0xe8402d85df1b9a 0x22d4458884f05e2 0x55c233803310ca 0x33409f40338046) (w 0x58c049c18d031e 0x1c040df40cb8066 0x98437340cd8432 0x33419b850d0efa)))) (q (q (q (w 0x1b409d88370d92 0xbc46c381cb0bbe 0x210404c84ed04aa 0x58c09f80cb0276) (w 0x1aac051819101da 0x119c0ad835b106e 0x4fc0a880230066 0x8e019818d02c6)) (q (w 0xc3c1ca80610075 0x21403f84150206 0x4fc0c1888311f2 0xcc011815b02c6) (w 0x46442e40238bbe 0x5040ef403385be 0x84c01f869a8077 0x1fe0f5889880c3))) (q (q (w 0xf2c34383310b51 0x994134865f0e76 0xa1401c883701fa 0x2304412885b11b2) (w 0x216c0f588e0810b 0x9a41f540999182 0x712065c3330662 0x994134807500ee)) (q (w 0x1d3a066c039098e 0xb84657882700b2 0x143c02b802d06d6 0x1ca43b38872805b) (w 0x170202bc4d909ae 0x135c2a8872907e2 0x174a02cca7509b2 0x7943ed88e1082e))))) (q (q (q (q (w 0x55e53a84d909ae 0x21743ee81250625 0x1b044ca8b1d10e6 0x1ca42e082610c3a) (w 0x29d426c84d70aa2 0xa140ab85de82b7 0x8c0ad887110b6 0x18a404c415788ce)) (q (w 0x21644b8871010a 0x19742708075123d 0x1df4132826905f2 0x215c01980df0432) (w 0x1ca4092831310a2 0x5e444c409983e6 0x7cc04c81251096 0xe8204cc4d909ae))) (q (q (w 0x596076815b85e2 0x147c042809900ad 0x8c2b3846702ae 0x16602c802280af) (w 0x134c17f80270c05 0x1f0c02c84d70a1e 0x15c2878023005a 0x154421b8c0a804f)) (q (w 0x143c2fd402d94ea 0x143c016835c80b3 0x16a426c8728805b 0x2362042c02303de) (w 0x2304412885b019a 0x1f14092821e8133 0x55c17885a882af 0x520abc0990e52)))) (q (q (q (w 0x21404c815702b6 0x281c083802d09ae 0x15c013850f0106 0x11ea016c1630046) (w 0x1a943758d8702ea 0x212c6ec840f0d7e 0x135c3018427005a 0x20c503810700b2)) (q (w 0x8c02b850f004e 0xf846238a74804f 0x9e0118027005b 0x8c02bc4d90391) (w 0x2c92013c02702c6 0x21c442d87db050a 0x32e06581808133 0xda0abc20d0639))) (q (q (w 0x1afc0928335058a 0x3a40b840378c82 0x131c07a821e82b7 0x135c4008a7481eb) (w 0x8a0b5c0270046 0xaec42e417189ae 0x136439480990302 0x197c0b8817f049a)) (q (w 0x5ac32088370d7e 0x5d623380270046 0x2160b884670109 0x5e615080ab0315) (w 0x2c9427388511006 0x323c0f68125006e 0x197439485a90802 0x5f641b865f0432))))))))) (q (q (q (q (q (q (q (q (w 0x35420f84a91129 0xbc40b283a1140e 0x2140be801504aa 0x190435f817f049a) (w 0x8c0ba816b02e2 0x952042c467004e 0x1e20b2c71105e2 0x15a0b5c041015e)) (q (w 0x8c042817182c6 0x21619a82208047 0x216a0bac1251c31 0xbc4065419188ce) (w 0x205442982850232 0x190435f88c71172 0x1572065c05d0cb2 0x514327419583d6))) (q (q (w 0x8342c6856c837f 0x82c04280968383 0x45a0e3c513145a 0xfd418a856d0b2e) (w 0xccc32b872d0e92 0x78602e83110662 0x62c09d84d71169 0x23042e682890502)) (q (w 0x7ce02e8311104a 0x82610682370ad9 0x7c4106c1e704b9 0x141c2d482ad03c2) (w 0x2641b28aa083e3 0x197c39281f108ce 0x71c469883701fa 0x232c41288c10b5a)))) (q (q (q (w 0x26647088710046 0x71e4388335012d 0x71c20083cb0321 0x20dc32f88711182) (w 0x206c04b41918ace 0x190435f88710322 0x5c022803e812f 0xc5410f816f022e)) (q (w 0x1d241fa8289062e 0xcc419986570376 0x17418882190cba 0x10440ba88b4808b) (w 0xfd414485c90316 0x7cc1558c3d0e92 0x230429480450802 0x86438088e1104a))) (q (q (w 0x141c02e831114b6 0xab41348044822f 0x234c28381170b52 0x238404c88d9012e) (w 0x230441288cb10e2 0xd943d940978046 0x105401740998fa6 0xcec12884d717ce)) (q (w 0x252c10e859918f6 0x8c289823f145a 0xfc037816e805f 0x77c06c80d703ba) (w 0x45e0dd864f04da 0x5d63cc848f03e9 0x45c2a282670e26 0xd943de82fd055a))))) (q (q (q (q (w 0x16b439483310666 0x1afc41488c310e6 0x64610c865d0c82 0x152c04280430ec1) (w 0xbec3de83650fba 0x16a420082f905fa 0x58c10c865d0322 0x359a0e3c8c310e6)) (q (w 0x71c46641dd883e 0x25c0118567005e 0x1cc26b86e0805f 0xe4c503407386ca) (w 0xf9c4328211001e 0x1cc43084d712ee 0x19741b289390f06 0x33a2007c2190e02))) (q (q (w 0x9b43cb839b013a 0x211c626841f0eba 0x58c3e3833f06ae 0x86432e88370b5a) (w 0x201c433805d14b6 0x1aa415682330f4e 0xd2415184f6813b 0xd5c4238c4d083e)) (q (w 0x296c67d809d02b2 0x21a4403886700ba 0x1aa4156823309be 0x7ba007c5df001e) (w 0x25c00785a908ce 0x1e92007c023005e 0x1f34503409d86ae 0xf9c3e782110726)))) (q (q (q (w 0x1cc3e584d712ee 0x13b4039c9390eee 0x86432e809d02b3 0x71e49c8776813b) (w 0xbc417e809d0bbd 0x1514106409d866a 0x1f043e8879b022e 0x520efc7d50fa6)) (q (w 0x7740ef81f386ae 0x197432086bf0b5a 0xab402e86590432 0x177c10c865d02b2) (w 0xcd41988333013a 0x3c011802f012e 0x2c94144818a813b 0x1ed43d8879f024a))) (q (q (w 0xbe441b865f1042 0x5662d482fb05fa 0x1ce10c865d00e5 0xfc1ab88510375) (w 0x8ac02180170512 0x139c48f8b250356 0x86432e8073010a 0x5642ef88370cbe)) (q (w 0x190435f81810802 0x1ce2d482fb05f2 0x60403981f30bbd 0x190435f800f013a) (w 0x962007c02f012e 0x1f740928b250512 0xbf417d87bd06ca 0x197c0c885a905f2)))))) (q (q (q (q (q (w 0x3c43988cd106e 0x3e04b8023005e 0xd7c68c823907ed 0xc7a017c2f905f6) (w 0x36406b82b703b2 0x13b404086e10f4e 0x1e0c32b84d71272 0x99413485e90bce)) (q (w 0xbc15687a100b6 0x1974320874d0e62 0x21b440388670432 0x8c4348097001e) (w 0x9ac20d40738ace 0x2762d484010d52 0xd7c68c85891ab1 0x1cc417882f905f6))) (q (q (w 0x27440388670c82 0x219409781d281af 0x1e0c34084d70d1e 0x16c13282690bd2) (w 0x7c06b82ad0f42 0x21ac26f88c9053e 0x21a4436809d00e6 0x3c04b8867100e)) (q (w 0x1bcc32e86410e9a 0x8c02e8a5b0432 0x27627687d280e7 0xe9c3e087d1005d) (w 0x2762b3809d09da 0x77427684670f89 0x35e19a805d0cb2 0x13b41d3805b038d)))) (q (q (q (w 0xcd404e80d701b3 0x247a04ec6410e62 0x86432e808505b2 0x35c276882081af) (w 0xbe43db87b104ca 0x71a097c2fb05fa 0x1820acc7d704d6 0x8ac02180170512)) (q (w 0x139c48f8b250356 0x197c10c865d010a 0x13b40ac4191906e 0x16a4200812f0322) (w 0x3c04b8567013a 0x34b204ec0730046 0x1a045a4812f803e 0x1f4428388c9038f))) (q (q (w 0xe9c4ea87d50f82 0xbec178805d14b6 0xccc198833509da 0x1a04097852683a7) (w 0x150413488c90a0e 0x27543ea87c10fa2 0x19640ee84ed074e 0xcc419a805d14b6)) (q (w 0x3640e982ad0666 0x71a06cc33503a6 0x1ecc28388c90412 0x1ed43db87b10f3e) (w 0x72c46488b8825f 0x177c12f814d0316 0x6ac105806d0512 0x21448f8b250322))))) (q (q (q (q (w 0x19740b18159024a 0x197c02e8a5b0432 0x16a417d82f9106e 0x4bc276840104c2) (w 0x60417c82fd05f6 0x27406c85a90802 0x1afc007809700e6 0x1c9402e8a5b0c82)) (q (w 0x5d2039c02301fa 0x1ca401781bd00b6 0x230c46686410e62 0xbe2b388db1052) (w 0xbc0c0846710b9 0x8c32086bf012e 0x3562017c00f00e6 0x20a446182f105f6))) (q (q (w 0x21cc1998331003e 0x11641d880c0813b 0xab40de82eb187a 0x19043a68331013a) (w 0x232441488c310e6 0x233446a85071692 0x27646d805d14b6 0xbe417d82651ab1)) (q (w 0x2742d484010302 0x23245a4801f1046 0x236c01788d50a0e 0x1cc46688c31052) (w 0x3f435f8a5b0e4a 0x25c011864100ba 0x8ac08b400f801e 0x86432e813b0642)))) (q (q (q (w 0x7b419b88370cbe 0x1afc35985cf05be 0x136445a401f8c82 0x1f6c1b287bb003e) (w 0x209443882df0322 0x178200fc5ad1182 0x1d3435482ad13de 0xbe00786410bca)) (q (w 0xbc1b287290ecd 0x3c2b3801f0c52 0x159c007801f0c86 0x160c1928368803f) (w 0x7b417b8116805f 0x49419c830080e7 0xd940be87db057e 0x1c9410480730f76))) (q (q (w 0x7b432e86bf0cbe 0x141c41b80fd0b52 0xcdc16f82190c82 0x2094465887111a6) (w 0x3c31480231182 0x1a12039c01f0b5a 0x1ca435085ef0b1a 0xbc417d83650516)) (q (w 0x201c43386290d52 0x4542c58110812f 0x132c2f0834508aa 0x173405980970b52) (w 0x1d343ad831116c6 0x190402e86e50d7e 0x201c434886b09be 0x12a450340978bca))))))) (q (q (q (q (q (q (w 0x1cc3218096813b 0x7e0078023003e 0x177c46085670329 0x674469407390e2) (w 0x21c446c833700e6 0x285c0e58c2480e7 0x121c1c2842713ba 0xac50380f917ee)) (q (w 0xbec2c785910376 0x2d8c17381ef0d52 0x296c18885e10ade 0x150424786bf0e9a) (w 0x21b43ac864100ba 0x1794433880710d2 0x8c00f80730c86 0xa040c5400f801e))) (q (q (w 0x7e10f86b90156 0x465b88d3d0021 0xae6fc84ed0421 0x21ca039c1cf0d3d) (w 0x914288409789ae 0xe82059c0b90106 0x323c3e280c181da 0x135c26c87dc81b3)) (q (w 0xae0158097024a 0x25e18381690001 0x3e64de82790705 0x98450387a70946) (w 0x211c08c870901b6 0x197443985df06ae 0x44610f80d50432 0x9a413282af03b5)))) (q (q (q (w 0x4642d486210f42 0x21b4233884703de 0x3c320874d0222 0x21c440388670056) (w 0xe0a088c02310d2 0xe4c70d4115936a 0x45e28886170c16 0x216c01b838f0fb5)) (q (w 0x712097c467043e 0xe403a826904ca 0x444015812e829b 0x914206835c825f) (w 0x3e20acc1630b32 0x212a07cc11904c2 0x3e44278855073a 0x144430b8733084e))) (q (q (w 0x190435f84fb02b2 0x19740b780d50e02 0x15e207cc21f0432 0x3e450388a11272) (w 0x3c233821f02c6 0x6c41c140f98046 0xde4137839318da 0x1bc0894117822e)) (q (w 0x44c08187808227 0x1c2407288511006 0x3e408b8a071142 0x3540b7806d002e) (w 0x86410f86bf0cba 0x8c0b184670c82 0x1c241a840f9801e 0x190435f8053140e))))) (q (q (q (q (w 0x119c10c865d02de 0x40e0158111001e 0x38c01e811300f1 0x22f442b80070dae) (w 0x1e00b8405103a 0x248c3d984a30229 0xf606a885301b6 0x2d242828ae70295)) (q (w 0x1e4318006822b 0x5bc036803d043d 0xe4c08a82190cba 0x17452d8379070a) (w 0x86432e816f00da 0x1c39c821f01aa 0x5bc10f86410d7e 0x1e02003c2190cba))) (q (q (w 0x21444018113034a 0x228438480e51332 0x5bc00b8007140e 0x86410f86bf0cba) (w 0x3e408184670c82 0xac007802302c6 0xe0a003c12f0222 0x27c0508067006a)) (q (w 0x1ef43cc84a3033e 0x98450387dd0226 0xf8c01b80e301b6 0x354233885d0066) (w 0x1b400b86bf0cba 0x89c3208219043e 0x1c4618829116e 0x444015800f025e)))) (q (q (q (w 0x21b42478620800f 0x3b450380b3112a 0x21c4434884703de 0xd606a800f0046) (w 0xf642d80371c31 0x2144401811311c5 0x281c450870901ca 0x111c533899080cf)) (q (w 0x58c01a803d00ce 0x190435f800f000e 0x19740b7801701aa 0xac233821f0432) (w 0x111c5338228806b 0xdc07687dd140e 0x35401a887310ba 0xac0078467043e))) (q (q (w 0xb142d44007800e 0x4ec233802b90b6 0x1c4388337116a 0xf62028052806b) (w 0x84401e80110da1 0xd94394401182c6 0x1afc4238181083e 0xf600386290c82)) (q (w 0x1c6c3be82fb07fd 0xf419b80330b9e 0x1afc5b1856700ea 0x440b7821f0c82) (w 0x86432e800f006a 0xf6003862908ce 0x1e9c033c4a31249 0xde41c9884701b6)))))) (q (q (q (q (q (w 0x10c078407581aa 0x1df417e88030156 0xcdc2e7871b0d72 0x5c01e840f00ea) (w 0x4410f816f00da 0x190410c86bf0cba 0x1c314846d08ce 0x5b2008c035001e)) (q (w 0x361c37c813903a2 0x219442381ef0e12 0xf6007802310d2 0x1ae43be80e50519) (w 0xbec33a8851043e 0xcdc01985cf0e36 0x19645b18467007a 0x86402e86bf0cba))) (q (q (w 0xd40088a070c82 0x460038629001e 0xce10c87011a3d 0xd609e830b0599) (w 0x5040b680730c9d 0x4e409a803501d2 0x1e9c2548374806b 0x87c01980db081e)) (q (w 0x6043948345006a 0x219442381ef16c6 0x219c403887110d2 0x1afc126805d0cb2) (w 0x1c31480230c82 0xce00784670022 0xd633a813b0e39 0x5c03c832b109d)))) (q (q (q (w 0xb140d680ab0086 0x87c35c877d02de 0x2a8408580350436 0x11b401983370b9e) (w 0x1afc12682190cba 0x4400386290c82 0x2d8c01e403388ce 0x1c2400a403d90e2)) (q (w 0x281c01e817d006a 0x197432c824d0066 0x190410c805d0d7e 0x1c314801108ce) (w 0xce1a387528023 0x2a407580cf0006 0x130404b80010092 0xe320875b0d7e))) (q (q (w 0x17ba01ac3030f05 0x1eaa01ec51d0a36 0x1e0a024c7cb06ca 0x177c480829f0cca) (w 0xe1435f88eb0e1e 0x116c39486990302 0x3540a9886109b2 0x1d543a785050a22)) (q (w 0x1c31480230106 0x211c438800f0022 0xc2a039c11f08ce 0x19641a280af027a) (w 0x3b402e85a909ee 0x3c0038073140e 0x21a4438880710ce 0x119c0f788470046))))) (q (q (q (q (w 0x1e9a04bc21f00e7 0x35406d88950952 0x211c008800f012e 0x5cc503409788ce) (w 0x119c4238073012e 0x3dc079870480e7 0x323c08f81470eaa 0xdc38d82c50a22)) (q (w 0xcdc2d480b90106 0x59204bc6410d7e 0x1b444b8a250856 0x216c0768b6f0002) (w 0x130431488251196 0x25c50382190cba 0x1cc19b85a91542 0x44011800708ce))) (q (q (w 0x1c6c00a409f801e 0x1afc09280d9013e 0x2a8404b8a070c82 0x119c03983370b52) (w 0x8c00780070022 0xbe4055828c8023 0xb1435c877d043e 0x1d6c01e80110056)) (q (w 0xb7c32085a903da 0x1c2338073066e 0x5540584007801e 0x1ca43e383690d7e) (w 0x19a007c873100e 0x29441c140118726 0x441bc402b895a 0x19e6d48b6e8023)))) (q (q (q (w 0x1ce2238a670f59 0x1ea04bcda51b31 0xcb204fc211031a 0x27e003809f0276) (w 0xcb41ad87cd0145 0x1aa04fc007013e 0x4fc011806b812e 0x1ea04bc00702c6)) (q (w 0x58c09f818d0276 0x3ac07f40a1800e 0x47468f8419079e 0x17452d82190e02) (w 0x2a61ad80a30862 0xf1c05488390099 0x123c16d843d07e6 0x19043a681830a06))) (q (q (w 0x1361ad82190e02 0x1e0c3d3893910e5 0x25c050804c8153 0x5440118007013e) (w 0x1c0b1813f031a 0x1340b88006809b 0x13603581c8800f 0x2b3a035cc510bbd)) (q (w 0x94c13b40978496 0x27e1238acf13d2 0x204c04f83b908c9 0x10b411e409f8a9e) (w 0xbb4134836c8143 0x1de03b815a8157 0x17042cd85590461 0x20ba057c2730b7e)))))))) (q (q (q (q (q (q (w 0xbc2de40b18956 0x53c19b82e70bc6 0x191442e8dcb16ba 0x7c4104836e805f) (w 0x7ac46a40b38a0e 0x178c4cb40d99176 0x1409588ce81cb 0x2cc1644005918e)) (q (w 0x20643b688288167 0x6fa074c1ab035e 0x19a417682e90456 0xe419b85cf0746) (w 0x1afc40e88bd11b6 0x86432e80770c82 0x6a41dd40eb850a 0x135405a40f183d2))) (q (q (w 0x3c416840b5888e 0x3c61428d670266 0x1b82079c5f312d9 0xa3c3d340f780da) (w 0x3fe1b287ce81f3 0x6ac021822d00c1 0x5c334843901c6 0x10e0d780a4802f)) (q (w 0x18645f838506f1 0xe4c25680910055 0x1cc503402b8706 0x2182039c0d5020e) (w 0x246434886500c6 0x24046f640a58366 0x19740b1821f19d2 0x3b404e40e38432)))) (q (q (q (w 0x256c2e3409d883e 0x24e467941038dfa 0x42e4b087ac820f 0x1fcc4f18a0f194d) (w 0x80430941118fce 0x44e3df833d0fde 0xa208ac2610d19 0xa640f80c91a1a)) (q (w 0x45e53a85591585 0x281c70280f910e1 0x47e12d85de81f3 0x177a095c8f90bbd) (w 0x75c2ef412f9a26 0x4d66a585de8267 0x177a09cc1e50bbd 0x2342ef413d99fa))) (q (q (w 0x51e11285de811b 0x177a017c02f0bbd 0xd6c05140af815e 0x52e27687be8147) (w 0x53e38385a9066a 0x1c3f383ab057e 0x13b409f4151857e 0x188424a818682a7)) (q (w 0x5563f987f10fbe 0xcdc0c181150325 0x1ff40aa87f7022b 0x28c15f870702a6) (w 0x18e400387e702a2 0x21cc2f287a082ab 0x554003855a82b3 0x188c39783de82ab))))) (q (q (q (q (w 0x47c2c0415b8c4a 0xe0c35683e1144a 0x144c5738bab11fe 0x1be40e8816a823f) (w 0x21b402d870916de 0x1aac49387e710d2 0x35720b2c1a9106e 0xdc42778cf101a6)) (q (w 0x67c25a837301a2 0x1efc06a8d8f0e4e 0xa1440d8d670df2 0x9841d481cb02ca) (w 0x1aac32086bf055a 0x1732068c405106e 0x342069c51d0a2e 0x3b404040d18c72))) (q (q (w 0xaf40d084d70fce 0x4f406882ef0f4e 0x2b9c41d8837124e 0x55408f80650a26) (w 0x31bc3b84165857e 0x135c3cd87cf1b3a 0x100419a84ed12ee 0x34c06882ef0796)) (q (w 0x20dc32f8927050a 0x1940b2805d0622 0x159c15f811f15ce 0x346289813d02aa) (w 0x36c30a84d70101 0x107431480a90f06 0x36e43688610fce 0x178c59d8cd30c3d)))) (q (q (q (w 0x35455e8427040a 0xa140ad82e71ace 0x249c253863901b6 0x17418888370d56) (w 0x29206dc0d102aa 0x1f9a08fc0ed09ae 0x34408f81658c72 0x34615f80db00ca)) (q (w 0x359c2af89391b1d 0x30641b86ab0182 0x1c2400c81a9037d 0x52c08fcb6f0486) (w 0xf2c2008333066a 0x1aac49380c105d2 0xa1406988370cbe 0x304176805d0622))) (q (q (w 0x36c03280d10c72 0x20ea060c567057e 0x55406080d18306 0x16c10b80a88183) (w 0x20dc49387e70f8e 0xae412482f481b7 0xb6c21e8427078e 0x1c041de80db1c22)) (q (w 0x57432082190d7e 0x110417384ed09ae 0x38a40a98a6f0d16 0x55431480c10c72) (w 0x36e253815a8183 0x57625386ad0931 0x1e0c3d382ef00b5 0x20ac0b4cbb506ca)))))) (w 0x21940ae806501da 0x197428982bf1882 0x21cc0aa886d08e6 0x15d8182))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2312449737668424247267662166745110),(1,2442101759366151978968425057591092927604711451),(2,503659280132715461768329599351570371051570),(3,16644522015),(4,1139547611097399374),(5,34758794281953104350126102),(6,16980517037),(7,343035533571541199243478917571377608515610),(8,71032324934640404693893234),(10,12215099446),(11,284758247746820766621336002575),(15,19109822904841900322993826641530314778),(16,136904701501641),(17,136354945515551),(18,114859759901112008570265632),(19,1117021915707818015),(20,1135044006033735710),(21,968390482010407065),(22,129208120205519),(23,5111783787106088913473426736726048),(24,16174932113),(25,960756330244797695198715183133),(26,986390583243653136),(27,265742616732360733),(28,247611886318976968973818789919),(29,7890565455356656166736593024065546),(30,208915598712892),(31,1823976541990764550),(33,4206335084793312657414),(34,1382809556954843590091062144868479267229663263),(35,58830448975883),(36,113254932381720),(38,8486488649093051850783),(39,129208120197234),(40,10551947481160811274251),(41,119861197521010),(42,623987673119892043589476409366),(43,14698135585),(44,1058472920723660914),(45,62126165319697),(46,420),(47,16712081577),(48,38884584363294414833376853084512665638),(49,103367400792108542871592982),(50,14362787926),(51,708172734943746073946409402399),(52,4868357730336064831845895062315120),(53,129207314800785),(56,282267860447734166629275320337),(57,569518614360795155363147276311),(58,39050433606810086905704411773041631255),(59,10551893424771143294983),(60,23575307942155871548686342),(61,102265117949976),(62,14429650968),(63,5111677286176934997575028611407904),(64,86446239720617418101612566),(65,8338914727845095194738),(66,32438411845661),(67,9187564045424532250829),(68,14698537099),(69,9335137998015014060238),(70,1058466323385409671),(71,16711401505),(72,6937153602761000625204830342168598),(73,837756396002091039),(74,86871620321313),(75,136905372786833),(76,126450682527768),(77,1134993977985957921),(78,977383377412022295),(79,9335174030110902845554),(80,1121528813870317682),(81,704545),(82,569518312129340214870402351126),(83,8389492795),(84,837737704304345104),(85,1441214006856851488),(87,75264524660118316544827506),(88,9298280541962410467443),(89,18582440458197078118141972640854060856041682106559899751432224),(90,1121523315506864242),(91,11601353052495474909730381347532284220424931843977408671899665),(92,986406528108871734),(93,9335174030111171895410),(94,7895918115859816964126),(95,2121223767992764304133457803596774729419829073878620192774),(96,9335133494415654862903),(97,421969577030705656456758333513648002187274),(98,1080939785864765552),(99,139103926280399),(100,16711901344),(101,594280738806770214743078035488),(102,2292159897098957734867316498489366),(103,1751918947952836614),(104,16980582433),(105,203417369485362),(107,2150183023828508639873210566041629),(108,76170960229920369300398112),(109,916150893189923075179802419250),(110,1769933346462318598),(111,1135009372893020214),(113,62266542601589531305304086),(114,1121514517064523893),(116,138554169499683),(117,5111761466099827669776568462606367),(120,51509917566327511716459643920892116998),(121,1121513417552896114),(122,123615579906890551083130902),(123,86446239720617425550704671),(124,74961296860323657812492343),(125,623997043438917406904027439126),(126,416),(127,119857035821084),(128,1139547610426310770),(129,76473745587089785239273586),(130,34759827313132031034253338),(131,9334764154158381129758),(132,76473745082632744527650841),(133,8486488680436113604722),(134,75264635318065312367788238),(135,1139543212648317134),(136,61481906586361469475084013708197158942),(137,65892287042754847546204190),(138,1085436233632907297),(139,1135044011470176475),(140,66524144861216),(141,9335174025161289031864),(142,1612415116274950179),(143,3457004807909685036328169793717562286308327455),(145,16926990841650492131721238),(147,11585118278274758623263),(149,13893189777),(151,132506923581613),(152,4746623645332425819207001845456928),(153,1121525515335049330),(154,1062978718568890545),(156,132506654941329),(158,139103993348269),(159,10604478497),(160,14351814606019314769930),(161,1053921485226065969),(162,14351832620417824284678),(163,4868238852423188762918383685656586),(164,208923651973180),(165,139098824359964),(166,18777373877034661764033056755624828934),(167,76473708495427852797476894),(168,1116994972772917280),(169,16979836961),(170,136354878406711),(171,11585037196439035723821),(172,62478827583201969768491270606204387384),(173,7505108117011886765905584742883378),(174,39881606809319321174810564192480002079),(175,96722920717973624549802014),(176,626472924403049035414726164632),(178,12482723870),(179,8855491060922825105507),(180,75262495166933353875562527),(183,1288047087694594062),(187,837755302798901281),(188,1193225991038563485151610531389329626622017559),(189,1139547608681250930),(191,792357796619945124310748626976),(192,1441218405239021600),(194,3813583975953095399874167421898407295639011343),(196,837756402578964513),(203,75264635322574959376261330),(206,68727060914236),(218,75264672234066509316030578),(219,4612203994514123972650),(221,14905419600110310195234),(223,2028387053007461865898507810070534),(224,13356005718149585920045),(225,1450127),(226,136122750940485778154724214206602305159174),(228,120407127719969),(230,9298140883638609731611),(234,1324114368224616454),(240,4036603680928788265304912132200573380002644002),(241,1121525515335147634),(245,37783175091530654948974624),(247,1116994974383554617),(248,4036603680928788265304912242890043921801691168),(251,3189129079498501617188107814150684140422447110),(253,517972787932028935),(254,1193230081073897613502191620003070664092303370),(255,139104932995186),(256,65892287042749350055206967),(257,1085496717980836020),(258,63779392602162),(259,517972787127312463),(260,13355924648405873598509),(264,981886983817388059),(268,428),(269,450647957179610338971116322833),(271,17594266632214),(273,3357573164031870754841),(276,14698479773),(279,119857304256536),(280,9187446934790850691186),(282,136904701567183),(285,96723215973965198516518944),(289,93695994163116321102151711),(310,277328793864097631546246447120),(311,1085496716705767610),(312,5111707018196975146580953457221654),(314,9150404802557564420126),(318,59487983428382150590640564383324520527),(329,14698143897),(331,562982392705581081),(333,13355924648407215857675),(334,9187523502580377649304),(338,1414163272303001611),(339,9187564043223227007144),(340,1121522765482541256),(342,3758489632),(346,131951999451169),(354,18136064266755552825303066),(356,4868357695575536308212293714706464),(357,93702598165047054264844328),(361,7505070978810781986970028349177906),(363,139104932929767),(367,68723436552224),(369,247603725516224686323537100806),(370,981868287690743863),(377,1135025863890272272),(385,14698094737),(386,563012079787958289),(390,16175161517),(392,3449203),(393,36574249064727902658232346),(401,9335174029561348718773),(403,9335174026812368273522),(404,9187577556224219463794),(423,12214255646),(425,8670956121173276205203),(426,1121514519010951282),(428,1711502556964683836),(429,1761313),(432,4243016879569996300310),(433,9187564034978299166872),(434,1286297),(436,175925887434784),(439,33801217365467661710479232388333880489371964375074),(441,13892722831),(443,442401),(445,7969961763792337756186),(448,1121528812595151024),(451,187),(452,132504574214174),(456,12027664488512367419398),(459,136901345615986),(465,68723436568618),(466,3501638965414092419356260011880152476537847839),(468,767579045237236939775961128998),(469,76171477040524195503800350),(471,86442144147048117584379915),(473,891425031574052344718489354278),(475,1121528813870309583),(481,87971534675998),(482,916141522391061676920597569591),(485,777461105199692869254003482673),(488,6369444173131509922946491580030998),(489,76170370253894177145102426),(490,12175256455500821782538),(497,5801393134317497750423480742182943),(498,71032915135853724371771415),(500,8855491099960185692214),(501,51509653890049997393332488773183012898),(503,136905372803229),(506,921139219441970303187357696050),(508,1135009371148189728),(512,4026925088),(515,32438814507037),(527,83566574952471),(528,460562359671187540424050270239),(530,563013732679901243),(545,1711436585461702715),(558,124258908258418),(561,9187564034978970435768),(563,183),(565,37781108803955435071840278),(567,1121528814138876111),(569,28723617905),(578,16980582617),(591,963870379506655255),(600,9335174030111171772494),(602,136903761952921),(606,1135044010866049139),(607,1117010368755138712),(611,17594266599438),(612,68722698223645),(623,8634112156672665083962),(632,16980181149),(635,30790016974870),(647,129208120270962),(648,15705358563),(649,15436898419),(650,15705333875),(658,66528238829624),(663,37783174879837282938126358),(664,70730646661362233630933022),(675,68727060914235),(685,16643981342),(692,981871590655082529),(697,1053928081825472543),(714,18438295717155610491609113),(724,4026990624),(738,72842392727668087144579101),(743,1441220604195176480),(750,16711393313),(759,1711436585663037500),(765,124259512524914),(767,1058472916629209118),(784,544997684231733304),(787,9335174030106943537182),(791,58829979664463),(796,159),(800,413),(802,119309226369078),(803,819742001720664094),(807,14315123789751604543522),(814,3514655),(815,3547451),(820,517946946456313882),(823,8523377665534265466995),(825,136905372541104),(826,8043618185727237677083),(830,8855148803290573307934),(832,14499591230488700059682),(834,14794739135668052885538),(836,3187015),(838,16174678176),(841,109412029908202684592807978),(842,30225285546889652440727562),(843,4243215057748501389391),(847,1396182408629731366),(850,3383607),(853,3547447),(854,9187460451637516640371),(855,3383611),(856,3416379),(860,32989308665882),(876,71032915275520298536501362),(877,12212194965348715659298),(879,3514703),(881,32989040082969),(889,3514711),(892,11437373169657520209951),(894,1139547610090455154),(896,3514715),(899,1116992773749678110),(900,10551929453568162258970),(905,66527433523256),(914,3416427),(916,138550948626493),(917,15089999657227509891106),(923,1441184869798633497),(925,3416435),(933,9187537018878160076914),(937,960756330244797695200460029984),(939,1139547608614109298),(945,6368939089060312379133258705018920),(952,94906506713487256041439262),(968,1441182120080048145),(1009,8043744285425212391538),(1030,16711778464),(1037,1441184320109936669),(1039,16711418013),(1047,9298280541962477576307),(1050,8634112154473641828406),(1051,432),(1055,596757829582484924594896044208),(1057,1058472920589369458),(1058,4612095891077415190557),(1062,71032730817082910458577057),(1098,986407080079573106),(1103,7505070978810781734718419558088734),(1109,517973337956999210),(1113,113810057953313),(1119,70730646787462470421659686),(1124,108203325485551235583762470),(1145,8671005662968670707912),(1152,10551893412126692392977),(1171,3547423),(1174,1035945575932559435),(1192,16711418009),(1194,16174686377),(1196,1121530463204606105),(1203,2580767),(1205,1134987379708313724),(1211,2072776),(1224,16980336840),(1225,108207347069405839422177310),(1226,3416445),(1227,1121530462063755417),(1240,1139547611097399480),(1254,8486484121853924925523),(1277,563013729122713632),(1287,9298275992726473170974),(1290,1117021357562339383),(1291,13651153631026661179442),(1298,129207314800782),(1299,1441220604195110944),(1302,1139543212648317098),(1307,11585073225236054728730),(1314,111829881547431942942285874),(1325,3449191),(1335,16711885004),(1338,1794248),(1343,9187577558973267247304),(1344,16711868576),(1374,136903627784342),(1380,13356005721448725102666),(1386,12765628834200219279389),(1412,10551893412126692425745),(1428,1035945575932575944),(1437,9187577558973267239112),(1444,13208413754460270772294),(1446,1121523315976634537),(1460,12618090908207934595091),(1463,10551929453568162258958),(1464,1638557),(1468,819754099772031030),(1471,16174915760),(1479,1010267275345448851108805279782),(1490,1121528814004502732),(1492,1135044011470176487),(1493,136903762043084),(1495,1121523315976560841),(1498,16711393425),(1502,1121523315976626377),(1511,136903694680181),(1514,8560329705974532849870),(1536,1085496717980950733),(1541,127008761258150),(1568,9298240006267967594703),(1569,1121528814138884313),(1574,13208413748962376736809),(1591,86441553801713007995387935),(1597,139104396075184),(1604,1121523315305160857),(1637,111829918476942290041921591),(1638,11437499272096421175334),(1643,98967590600871),(1649,136905372827849),(1670,138553096478876),(1677,139104932995248),(1679,1558304301049831450),(1680,1139544862318485692),(1690,1139547611097522381),(1691,4612208486017445126173),(1700,30225396254380090508771338),(1712,8486430102296889712670),(1714,1040418382992457758),(1715,11437499272096421175318),(1716,981870484633411611),(1734,94911671576630870917136428),(1738,16711409817),(1746,10537345169),(1748,129207314800655),(1758,136905573728409),(1765,1121528813870317752),(1767,5111783787106199810167836115632335),(1776,98967926169768),(1780,708177872841491411418101317646),(1788,9298140900131283918875),(1800,981871590654828571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e9c13581a50f05 0x108439486e30802 0x484067803282d7 0x2dbc3848041030a) (w 0x5ac540806501da 0x1d6c0ae886100ee 0x190432e86f30d7e 0x21cc43687e708e6)) (q (w 0xafc403886710d2 0x87a019c1550182 0x1ff46f48df9002e 0x249c18880d303d6) (w 0x5e142883700ba 0x144c06085671882 0x9ac17940cf8066 0x33401c87dd013a))) (q (q (w 0x20a446d8899006e 0xc4406981eb0ffa 0xcc14280cf00ba 0xce31c80c10ace) (w 0x66c39486e300f9 0x622067ca810332 0x412090c183103e 0x41605187fd1bf2)) (q (w 0x41419b85dd0401 0x60c064415d8242 0xcdc40f820082db 0x304090816d020a) (w 0x18e4019818302aa 0x4860cc881e8067 0x1920b6c16d02b9 0x2344b5406780ce)))) (q (q (q (w 0x1f74033808906a6 0x249c15f87fd006e 0x36a42634067906e 0x35400887bc811b) (w 0x1b410f822300ca 0x37a46fc88b707c6 0xcc15f80c10ffa 0x14aa008c837124e)) (q (w 0x1e42d8888f0036 0x296c18280a7019a 0x1d6c01e82df00ba 0x173c1628137098e) (w 0x6e19b86410d7e 0x1dc07a8043171d 0x4dc00d88c71126 0x17452d8927058a))) (q (q (w 0xa0c16182c1035a 0x20dc32f82e90ec6 0x1afc2e782df03da 0xcdc320875b007a) (w 0xbbc03d87288037 0x1e0c135805b0802 0x10e43680c100d6 0x5ac000810b00c9)) (q (w 0x1304021886100e6 0x201c01982bf0182 0x1d2021c86d10d2 0x107c032836501ee) (w 0x202035c2bf01da 0x249c019806b02d2 0x1ae4368155106e 0xafc076805300c9))))) (q (q (q (q (w 0x1d440f808080eb 0x10c035886102d6 0xcc060886d0fce 0x10e0aa8837124e) (w 0xba404682c30ec5 0xb7c2e7803d03da 0x3042b38067066e 0x197c320875b0d7e)) (q (w 0x2262033c043106e 0x20a446188db019a 0xafc03380730036 0x3040aa86110ace) (w 0x1e72033c0430066 0xcdc14b815f0606 0x1afc06080670ffa 0x35a2033c0430c82))) (q (q (w 0x173c162813b045e 0x1afc0088337052e 0x1dc0a640118c82 0x230c46d8de91132) (w 0x159c008801b1052 0x249c01980c10c22 0x19c0218155106e 0x57c6d2879c8023)) (q (w 0x1ff40898337052e 0x1afc02180670022 0x192008c0c10c82 0x354076809d112a) (w 0x18e4008401b857e 0x207c4a881768023 0x18e404740338306 0x460aa80110087)))) (q (q (q (w 0x2eac118802b06c5 0x4d42df402b86aa 0x49a033c59b07b2 0xe02035cc6f12ce) (w 0x289447981c306fe 0x2e94312407584de 0x1f8a03cc4b501e6 0x2134339407b861a)) (q (w 0x19c406805f14ea 0x3b432e8080811b 0x343451b83890d6e 0x3c432408f9c22) (w 0x35455e400f8422 0xa14047812300ca 0x118431182e7001e 0xe0c394821108d2))) (q (q (w 0xafc417838916e2 0x29bc25885ad0ace 0x1014033880d0306 0x5540088513011a) (w 0xfbc14e400f8c72 0xe5c03d408f834e 0xac0188075011e 0x29bc406800f0c72)) (q (w 0x55415f806700be 0x181c690400f8022 0xc744aa8de1065e 0xae516820b18f6) (w 0x1d62cc8ce31321 0x17418880d300fd 0x384297407b850a 0xdf4114407f85de)))))) (q (q (q (q (q (w 0x1eac17387cb00f2 0x1fac14b85cf006e 0x190435f800f1132 0x23e0aa80110176) (w 0x1ff446680ed0001 0x27602e8a5b023a 0x1ef417785950e6d 0x29e32086bf0ffa)) (q (w 0x43c058c0b10551 0x1d404540bb8a26 0xc0c37187a680eb 0x24040fb8783068e) (w 0x249c076807716d2 0x201c10c86f3106e 0x1ca4371408b8982 0x66c0cc87a70183))) (q (q (w 0x21cc064808b0fce 0x24407681648117 0x1941c580750116 0xafc43488610176) (w 0x1bcc289800f0022 0xe9203ac1550432 0x34c41b865f0d56 0x22e02e8311050a)) (q (w 0x66c0cc80c10f79 0x1ca40e686688123 0x1ff404880c9103e 0x20a405880650116) (w 0x34c01581eb00f6 0x197c1888075050a 0x5542b3883700ba 0xafc0088513001e)))) (q (q (q (w 0x1d6076846a8057 0x14c26c807301c5 0x2ed43c14053815e 0x2404001821100e7) (w 0x14c03280ed0e12 0x201c15f86390fce 0x249c430886910ce 0x7fc439800f106e)) (q (w 0xe0aa80110056 0x129c02980250ff9 0x1d6c35f863903fe 0x29bc23140258c82) (w 0x262029cc0108ba 0x296c08e80370002 0x35844c9400180ba 0xb0c02985050002))) (q (q (w 0xba43b1827b0582 0x173c01e81ed05ce 0x27414b833705be 0x7fc2b384c1011e) (w 0x197c320875b0d7e 0x19402e8a5b106e 0x18e415f8003004a 0x554008800f0056)) (q (w 0x1ee1f187fc80a7 0x249c63780011115 0xd943ce408b906e 0x1d8c161808b0226) (w 0x173c01e81ed05d2 0x1ec14b833705be 0x197c012806500a6 0x20dc35f875b124e))))) (q (q (q (q (w 0xafc00785670c82 0x4431c800303fe 0x55402181550056 0xcd40a587fc8007) (w 0x1f9c3f8827503d6 0xc0138567057e 0x6a41f5400f8c72 0x3334199833103ce)) (q (w 0x20dc35585a9055a 0xa1402e831101a6 0x1a0419982a48023 0xea40ea868f01ba) (w 0x3bc07385490bd2 0x1c4c29286b10d56 0xa1407e883709ee 0x285c0a987fc804b))) (q (q (w 0x13dc012873b08e2 0xafc32380a301fa 0x1f9c14287f10fbe 0x147c3fd87f7004b) (w 0x18e40078003004e 0x283c19b89fa801f 0x3632015c4ed0ffa 0x1a4434d82cb0372)) (q (w 0x1abc34f801d007e 0x1afc09681290d4a 0xcd440d800b0626 0x147c2b3802b0f7e) (w 0x2e14287df0ff6 0x60c04a8139097d 0x2c0c183c306b6 0xafc3fd86470fce)))) (q (q (q (w 0x18e40078003004e 0x9c31c85fe8017 0x65a005c00b0006 0x19bc1c1860508c2) (w 0x2f545a6400f9756 0x7e408d401d8aae 0x9e2ab85370a6a 0xae02e83110789)) (q (w 0xf666b8c0b12ed 0xf430382d70c3d 0x4f42748a6f004e 0x187c2f1802a804f) (w 0x3c03289770aaa 0x2c013850514de 0x13a426b82bf0006 0x3b42178270801f))) (q (q (w 0xa9a013c7fd116e 0x12d46e58c890612 0x178c69b87c68057 0xbbc3d38dbd06ca) (w 0x15201ec00b05ce 0x84076803d16e2 0x2194217800f10e6 0x2c11a8065005a)) (q (w 0xf60b282bf0006 0x2dc1e3812b0f31 0x236c45b87fd004e 0x18442b388291186) (w 0xb411a8065001e 0xf415f80030016 0x10e07f87ae804f 0x1efa029c06b00ea))))))) (q (q (q (q (q (q (w 0x1e742178365108a 0x9c03f80530fde 0x2c016823500ca 0xf414282bf0006) (w 0x177445940278c72 0x9c31c815c807b 0xc005802d001e 0x9e005800308de)) (q (w 0x1b8c13580350f4d 0x5ac40f87290802 0xb643688610fce 0x197c18880d30795) (w 0x20dc02e80110802 0xb426c8729050a 0x2c001851f0ace 0x1d4a016c027001e))) (q (q (w 0x207c39480810282 0x1afc3ad892700a2 0x1f9c320883702d6 0x21b4439886510c2) (w 0x3c005880710ce 0x3c2b38017004e 0x12f200bc639005a 0xc2a78c43001e)) (q (w 0x2a00bc0170016 0x18e4007801702da 0xca40da874a801f 0x6841f280e2802f) (w 0x18e440683031aca 0x1b641c18555053a 0x310400e874b07ba 0x159c0278059016a)))) (q (q (q (w 0xc005850f064e 0x15a00ec00f057e 0x3c00e804f0c72 0x210c050401d8006) (w 0x143c00e81e30406 0xe001800b001e 0x71428381c107e9 0x4dc07882e90e8a)) (q (w 0x2dbc38486f9028a 0x20dc355892701da 0xa1406980fd0e4a 0xb92005c05d0622) (w 0x16a453f813b095e 0x173402285e3003e 0xa1406986110a0e 0x2ac314805d0622))) (q (q (w 0xd82007c6410d7e 0x90c0d480c3026e 0x28c41b86ab01da 0x151c3fb401d850a) (w 0x3f439281c1003a 0x141c2e884330b9a 0x28c142805d0622 0x7e06588ca803b)) (q (w 0x2b4132833105c5 0xab42d481a903a2 0x20dc3558ccd1ace 0x174188828501a6) (w 0x9e32086bf0156 0x296c40e80b3118d 0xa1406980fd0e4a 0x182016c05d0622))))) (q (q (q (q (w 0x19406a82c700da 0xafc384821f02de 0xd60018837124e 0x1a52022c3411a91) (w 0x16a420082e904ca 0x6dc564804b008a 0x21b405584d710e6 0x219c43484df10d6)) (q (w 0x3f439286410d7e 0x369420f40458006 0xe406687d50286 0xe63fa8891006e) (w 0x262025c167118d 0x443f982ef006e 0x14608f8064809f 0x7042f6879d00fa))) (q (q (w 0x249c15f80a7052e 0x3f439288370d56 0x17418885cd01a6 0x9940284053850a) (w 0x19f417382e9132e 0x1ca42d4823b0802 0x249c15f83650606 0xa1406988370d56)) (q (w 0x1afc055805d0622 0x1c50740518c82 0x2ac028805280ab 0x17342f186410d7e) (w 0xa1402e83110a0e 0x4c0df866880a3 0x173c0e085ed03da 0x1fdc16480c5066e)))) (q (q (q (w 0x1734028881d11b6 0x190435f804f0a0e 0xa1406980fd0e4a 0x364044805d0622) (w 0x18e4022800309ae 0x33406d849e8027 0x1fcc447801f05ce 0x6bc02585070022)) (q (w 0xc4414280d3057e 0x7ec005405180ba 0x15e41b892716de 0x1663fe833702bd) (w 0x2dbc12180190015 0x12ec086806500b2 0x3a405580530606 0x249c32086bf057e))) (q (q (w 0x174421388370d56 0x36402885cd0bc6 0x1844142805d0622 0x1fdc07588928017) (w 0x1442e680550016 0xc02e831101b2 0x4c26b8045050a 0x1ab459d400b8c72)) (q (w 0x173452285e300ca 0xd40b482108027 0xc4415f80070026 0x21ac26f886900ba) (w 0x594432886d0006 0x11c68f40358016 0x115c21a81fd008b 0x86438085d10b9a)))))) (q (q (q (q (q (w 0x161c2c4805d0622 0x3f439283cd0ad6 0x9fc0228694808f 0xf342b58589008e) (w 0x1c0401a88610d26 0x219c07e87250432 0x219443584df10d2 0x1afc43680ab0016)) (q (w 0x1f5201ac0030c82 0xc3fa803709da 0x1dc2022c0350c72 0x11e00387ef09da) (w 0x15c03286ad001d 0x190435f82bf0156 0x20443f7802d0c22 0x141c02386110026))) (q (q (w 0x18a431c804f008a 0xc4441b865f057e 0xa14005800300ba 0x2ed43e7400f806a) (w 0x1fbc45883d3006e 0x141c2e680550026 0x36402e8311009e 0x3c15f800b050a)) (q (w 0x3e31c80350006 0x233a009c4a70219 0x53a01cc8190072 0x332022c2bf000e) (w 0xb4c44f80ed023a 0x34c52d82bf00ca 0x11e02e8311050a 0x1143088013005a)))) (q (q (q (w 0x17442e684270bc6 0xa14069803900a2 0x3c314805d0622 0xe6001800b006a) (w 0xc50a84ed0261 0x13b41738130809f 0x14e00184a702b6 0x116405f83ad12ed)) (q (w 0x1a5c07080e701de 0xe2c031842f1996 0x13c308805300ca 0x206444888c5115e) (w 0x1c0437986df057e 0xc4414280d30432 0xe42027c00300ba 0x9c0e883b10536))) (q (q (w 0xbc44648b490c42 0x1a14344874707ea 0x3f43928a5b0c9e 0x190435f80ab01a6) (w 0x17418885070ba2 0x14e1998331050a 0x6ac40886931011 0x1afc0c0855a80af)) (q (w 0x9f416940618c82 0x184029846d148a 0x296c15f801f00ae 0x3f4392805d0622) (w 0x256200fc2850006 0x149c17382e50a7e 0x291414d838b004e 0x178c009806505a6))))) (q (q (q (q (w 0x141c2e885cd084e 0x1741888a5b057e 0x9e14280fd0e4a 0x36c03289cd0c5d) (w 0x4444788ad05ce 0xafc027801f004e 0x18a4142805d0622 0xc0058035001e)) (q (w 0x359a00fc03902c6 0xbc40c0829b028e 0xb40258209189a 0x231c46782c91126) (w 0x190435f8629003e 0x17452d88370d56 0xd400180fd0e4a 0x4c02a401f801e))) (q (q (w 0x17442e684270bc6 0x1741888051008e 0x2c00780d9050a 0x18e401a8003003e) (w 0x33c2538004801f 0x7c007806902fe 0xafc0058035050a 0x17418886410d7e)) (q (w 0x18e40a940058006 0x291416388be8017 0x219405288610716 0x3e001886910d6) (w 0x28c0038639113d 0xa14001805d0622 0x2e00580048027 0xcc43881ef02b1)))) (q (q (q (w 0x14320874d057e 0x1c088401f8016 0x18e4001803d004f 0x1c31c8110805b) (w 0xc005805d0622 0x1fd440f85728067 0x3ec17940358306 0x63c07681c9003a)) (q (w 0x110c3fe40398146 0x19043ad8039007b 0x1343f94039856a 0xcc31c80350072) (w 0x7c02e8311005a 0xce00180050016 0xd4103801d1159 0xb4c00980a3020a))) (q (q (w 0xc44005802d050a 0xcc1ad801f00ba 0x1631c8003000a 0x2e09b801901e1) (w 0x90c0768b6f0e12 0x665de89768027 0x76002802302c9 0xc00cc5150031)) (q (w 0x25da00fc01d000a 0xb8a019c515175e 0xab4143827f04ca 0x240405482ef0df2) (w 0x104019886100ee 0x140768b6f0e12 0x20dc35589270c52 0x21b40558867100e)))))))) (q (q (q (q (q (q (q (w 0x19400186410d7e 0x7400f8165057e 0x8c31c8706803b 0x7e28f8011057e) (w 0x1fdc3ce81070fd5 0x31c00c80650026 0x20dc3558927057e 0x4400f82ef0006)) (q (w 0x18e4002851f003a 0x8c01287fa8033 0x54c00c401d856a 0x1ca41ac40198c72) (w 0xbbc3d383651b7a 0xfe2011c87305ce 0x1d6c011805b00e6 0x21ac43985850c82))) (q (q (w 0x1f9c001886d000e 0x87a012c0190047 0xa1416884c70016 0x1fda005c8370d56) (w 0x35400587fd084a 0x178c1028427157a 0xb9c142807d1b7a 0x802005c01105de)) (q (w 0x1e7419b8da50606 0x19400987fd00b2 0x36400f82ef0016 0x147c15f80250022) (w 0x190435f8019000a 0xc41b86ab124e 0x24c3f3400b8c72 0x1428f801c803f)))) (q (q (q (w 0x207c04d40058016 0xad4221801d8306 0x6400f8005006a 0xc320875b0016) (w 0x1c0b240058c72 0x40c15983228017 0x1400182bf0dfa 0x19408487a68033)) (q (w 0x40424784a70976 0xafc00580190a22 0x8c012c003000a 0x2c0ce87290242) (w 0x21ac436802510e6 0x18e400f40238006 0x18e40a740238046 0x9615f8023000e))) (q (q (w 0x6428884850201 0x160028003004a 0x1f743ea85470fad 0x14011803706ca) (w 0x151c3fa40198006 0x1eda012c7fd0fee 0x29c14b87b50a8e 0x8c00280250032)) (q (w 0x54c002c6390006 0xf43fa40198c72 0x265401180070fee 0x4fc2ee800301fa) (w 0x1631c8019000a 0x2e31c80450015 0x1fec09f83650179 0x2c003863906b6))))) (q (q (q (q (w 0xacc0bd87568017 0x6637e81030562 0xdba011c6390c4d 0x197c28381e102ae) (w 0x3f43928a5b106e 0x174188828501a6 0x98468d402585da 0xce002800b055a)) (q (w 0xd9420083430f8d 0xdbc05487a704c6 0x137c434803305de 0x16b4001880710ce) (w 0x296c3088629000a 0xce005805d0622 0x9843ea867309e1 0x44156881b03e2))) (q (q (w 0x18a400285ad0006 0x1c9432086bf0c22 0xc4414280d301fa 0x1aac66681a900ba) (w 0xd6019800b106e 0x100201cc4a71361 0x6a4012833307a2 0x90c0768013023e)) (q (w 0x20dc32f86ab124e 0x174188828501a6 0x19401182ed05d2 0x342d682bf0072) (w 0xcc01a82e7000a 0x7fc314800b0c22 0x582009c00b000a 0x153c69a8a6f0056)))) (q (q (q (w 0x1400682bf0026 0x344005400d8016 0x1bc1d7400b801a 0x13da006c837124e) (w 0x74401f8141050e 0x6ec32787210766 0xda41a083450e56 0x17452d86410d7e)) (q (w 0x30c13184c88027 0x2dbc21981fb03ee 0x265c0328a4501da 0xafc2e685d10bc6) (w 0xc4441b86ab124e 0x2332011c00d00ba 0x7c2012c829004a 0x1afc2e780111052))) (q (q (w 0x34c07e87250c82 0x4602e8311050a 0x1e0c3c8800d0025 0xda4394881f0346) (w 0x190435f80050b5a 0xc4358867100e 0x1c308800b10e6 0x20fc108837a8027)) (q (w 0x19cc25d811710ca 0xd94394840104c2 0x21a400982ef0f4e 0x1c001800b09be) (w 0x8a015c0050fce 0xc0c3c180e30586 0xac4308ad510ca 0xbbc3d383650f8e)))))) (q (q (q (q (q (w 0x1f9c003801305ce 0x21ac40382190e02 0x21cc434800309be 0x66434640138016) (w 0x60408c872904c2 0x8e002800b10e2 0x1ca43718d950f4d 0x1afc00980230242)) (q (w 0x9a009c00b0c82 0x36f2011c0030016 0xec298879d0bc6 0x6ac115864f04da) (w 0xcdc1d182df054a 0xba417782ed004a 0x8c308801105ce 0x20dc32f89270b5a))) (q (q (w 0xa1406980d9000a 0x2c02e83110026 0x3e2008c6390006 0x7c00780c90526) (w 0xb4051835b0306 0x2c02e83110022 0x207c0648568801f 0x8c00e8029024e)) (q (w 0x17418888370cbe 0xa1400881830016 0x1e0a007c639001e 0xd940d1841f00e2) (w 0x3c1b48729103e 0x1c00586410d7e 0x36f439481488023 0xb9c17787a706ca)))) (q (q (q (w 0x19043ad80070022 0x460b2800b10e6 0x2c15f80070755 0x17bc0728b288027) (w 0xdf42df858307fa 0xd943ee401d80f2 0x743d74023814e 0x4032401d822e)) (q (w 0xafc00d80830092 0xa5c01b800f0a22 0x173c19b82c50276 0x4400186410d7e) (w 0xb9c09d801d0086 0xb7c2e782c504c2 0xdc0118337052e 0x1d6c35f800f000a))) (q (q (w 0x4c001800b0c82 0x2dfc03c40018022 0x173c3ce826105ce 0x43fe829705be) (w 0x190435f800f0026 0x18e400280110016 0x1c1c08a87fc8003 0x1400582bf000e)) (q (w 0x207c000800f803e 0x18e40008183027e 0x3c31c81508003 0x2c0018ba90c72) (w 0x1f92000c0050002 0x2172001c00108ce 0x41bb400587d2 0x9a415080d68017))))) (q (q (q (q (w 0x100435c85a90456 0x3e0928335010a 0x215c42888470ace 0xd3c00080150f8a) (w 0xddc23380118002 0x16c429340138002 0x10541e383850ad6 0x9ac3c0812b06e6)) (q (w 0x3f42038a5b0e4a 0x1f14429850700ba 0x64002401b802a 0x215400d8511000e) (w 0x4009884710ae 0x2c2338001069e 0x1401089768027 0x4400987e5000e))) (q (q (w 0xddc23386390002 0x265c49640058002 0x13cc18486090b8a 0x2345bc884f1a1a) (w 0x12c442e8847025e 0x69c3e2805f080a 0xc40338a6f0a06 0x5400287e5000e)) (q (w 0xc345bc40118002 0x69c0088513072e 0x54537805f0a06 0x1f9400380670062) (w 0x4631c8001000a 0x143c0998baf002d 0xedc04384b1005e 0x44238005080a)))) (q (q (q (w 0x1c1a740118022 0x4600080110027 0x162c1ea82810db5 0x7044558571063a) (w 0xc6c5e785cc802f 0xb9c0f6813b002e 0x1c9451383370436 0x217406f865f0622)) (q (w 0x17407e800d0d7e 0x20d43208009106e 0x214440188470c8a 0x1c000885310aa) (w 0x17ec05c8dce801b 0x6442e821b0cea 0x1c0188781001a 0x21544238005080a))) (q (q (w 0xd3c00880010a22 0x24017400d8002 0x1420280130c8a 0x260068001108e) (w 0x1c04b809f1751 0x4400080050fca 0x119c31c8009001a 0x5e2002c00106ee)) (q (w 0x87c35c85a904d2 0x3c0928335080e 0x215c00a87e50f8a 0x4423880310a2) (w 0x1e005863908ce 0x7b41508b0904d9 0x100435c89270456 0xcd441b80850b52))))))) (q (w 0x214442587c5024a 0x1400088471006 0x400a80070b5a 0x18e4005800308ce) (w 0x70e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h32 h40 h55 h59 h61 h95 h97 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3982 u23 23),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1008 82),(R u110 (R u98 Z1949 98) 110),Z2998⟩,⟨⟨Z334,Z4095,Z334,Z334⟩,Z1242,Z2211,Z3488⟩,⟨Z557,Z1418,(R u112 (R u110 Z2474 110) 112),Z3739⟩,⟨(R Z772 u111 111),(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4011,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1070,(R u40 Z2030 40),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z404 u104 104),Z4119,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u18 Z1290 18),Z2252,Z3559⟩,⟨Z619,(R (R Z1471 u31 31) u61 61),Z2598,Z3800⟩,⟨(R u112 Z816 112),Z1790,Z2788,Z3921⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4031 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),Z2094,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1343,Z2276,Z3615⟩,⟨Z643,(R u32 Z1513 32),Z2652,Z3840⟩,⟨(R u82 Z903 82),(R u98 Z1840 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3941⟩⟩,⟨⟨⟨Z275,Z4053,Z275,Z275⟩,Z1182,(R u110 (R u98 Z2148 98) 110),Z3341⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1381,(R u110 Z2364 110),Z3690⟩,⟨(R u110 Z713 110),(R u32 Z1618 32),(R Z2696 u114 114),Z3876⟩,⟨Z964,Z1892,(R (R Z2964 u123 123) u125 125),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),(R u40 Z1965 40),Z3007⟩,⟨⟨Z342,Z4103,Z342,Z342⟩,Z1254,(R Z2220 u123 123),Z3495⟩,⟨Z564,Z1436,Z2511,Z3765⟩,⟨(R u32 Z780 32),Z1754,Z2757,Z3907⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4015,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z2065,Z3177⟩,⟨⟨(R u1 Z417 1),Z4123,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1302 18),(R u112 Z2256 112),Z3578⟩,⟨Z624,(R u95 Z1484 95),(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1795 u97 97),(R Z2804 u114 114),Z3926⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4036,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),Z2103,Z3317⟩,⟨⟨Z460,Z4155,Z460,Z460⟩,(R Z1362 u31 31),(R (R Z2301 u46 46) u61 61),Z3619⟩,⟨Z657,Z1525,Z2665,Z3849⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1854,Z2922,Z3947⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4059,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1200 32),(R u110 (R u98 Z2160 98) 110),Z3424⟩,⟨Z529,(R u32 Z1395 32),(R u112 (R u110 Z2369 110) 112),Z3706⟩,⟨Z735,(R u32 (R Z1629 u31 31) 32),Z2710,Z3881⟩,⟨(R u18 Z972 18),(R Z1899 u97 97),Z2969,Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3997,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1044 u23 23),(R (R Z2006 u104 104) u111 111),Z3071⟩,⟨⟨Z347,Z4109,Z347,Z347⟩,Z1265,Z2226,Z3505⟩,⟨Z588,(R Z1445 u96 96),(R (R Z2537 u97 97) u114 114),Z3786⟩,⟨(R u32 Z789 32),Z1768,Z2768,Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4020 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1083 18),Z2077,(R (R Z3200 u46 46) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4129,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),(R u112 Z2261 112),Z3591⟩,⟨Z628,(R u32 Z1501 32),Z2624,Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),Z2872,Z3932⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1158,(R Z2115 u97 97),Z3324⟩,⟨⟨Z497,Z4159,Z497,Z497⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z665,(R u127 (R u95 Z1592 95) 127),Z2679,Z3860⟩,⟨Z937,Z1868,(R (R Z2938 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨Z305,Z4063,Z305,Z305⟩,Z1215,Z2174,Z3452⟩,⟨Z536,(R u32 Z1401 32),(R u110 Z2375 110),Z3721⟩,⟨(R Z749 u31 31),(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨(R u18 Z983 18),(R u40 (R u34 Z1906 34) 40),Z2978,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1059,(R u40 Z2014 40),(R Z3094 u59 59)⟩,⟨⟨Z387,Z4113,Z387,Z387⟩,Z1277,Z2239,Z3521⟩,⟨Z614,Z1455,(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨(R u112 Z807 112),Z1780,Z2781,Z3917⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4026 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),Z2088,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z443 65),Z4141,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),(R u112 Z2267 112),Z3596⟩,⟨Z633,Z1506,(R Z2643 u119 119),Z3833⟩,⟨(R u18 Z890 18),(R u98 Z1827 98),Z2898,Z3937⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4047,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1166 95),(R u34 Z2131 34),Z3333⟩,⟨⟨Z517,Z4163,Z517,Z517⟩,(R u95 Z1372 95),(R u112 (R u110 Z2359 110) 112),Z3644⟩,⟨Z671,(R u127 (R u95 Z1598 95) 127),Z2690,Z3868⟩,⟨Z952,Z1881,(R (R Z2960 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4083,(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1230 u96 96),(R Z2195 u59 59),Z3462⟩,⟨Z548,(R u32 Z1407 32),(R u63 Z2398 63),Z3733⟩,⟨Z755,(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),Z3897⟩,⟨(R u82 Z998 82),(R u34 Z1924 34),Z2992,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3983,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R u98 Z1950 98),Z3001⟩,⟨⟨Z335,Z4097,Z335,Z335⟩,Z1247,(R (R Z2217 u111 111) u123 123),Z3489⟩,⟨Z558,Z1424,(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3741⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753,Z3902⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4012,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1071,(R (R u40 Z2032 40) u48 48),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z405 u104 104),Z4120,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u18 Z1293 18),Z2253,Z3560⟩,⟨Z620,(R (R Z1473 u31 31) u61 61),Z2604,Z3801⟩,⟨(R u112 Z818 112),Z1791,Z2793,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4032 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1113 82),Z2096,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z452 65),Z4151,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1344,(R (R Z2297 u46 46) u61 61),Z3616⟩,⟨Z646,(R u32 Z1514 32),Z2655,Z3841⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),(R (R Z2911 u104 104) u128 128),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z276,Z4054,Z276,Z276⟩,(R u32 Z1196 32),(R u98 Z2151 98),Z3375⟩,⟨Z524,(R u95 Z1384 95),(R u110 Z2365 110),Z3691⟩,⟨Z724,(R u32 Z1620 32),(R Z2697 u114 114),Z3877⟩,⟨Z967,Z1893,Z2965,(R Z3963 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3994,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,Z1971,(R Z3015 u114 114)⟩,⟨⟨Z344,Z4104,Z344,Z344⟩,Z1256,(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨Z565,Z1440,Z2512,Z3773⟩,⟨Z782,Z1763,Z2761,Z3908⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),Z2067,Z3195⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),Z2257,Z3579⟩,⟨Z625,(R u95 Z1487 95),(R (R Z2619 u55 55) u59 59),Z3816⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1796 u97 97),(R Z2805 u114 114),Z3928⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4038,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1121 82),Z2106,Z3318⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,(R (R Z1363 u31 31) u59 59),(R Z2302 u61 61),Z3620⟩,⟨Z659,Z1535,Z2670,Z3854⟩,⟨Z917,Z1855,(R (R Z2933 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4060,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1202 32),(R u110 (R u98 Z2161 98) 110),Z3432⟩,⟨Z530,Z1397,(R u112 (R u110 Z2370 110) 112),Z3716⟩,⟨Z737,(R u32 (R Z1630 u31 31) 32),(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨(R u18 Z974 18),(R Z1900 u97 97),Z2971,Z3969⟩⟩⟩,⟨⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R Z1046 u23 23),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3085⟩,⟨⟨Z353,Z4110,Z353,Z353⟩,Z1268,Z2227,Z3506⟩,⟨Z590,Z1447,(R (R Z2538 u97 97) u114 114),Z3787⟩,⟨(R u32 Z791 32),Z1777,Z2776,Z3914⟩⟩,⟨⟨⟨Z158,(R Z4022 u23 23),Z158,Z158⟩,(R u18 Z1087 18),Z2080,(R (R Z3201 u46 46) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),(R u112 Z2262 112),Z3593⟩,⟨Z630,(R u32 Z1502 32),Z2630,Z3827⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R u40 Z2875 40),Z3934⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u95 Z1160 95),Z2117,Z3325⟩,⟨⟨(R Z510 u66 66),Z4160,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u95 Z1368 95),(R u112 (R u110 Z2356 110) 112),Z3639⟩,⟨Z666,(R u127 (R u95 Z1594 95) 127),Z2680,Z3861⟩,⟨(R Z938 u23 23),Z1872,Z2946,Z3955⟩⟩,⟨⟨⟨Z309,Z4064,Z309,Z309⟩,Z1218,Z2185,Z3456⟩,⟨Z542,Z1403,(R u110 Z2380 110),Z3722⟩,⟨(R Z750 u31 31),(R u34 (R u1 Z1666 1) 34),Z2732,Z3886⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),Z2989,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4008,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1064,(R u40 Z2017 40),(R Z3096 u59 59)⟩,⟨⟨(R Z401 u104 104),Z4114,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1280,Z2243,Z3524⟩,⟨Z615,Z1464,(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨(R u112 Z810 112),Z1781,Z2782,Z3918⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4028 u23 23),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1095 18),Z2089,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1334 82),(R u112 Z2268 112),Z3602⟩,⟨Z634,Z1507,(R (R Z2645 u119 119) u123 123),Z3835⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1169 95),(R u34 Z2132 34),Z3335⟩,⟨⟨Z518,Z4164,Z518,Z518⟩,(R u95 Z1373 95),(R u110 Z2361 110),Z3665⟩,⟨(R Z694 u46 46),(R u127 (R u95 Z1599 95) 127),Z2691,Z3873⟩,⟨Z953,Z1882,(R (R Z2961 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨Z328,Z4087,Z328,Z328⟩,Z1235,(R Z2196 u59 59),Z3463⟩,⟨Z551,(R u32 Z1412 32),(R u63 Z2399 63),Z3735⟩,⟨(R u95 Z756 95),(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3898⟩,⟨(R u82 Z999 82),(R u110 (R u98 Z1936 98) 110),Z2994,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3984,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1010 82),Z1958,Z3003⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,Z1248,(R Z2218 u111 111),Z3491⟩,⟨Z559,Z1429,Z2488,Z3756⟩,⟨Z778,Z1746,Z2755,Z3904⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1072,(R (R u40 Z2037 40) u48 48),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z406,Z4121,Z406,Z406⟩,(R u18 Z1297 18),(R u112 Z2254 112),Z3572⟩,⟨Z621,(R u95 Z1474 95),Z2610,Z3803⟩,⟨(R u112 Z821 112),Z1792,Z2794,Z3923⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4033 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1114 82),Z2100,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,Z1349,(R (R Z2299 u46 46) u61 61),Z3617⟩,⟨Z651,(R u32 Z1515 32),Z2656,Z3842⟩,⟨(R u82 Z907 82),(R Z1850 u104 104),Z2912,Z3944⟩⟩,⟨⟨⟨Z287,Z4055,Z287,Z287⟩,(R u32 Z1197 32),(R u110 (R u98 Z2154 98) 110),Z3385⟩,⟨Z525,(R Z1391 u123 123),(R u112 (R u110 Z2367 110) 112),Z3697⟩,⟨Z725,(R u32 (R Z1627 u31 31) 32),(R Z2699 u114 114),Z3879⟩,⟨Z970,Z1894,Z2966,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3995,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1032,(R Z1984 u55 55),(R Z3016 u114 114)⟩,⟨⟨Z345,Z4106,Z345,Z345⟩,Z1259,(R (R Z2222 u111 111) u123 123),Z3498⟩,⟨Z568,(R Z1441 u96 96),Z2513,Z3774⟩,⟨(R u32 Z783 32),Z1764,Z2762,Z3910⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4017 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z2070,(R (R Z3198 u46 46) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4127,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1305 18),Z2258,Z3582⟩,⟨Z626,(R Z1498 u125 125),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨(R u18 (R u1 Z838 1) 18),Z1799,Z2859,Z3929⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4039,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1156,Z2109,Z3319⟩,⟨⟨(R Z483 u2 2),Z4157,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1364 u31 31) u59 59),(R u110 Z2307 110),Z3632⟩,⟨Z663,(R Z1549 u96 96),Z2673,Z3858⟩,⟨Z925,Z1866,(R (R Z2934 u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨Z300,Z4061,Z300,Z300⟩,(R Z1205 u23 23),Z2170,Z3445⟩,⟨Z531,(R u32 Z1399 32),(R u112 (R u110 Z2371 110) 112),Z3718⟩,⟨(R Z747 u31 31),(R u32 (R Z1631 u31 31) 32),(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨(R u18 Z981 18),(R Z1903 u97 97),Z2972,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4005,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1053,(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3092 u59 59)⟩,⟨⟨Z356,Z4111,Z356,Z356⟩,Z1271,Z2231,Z3510⟩,⟨Z597,Z1452,(R (R Z2539 u97 97) u114 114),Z3789⟩,⟨(R u32 Z794 32),Z1778,Z2778,Z3915⟩⟩,⟨⟨⟨Z185,(R Z4023 u23 23),Z185,Z185⟩,(R u18 Z1088 18),Z2083,(R u110 Z3220 110)⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),Z2265,Z3594⟩,⟨Z631,(R u32 Z1503 32),(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u34 Z1810 34) 40),(R u40 Z2878 40),Z3935⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4045,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1161,(R u34 Z2119 34),Z3327⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,Z1369,(R u112 (R u110 Z2357 110) 112),Z3641⟩,⟨Z667,(R u127 (R u95 Z1595 95) 127),Z2681,Z3864⟩,⟨(R Z940 u23 23),Z1874,Z2947,Z3956⟩⟩,⟨⟨⟨Z315,Z4079,Z315,Z315⟩,Z1224,(R Z2191 u59 59),Z3458⟩,⟨Z545,Z1404,(R u63 Z2394 63),Z3724⟩,⟨Z752,(R u34 (R u1 Z1668 1) 34),Z2736,Z3895⟩,⟨Z995,(R u34 Z1912 34),Z2990,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4009,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1065,(R u40 Z2021 40),Z3112⟩,⟨⟨(R Z402 u104 104),Z4116,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1282,(R Z2249 u48 48),Z3546⟩,⟨Z616,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3795⟩,⟨(R u112 Z812 112),Z1782,Z2783,Z3919⟩⟩,⟨⟨⟨Z194,(R Z4029 u23 23),Z194,Z194⟩,(R u82 Z1103 82),Z2091,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1337,Z2269,Z3613⟩,⟨Z637,Z1510,(R (R Z2646 u119 119) u123 123),Z3837⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z3939⟩⟩,⟨⟨⟨Z244,Z4049,Z244,Z244⟩,(R u95 Z1172 95),(R u34 Z2137 34),Z3337⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,(R u95 Z1378 95),(R u110 Z2362 110),Z3684⟩,⟨(R Z695 u46 46),(R (R u95 Z1600 95) u96 96),Z2692,Z3874⟩,⟨Z961,Z1886,(R Z2962 u123 123),Z3960⟩⟩,⟨⟨⟨Z330,Z4091,Z330,Z330⟩,Z1236,Z2198,Z3465⟩,⟨Z554,(R u32 Z1413 32),(R u63 Z2401 63),Z3737⟩,⟨(R u95 Z758 95),(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3899⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z2995,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),(R u40 Z1959 40),Z3004⟩,⟨⟨Z341,Z4101,Z341,Z341⟩,Z1251,(R (R Z2219 u111 111) u123 123),Z3493⟩,⟨Z562,Z1430,Z2499,Z3763⟩,⟨Z779,Z1752,Z2756,Z3906⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4014,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1074,Z2064,(R Z3123 u128 128)⟩,⟨⟨(R u1 Z411 1),Z4122,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1299 18),(R u112 Z2255 112),Z3575⟩,⟨Z622,Z1478,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R Z824 u96 96),(R Z1794 u97 97),(R Z2802 u114 114),Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),Z2102,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,Z1355,(R (R Z2300 u46 46) u61 61),Z3618⟩,⟨Z653,(R u32 Z1516 32),Z2664,Z3847⟩,⟨(R u82 Z910 82),Z1852,Z2920,Z3945⟩⟩,⟨⟨⟨Z288,Z4057,Z288,Z288⟩,(R u32 Z1199 32),(R u98 Z2157 98),Z3415⟩,⟨Z528,Z1394,(R u112 (R u110 Z2368 110) 112),Z3703⟩,⟨Z731,(R u32 (R Z1628 u31 31) 32),Z2700,Z3880⟩,⟨(R u18 Z971 18),Z1898,Z2968,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z3017 u114 114)⟩,⟨⟨Z346,Z4108,Z346,Z346⟩,Z1260,Z2223,Z3500⟩,⟨Z569,(R Z1443 u96 96),Z2525,Z3784⟩,⟨(R u32 Z785 32),Z1765,Z2767,Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4018 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1082 18),Z2076,(R Z3199 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4128,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),Z2259,Z3589⟩,⟨Z627,Z1500,Z2623,Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1800 34) 40),(R u40 Z2871 40),Z3930⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u95 Z1157 95),(R Z2112 u97 97),Z3321⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,(R (R Z1366 u31 31) u59 59),(R u110 Z2311 110),Z3633⟩,⟨Z664,(R Z1550 u96 96),Z2678,Z3859⟩,⟨Z926,Z1867,(R (R Z2935 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨Z302,Z4062,Z302,Z302⟩,Z1212,Z2172,Z3451⟩,⟨Z532,(R u32 Z1400 32),(R u110 Z2374 110),Z3719⟩,⟨(R Z748 u31 31),(R u32 Z1632 32),(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨(R u18 Z982 18),Z1905,Z2977,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1058,(R (R Z2010 u111 111) u119 119),(R Z3093 u59 59)⟩,⟨⟨Z384,Z4112,Z384,Z384⟩,Z1274,Z2233,Z3517⟩,⟨Z608,Z1453,(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨Z805,Z1779,Z2779,Z3916⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4024 u23 23),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1089 18),Z2086,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1325 82),(R u112 Z2266 112),Z3595⟩,⟨Z632,(R u32 Z1504 32),(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1811 34) 40),(R Z2881 u55 55),Z3936⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4046,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u95 Z1163 95),(R u34 Z2125 34),Z3328⟩,⟨⟨Z513,Z4162,Z513,Z513⟩,Z1370,(R u112 (R u110 Z2358 110) 112),Z3642⟩,⟨Z668,(R u127 (R u95 Z1597 95) 127),Z2682,Z3866⟩,⟨Z950,Z1880,(R (R Z2959 u123 123) u125 125),Z3957⟩⟩,⟨⟨⟨Z318,Z4081,Z318,Z318⟩,(R Z1229 u96 96),(R Z2193 u59 59),Z3460⟩,⟨Z547,(R u32 Z1406 32),(R u63 Z2396 63),Z3725⟩,⟨(R u95 Z753 95),(R u34 (R u1 Z1669 1) 34),Z2745,Z3896⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1917 34) 40),Z2991,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4010,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1069,(R u40 Z2027 40),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z403 u104 104),Z4118,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1288,(R u112 Z2250 112),Z3553⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),Z2594,Z3799⟩,⟨Z814,Z1789,Z2787,Z3920⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4030 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1107 82),Z2093,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z449 65),Z4147,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,Z2273,Z3614⟩,⟨Z638,(R u32 Z1512 32),Z2647,Z3839⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3940⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4051,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1178 u119 119),(R u98 Z2145 98),Z3339⟩,⟨⟨Z521,Z4166,Z521,Z521⟩,(R u95 Z1379 95),(R u110 Z2363 110),Z3686⟩,⟨(R u110 Z701 110),(R u32 Z1617 32),Z2693,Z3875⟩,⟨Z962,Z1888,(R Z2963 u125 125),Z3961⟩⟩,⟨⟨⟨Z333,Z4093,Z333,Z333⟩,Z1239,Z2200,Z3467⟩,⟨Z556,Z1414,(R u63 Z2402 63),Z3738⟩,⟨(R u95 Z767 95),(R u98 Z1736 98),(R Z2751 u125 125),(R Z3900 u23 23)⟩,⟨(R u82 Z1007 82),(R u110 (R u98 Z1948 98) 110),Z2997,(R Z3981 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
