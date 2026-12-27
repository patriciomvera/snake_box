import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123156980039726) (lf 141838208024582) (lf 141838208024582)) (lf 62126769446929) (lf 123709085524113) (lf 66528305913909)) (node (node (lf 13892722831) (lf 138554169589866) (lf 13892722831) (lf 13892722831)) (lf 11437260579116744491030) (lf 136354476007636) (lf 3162371)) (node (lf 1286173) (lf 96718788228421268288241696) (lf 106390194929471084095537184) (lf 3342667)) (node (lf 32438747504683) (lf 129207314768011) (lf 129758144315562) (lf 3424633))) (node (node (node (lf 13355786375) (lf 105565599039546) (lf 13355786375) (lf 13355786375)) (lf 132504104607889) (lf 63228026183699) (lf 1990887)) (node (lf 792713258540826760) (lf 106115288719541) (lf 990912328639266970) (lf 3244303)) (node (lf 53328528777233) (lf 5302198343) (lf 16242229475) (lf 3490139)) (node (lf 129204361715851) (lf 14832771277) (lf 130307900154029) (lf 3539327))) (node (node (node (lf 2885902347) (lf 133053792796736) (lf 2885902347) (lf 2885902347)) (lf 11289668611578937106450) (lf 14564368595) (lf 16711884985)) (node (lf 14161240211) (lf 12550815914) (lf 68725718491165) (lf 3309867)) (node (lf 56628540203047) (lf 5436416071) (lf 62129454243913) (lf 3211625)) (node (lf 11879686285) (lf 114363102478478) (lf 13577380161131920359472) (lf 1277980))) (node (node (node (lf 918828892453707914) (lf 136354072559706) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852204085) (lf 5570617367) (lf 139104597410012)) (node (lf 50031738707979) (lf 68723570810909) (lf 9298167940976811344028) (lf 3522875)) (node (lf 1035927981128999046) (lf 1663051) (lf 1117020816129196200) (lf 3441009)) (node (lf 96218744414351) (lf 62128917192777) (lf 1666395641519816754) (lf 102265050841116)))) (node (node (node (node (lf 9799024774) (lf 133052584837166) (lf 9799024774) (lf 9799024774)) (lf 106114751783081) (lf 8855378520966094717072) (lf 139104933028083)) (node (node (lf 113811198697611) (lf 136355683172466) (lf 113811198697611) (lf 113811198697611)) (lf 12282388647) (lf 51133398278219) (lf 3260675)) (node (lf 85837127663781805736280076) (lf 12953518256) (lf 123709890961617) (lf 3457359)) (node (lf 58827831894059) (lf 1053962173263995018) (lf 62129722712141) (lf 3375485))) (node (node (node (lf 11208417415) (lf 126456320278586) (lf 11208417415) (lf 11208417415)) (lf 8855301943827497287824) (lf 133605361344659) (lf 2039929)) (node (lf 936845489248256136) (lf 136902151184553) (lf 120410617757850) (lf 3211553)) (node (lf 1297089473536073744) (lf 5302181895) (lf 57731273482279) (lf 3440993)) (node (lf 1053937981860438154) (lf 14832738445) (lf 1080994218401956012) (lf 100065222246416))) (node (node (node (lf 10403029131) (lf 123159127523406) (lf 10403029131) (lf 10403029131)) (lf 133603213615283) (lf 16443449557) (lf 2072701)) (node (lf 98966516703378) (lf 102816283967642) (lf 123709890977949) (lf 3522863)) (node (lf 10847144907794660253702) (lf 7047094345) (lf 66528037642313) (lf 3359083)) (node (lf 26941189349415) (lf 53331750412365) (lf 132506789224625) (lf 1572928))) (node (node (node (lf 43431850270727) (lf 131956428636256) (lf 43431850270727) (lf 43431850270727)) (lf 16443154611) (lf 1540282755513368598) (lf 778303)) (node (lf 12550643867) (lf 4362592311) (lf 794719) (lf 3440961)) (node (lf 3825606697) (lf 50033081278475) (lf 58830516477995) (lf 3539313)) (node (lf 96218677297294) (lf 132505178595533) (lf 16443662515) (lf 123155772080156)))) (node (node (node (node (lf 4764852231) (lf 113261912113206) (lf 4764852231) (lf 4764852231)) (lf 132504104607919) (lf 1728595) (lf 139104933028053)) (node (lf 13892968591) (lf 1515577) (lf 12765570287955625000986) (lf 3350935)) (node (lf 990878240020267148) (lf 630857) (lf 15101264080) (lf 3408215)) (node (lf 10994736881380184383498) (lf 7315497035) (lf 13429734148749316948012) (lf 3473789))) (node (node (node (lf 92918464454791) (lf 136351925076026) (lf 92918464454791) (lf 92918464454791)) (lf 63225610018867) (lf 133055538421906) (lf 13872528070710125199448)) (node (lf 3422740499) (lf 33539064487979) (lf 68725987057755) (lf 3227941)) (node (lf 1482921) (lf 127007486189767) (lf 1612345298024710182) (lf 3162467)) (node (lf 4094009387) (lf 12322848423588720623630) (lf 70926084186217) (lf 119856431841296))) (node (node (node (lf 13624270987) (lf 133054732320846) (lf 13624270987) (lf 13624270987)) (lf 837769598330101906) (lf 16443416725) (lf 14020102025498824900668)) (node (lf 3691175943) (lf 68723839311931) (lf 139103322218709) (lf 3391797)) (node (lf 127005338443943) (lf 15638012103) (lf 13282196226605859799080) (lf 3506539)) (node (lf 25841409253391) (lf 62127843434569) (lf 132506722107568) (lf 1884262))) (node (node (node (lf 9961593089371192508422) (lf 128658296356966) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 34638441930803) (lf 8120901717) (lf 8658067553)) (node (lf 12550627475) (lf 4228309039) (lf 778319) (lf 3178821)) (node (lf 12416524455) (lf 12175328513094859710474) (lf 1630361895557480490) (lf 3473779)) (node (lf 62125695688745) (lf 114912858284177) (lf 1099011914909499570) (lf 133051376877596)))) (node (node (node (node (lf 79187223900077411688054791) (lf 128655075131446) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 132503030833297) (lf 63227623530515) (lf 1117027414004367540)) (node (lf 44532435656719) (lf 66524816023607) (lf 121510733439131) (lf 3514795)) (node (lf 1261710) (lf 1745097) (lf 194621209362531) (lf 3359067)) (node (lf 102815948431499) (lf 7315628109) (lf 132507057873101) (lf 3408255))) (node (node (node (lf 1138699) (lf 123158187999296) (lf 1138699) (lf 1138699)) (lf 32439284424723) (lf 6241853525) (lf 16712114409)) (node (lf 10403111059) (lf 11584834534455803985946) (lf 68725718605853) (lf 3162407)) (node (lf 30239724216359) (lf 126457663258823) (lf 15503777959) (lf 3359079)) (node (lf 7315267629) (lf 114912858300559) (lf 62129454063665) (lf 131951059927056))) (node (node (node (lf 7453250302387237781643) (lf 126458467762266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094074931) (lf 5973368855) (lf 139104597410012)) (node (lf 100065692762246) (lf 35738221977629) (lf 139103322218653) (lf 3473719)) (node (lf 127005875364007) (lf 14027399305) (lf 136905372803273) (lf 3309933)) (node (lf 11142112669538808283150) (lf 62127843434513) (lf 64329148555315) (lf 2031736))) (node (node (node (lf 9731956871) (lf 138553901154406) (lf 9731956871) (lf 9731956871)) (lf 30239992635415) (lf 66526963769429) (lf 8658034753)) (node (lf 14698373275) (lf 35738222010401) (lf 53332555735073) (lf 3342661)) (node (lf 15637815465) (lf 129207314784459) (lf 129207851638955) (lf 3309941)) (node (lf 35737416605713) (lf 132506252353741) (lf 66528306159669) (lf 102266258800686))))) (node (node (node (node (node (lf 1138823) (lf 126455514972206) (lf 1138823) (lf 1138823)) (lf 91882494582086001678942224) (lf 132505178546321) (lf 13724918087124272185396)) (node (node (lf 113811198713999) (lf 133057014022256) (lf 113811198713999) (lf 113811198713999)) (lf 101717107957911) (lf 136354006204616) (lf 3187075)) (node (lf 51129505521691) (lf 96718788228421268288176160) (lf 106390194929471084095471648) (lf 3359055)) (node (lf 58827026571307) (lf 1053962173398221003) (lf 129207784521898) (lf 3449251))) (node (node (node (lf 10134610055) (lf 113262180548666) (lf 10134610055) (lf 10134610055)) (lf 7084346957107568115856) (lf 12470512453668838203410) (lf 1990839)) (node (lf 936828446616682632) (lf 106115288719529) (lf 120960977617050) (lf 3162391)) (node (lf 53330676293661) (lf 56630151028807) (lf 16242262243) (lf 3318163)) (node (lf 129205167022219) (lf 15906513101) (lf 139104396091597) (lf 1179664))) (node (node (node (lf 5033385995) (lf 136352327729216) (lf 5033385995) (lf 5033385995)) (lf 11289920815357093109778) (lf 14832804051) (lf 136905641238745)) (node (lf 14161436819) (lf 12550815898) (lf 123709890978005) (lf 3408175)) (node (lf 56628003266567) (lf 5973286983) (lf 62129454243881) (lf 3260777)) (node (lf 15906250925) (lf 114363102445710) (lf 132507057856721) (lf 1425454))) (node (node (node (lf 918828892453732493) (lf 138553095848026) (lf 918828892453732493) (lf 918828892453732493)) (lf 7852236853) (lf 1540282755513466950) (lf 139104597410012)) (node (lf 10404368996933625331722) (lf 68723570745373) (lf 9298167940976811278492) (lf 3277117)) (node (lf 3288670247) (lf 50033081294923) (lf 1117024664621220008) (lf 3457393)) (node (lf 96768768688294) (lf 62127843385361) (lf 1666395641519685682) (lf 105563585773596)))) (node (node (node (node (lf 1105927) (lf 136351119769646) (lf 1105927) (lf 1105927)) (lf 97318524493969) (lf 8855446076609906966672) (lf 139104664576213)) (node (node (lf 11745222791) (lf 138554706460786) (lf 11745222791) (lf 11745222791)) (lf 12282388631) (lf 51133398278171) (lf 3285391)) (node (lf 86321998758028) (lf 1581240) (lf 123709823844560) (lf 3490127)) (node (lf 58827026554891) (lf 1679437) (lf 68726792478765) (lf 3391869))) (node (node (node (lf 13355901063) (lf 128655343566906) (lf 13355901063) (lf 13355901063)) (lf 8855301943827363070096) (lf 119860996235410) (lf 66528306077785)) (node (lf 936845489248239752) (lf 1116998273120780468) (lf 1810525) (lf 3277089)) (node (lf 434221) (lf 56630151012359) (lf 1612345848116297798) (lf 3473761)) (node (lf 1053944578930204810) (lf 1695823) (lf 1135037413930401964) (lf 102264245534736))) (node (node (node (lf 11476770955) (lf 126457662455886) (lf 11476770955) (lf 11476770955)) (lf 102816619585683) (lf 14564368533) (lf 68727329366109)) (node (lf 116560313360530) (lf 35738222026805) (lf 139103053766869) (lf 3211569)) (node (lf 10847144912192706764806) (lf 7047159881) (lf 66528037642281) (lf 3391851)) (node (lf 26941189349391) (lf 62127843434573) (lf 132506990739664) (lf 1687630))) (node (node (node (lf 43433863553039) (lf 133055940280416) (lf 43433863553039) (lf 43433863553039)) (lf 12416622741) (lf 1540282755110715414) (lf 210015311609918)) (node (lf 14698127515) (lf 4362592303) (lf 6510338127) (lf 3506497)) (node (lf 7046832169) (lf 58829174300683) (lf 1630362445917470794) (lf 3359091)) (node (lf 1450033) (lf 114912858316945) (lf 134706483716307) (lf 126454307012636)))) (node (node (node (node (lf 2617434119) (lf 119858981978166) (lf 2617434119) (lf 2617434119)) (lf 132503030849681) (lf 6107603027) (lf 139104933028021)) (node (lf 7600842263877932630150) (lf 35737953558581) (lf 12765570287955624935450) (lf 3416479)) (node (lf 120956816359564) (lf 696393) (lf 1859683) (lf 3424599)) (node (lf 102816082665643) (lf 6241787981) (lf 13429788191944845393964) (lf 3539325))) (node (node (node (lf 92368641532038) (lf 138550948364346) (lf 92368641532038) (lf 92368641532038)) (lf 32439150206995) (lf 1744981) (lf 13872528070710125199416)) (node (lf 5570224147) (lf 32439015923739) (lf 53332555816989) (lf 3260709)) (node (lf 1482925) (lf 113812943986823) (lf 15638257891) (lf 3260771)) (node (lf 7315234859) (lf 12322848423588720590862) (lf 62129722695761) (lf 123154966773776))) (node (node (node (lf 11476885643) (lf 136353267253326) (lf 11476885643) (lf 11476885643)) (lf 1089971177462849682) (lf 9003002018649834406036) (lf 14020102025498824769596)) (node (lf 1252030384766599174) (lf 68723570860085) (lf 123709890928797) (lf 3359031)) (node (lf 100616656707719) (lf 13490512009) (lf 136905372803303) (lf 3539307)) (node (lf 11142112670088899674150) (lf 44535523123217) (lf 1085497268139327664) (lf 1917034))) (node (node (node (lf 9731956875) (lf 131956831289446) (lf 9731956875) (lf 9731956875)) (lf 31339772796967) (lf 6510288969) (lf 8658067521)) (node (lf 14698111123) (lf 1581121) (lf 1843297) (lf 3195205)) (node (lf 15637749927) (lf 12175328519691929477130) (lf 130307900334283) (lf 3506547)) (node (lf 35737416622097) (lf 132506252353743) (lf 2007157) (lf 136349911810076)))) (node (node (node (node (lf 9597689991) (lf 131953610063926) (lf 9597689991) (lf 9597689991)) (lf 106114751733905) (lf 7718264915) (lf 2040051)) (node (lf 44533509398537) (lf 66524279136297) (lf 121510733373595) (lf 3547567)) (node (lf 1228942) (lf 1745101) (lf 194621209395299) (lf 3391835)) (node (lf 129205167038635) (lf 14027432139) (lf 132507057873069) (lf 3441023))) (node (node (node (lf 1812062219) (lf 126456722931776) (lf 1812062219) (lf 1812062219)) (lf 63225878470707) (lf 7852466261) (lf 16712114393)) (node (lf 12013723795) (lf 11584834533905444192282) (lf 68725987057749) (lf 3211559)) (node (lf 56628003282983) (lf 113263121064070) (lf 1044962122311188646) (lf 3408231)) (node (lf 7315365933) (lf 113813078204559) (lf 13577380161132188991568) (lf 133050571571216))) (node (node (node (lf 95118293082253) (lf 128657491050586) (lf 95118293082253) (lf 95118293082253)) (lf 7852171315) (lf 6376071191) (lf 16980541676)) (node (lf 1269787) (lf 68723839311925) (lf 139103053717661) (lf 3522871)) (node (lf 127005338427527) (lf 15638143177) (lf 136905372803241) (lf 3342701)) (node (lf 97318524510375) (lf 62128917192781) (lf 64329148424243) (lf 2064508))) (node (node (node (lf 96216999387271) (lf 131957099724906) (lf 96216999387271) (lf 96216999387271)) (lf 11437260579666835947558) (lf 66526963769417) (lf 8657969249)) (node (lf 120409073868947) (lf 35738221944865) (lf 70925010280529) (lf 3162439)) (node (lf 12416524425) (lf 129207314800843) (lf 129758144512202) (lf 3342709)) (node (lf 62126769446957) (lf 123709085556881) (lf 68727329415221) (lf 105564793733166))))) (node (node (node (node (node (lf 1204359) (lf 128654538260526) (lf 1204359) (lf 1204359)) (lf 106114751783085) (lf 132506252353681) (lf 13724936101522781667380)) (node (node (lf 11745222795) (lf 136355548954736) (lf 11745222795) (lf 11745222795)) (lf 12416639155) (lf 136354476007624) (lf 3195139)) (node (lf 51131384602653) (lf 96718788228421268019740704) (lf 106390194929471083827036192) (lf 3408207)) (node (lf 58827831877675) (lf 981897982156300426) (lf 1941613) (lf 3187075))) (node (node (node (lf 11208351879) (lf 119859250413626) (lf 11208351879) (lf 11208351879)) (lf 8855234388183685070992) (lf 133605361361107) (lf 1892535)) (node (lf 7674638247921714299016) (lf 136902151184567) (lf 120960977551514) (lf 3162395)) (node (lf 53330676293649) (lf 6912811079) (lf 1892455) (lf 3375457)) (node (lf 837765199746654346) (lf 14027432077) (lf 139104396091565) (lf 85771570872336))) (node (node (node (lf 5033517067) (lf 138551351017536) (lf 5033517067) (lf 5033517067)) (lf 102816619602099) (lf 16443416787) (lf 136905641238713)) (node (lf 46732801122323) (lf 12550750362) (lf 123709890977997) (lf 3457327)) (node (lf 56628540137479) (lf 7047028807) (lf 66527500755017) (lf 3309929)) (node (lf 15906218125) (lf 113813011087502) (lf 132507057856689) (lf 1490998))) (node (node (node (lf 1171471) (lf 126458870415456) (lf 1171471) (lf 1171471)) (lf 93091568025198314593337364) (lf 12617996333166321254422) (lf 1056863)) (node (lf 10537361555) (lf 95509714816837451367415836) (lf 9298154428528259072156) (lf 3350935)) (node (lf 3825541159) (lf 58829174317131) (lf 1925227) (lf 3482023)) (node (lf 96768768688270) (lf 62128917192721) (lf 1666395090623021106) (lf 113260167282716)))) (node (node (node (node (lf 1543626759) (lf 102266795671606) (lf 1543626759) (lf 1543626759)) (lf 132503030849705) (lf 8855446076609906933904) (lf 139104664576181)) (node (node (lf 13892706439) (lf 138555109113976) (lf 13892706439) (lf 13892706439)) (lf 12282290327) (lf 51133398212635) (lf 3293443)) (node (lf 120956816408724) (lf 1581232) (lf 15101296856) (lf 3162451)) (node (lf 58827831861259) (lf 5436448843) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 13356032135) (lf 131953878499386) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 133055135768722) (lf 66528306077753)) (node (lf 1204243) (lf 1116994424628740264) (lf 53332555817045) (lf 3178789)) (node (lf 160532187676712) (lf 6912794631) (lf 1612345848116297766) (lf 3490145)) (node (lf 1417261) (lf 44535523139599) (lf 1135039063399170220) (lf 105562780467216))) (node (node (node (lf 10403045515) (lf 128656685744206) (lf 10403045515) (lf 10403045515)) (lf 133603213631667) (lf 16443482325) (lf 68727329235005)) (node (lf 1237015) (lf 35738222026797) (lf 139103053766861) (lf 3162419)) (node (lf 100617059377319) (lf 14027399367) (lf 13282160193960348811304) (lf 3441003)) (node (lf 26941189316623) (lf 44535523155985) (lf 132506990739632) (lf 1785946))) (node (node (node (lf 43433863536651) (lf 136354475212896) (lf 43433863536651) (lf 43433863536651)) (lf 16443187381) (lf 1777753) (lf 8658067577)) (node (lf 120407060603027) (lf 4228341815) (lf 778331) (lf 3522881)) (node (lf 7046897705) (lf 58829979607051) (lf 1630362445917470762) (lf 3391859)) (node (lf 35737416622125) (lf 123709085573321) (lf 134706483716275) (lf 128653330300956)))) (node (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (lf 106114751766673) (lf 7718215763) (lf 139104664330421)) (node (lf 1187857) (lf 66524279136309) (lf 12765570287405265141786) (lf 3449251)) (node (lf 10335993998) (lf 178126521466952) (lf 63229100089443) (lf 3473751)) (node (lf 96218878664843) (lf 7315529805) (lf 13429788193594314162220) (lf 3359103))) (node (node (node (lf 109962438189190) (lf 113262583201856) (lf 109962438189190) (lf 109962438189190)) (lf 63225878454323) (lf 6241820755) (lf 13872528070710125068344)) (node (lf 3422773267) (lf 11584834534455804051498) (lf 68725718605909) (lf 3309861)) (node (lf 12081004712) (lf 127007083520135) (lf 15638257831) (lf 3309923)) (node (lf 4094042157) (lf 12322848423038629232654) (lf 62129722695729) (lf 126453501706256))) (node (node (node (lf 13624369291) (lf 138552290541646) (lf 13624369291) (lf 13624369291)) (lf 1089973376486105234) (lf 6376071251) (lf 14020102025498287898684)) (node (lf 12282159251) (lf 68723570860077) (lf 139103322218701) (lf 3408183)) (node (lf 127004935774343) (lf 14564335817) (lf 132506789404873) (lf 3178861)) (node (lf 11142112670088899674126) (lf 62128917192783) (lf 1990771) (lf 1966192))) (node (node (node (lf 96216999387275) (lf 133056342933606) (lf 96216999387275) (lf 96216999387275)) (lf 31339772796951) (lf 8120967257) (lf 8658034801)) (node (lf 12550627467) (lf 35738356260921) (lf 53332555800657) (lf 3227973)) (node (lf 12416589993) (lf 120410416455883) (lf 130307900334251) (lf 3195253)) (node (lf 62126769446959) (lf 123709085573265) (lf 68727597867123) (lf 138548935098396)))) (node (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (lf 132504104607913) (lf 6107586579) (lf 2040039)) (node (lf 44533509529617) (lf 66524816023605) (lf 120410684874907) (lf 3383707)) (node (lf 10335993998) (lf 14228750536) (lf 133606435250403) (lf 3440987)) (node (lf 102816082649227) (lf 14832738507) (lf 139104127639757) (lf 3473791))) (node (node (node (lf 2885804043) (lf 128655746220096) (lf 2885804043) (lf 2885804043)) (lf 63225610002451) (lf 5973385237) (lf 16712114361)) (node (lf 14161207443) (lf 102816351084699) (lf 68725987057741) (lf 3162411)) (node (lf 56628540153895) (lf 126457260597382) (lf 1908841) (lf 3424615)) (node (lf 11879686315) (lf 114363102478534) (lf 13577380161132188991536) (lf 136349106503696))) (node (node (node (lf 112710479126669) (lf 131956025983066) (lf 112710479126669) (lf 112710479126669)) (lf 4094107701) (lf 5973270551) (lf 16980541660)) (node (lf 50031738724379) (lf 68723839311917) (lf 139103053652125) (lf 3359035)) (node (lf 819750800968704134) (lf 14564270217) (lf 132506789159081) (lf 3285391)) (node (lf 97318524510351) (lf 53331750395921) (lf 63228563054643) (lf 95667980976156))) (node (node (node (lf 113809185431687) (lf 133056611369066) (lf 113809185431687) (lf 113809185431687)) (lf 11437260579666835947542) (lf 136904298930389) (lf 8657969217)) (node (lf 120409073868939) (lf 35737953509409) (lf 53332287299617) (lf 3211591)) (node (lf 15637881001) (lf 120410416439435) (lf 129758144512170) (lf 3252619)) (node (lf 35737416572945) (lf 132505178579089) (lf 68727597867093) (lf 113261375242286))))) (node (node (node (node (node (lf 1204363) (lf 131953073193006) (lf 1204363) (lf 1204363)) (lf 132503030849709) (lf 8265082710607389065360) (lf 13724936103172250435636)) (node (node (lf 13892706443) (lf 138554572243056) (lf 13892706443) (lf 13892706443)) (lf 100617327796375) (lf 1794139) (lf 3227907)) (node (lf 85837127663781805736280084) (lf 12953518256) (lf 106390194929469984315408416) (lf 3440975)) (node (lf 32438747488267) (lf 1053955576194228362) (lf 68727060930667) (lf 3219847))) (node (node (node (lf 13355835527) (lf 123157785346106) (lf 13355835527) (lf 13355835527)) (lf 8855301943827497320592) (lf 120410819158163) (lf 136355684073654)) (node (lf 936845489248256140) (lf 136902151184565) (lf 990912328639266970) (lf 3490077)) (node (lf 1297071879269613584) (lf 6912860231) (lf 57731273482311) (lf 3408225)) (node (lf 1053944579064430763) (lf 15906611405) (lf 132507057627309) (lf 95667175669776))) (node (node (node (lf 9597722763) (lf 119860592590926) (lf 9597722763) (lf 9597722763)) (lf 102816485367955) (lf 14832836821) (lf 1121530463204868280)) (node (lf 99516339626131) (lf 102816283967642) (lf 139103322218715) (lf 3506479)) (node (lf 10846928735012546469894) (lf 5973352521) (lf 66527500754985) (lf 3342697)) (node (lf 1433647) (lf 1712209) (lf 132507057660081) (lf 1523770))) (node (node (node (lf 25839664226315) (lf 128657893703776) (lf 25839664226315) (lf 25839664226315)) (lf 12416622771) (lf 1540282755513466902) (lf 1056831)) (node (lf 10537361547) (lf 4362592315) (lf 6510338139) (lf 3375425)) (node (lf 7046766631) (lf 58829979639883) (lf 59930564976683) (lf 3506545)) (node (lf 96768768655502) (lf 123709085573325) (lf 16443662563) (lf 119857237147676)))) (node (node (node (node (lf 2617368583) (lf 105565330604086) (lf 2617368583) (lf 2617368583)) (lf 106114751783057) (lf 8855446076609772716176) (lf 134706483601589)) (node (lf 113811198697607) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3326211)) (node (lf 120956816408716) (lf 12953518256) (lf 15101296848) (lf 3359063)) (node (lf 10994736874783114616842) (lf 6241755211) (lf 68727060930605) (lf 3441021))) (node (node (node (lf 7305658333200028598407) (lf 133053390143546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32439284441139) (lf 1089990970819895442) (lf 66527500640313)) (node (lf 1812127763) (lf 1531963) (lf 53332555817037) (lf 3195173)) (node (lf 1417385) (lf 12027736546106405347334) (lf 1612345848116068390) (lf 3514795)) (node (lf 3288703019) (lf 12322848423588720623686) (lf 1974385) (lf 113259361976336))) (node (node (node (lf 11476787339) (lf 131955220676686) (lf 11476787339) (lf 11476787339)) (lf 133603213598867) (lf 14832803989) (lf 14020102025498824900700)) (node (lf 3691175955) (lf 35738222026781) (lf 139103053766813) (lf 3277107)) (node (lf 96218610196615) (lf 14564270279) (lf 13282196222757367775272) (lf 3457387)) (node (lf 34637770743847) (lf 53331750412361) (lf 132506990543024) (lf 1835104))) (node (node (node (lf 43433863536647) (lf 138553498501216) (lf 43433863536647) (lf 43433863536647)) (lf 1499191) (lf 6510288981) (lf 8658067569)) (node (lf 102814874558603) (lf 4228341807) (lf 6376087631) (lf 3547567)) (node (lf 11879653543) (lf 12175256455500821782538) (lf 1630362445917274154) (lf 3424627)) (node (lf 35737416622121) (lf 132505178595529) (lf 16309313715) (lf 131951865233436)))) (node (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 132504104607917) (lf 63228026200147) (lf 1135043461982863540)) (node (lf 26940249612303) (lf 35737953558569) (lf 121510733439179) (lf 3482023)) (node (lf 1261718) (lf 1679561) (lf 194620672491619) (lf 3490135)) (node (lf 129204361732267) (lf 5436448781) (lf 139104396091627) (lf 3383707))) (node (node (node (lf 109962438246537) (lf 119859653066816) (lf 109962438246537) (lf 109962438246537)) (lf 63225475784723) (lf 7852433491) (lf 13872528070709319761976)) (node (lf 5570256915) (lf 11584834534455804051482) (lf 68725718605901) (lf 3326245)) (node (lf 1368103) (lf 127007486173319) (lf 15504007335) (lf 3342691)) (node (lf 3288702989) (lf 114912858300615) (lf 62129722499121) (lf 128652524994576))) (node (node (node (lf 13624500363) (lf 123159932829786) (lf 13624500363) (lf 13624500363)) (lf 1482805) (lf 5973368903) (lf 139104664527069)) (node (lf 12282159239) (lf 68723570860061) (lf 123709890863261) (lf 3424567)) (node (lf 100617059360903) (lf 15638077641) (lf 132506789404841) (lf 3244397)) (node (lf 11142112670088899641358) (lf 53331750412305) (lf 64329148555347) (lf 1982578))) (node (node (node (lf 113809185431691) (lf 136354877866086) (lf 113809185431691) (lf 113809185431691)) (lf 31339772698647) (lf 8120901705) (lf 8658034785)) (node (lf 14698111115) (lf 35738222010417) (lf 53332555800609) (lf 3293509)) (node (lf 11879653513) (lf 129206509478091) (lf 130307900137643) (lf 3277173)) (node (lf 62125695688721) (lf 132505178595473) (lf 66528306159701) (lf 100067235512366)))) (node (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 7718199315) (lf 2039991)) (node (lf 97316511015053) (lf 66524816023593) (lf 120960977617098) (lf 3522823)) (node (lf 35736342732817) (lf 1630279) (lf 15705358563) (lf 3473755)) (node (lf 129205167055019) (lf 15906480331) (lf 139104127639725) (lf 3506559))) (node (node (node (lf 5033287691) (lf 131954281152576) (lf 5033287691) (lf 5033287691)) (lf 63225878437907) (lf 7852499029) (lf 16712016089)) (node (lf 12013756563) (lf 102816283967642) (lf 68725987057693) (lf 3244331)) (node (lf 30239724199943) (lf 1646665) (lf 66528037642343) (lf 3457383)) (node (lf 15906218155) (lf 936862535504150670) (lf 13577380161132188794928) (lf 138548129792016))) (node (node (node (lf 918828891648401546) (lf 133055537627226) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825639445) (lf 6376022039) (lf 16980476124)) (node (lf 50031738707987) (lf 68723839311901) (lf 8265136760400524181660) (lf 3391803)) (node (lf 1035923583082487942) (lf 8560262142083443769480) (lf 1117024664621465768) (lf 3375473)) (node (lf 97318524477583) (lf 62127843418129) (lf 1666395641519816786) (lf 100066027552796))) (node (node (node (lf 11745239183) (lf 136355146301546) (lf 11745239183) (lf 11745239183)) (lf 11437260579666835849238) (lf 136904298930377) (lf 8657838145)) (node (lf 8043618171440365453450) (lf 96718788228421268288241712) (lf 106390194929471084095537232) (lf 3162443)) (node (lf 1400875) (lf 129206509461643) (lf 1062978719843958954) (lf 3375481)) (node (lf 62126769446953) (lf 132506252353737) (lf 68727597867061) (lf 119858445107246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x223e3d981f71001 0x22460fb82010ff5 0x22443d381f50f59 0xf5427583ae9123) (w 0x22561aa831c9127 0x225e1e2834d0781 0x1ce244cc8910b81 0x226e37387398f2e)) (q (w 0x2276432853f10d9 0xf0244fc7970dcd 0x1a6c37648a187d6 0x228e3c187808ddb) (w 0x1e0c3b046e98dd2 0xba43fb47618f02 0x1e0c39448a585d6 0x18c23c0c781114f))) (q (q (w 0x8c00448a98a7e 0x19aa456c0bb1157 0x1dfa457c69d0f2a 0x1e5c39248b18f2e) (w 0x22d63cb87949167 0x141445bc66b0e4a 0x1c943cb86dc9173 0x21cc1f287b48dbb)) (q (w 0x1cfe34b873e9177 0x22d43bf48bd8a62 0x22fe454866b116b 0x127a369c8b10da5) (w 0xd5c2b148b186f6 0x230e1cd88949183 0x1e5c3af48c58786 0xfc418e48c78f2a)))) (q (q (q (w 0x1df43ab48c987d6 0x4b42c986b11197 0x164c46586f4919b 0x67c0f44593862a) (w 0x233e0a081d29197 0x1fba468c1f50609 0x19aa469c85d0966 0xb3c3f748d58f3e)) (q (w 0x236618f83c291af 0x7940f4816f02c1 0x237617787fa91b7 0x2262462c8c50789) (w 0x6240ea48998a7e 0xbac17387f891bf 0x238631785c08ff3 0x1b32471c24f0011))) (q (q (w 0xa6413d46cd8f0a 0x239e16882fe91cb 0x23a60f8854b0b79 0x196a475c26704a1) (w 0x1acc09648ed837e 0x131c42248ef8d16 0x172a478c8371072 0xdec3f648f38b2e)) (q (w 0x230a47ac7e70fca 0x128c286850f0882 0x165c2bd48f7894a 0x23ee0ce800891f3) (w 0x23f616182c50496 0x23fe3c5878d0e4d 0x462480c3f30a21 0x24440849038122))))) (q (q (q (q (w 0xb9c18147f78fee 0x241e397872c920b 0x242e28189098dd6 0xc3a384c7650e11) (w 0xffc288490d843a 0x1f2433f87ce921f 0x1c2e397870a9223 0x1a5436b49138d8e)) (q (w 0x1c663cb87188daf 0x1e3436f49158e4a 0x208433f88268dbf 0x2466339886e922f) (w 0x246e42b867f106d 0xc0a48ec7190f11 0x39c004490b9216 0x1be2490c0e5123f))) (q (q (w 0x248e35b83150d22 0x1344492c3ed0639 0x249e286851109aa 0x19aa494c4c51249) (w 0x134418e479b8f36 0x70c186492b89aa 0x1292497c65f125b 0x1b12498c4cd06ea)) (q (w 0x21c00449338d2e 0x24de1f3831c926b 0x3cc49cc0f70011 0x24f63c187129277) (w 0x1e72387c7970e1d 0x1b1633586c50eca 0x1a6c364493f83ae 0x1c1a4a0c1d70d93)))) (q (q (q (w 0x8141864943927a 0x251e266831c928b 0x1e2a4a4c70f0e49 0xa64436494b8f1a) (w 0x140a4a6c8151072 0x46234cc6990e5a 0x254607a894f810e 0x7924a9c2050269)) (q (w 0x1a2c36749558122 0xc52121c6b30486 0x1a4435b468b8de2 0x97c37c8691825a) (w 0xdf4252425f862a 0x1ade05e84a28d67 0x254a367c0850231 0x1abc09649538412))) (q (q (w 0x255e48483028d5f 0x224acc0f90239 0x257607a895b81e2 0x3d44afc0850239) (w 0x258e49a883492c3 0x2443fdc2f10ff5 0x1fda4b2c835101e 0x1fde4b282eb05d2)) (q (w 0xc224b2c0910239 0x8443ea49678422 0x25ae1be800892d3 0x224b6c5150fa1) (w 0x92c004496f848e 0x25ce28e857c92e3 0x1f124bac0f30011 0x1e5c38149778c3e)))))) (q (q (q (q (q (w 0x24aa4bcc7250e07 0x1e3438d497b87fe 0x14ba4bec7110e37 0x19f4421497f8e7a) (w 0x1a544bf49818cea 0x19d433d886c8d2b 0x20e433b884292ff 0x19fc33c886c9307)) (q (w 0xe7428749839306 0x261604883e70782 0x4d44c3c2170619 0xc2c15182a11313) (w 0x1f6c33787d49317 0x263e0ac81e8931b 0xf0c1e0833d00ae 0x106c42c49918112))) (q (q (w 0x1fd24cac8751327 0x1e524cbc2d1059e 0x227e3358303113e 0xb3c3f5499985be) (w 0x106c420499b9052 0xb7c440499d906e 0x14fc297499f8fda 0x268e28a88669343)) (q (w 0x2244d2c19d03c9 0x17341ab8560934f 0x1cbc3cf49a98b9e 0x21a433b88848f3f) (w 0xd6c2e8497f92fe 0x1a5c3b149ab86aa 0x1d8e23a880a8d2f 0x1fa443784b910ad)))) (q (q (q (w 0x26be1d185ac935b 0x26c618c831b081d 0xaac15681750619 0x1d22155c26d0c7a) (w 0x1d8431b47498f2e 0x26ce27487ce8ec3 0xab24dac3370785 0xc124dbc12f0266)) (q (w 0x2fc12949b983e6 0x1dba4ddc2c1058a 0xe6c1c449bd8f06 0x27061e189bf878a) (w 0x16aa3cbc7970ed5 0x270e2e885cd0746 0x15842e849c582fa 0x16ac18b83a3138f))) (q (q (w 0x272e4e289c99352 0x128c254839d070d 0x273e12582c2939b 0x2746409814110b1) (w 0x18da49ac08d1269 0x99c16149d38efe 0x275e0de813493ab 0x4d24ecc0cd0235)) (q (w 0x1e1434049db82ea 0x4b400086ad13bb 0x27860c1818b13bf 0x278e41180810f55) (w 0x3e44ae80790f61 0x279e3c6876c93cb 0x9f24f4c0910f85 0x1dfc36a863508b6))))) (q (q (q (q (w 0x1dac3b6869d0d26 0x18d222dc6690cca 0x117c22a827d0da6 0x19a4332845b0bc6) (w 0x116e0c481d888ab 0x117e3b6878d0e75 0x1a4e43f82991079 0x4dc34ec22d051d)) (q (w 0x1cee06a81168da7 0x27ae004876b81e6 0x1a0634186810001 0x1894341c34d0679) (w 0xdf406c83c50782 0x224f6c003000e 0x27c606b89ef81aa 0x4724f9c0eb0231))) (q (q (w 0xac1e149ed93da 0x3cc35b811c93eb 0x27de07b89ec8d6f 0xf024fcc5f50bc5) (w 0x6aa341c3c50d06 0x1e3436149fb837a 0x7a44fd81e693fb 0x27fe14c87d893f7)) (q (w 0x202e41881891015 0x128a500c1890f8d 0xfbc18e4a0381f2 0x281e05c8008940b) (w 0x194a34dc69b0dc1 0x33408b46e18bea 0x282e05e81169413 0xf14506c02b0235)))) (q (q (q (w 0x5042984a0f811a 0x284e046811a9423 0x285602980550b05 0xf1250bc5850af9) (w 0xd5c2034a1986f6 0x160a50dc5cd0b9e 0x115250ec04f00a2 0xa6418244558bea)) (q (w 0xf940fb85c0943f 0x288e2cb857c9443 0x79a512c5f30cb1 0x67c0f24a27805a) (w 0x28ae2f9865c9453 0x19623b0c7610b81 0x187c4364a2d8b2e 0x22c0044a2f902a))) (q (q (w 0x14c02781189463 0x186c2904a33834a 0x18942904a358c3a 0x132c4a34a378c46) (w 0x2251cc49f128f 0x112430c4a3b8056 0x28fe29e835e947b 0x28923b6c9fd0ed9)) (q (w 0x1d3a512c5df0b0a 0x5bc0f24a418eca 0x5bc01481609487 0x7a2522c1e503d2) (w 0x29264fd8a4780a6 0x15ba525c23b056d 0x1e343a54a4d8312 0xf0a528c6d5149f))))))) (q (q (q (q (q (q (w 0x9a41294a5387de 0x295e2e385a894ab 0x15ac3b787830e99 0x1a6c15a476f8bbe) (w 0x296e2aa85ca94b3 0x15aa3a5c9fd0e95 0x113432f49fd8b0a 0x1bc43c2870c94bb)) (q (w 0x1bfe3c286fe8e1b 0x24a252fc5f510a9 0x143428889298986 0x298e1f9850a94c3) (w 0x299640381f30f71 0x2992533c1c703ea 0x161c32a4a659122 0x29ae2c385be94d3))) (q (q (w 0xc7239ec7830e79 0xb5c3f14783898a 0x29be223831c94db 0x258a538c0910781) (w 0x8aa4b1c835011a 0x5e42b04a738266 0xc7253ac5cb0b9e 0x11fc18e4a778892)) (q (w 0x29ee1a7831c94f3 0x278253ec1891041 0x130c3c14a7f865a 0x8a409782269503) (w 0x20ec28a883c844f 0x2896512856a8453 0x15ba541c1a103d1 0xfb449b4a859482)))) (q (q (q (w 0x24b649689ae926f 0xc324d7c0910789 0x2a1e0988133044a 0xc5400089dd0de1) (w 0x2776475830a8de3 0x2a26117823913bd 0xc2c545c1750559 0xffc18e4a8d861a)) (q (w 0x2a460398118951f 0x2a4e28883a10a19 0x2a5618b831b0906 0x46a54bc4ed0f99) (w 0x2a6e08c8a998172 0x1f2a54ec4010639 0x9341644a9f89e2 0x248e491812c9543))) (q (q (w 0x2a8e28783550a19 0x1f42552c4490cb1 0x2aa63e18aa78282 0x2112555c0bd01b1) (w 0xcea556c6710cfe 0x255c2804aaf869e 0x138418d84e292af 0x138e1f2850489c3)) (q (w 0x22558c72f0ecd 0xef2559c04d004a 0x131c32e4ab586f6 0x90e121812c956f) (w 0x143a55cc2a112a5 0x22d431a4abb87f6 0x2af62fa88b58cd6 0x1e6245bc8b70a01))))) (q (q (q (q (w 0x19ac2478abf8e36 0x139c33884b11583 0xd8c1b486f09587 0x127c02a838686c7) (w 0xe9c2d54ac58946 0x2b2607c82c2958f 0x2b2e2b882b30bc9 0x2b3629e85f30c61)) (q (w 0x3e425485790591 0x2b4610e85cc959f 0xd2569c5870ad5 0x5ec1a9c02106a6) (w 0x2b562a985d082f7 0x2b5e20e84130de1 0x2b660f5853d0ba1 0x2a3a53cc47d14f1))) (q (q (w 0x70c5634a8f87f2 0x1c7a56dc5d10b96 0x15c4247874f0eca 0x1d9613482c08e9f) (w 0x124a56ec0e50011 0x290c0f44adf8962 0x15402683c09487 0x124448a850095c3)) (q (w 0x2b962ce857a95c7 0x2ac43964ae786ee 0x15041f085ba8e5b 0x14144bc83ae8a83) (w 0x2ac62cd813492f3 0x1402574c2a90269 0x1412389c713114e 0x1e7c38b48a7879e)))) (q (q (q (w 0x1e64335479f8cd6 0x2bb60df81a495d7 0x22da577c4bf116d 0x1e343cc4af18962) (w 0x193c3c5c66b0f16 0x1be637c83148f33 0xf12579c7890ca1 0x6fc2c14af5810e)) (q (w 0x22cc27f4af78b5a 0x1cbc38b47958f2a 0x22ce34d87a08e2f 0x1b6a15dc66b0576) (w 0x9f43d086db8dde 0x9c1de4af98cd6 0xb5c15b4afb8782 0x47401583c495fb))) (q (q (w 0x2c06148830e95ff 0x8742e8817d061d 0x2c0e1f98afa82fb 0x2c161de8afb0679) (w 0x140a583c3d50b7d 0x9843024915922a 0x231e463866a9613 0xc52585c53f0a55)) (q (w 0x182432c46f58dea 0x2c3e1bb8b04961b 0x127a588c31d126e 0xdca589c379098a) (w 0x1bdc18a4b15807e 0x2c5e0dc85928def 0x154258cc7790c05 0x2c6e295853102ce)))))) (q (q (q (q (q (w 0x29d23cac7950cd5 0x104c1b14b1d87f2 0x1c3418a441d883a 0x1c8639787208e1b) (w 0x19aa58fc0fd0951 0x14f429548b39166 0x2c8e26586589643 0x15f42bd80570709)) (q (w 0x22ce45982b6964b 0x2c9e30584d10cb1 0x1242594c2170269 0x144255fc66b157e) (w 0x22c2595c50f088e 0x3a41614b2d8986 0x2cc64958658965f 0x224a599c327075d))) (q (q (w 0x2ec0044893864e 0x2cde2a985ca966b 0x2ce608b804d0235 0x22a2532c2f314c9) (w 0x21454148a98cea 0x2b7e2738ade9507 0x239a474c67511d1 0xba447248e785ce)) (q (w 0x27de04389f691cb 0x255a271c67b09c5 0x13ac4bc49578cfe 0x2bc62738af092f3) (w 0x2662571c4e715c5 0x1a3400049998ce6 0x1a3e34780008d1b 0x2342c6850001)))) (q (q (q (w 0x1a2400046878d0e 0x6634f80188003 0x4b2344c6ad0259 0x1ad4096469f8d62) (w 0x9963688264825b 0x19aa18ac6f30629 0x1e7433546ad8f42 0x9963c682648cd7)) (q (w 0x62353c72f0d4d 0x1e1439840198dde 0x1ad63c286fa8d63 0x1a92351c7850d45) (w 0x1e1435c46a58f0a 0x1af63c286bc8d73 0x1a12368c7870ee9 0x1e1c35746858f0e))) (q (q (w 0xc563c383148d5f 0x1a7a343c77d0d0d 0x1df437a469f8efa 0x1bce3ae87328ddf) (w 0x237ac75d0e85 0x1c8c34640018eba 0x1bde39186f68d1b 0x295a347c6e50d1d)) (q (w 0x19cc47346e58746 0x1c8e33a88988df7 0x2bc2397c0031321 0x11c437b47318ce2) (w 0xfec391473388ee 0xd9c5994743878e 0x1c1638d87048ebb 0x16ac0e1812f138d))))) (q (q (q (q (w 0x1df606e8afc8eeb 0x18ca141c28311d5 0x1dfc2de865105ee 0x2bac45786971296) (w 0xb3c18047858cd6 0x1e361d385ce8f0f 0x1e762a285471245 0x6a23d0c02301b1)) (q (w 0x304161489980a6 0x264645786e691cf 0x4d24e3c8c70b7d 0xdd45824a57843a) (w 0x2bf64a183b495e3 0xe22599c5a314e9 0x2cee1e183bd00a2 0x172c2e881c30b55))) (q (q (w 0x2cf616e86908b57 0x1cda59fc71b15d5 0x135c55d4b418d1e 0x2d1602781a89687) (w 0x18da5a3c9910609 0x7ac29e83050dd2 0x3fa5a4c5cf0b96 0x6144914b4b800a)) (q (w 0x271e2c389c6969b 0x2d3e06d84110945 0x1c1a5a8c1eb0619 0xcac1d94707937a) (w 0x10841b1406980d2 0x1086382848e8657 0xc2a48ec91d0921 0x1c843b34b538522)))) (q (q (q (w 0x2ba61538ae88ecf 0xb5c06e891d0ca5 0xc19e83c2923b 0x2d5e1c48b5580a2) (w 0x176c2484b59960a 0x4d22edc6530efa 0x35449a4b5b842a 0x2d76222865c926b)) (q (w 0xd8a5afcaf70af5 0x1d125b0c3290642 0x1a3c3a347458dee 0x2d962cb8b2496c7) (w 0x1d662c886f70eb1 0x1d042a64b678376 0x2d0428b4b698d5e 0x15ac520871496d7))) (q (q (w 0xd9c193851508c6 0x1e408d4b6d8836 0x2b8457d800896df 0xf1c2874b71893a) (w 0x247625c891c96e7 0x163e2c7858d1245 0x18b418781eb0b81 0x1d7c3bf86370522)) (q (w 0x16ea5bac77f0c62 0x161c2dd4b77918e 0x2dee308865c96f3 0x2d7a5bec6110cb1) (w 0x3742ed4b7f86f6 0x26f438e45db8972 0x2e0e29e85ca9703 0x2b025c2c39d0af5)))))))) (q (q (q (q (q (q (q (w 0xf543ca4ac186ce 0x136c26e831c970f 0x1d6a5c5c65f1713 0x111c5524b8d8d22) (w 0x2e3e2c3864e954b 0xc322c8c7570b21 0x145c2f04b918442 0xd441a685ca9727)) (q (w 0x173c1ab85cc972b 0x2e6628e857a972f 0x2c263188b090c6d 0x2e6e1c9838f075d) (w 0xebc01f800d0d1d 0x2cc2114b9d8766 0xe1a211c46308d2 0xcd40044b9f873e))) (q (q (w 0x2e8e05e80089743 0x15ea5d2c7350a2d 0xeba5d3c59906f2 0x2c5a58ac3b3162a) (w 0x14fc2dd85c10732 0xe641c7856a962f 0x2eae34887469753 0x194c47fc8ff0a01)) (q (w 0x2e3e2fa8b8e975b 0x14aa5d7c3810949 0xf1c2e54b839706 0xd541ad88f29763) (w 0x2ed637383049767 0x2ede0d180ef0589 0x2ee625280c10859 0xc6c26283791626)))) (q (q (q (w 0x2ef6547850e9777 0x2efe0ff829f0df5 0x2f0616889911209 0x118a5e1c5850ba5) (w 0x30c4734bc5864e 0x7fc17f48e7885a 0x17fc2fe858f053e 0x16ea5e3c6550ca6)) (q (w 0x2f2e1e58bc98b1a 0x2f3618b85550b55 0x12925e7cbb3121d 0x1c0608bd1870e) (w 0x22d25e9cac5085a 0x8c5d14bd59456 0x1a7c35f818e97af 0x1a2a0d7c1af031f))) (q (q (w 0x235235fcb150dfe 0x19408c46998d32 0x2f662d18658962b 0x129420883611449) (w 0x156418e4a258946 0x111c1d0889497b7 0x2f762cc85ca912b 0xc025dccbb9093d)) (q (w 0x3b42514bdf85a2 0x2f8e168890497c3 0x197a572c37915c9 0x184c32e4be58b3e) (w 0x2fa607d800897cf 0x2fae3cd89bd0bbd 0x88a4e7c9cf0011 0x2a3c4794bed837a))))) (q (q (q (q (w 0xcae20b832a97df 0x174220bc2450269 0x33c1b14bf1878e 0x106c5e24bf38642) (w 0x2f765478bdc978b 0x174a3cfc79f1789 0xe8418e4bf58432 0x2fe612682c297ef)) (q (w 0x196a5bcc3d516f1 0x168c5864bfb8b4a 0x2ff62128947063a 0x176a5ffc6b10d11) (w 0x20408c45db85ae 0xef41a78b049803 0x301622088b09807 0x80e10186af0d95))) (q (q (w 0xdc634586ff06e1 0x177c2f2825b0c0d 0x1bfe308831c8d97 0x301e22684451161) (w 0xc72604cb7b0639 0xdc25bec94716fa 0x1cb42df43718086 0x118c00a832e9817)) (q (w 0x13c1e0432f88ce 0x30162238c04981b 0x22c425280c116e1 0x1e0428048b186f6) (w 0x2dc618c84de8f03 0x303e0fd81ff0d21 0x30462a3813d0a59 0x2c62609c02502b9)))) (q (q (q (w 0xe745374b198dee 0x98c21d8b18982b 0x30661bf83c0982f 0x305e32a8c170c9d) (w 0x172a450c3771141 0xfa45024c1b873e 0x2c3e18b8b0e940b 0x165c5d98aa50639)) (q (w 0x29d41cf8774983b 0x2b462ab8ad08eeb 0x141260fc6f70ef1 0x109c2514c2188ea) (w 0x30960c685709847 0x1dca214c42917c1 0x168c32f4be18e2e 0x30a60c689de984f))) (q (q (w 0x16a2615c16f02b9 0x16e41824c2d8636 0x228c37385050c6e 0x23543cd88af120e) (w 0x138c39685c0985f 0xccc1e14c3187ca 0x30d620d84669867 0x118a61bc0e50229)) (q (w 0x14fc2e04c398836 0x123c4be846a9877 0x30fe1a78b3a987b 0xc5c1a78bb31675) (w 0x143c23f892a9883 0x10843ae4c438a22 0x183432e442186ce 0x311e306865a988b)))))) (q (q (q (q (q (w 0xae252bc21714ad 0xe9c2e54c498d36 0x16945744c4b863a 0x313e2208ac4989b) (w 0xf9c53c4c51863a 0x3156346877898a7 0x172a62bc4c714c5 0x31662d186590c86)) (q (w 0x196a62dc26d0615 0x302c2714c5d8386 0xd844494c0b87ca 0x1064138824098bf) (w 0x1b3428b85df0bc2 0x163c34886890e6e 0x9c6040811a8483 0x1b361ad81790ac5))) (q (q (w 0x31862ff85fd0b1d 0xb5c2a585490481 0x18c445482e305c2 0x194c5c7864f0c6a) (w 0x1c943cb86670bea 0x1ca445187271296 0xb8606e84908483 0xb8e34486bd0321)) (q (w 0x6dc1cb843d04bd 0x41e084810702d2 0x42616f84bf12ad 0x79a0dbc19f0591) (w 0xfac1c4425f841e 0x152c2c74397878a 0x68c164443d8a92 0x1e5e00a868c8e4f)))) (q (q (q (w 0x255e14e82db0601 0x318e0f681ef0d11 0x319626b84d30639 0x319e0f681ef0259) (w 0x197a634c0f90951 0x77c6154c6b89a2 0x12cc5714c2b804a 0x31be03d81e698db)) (q (w 0x792638c5c903cd 0x14d46384c73840e 0x31c604483c48a6b 0x1e0a63ac4410855) (w 0x30424f4783888e 0x2f7453c4c77894a 0x2441e14c7988fa 0x147c2f8862698f7))) (q (q (w 0x26fe4df8c7a98fb 0x2f124bcc3d712f1 0x118a57ec32715fa 0xb024bec49512fa) (w 0x11242414c7f8492 0x15f41cf83849903 0xc642424c838b06 0x307c58444818902)) (q (w 0x2c261fa850e890b 0xb0a642c2150619 0xe7453d4c87849e 0xd4a53dc3c10786) (w 0xd4e05180a702ee 0x197a644c53902c1 0xac06c4c8b8386 0x323e0b98160991b))))) (q (q (q (q (w 0x14765cc851d15ed 0xb0257bc15103c5 0xc725ccc2c5017e 0x7a2498c9310662) (w 0x1cfc5c14c91826e 0x324e4a384a29707 0x177a64ac3ef0779 0x81c4d4445f88be)) (q (w 0x1b240ea4c97825e 0x326e569886e9933 0x12a4252844317ed 0x32760df813497ef) (w 0x146a64fc1b113bd 0xfdc3d94b419682 0x32860fa81f310d2 0x2bb62c18aed0af5))) (q (q (w 0x14c2651c74b0add 0xd345fb4ca5863e 0x4625fbc3c50782 0x4ec4ef4ca781ee) (w 0x1cb4283413b8286 0x7dc3d5450794d6 0x32a611d85e28e5b 0x32ae1b085850b01)) (q (w 0x1c603886870d41 0x14b2343c6bd0d11 0xe8420746a18a7a 0x1af64f385e2881f) (w 0x9ea656c6c903a5 0x85c1844caf8476 0x7cc16883029963 0x3cc05e811c9967)))) (q (q (q (w 0x3ac26784a4996b 0xc00380d8996f 0x10b422184a49973 0x8ec22a4b1f963e) (w 0x32ee221842c88ab 0x294a65ec14110c9 0xd441e143338666 0x324a2d5c3ef0b56)) (q (w 0x294e18c84cb16ba 0xbb411782d30569 0x32fe04689b496bb 0x29ea60acc150a1d) (w 0x2c24660c5111656 0x330e0408b0987ea 0x143a662c3311255 0x26cc2868cc798a6))) (q (q (w 0x332e28a885a9993 0xcf2666c3510679 0x14542f04ccf869e 0x334e2ac85ca99a3) (w 0x33562be839f0b05 0xba66bc3270765 0xf642e043398672 0x1b1636281d899b3)) (q (w 0x1fee45287fb101d 0x2052452c141127d 0xbc43e2493f997a 0x336e16f87e8997b) (w 0x1f6a66ec0e9022d 0x33863e68cdf8962 0x1ab2671c4bf0a01 0x33961688a5994b2))))))) (q (q (q (q (q (q (w 0x199c25989150925 0x1a3436049158cd2 0x339e045811a8d83 0x2ace0f28ab303c5) (w 0x2aca674c0f50589 0x64c675c2c51732 0x1264221842e99db 0x196c226861899df)) (q (w 0x33ce0c9813499e3 0x24561b383d71229 0x18d2518c0851461 0x2440af47818f02) (w 0x12a20afc11b1426 0x237441040c38186 0x33d6193883a91bb 0x5c40f14cf78c42))) (q (q (w 0x33c45f24cf982ea 0x110c2154cf18b3e 0x297652e861899f7 0x33f60f4819713f5) (w 0xb0267fc5a5192d 0x297430b4d0184ce 0xf5c1f2884e94bb 0x12c425987f49a07)) (q (w 0x1f8448a88249a0b 0x245641588230f56 0x341e06d80f501ee 0x36c07880f31229) (w 0x209a48acd070012 0xa8409a4d0792ba 0x342e17787c29a13 0x2372636c66718d9)))) (q (q (q (w 0x2a3c2e847f98ff2 0x209c25987e091bb 0x343e17687c49a1b 0x582688c7030761) (w 0x7940f1808b02e2 0x34561b383ae9a27 0x6aa68bca490231 0xbac3e44d1980a6)) (q (w 0xb1268ec7c31a37 0xa8c6844d1f81f2 0x32f665e87c29a43 0x34143f384bf10c5) (w 0x214c1eb87bc9a0b 0x297e52f88509a47 0x17e4692c79d10f1 0x17d43dd4d278bea))) (q (q (w 0x199c3c04d298f7e 0x13c16247818cd2 0xb22695c0f50232 0x22b41614d2d84a6) (w 0x182432d48ad8232 0x34be0ba89d68c13 0x205a389c7131869 0xe940304d318a2a)) (q (w 0x22b2699c0a10152 0x1ac3d448ad9a56 0x124c3b385be9a6b 0x1f2c1b3858707b2) (w 0x7a40cf89bf0fa6 0x7ac10789690f46 0xac01484b9061a 0x1f343e487c10fb6))))) (q (q (q (q (w 0x46408d80db01f2 0x22c00186690cce 0x16a23b3c2e9197a 0x196c0cf8d37874e) (w 0x254c1368d010cba 0xc341858211040a 0xba43b387c91a73 0x4623b3c7c5197a)) (q (w 0x91c15f4d3b81ea 0x81410481351a7b 0x3c469fc30d03ba 0x350e59a81169a83) (w 0x32f40428d410011 0x1d9c3e282e90f92 0x351607881189a83 0x35043b38d3b0011))) (q (q (w 0x223b3cd411a8a 0x46404580851a7e 0x1f1417487c901d2 0x17a3b3c767197a) (w 0xea6085810d0752 0x31f265ec19f1905 0xaac1854d3f8c42 0x1c50589cc9a83)) (q (w 0xc5c18c84e49a8f 0x352e0ee830c9a93 0x2a8a4d6cd051359 0xaa41874d499a92) (w 0x196c69b865c9a9b 0x17c424c8cfa9a6f 0x353e0ad81e699f7 0x2a72637c14f18dd)))) (q (q (q (w 0xa40f343fb87f6 0x81c09a4d518046 0x137a6aac20d1aa7 0x2e241d0892b128e) (w 0xc5c2064d57889a 0xf54281440b8816 0x79c02781aa881b 0x5c40978cf9009f)) (q (w 0x14fc2de4cf982ea 0xeba6adc1f51ab3 0x2f326aec4631286 0x197a5e6c319151e) (w 0x15642e94d5f8b2e 0x196c6ab865e9ac3 0x154e2a985cc9aaf 0x142a6b1c6130cb5))) (q (q (w 0x165c32d4d65951e 0x35a630986589acf 0xc726b5c3670925 0x117c2954d6d8806) (w 0x19bc2c38b7688bf 0x35be1ad856296ef 0x75a6b8c1890ad9 0x12ac32f4d739226)) (q (w 0x35de3bd86049aeb 0xf026bccc770011 0x20e26bdc3f50106 0x19aa48ccaad1232) (w 0x30f245ec515117a 0x1d8c4004aad8836 0x106c38282e08ec7 0x12ac3e687c10766)))))) (q (q (q (q (q (w 0x3cc0728327078e 0x243e585110a1a 0x2443e887d70f9e 0x11d402680650116) (w 0x45c08d86250c46 0x1f0c23687c50fb2 0x345a382c2ef05da 0xa340048a83010a)) (q (w 0x1f1438280d501ae 0xbb43e18669055e 0xbb6176897705de 0x1f3a177c9f10235) (w 0xc3a382c7d908ea 0xc6c20449778546 0xb9c3e44d7d8632 0x13442d486629aff))) (q (q (w 0x11d44214d818636 0x2f842f24d838c3e 0x79a5f0c41b186a 0x16aa6c2c17902e6) (w 0xe2444b45ab862e 0x156c4e14d87862e 0x269604289a49b13 0x23da6c5c95d0239)) (q (w 0x185418e4d8d8992 0xb3c091890a9b1f 0x1b960e186e49217 0x1f12677c0c119dd) (w 0xb46444d9185d2 0x2c8e3058b229913 0x29aa5f1c67317c5 0x3543e24a6b8cde)))) (q (q (q (w 0x36561f78cd29b27 0x29a2370c66d0dc1 0x13b461a4a698cde 0x1d76277875c986b) (w 0x31025e2c4ef1789 0x19b44ab4c4186aa 0x103633d840c92af 0x356a678c13319e1)) (q (w 0x19ec5bc4d5b8cea 0x1e7e277879e96f3 0x29ea659c2eb1965 0x48c0844a7b888e) (w 0x351e0798d468213 0x22fa6c4c12f1b11 0x19b455e48bf8cea 0x2bc618b8af0957b))) (q (q (w 0x25f25c3c67b170d 0x19ec605497d89da 0x30f62768c3c9817 0x33925e0c2e71781) (w 0x19bc2834ce585ce 0x35762788d5c8a0f 0x2dd2693c5f71a4d 0x19b43c24b758cea)) (q (w 0x2d2633c8b488f0b 0x2f2a2a0c67b0a81 0x13b461c4bcb8cde 0x1036275840c9873) (w 0x32ca5c7c675171d 0x13ac5c34cb38ce6 0x2b062778ac0970f 0x108257ec4f115f9))))) (q (q (q (q (w 0x2444df442189e2 0x2f063398bc0937f 0x2ab2672c67319c9 0x13c45b64aad89da) (w 0x2c5e33a8b1696db 0x16a26cbc2cf113d 0x1ac1d94d99837e 0x366e274832707ae)) (q (w 0x367602a849b0711 0x46a6bdc37b1af5 0x106c6364d9f8052 0x31c07283a898db) (w 0x12ac25140c7800e 0x368628a852c8753 0x2fda5a5c0031695 0xf5c3df4bf786f6))) (q (q (w 0xf5c3f24da390aa 0x6fc0d54da58f4a 0x4726d3c57700ae 0xc9c2974da9851a) (w 0x36b61cd83849b57 0x21e26d7c36715f9 0x1cea6d8c855064e 0x361c19e4db381ca)) (q (w 0x1a0a6dbc9bf1b6b 0x14c5594db980ae 0x36f61868d7e9b77 0x36fe43c853f1119) (w 0x14426e0c0e70231 0x29be54a850f14de 0x6926e1c3c71161 0x6962be857b00ae)))) (q (q (q (w 0xcca2a7cbab0a9d 0x1fc08d4dc5811a 0x1ecc1ec88489b8f 0x4641468a469b93) (w 0x342c68780850236 0x2fc150828e948f 0x2406a873b026a 0x343c177808b03be)) (q (w 0x342c1048205148e 0x106c4be42ef9b7a 0x372e06b811a92fb 0x373e5188dcd8012) (w 0x36c079897d106d 0x29c44b2831f06c2 0x1eb41ec883518f6 0x21046e780d51b8e))) (q (q (w 0xbb43118a4705de 0xf1c6858d0f05ce 0x25f604789f485df 0x291e2be8cd50b59) (w 0x335608d828d1a2d 0x21fa68bcd471461 0x226e7c8710a7e 0x335406a80d7142a)) (q (w 0x335651b811b0232 0x35439d80bf051d 0xabc66a8a3103be 0x77e6858dbd1a1e) (w 0x7ac17686670ec1 0x20ea176c2ef1b7a 0x14fc17642ef9572 0x18940ef82ef0522))))))))) (q (q (q (q (q (q (q (q (w 0xb9c6878dbd1a16 0x210c1028d0885db 0x187c0ef817505da 0x342c6de8d0f05ce) (w 0xc1bf868283bf 0xbb606a811c85cf 0x215a177c5871815 0xd9c24a4761986a)) (q (w 0x33561b385709817 0x36f468589691afd 0x25a63e381df83be 0x34262e783b90af5) (w 0x197a685c0b90585 0x29745fd4d0f8b4a 0x17d44414d7f8b4a 0x12e44304dbd910e))) (q (q (w 0x23bc3714dd18fe6 0x23c51383c48dc7 0x374e29f8632944f 0x30e07d80c30585) (w 0xa3a6eac19f19d5 0x7926ebc22502a6 0x91415f4dd98426 0x93612682c09bb7)) (q (w 0x29aa6eeca5d0cb5 0x30b430c4ddf87b2 0x376a616cd371bba 0x70c6ee40ef81de) (w 0x70c2be4ddb985a 0x10441d44de1948e 0x19b43c586e09bc7 0x2bde1048af68f17)))) (q (q (q (w 0x9f26f2c0fb1565 0x1c2c1da4de78476 0x1d9c3e34de991aa 0xc2c3e44deb83be) (w 0x17d431a829113fe 0x189431087c50fae 0x1f526f6c7d90cda 0x37b43e8853f15b6)) (q (w 0xd3c27887cb156a 0x18a4284846d0f06 0x25023c1c53d0c92 0x16f43e287690282) (w 0x14fc2c3873b03ee 0x1f0c3ea80090f46 0xdf4032808d0102 0xf0c63d8adb0936))) (q (q (w 0x19b432487d11806 0x1f2c55a87d30cd2 0x18843eb494189e2 0x2a5a6f7cb8f1bdb) (w 0xf1c4d985110f06 0x1e0e33685bd0b7e 0x2a4187817b0785 0x1e8c3e4808107ea)) (q (w 0x1e0c0f581f703ea 0x1e443c786971146 0x161c4d984ab1bde 0x37c64948a9682f7) (w 0x5fc2b7836114e2 0x2443c181eb03ca 0x1f0c3a486971146 0x5ec3c487910f1e))))) (q (q (q (q (w 0x161c4d984ab1bde 0x37c44d9417b8fa6 0x5ec30e87d88f07 0xcc455a8bcd0faa) (w 0x1314263831d0fb6 0x26cc3c18a970986 0xcc628889b282f7 0xd3c1ad89410fb1)) (q (w 0xc740bd833114f2 0x131c3ed84c50986 0x26cc6f88a971366 0x64c5cc417b953e) (w 0x212c0a088108663 0x62465188de8f07 0x15ac3a581d68f23 0x20a428a82f10282))) (q (q (w 0x1e423a5c82f101a 0x1d2e3a5879183be 0x74a4a0c2c50f8d 0x20923b6c5e10eda) (w 0x20ac41788291b5e 0x36be3a285509947 0x37be424836710ad 0xc2a6f8c21d1a99)) (q (w 0xc2c31e865b189a 0x35c4528827a989b 0x8ec17885150282 0xe4421b874494a3) (w 0x17841a2816b0aa2 0x14b429885710bca 0x14540c48a5103a6 0x1b64520873f1266)))) (q (q (q (w 0x8ec13d86d513ce 0x78a36ac2f10282 0x206236cc13702fe 0x1e8a3a2c80d0312) (w 0x19dc45c41218242 0x32be0ef8cae94a3 0x946f9c1ab03c9 0x244c1d84df58006)) (q (w 0xd842b7491383aa 0x3743e04df78b0a 0x32b665686ac9bf3 0x37ee40e814110ed) (w 0x19aa6fec3f70ba1 0x327a6ffc1df0cde 0x327e0eb81d3007a 0x45a459c1df1165))) (q (q (w 0x7d41814e018046 0x381611c82809c07 0x381e0b282610259 0x246648c86131305) (w 0x21c2654c41b1951 0xecc1d8832706ce 0x299c448883e9c13 0x299e0a088709123)) (q (w 0x382e0eb88df1032 0x383644086fb1079 0x383e33e86791109 0xc325a3c299168d) (w 0x1fc6ec4e11841e 0x24dc0468c329c27 0x19bc1ec89c69867 0x385e52187c29c2b)))))) (q (q (q (q (q (w 0x19420a7c14f03cd 0x12ec37b4e198372 0x2cf616d8b3c9c37 0x2f22456c8ad022d) (w 0x303c3bd4bc987b6 0x387e01e81909c3b 0x388625e84bb0df1 0x38761308e1d0c05)) (q (w 0x75a2c1c3810b05 0x229a70fc1d31c3e 0x12f470d48a788f6 0x388e0b6854e9c37) (w 0x74c0ea800f0295 0x52600981488297 0x389614d82950d21 0x1942713c7051169))) (q (q (w 0x22b2714c5bd0c5a 0x1ae40a54e2b81d2 0x504296414b8d12 0x38be03e89b49c5b) (w 0x164a718c07f0231 0x6840f245938732 0x38d6520856c9c67 0x2a4271bc4b10a05)) (q (w 0x1c1445b4e3981ce 0x38f61be83c09c77 0x164271fc37b1605 0x38d46ff45918d3e) (w 0x3124356469f8b0e 0x39061fa85109893 0xfea721c20d0269 0x3916288850d09a6)))) (q (q (q (w 0x391e53a83510b95 0x124a724c20119b1 0x362725c6550ace 0x386c0964e4d8172) (w 0x19bc1f28e369c9f 0x35d62c28d749c6f 0xb82728c1df115d 0x10dc3034e538966)) (q (w 0x395e35c86889cab 0x39665de847d0a19 0x44a713c9b31c4d 0x77c52541138896) (w 0x2e465c80fe9497 0x225c20783c09cb7 0x225e33a8dd2881f 0x14b429883450aa1))) (q (q (w 0x26ac1d3831c9ba7 0x17cc5c94e5d8b9e 0x397e09c89de9727 0x39865958e5d0a1d) (w 0x131453c4e638442 0x4fc09c8a889ccb 0x13fa733c181030e 0xa9c1854e6988f6)) (q (w 0x194a736c1351cd7 0x62452c4e6f8962 0x5f409a4a5983be 0x39c653c890e82fb) (w 0x24dc739ca790a21 0x29e273ac4d309ae 0x135e287851109ae 0x39861f98e611201))))) (q (q (q (q (w 0x179273bc6111409 0x145c72ac5e11caa 0x1a2434886b10ef6 0x145c2fc85e09cf3) (w 0x74a73dc735025a 0x182c32e4e7d8302 0x3a062cb85ce9cff 0x3a0e054835d1255)) (q (w 0x2a22742c4050a1d 0x3972743c06f00da 0x30467d4e89888e 0x24ac2864cfb8be2) (w 0x3a360c4814a9d17 0x1602747ce1b18cd 0x2f6a748c1bd0386 0x169e2e785d10b4e))) (q (q (w 0x169c5edc3fd1ad9 0x35b60c482b48b4f 0x45c08c807313e1 0xc8c1e783ae9d27) (w 0xc8e38086f906e6 0x196a1b9c5150d3d 0x3a5609a869f84da 0x355a74bc5150bc9)) (q (w 0xec274cc5cf172e 0x100c52d4e9b80d6 0x18dc21d86049d3b 0x2e342ca443b8c66) (w 0x3a7e1c88594971b 0x3a862aa84030ba1 0x3952751c361077d 0x19408d4ea58ef6)))) (q (q (q (w 0x3aa60ef88df1d4f 0x3aa25c5ce9d1715 0x293c2b84ea98d92 0x1e72755c51515d6) (w 0x374a756c43f0726 0x2f02757c6910e8e 0x39742884eb183ea 0xc7272ec50f1656)) (q (w 0xd9c526455d8aba 0x3ace200892a949b 0x218275ac0db11ed 0x214a75bc88d0962) (w 0x1404281847507ae 0x3aee04781e69d73 0x73475ec1e70f85 0x7360f58065026e))) (q (q (w 0xc126a7c08f1a9d 0x3b0614b8ebf83fa 0x221a172c6e305c9 0x22452146e387ca) (w 0x3b1616f87e49d87 0x7a2763c3271421 0x11d43de4ec9811e 0x308275cceb90a02)) (q (w 0x3082765c7f31b4a 0x3b2c25f888d1b46 0xf543dc4c219d72 0x1ed2681cd030f5e) (w 0x11d44424ecd87ae 0x3b3e281850107ca 0x211a768c66f10d1 0x87c2e84ed387ae))))))) (q (q (q (q (q (q (w 0x1f1276ac3f70ab6 0x27fc3e44ed793fe 0x3b6e1eb87b09db3 0x3b76105814d03cd) (w 0x170276fc1f5113d 0xc9c45e4ee1918e 0x12cc7654ee38282 0xa643d44eb99d72)) (q (w 0xc0c18081f30f7a 0x2fc629e8bf09d97 0x2e7e02b8577173d 0x1602583c1f5160d) (w 0x1ac3d64ee58702 0x2f144014ee7906a 0x1ffe3ff87fd1012 0x3ba63df84b10f61))) (q (q (w 0x3bae3f782df110d 0x1a0216cc2d90d21 0xeb4249848f016e 0x335a776c06f00da) (w 0x2d9a6b9c1411ae6 0x2d9e3278653072a 0x1a6438d838d0925 0x21fa777c4af15d6)) (q (w 0xe341b8480b9016 0x3bc61a48b1886e3 0x3bce33c81f5168d 0x3b7a21ec43d0b81) (w 0x8ec4594edf8cfa 0x48c09287a49deb 0x39a61e78e689def 0x3be6249832b0921)))) (q (q (q (w 0x18da6d5c1411b55 0x3bee33f829908ea 0x213a77ec3270a61 0x214a77fc84d0b0e) (w 0x197a780c8110532 0x106c2f24f03899e 0x48c6cb4f058476 0x12c442d4f078cfe)) (q (w 0x3843464f099102 0x104425340df81be 0x3c2e20a86f0894f 0x2cda786c4b30fc5) (w 0x5046d04f0f8b46 0x3c4e6cd87aa9e23 0x3c56418818910fd 0x221a78bc1331a6d))) (q (q (w 0x21ea78cc67b0ce2 0x89278dc82d0312 0x20b278ec1310266 0x7dc3d7472d8e5a) (w 0x14546b84f1f909e 0x22e2791c7eb1e43 0x165c5684f2587ca 0x3c9e193887295a3)) (q (w 0x1f2c794c3d70f45 0x1ac3d14f2b8a06 0x48609087c09e5b 0x1f02797cc850269) (w 0x2152798c7db097e 0x368a799c7e5097e 0x3cd628285010962 0x3cde44384bf0fdd))))) (q (q (q (q (w 0x22da66fccdf1e55 0x86c6a64f39935a 0x1f2c1ea87d49e77 0x2436151890c9e7b) (w 0x141e442850710fd 0x1ec279cc4f31e71 0x1e5279fc84700d6 0x13cc3828d0319c2)) (q (w 0x1f2c5c387d48f2b 0x211c79f83b09e83 0x90442f4f3f8926 0x21843f3886310ba) (w 0x43c22780ca9e87 0x16cc31840cb8216 0x113e3cd88a30f32 0x3c2442e81f705dd))) (q (q (w 0xbbe32484b11dd2 0x35fa242c43f0909 0x165c0d245b38266 0x35fe50e82e6834b) (w 0x1f327a2c3d51171 0xbbc3714cdf99be 0xbbe28285011dd2 0x1b8e41981891101)) (q (w 0x21fc40583731109 0x20c4446888910ee 0x1ee469488a886e7 0x3442405c7bd1176) (w 0x274a688c72507ae 0x317469b49d3915e 0x3d1e29f89d298bb 0x13fa7a4cd0d1049)))) (q (q (q (w 0x113e46a8907089e 0x1dfc1ed83e10909 0x22bc52888b7117e 0x12c422744858a7e) (w 0x1f543eb87cd0bea 0x16fa227c7db0fb2 0x231c66c443d887a 0x14fc51048c783ee)) (q (w 0x3d2e1bd8aec9443 0x3342770c53f1dc1 0x36f6441887b1b7a 0x1f5a7a6c3e514d5) (w 0x7dc6184f4f8c46 0x289628a8a249863 0x37827a8c5150fa5 0xb027a9c3090336))) (q (q (w 0x27dc7a54285850a 0x1e941f287ee9e97 0x3d5e073894e9eab 0x3d5645c8aef1ea9) (w 0x3d543df8f25110d 0x48427987051e4b 0x1efc61888869eab 0x329a618c8871b7e)) (q (w 0x35c5b74ca780e6 0x36cc71c800896df 0x329c4f54f5996de 0xd27aecb6f1eb7) (w 0x2d6c05080a706b2 0x2403981190092 0x46402380ca806b 0x11e6d9800901ce)))))) (q (q (q (q (q (w 0x284c08b80eb0f29 0x77c7aa804701ae 0xa94150898b0f8e 0xd665c880a78616) (w 0x3d02023cb6f008d 0x3cc08d89ad0102 0x11c4b480d50e76 0x1c1415080a706b2)) (q (w 0xd418582a509e6 0xa8415180a716de 0x1ac42940358616 0x21c08e40478f7a) (w 0xd661ce8d9c814f 0xada3cac1c71121 0x77c15c42b783be 0xad60ef82b48573))) (q (q (w 0x237a3bec1df0ef9 0x13c466b489183be 0x2d6e2778d1491bf 0x394a66bc67d1c91) (w 0x31342d94d1589ce 0x342e05d8d0a9b3b 0x2342063c133018d 0x19bc5e448d18cfa)) (q (w 0x229e27588a69793 0x38da6acc6751ab1 0xbac4dc4e3789ce 0x39261748ec09373) (w 0x2882729c6771cd1 0x134432e4a218cea 0x229617888a49cd3 0xaea760c2f11de5)))) (q (q (q (w 0x19fc48542bb83be 0x382e0ef8e0a9217 0x2d1a704c4ed1c11 0x77c6244b4785d2) (w 0x3b3e2748ece9893 0x3b8a273c4e70e25 0x77c2ed44f189e2 0x1c4e0ef89148bb7)) (q (w 0x30ca48ac1df1b2d 0x13bc6f44c338632 0x13a62748c209b2f 0x10f2610c4ef1dd9) (w 0x19f45e3443d8cda 0x379e0ef8de6978f 0x229a468c2eb11a1 0x13ac72948a78cee))) (q (q (w 0x394e3388e6e9bd3 0x35b26b5c4ef1ad5 0x182c7344d6d83be 0x2c1e33e8b069cd3) (w 0x2f82485c1df1215 0x19e45a344ed89da 0x271e33789c6968f 0x13c22d3c2190b4d)) (q (w 0xbc46b944f185e2 0x13be2778ef897c3 0x2c7a191c4eb0645 0x348418544eb80a2) (w 0x22146de88729ae7 0x1ef41f285069b7b 0x202e1f2880a8a0f 0x29ac2e0853f10e1))))) (q (q (q (q (w 0x2f42283c5071016 0x273421684430636 0x246eb83089017 0x14847a98a47057a) (w 0x9043de42bd8c4a 0x141c0fb87c10f76 0x1ca4451872b0d2e 0x34ac4f742419862)) (q (w 0x141e08c81170046 0x1eec4418a211111 0x3c947a189950836 0xbbc3958697135a) (w 0x2b8c31284f30e0a 0x1c1479282ef1e86 0x36c27989ad1316 0x2d12394c0350a0e))) (q (q (w 0x46418382c5037a 0x13ac004430781d2 0x46408b873b0046 0x48439447bb81f2) (w 0xd40e383070f76 0x257474943078c3e 0xd4183872996de 0x257406b82bc860f)) (q (w 0x141c07880f5038e 0x1ca401a898b060e 0x90215ec623006a 0x26b417787d50c4a) (w 0x13cc38281211e4a 0xc340e082248483 0xa8c0748db30196 0x71c12080cb8542)))) (q (q (q (w 0x1eec15e82a51316 0x90601a8729006a 0x16842dd8a3f0639 0xd840cd85810b0a) (w 0x6c0138f3f026a 0x46c681840b0faa 0x1c0c38c869708a6 0x10c406480d71426)) (q (w 0x3c44ae87250e56 0x1384283850101b6 0x71c0658121135a 0x1c1424082a31316) (w 0xa94150861709e6 0xd412087bb057a 0x32439480348193 0x9340de830c8193))) (q (q (w 0xd415e80c91a42 0x1ec425987a4806b 0x32e78e8dda8193 0x9063f88f230fd9) (w 0xa8479780cb0619 0xd40e3830b0546 0xa9609b828e8197 0xd40658cf11ae5)) (q (w 0x6a201ac61f1316 0x86c4bb40cb837a 0xa86150830a857b 0xbbe4c3890d0269) (w 0xd2183cca70011 0x2cfc68a40358c46 0x2184510885c8817 0x4d2229c8590f62)))))))) (q (q (q (q (q (q (q (w 0x161c43344818542 0x13ae00384ea89c3 0x14b2283c5dd0ae1 0x73e28a856d039e) (w 0x1eda2d0c70911bd 0x185e0c48f1b03ee 0x1ce43a481cf115d 0x14fc2c38d590ebe)) (q (w 0x73e3e887d50fa6 0xa1215fc22d057d 0xa8c1868225037a 0x29ba142c1c70616) (w 0xdca38cca950812 0xa145a881c7039e 0x6f46f041cf8fb6 0xa16151830d044a))) (q (q (w 0x73a1b9c0d71425 0xc2c0e38521050a 0x45c39d88aa839f 0x73c3eb42858232) (w 0xaf424041cf8c4a 0x1fd20e7c1cf190a 0x262c0e742bd81ba 0x12060268092839f)) (q (w 0x2a3a394c4410941 0x44c28644c38986 0x26b43c5411389a6 0x1cae436886b10de) (w 0x1d2628788c31771 0x21620e7c61f039d 0x1fd62348c35064e 0x120608d8481022d)))) (q (q (q (w 0x3274444c4170581 0x22ae6ee8ddb0b3e 0x24cc2a5853f1d19 0x19ac4e988670bf2) (w 0x77c0d68cf11c4e 0x21a441381350e0a 0x1972486c86d10d6 0x31724bbc50d147a)) (q (w 0x134430c813519e2 0x7ac455890d12ee 0xc2c14882a3061a 0x73c150826f006a) (w 0xd630f82a105de 0x73e2888c3f14dd 0x214c150c3d911bd 0xa8e3de8877008e))) (q (q (w 0x73a01ac6230069 0x37442c41cf952a 0x131c28742ef8fd6 0x243610487c29157) (w 0x1f5a4bbc475104d 0x1f4445f87db0bea 0x36c445e49ef8faa 0x2886445888110f2)) (q (w 0xd43e18ab90615 0x28fe04482e6806b 0xc3201ac0350619 0x2b8e3e18ab98422) (w 0x1bda5e8c53f0fa9 0x11d44374c3187c6 0x32764a28134987f 0x1ed2447c88f10d1))))) (q (q (q (q (w 0x3ba268ac87303ee 0xf7c6184d2187ca 0x30c60ee83c087bf 0x1b244484d2b8b02) (w 0x375e73185109ae7 0x21a2027c04f03c5 0x20c2713c88508ea 0x12cc4304e6392ee)) (q (w 0x35d66ba8d6a9cdf 0x143c18686e50cbd 0x1d47194e8d89b2 0x3a4e1ea88de9c67) (w 0x13cc38287bb089d 0x3472227c0351a3a 0x3c439d4ee3806a 0x113c3fc89ee9ddb))) (q (q (w 0x113e2798705006a 0x244f7c0851a75 0x17d44544d3b9dda 0x1f543ed87d10fae) (w 0x13cc38288af0efe 0x113e69d844e9153 0x113c3e381df1151 0x1fc090444f8c46)) (q (w 0x227a454cdb30236 0x388470d8b3d18ce 0x23fc7294ef3916e 0x1dc17348ff8962) (w 0x139e25984e69ca7 0x2277cc0350f91 0x34ec7714eed9dda 0x1cc08e4d3b92d2)))) (q (q (q (w 0x198278ec95d1dc7 0x17cc2558d5b0b0a 0x22bc45f88b70ebe 0x113c69d87c30fa2) (w 0x1f02791c4751df2 0x3be479181231c56 0x2a443d14ef98faa 0x3c8c548c7c9024a)) (q (w 0x1cec0044f25806a 0x1f02792cf251e7f 0x3d4e0918f4381ce 0x3c9401a87c91e46) (w 0x75c36982b69eab 0xf54364869b13c6 0x3b84356829105f2 0x19409281f51e8e))) (q (q (w 0x2407287ea8da7 0x48c06d811b0da6 0x1f0c23a8f55140e 0x3be479287c91e46) (w 0x1b4e3ea80351a76 0x1a4444f81bb1ab1 0xa7421f86f9181e 0x1d7c7a388bf053e)) (q (w 0x6842c149e3915e 0x1f8c20588368b07 0xf844f1440b9042 0x11d452888b707b6) (w 0x2c2c2eb846293c7 0x1eb404183c3063e 0x3d1427183c7106a 0x1c9445f848514a2)))))) (q (q (q (q (q (w 0x1cf446a8717115e 0x1f444f18d830f36 0x34ec2278649006a 0x92c164444f8da6) (w 0x3c3441b4485833e 0x128a503c8b713c7 0x1b3c0044d3b899e 0x1f226c1c6d30e76)) (q (w 0x302c41a4ef99ea6 0x22a2605c83d106e 0x22a677c80090172 0xd4369844f1b06) (w 0x2592227c7d90faa 0x366c3ff46d381aa 0x1c3c3d6808712c6 0x3c7408e89610e06))) (q (q (w 0x139c28080cd0e4a 0x210441d80070966 0xafc27644e7906e 0x47402b80cd057f) (w 0x3572276c0870d06 0x20d467a83d706ce 0x106c41d851509da 0x2edc41e8e390f5a)) (q (w 0x20dc23a84e70fc6 0x25243ff44e79082 0x13b627987630a02 0x253c27682eb1c75) (w 0x21c46c44ed89e6 0x1c5c1e387e51872 0x11d446a8a510f3e 0x1f743f587f105d6)))) (q (q (q (w 0x13b43e687dd8966 0xafa276c6cf0c46 0x200c40488050a2a 0xc7c61c87d6857f) (w 0x294449e83c70786 0x1c1415f82eb0f36 0x1a0c08e8057019a 0x25e215fc4f3010e)) (q (w 0x1ff43d3832706ce 0xbac4018763100a 0x1144088476389e6 0xb0c13486190096) (w 0x3cd4255865d058a 0x12e4578725116e 0x3b0c10380ef0269 0x1a0c15f89a500ae))) (q (q (w 0x188c27384ed010e 0x12a088c44f006a 0x290c6a9404b8ec6 0x67404289a501de) (w 0x1c1471c81110096 0xd431184e709da 0x2142025c4f3089e 0x11a461a8995064e)) (q (w 0x334392870f08ce 0x35fc511811d19be 0x148402581a3143a 0x139c27687051c72) (w 0x13cc22780350c46 0xbac4c889b88097 0x12e02587cc81df 0x3032088c7310fb5))))) (q (q (q (q (w 0x1d46ec42bf80ae 0x114620d8e9680eb 0x22025c04b1e7d 0x2af44224485890a) (w 0x6d418044e79082 0x12bc4458d27060a 0x1cc44e988b50dce 0x139e27388af116e)) (q (w 0x18c414f85451de5 0x228c2fa8abd12ae 0x13b645786e70f36 0xc7c6d8836115e9) (w 0x3c2443c8c391d56 0x235438b86e31116 0x1f445e287ca8e1f 0x30e418f8c271676))) (q (q (w 0xf1c25587170fae 0x22dc38788d514a2 0x25a43e184750e62 0x3122387c44f0096) (w 0x15c45c681bb091a 0xa7414f85151ae2 0x139c784884510f2 0x293c41986e31116)) (q (w 0x22dc257873115d6 0xcb41a08ad689cf 0x472371c46908ce 0x21d23b1c521143a) (w 0x1d8a371cc350dc6 0x1c5c25786e3019a 0xe446a88b714a2 0x12c4b4870f08ea)))) (q (q (q (w 0x1b8c066895e8e1f 0x22dc5288717095e 0x1b8e23a803911aa 0x1b8a3b1c29f1d7d) (w 0x1b8e387804b12d2 0x1b8a387c1f31121 0x2ccc18e46e38c46 0x1ff62cb8e468f4f)) (q (w 0xf1c5168acd11e5 0x22dc52888a30956 0x1a8c06947ff8f36 0x30e400a83410d16) (w 0x2b40044015986a 0x9bc3eb801501a7 0x12bc25686e30d47 0x22bc39285050a02))) (q (q (w 0x12c3fc88d50e2e 0x1c3c3d14803806a 0x11d4401470f8fa6 0x16cc0d248038c46) (w 0xbd617a8780900b 0x20cc2fa84b111fe 0x1e060ef8821105e 0x47441180651945)) (q (w 0x77c00486d301aa 0xc5c1cf8a749013 0x1a8a46ccb3b077a 0x22e438b84ad095e) (w 0x11d440488d5116e 0x1a8e02586e31006 0x474411806515f9 0x15ec1b086d301aa))))))) (q (q (q (q (q (q (w 0x20a4004882f0b2e 0x11d429081df0f02 0x30e43698db09013 0x1cc438b888b0012) (w 0x1a8c404847511aa 0x113c02586e31006 0x34240f346d3806a 0x1b4a47fc20d029a)) (q (w 0x11d435188090ffe 0x200c371804b006a 0xfa43d3404b889e 0x188c02546a38636) (w 0xef419388468097 0x172c29e8ccd0a56 0x15b41b0858510b2 0xf1c0c485151d56))) (q (q (w 0x22e442d873d149e 0x218c3ff879b15d6 0x20940ef885909da 0x78a369c47510be) (w 0x325a371c20d029a 0x12c3e6459b8b36 0x1e2c23d8e8e8097 0xb442768bc112ae)) (q (w 0x200e0ef88af0dce 0x2c7a404c3410a5d 0x347c4e78057000e 0x1eee3dd804a929f) (w 0x2f0a4bccdb108c5 0x264631886510a7a 0x1f5a4d2c5f51759 0x1f1c3ed87d11006)))) (q (q (q (w 0xd43dd87c30f92 0x17d417a89a49007 0x1a4470c889e85eb 0x18c41a48e21167a) (w 0x1dfc3c4829d053e 0x22bc45b88b9157a 0x273e4b489a58bea 0x4b409b88091c35)) (q (w 0x15bc0bf818503c6 0xa7c325862d06c2 0x255c1808991094a 0x1cf452784ab078e) (w 0x7ac373877f0f12 0x1e6c57588b71172 0x21f41688bc1115e 0x25a44e7882f10ea))) (q (q (w 0xc0414f8b8c8c5b 0x15ac2fc82b1030a 0xd845f585e50ae2 0xe4c25184a50822) (w 0x1b9c4de8a4f0956 0x2bac45b88b90a2a 0x20cc44088af0f36 0x25a431688791116)) (q (w 0xe0479f462d8b5e 0x20cc17a84ab094a 0x1f5a17ac1df105e 0x1f2431682f5134a) (w 0x10441bd89789013 0x1c5c25584a3094a 0xbd440488d5116e 0x1eec40187c90c5a))))) (q (q (q (q (w 0x11d401a844f0096 0x1f5c51287d285eb 0x9a432e462d8fa2 0x22dc255862c9007) (w 0x293c3cd89bd0096 0xbd4290880515d6 0xd43dd87f9089e 0x25941c3462d88ea)) (q (w 0x1eec4b4480992be 0x119c06688088f77 0x128c2528c270822 0x1ffc45b87170956) (w 0xbd423a87bb11aa 0x12e025844f0c5a 0x12a17accf51069 0x28141de404b8c46))) (q (q (w 0x3d44ad804a8c5b 0x13b443147bb8096 0x139c41b885910be 0x1eec3fc87c308ea) (w 0x139e22785af006a 0x1a0c3c087311441 0x1543dd80350f9a 0x139c02681e9026e)) (q (w 0x2092273c04b00a6 0x139a276c1df0f02 0x39479c44e788ea 0x1eec273800909da) (w 0x24ec23a804b006a 0x28544ad44e78096 0x1e06025852109ce 0xd43c084ed0221)))) (q (q (q (w 0x25d2088c4750f9a 0x139c0888521142a 0x1ce465241118096 0x1c4c09b872518e2) (w 0x1d40f485150a02 0x20a4417882b1e92 0x15427981df0ff2 0x3ae2273c053009a)) (q (w 0x1f343ee807514e2 0x3fc0298055089e 0x1c941e3804b0f76 0x281c45788b71172) (w 0x113c02580ff09ce 0x12c48f80350f76 0x139e1b3884a80eb 0x1f8203ac47500e9))) (q (q (w 0x77c417882518da 0x3c1c12087c289db 0x361c0f585850122 0x333419e85d10b96) (w 0x543f8424191b2 0x281c36984b3095a 0x3b4c3d840158726 0x6ac7098eb90da7)) (q (w 0x90400a87c319fe 0x1c5c5278f49078e 0x2bac45b88b90e4a 0x13b450388af11aa) (w 0x113c13780e509e6 0x2b4003811101b6 0x1eec025807508ea 0x1a7c1474015806a)))))) (q (q (q (q (q (w 0x23fc4d481db026a 0x2e46af839d164a 0x15ec64b8009017e 0x165c5118805142a) (w 0x444290804b002a 0x12a00ac7bb089e 0x12c07980151272 0x1343414015802a)) (q (w 0x3c84420404b80aa 0x1d641e883b1042 0x1e8a00ac6230029 0x2a440044111824a) (w 0x5401a82418e76 0x1c4e77c800889db 0x210441b841b0815 0x1e7c04087e48817))) (q (q (w 0x1f9c3f887eb0f4a 0x46c2058123024a 0x1c4c23a80b901ca 0x1fe401a801512ba) (w 0x188c276803512ba 0x1dac38982408817 0x90601a80150816 0x13b2205c51519a9)) (q (w 0x90400a80351152 0xa92120c7d9002b 0x107c78542a58522 0x1c4e16787c089db) (w 0x1ce606b8a13153d 0x1e0618b859d1661 0x1eee00380fd163d 0x308a3eec1e50f85)))) (q (q (q (w 0x3dc35947f181e6 0x1acc39c89ea8d67 0x1ce654b8a9f02f6 0x12923fcc28b0591) (w 0x1ffe6bc837d15c2 0x1f4a404c0871831 0x67c3e1482f94d6 0x3341488de690eb)) (q (w 0x22a60f58ebc9117 0x24da46cc37d0f75 0x24a44d948ff9cd2 0x24a607c88ac923f) (w 0x239249cc11f0f45 0x1094562495f8462 0x5ec28749798636 0x24e649c87c09323))) (q (q (w 0x2b844d2ccb90239 0x273e59d83890776 0xca4f5c0f7175d 0xce2e8835f02ee) (w 0x28c05481c100c1 0x70663d87c282ef 0x1eda4c8c9911365 0x265c3e34a0799ae)) (q (w 0x288628689b2932f 0x1f02512c3f30fa9 0x1da4376830305be 0xf1c334866514d6) (w 0x236a332c2011322 0x36408d4669833a 0x247c4c847699536 0x264451289b2923f))))) (q (q (q (q (w 0x47c3324a25953e 0x128c07587a30f82 0x26444d983f5084a 0x26cc1f683e7063a) (w 0x2a7c51287d31322 0x2772332c17b152e 0x11042248c7d0fe2 0x1ce451086210906)) (q (w 0x26444d98a9f07da 0x1f22512c17b152e 0x1f5a332ca250cca 0x1ce476b87c708aa) (w 0x2896014853a88ab 0xc3408d86cd01b2 0x1fc424f83b9076e 0x288431384830882))) (q (q (w 0xfcc0bd8a970e72 0x26444d98a9f07da 0x11543e243b78a46 0x199439c83b70f92) (w 0x4621dbc7db0fb2 0xedc07c84a50772 0x264454f817b152e 0x24dc224850c876f)) (q (w 0x5ec54f83b70cba 0x33220bdc9911366 0x5ec54b8a9f123e 0xede540897882f7) (w 0x11560c381811511 0x2cb2332ca1d0231 0xdec28e8b11084a 0xfcc1f3817b152e)))) (q (q (q (w 0x26444d98a9f07da 0x1476046811c884b 0x2404683371431 0x148454086b318ee) (w 0x109454b837b16fe 0xfb41f983e702f6 0x10964c889b3153e 0x131c49b8c050a19)) (q (w 0x5ec2128a9f152e 0x203a0bdc9b31322 0x19b444344259db2 0xaf443146cd8cea) (w 0xe0e1ce8382857b 0x1ce6336866f1109 0x212441a81250f5d 0x25e60ef8bde923f))) (q (q (w 0x161c3af8b510b7d 0x26ce0bd8bc09323 0x28763e182130f59 0x2cfa510c0db1ad5) (w 0x1ddc3014a9182f6 0x2a7e5a88a6a952f 0x140a566c2070f85 0x5ec1eb806b1a22)) (q (w 0x44608887ce95eb 0x21546d18e9b0f7d 0x2f8c41a4afd82f6 0x5ec0a086c49623) (w 0x1e361d0878c8d8b 0x2c7e1d083a714e9 0x1e361ce8e910f19 0x14424b3c9670f85)))))))))) (q (q (q (q (q (q (q (w 0x2ec14144018802 0x2cb60bd8e508507 0x21a2366c6cd1119 0x8246a644e189c2) (w 0x2cce2c38a4c9663 0x2cfe42383d510b9 0x2dfe7358f3b1e5d 0x2b4a5d6c2670615)) (q (w 0x14fc66b4baf86ce 0x218433c8836976f 0x2604707883e9783 0x2f0e10981e69303) (w 0x2dc25efc597172d 0xa743444b71862e 0x306608f87b0981b 0xbfa611c1110f91))) (q (q (w 0x19fc41f4c6d83ea 0x235c41f4c978cf6 0x328e76b830491af 0x2152652cf3b0269) (w 0xbac7014cc99d8a 0x342633687d899eb 0x1ea2366c7390d99 0x33ca688c7b50282)) (q (w 0x33ce16282c30492 0x15b20a7c20d029d 0x349e42a884d1dfe 0x33aa270c4e110dd) (w 0x2a1c5454ceb83d6 0x206a543c30d0616 0x21ba545c8730282 0x1e6a6a6cf191da2)))) (q (q (q (w 0xba43e4479b82f6 0x33ae67583049abb 0x2afa457c17b115d 0x355c53a4abf82f6) (w 0x14c1264d798b2e 0x297c429424d97f2 0x118e0bd846294bf 0x1402282c17b0a09)) (q (w 0x5ec249450182f6 0x12460bd84908927 0x140a247c17b091d 0x5ec27f450382f6) (w 0x11a60bd846889ff 0x119a235c17b08d5 0x5ec24a446782f6 0x11960bd8464892b))) (q (q (w 0xeca1d8c17b0761 0x5ec1d743b382f6 0xed60bd83b4875f 0x22da4ccc17b1331) (w 0x5ec27148b782f6 0x2af60bd8abc89c7 0x247257cc17b15f1 0x5ec45a491d82f6)) (q (w 0x1e160bd8784916b 0x2baa356c17b0d59 0x5ec46a4aeb82f6 0x19ae0bd866a91ab) (w 0xaea5cec17b1739 0x5ec21142bb82f6 0x176e0bd85da8847 0x2e6a034c17b00d1))))) (q (q (q (q (w 0x5ec35f4b9b82f6 0x1d3e0bd874e8d7f 0x22e2197c17b065d 0x5ec67248b982f6) (w 0x4260bd810897f3 0x2dda170c17b05c1 0x5ec45e4b7782f6 0x2fae0bd8bea917b)) (q (w 0x242a48ac17b1229 0x5ec34c490b82f6 0x22fe0bd88be8d33 0x1e62489c17b1225) (w 0x5ec3c5479982f6 0x22ce0bd88b28f17 0x38525a3c17b168d 0x5ec5284ce582f6))) (q (q (w 0x360e0bd8dfe94a3 0x29626ecc17b1c95 0x5ec4e34a5982f6 0x37fe0bd8eb0938f) (w 0x3aaa44fc17b113d 0x5ec6564e0382f6 0x22960bd88a4995b 0x3bba5f0c17b17c1)) (q (w 0x5ec6244e0f82f6 0x38560bd8f2a9893 0x3b0270cc17b1e0d 0x5ec76f4e1b82f6) (w 0x392e0bd8ef49c77 0x231a728c17b1e8d 0x5ec39548c782f6 0x1fd60bd87f48e57)))) (q (q (q (w 0x337a671c17b19c5 0x5ec4e94cdf82f6 0x2bbe0bd8aee93a7 0x5201ac17b0069) (w 0x5ec077401582f6 0x302e0bd8c0a81df 0x3d12227c17b089d 0x5ec6174e9782f6)) (q (w 0x3a6e0bd8ee0985f 0x9025eac17b17a9 0x36c24a417b82f6 0x3aae31d86588483) (w 0xfcc53c863f1835 0x3ac659b8b049837 0x3ae63e486730fb5 0x1f4275fc71708d1))) (q (q (w 0x8443e14ec1864e 0x3b160e688de9d87 0x35b2768c61b0fad 0x20f43f1882105ae) (w 0x6c1af4ed3908a 0xb5c414401b804e 0x17242884edf8fd6 0x79401281609dc3)) (q (w 0x39644878a809ddf 0x1f32320c30b0c82 0x2162779c46b0836 0x244a77ace0911be) (w 0x3c3a77cc3670312 0x1dc1e14f0787f2 0x140c1cc85be80ef 0xf6e1ed87250ebe)))))) (q (q (q (q (q (w 0x3c261e484af0a05 0x52e0a5816503a5 0x4b414982cb05fd 0x4fc0c081870d1a) (w 0x1b240eb81d50272 0x13fa0b2c2e90dda 0x19dc23a88d5120e 0x31ce0428c7285d3)) (q (w 0x2f1a393c0f50e4d 0x1ab445786ed0f12 0x3c2e33981df05a2 0x36ea786c94b15d5) (w 0xbac71d4dbb800e 0x3c3e0c482ba9c77 0x2ad278cc2df19e9 0x1c9a78ec355069e))) (q (q (w 0x28dc65e89610516 0x3ec05e89cc8e4f 0x3c8600a884281f7 0x250e46f89431789) (w 0x2df2791c41b157d 0x1e9a792c40307fa 0xc6c1fc8bdd0aae 0x15745f747a7862e)) (q (w 0x2f7620d84948abb 0x1f24795c67d0fa9 0x3cd610687c29e5f 0x10b279cc6790fb1) (w 0xe741c24cb5996a 0x7c644835e9e77 0x19f441c401f82c2 0x203a0b0cc9710d2)))) (q (q (q (w 0x20ec41e88410daa 0x21ac36a881486bf 0xd7a36ac86510ce 0x1f0c1afc6d50cfe) (w 0x3d1632d8eb88dab 0x6a279ccf390f91 0x6f415f83891862 0x134426a89251863)) (q (w 0x5d474a49259d72 0x171c50286110c8e 0x3ac274ac1bd0b92 0x30c418b85a3073a) (w 0x3ae449281611d2a 0x3ac631c8bd8924b 0x30c40b085a30b96 0x3ae27a3ceb90a16))) (q (q (w 0x1bfc3234f499d2a 0xf9c0ee8d8502ea 0x584113822b07da 0x6f44928f471e92) (w 0x3022113cf391d72 0xfb41f3831d09a2 0x3d12115ceb902c2 0xf9e75c86110b4a)) (q (w 0x6ac00180891b71 0x2440f341a7834e 0x2d140018db887db 0x7841f646ff8352) (w 0x269c1c48a270d06 0xfa41f381a70dfe 0x8ac1138a050c3a 0x19fc41d422b9e72))))) (q (q (q (q (w 0xe2458243e790ca 0x174415f85a30ab2 0x21021f6cad50b9e 0x1bfa4d3c8830cfa) (w 0x23b675c88ed14e2 0x2172478c41b11e1 0x1924478867d0836 0x2d8a478cc971d72)) (q (w 0x14c458d846b0026 0x1dcc1b6873f0e2e 0x14542ef874f0ee2 0x1d3e42e887b10e6) (w 0x117c3b885b11c69 0x20f441d85150bbe 0x17cc478874f0cfa 0x2b430d89a711da))) (q (q (w 0x2bec5828009067e 0xafc59d8389063e 0x1354255817f0c52 0x8ac1f681610a16) (w 0x117e75c8f39044e 0x135422f8cc51675 0x8ac1f681610a16 0x89e79c8eb9044e)) (q (w 0x281418e8b37161d 0x184432d422b9b2a 0x3cbc2cb8f390456 0x20f2113c2271d72) (w 0x1f0a1f6c8670cfe 0xfcc488445f83c6 0x1d3e68089ba8b63 0x187c30d835f122e)))) (q (q (q (w 0x355a3b8c2910c52 0x78a2e1c6470b86 0x344c3e147739dde 0x23b62d7861f0ee2) (w 0x23c62ad81750ba1 0x17442d1855916b1 0x269e74085cf15aa 0x269c2e286450cb5)) (q (w 0x322404881e88c8b 0x168c1118b3b0c3e 0x191447985cb0b4a 0x23c475c89a7044e) (w 0x21aa322cf390b62 0x15b403a85150cfe 0x245c1f6818907ce 0x205433f880e944f))) (q (q (w 0x1b240e9814115ab 0x1f0c0c48a270ea6 0x4d41f683e7041a 0x195c4dd850b122e) (w 0x191c30f861d0c26 0x16142d285970b8a 0x3ae430d81eb0cce 0x302632f8eb896b3)) (q (w 0x288c1c48c97873a 0x2cdc582852116aa 0x191430d8b591b2a 0x3ce475c85b1134e) (w 0x89e3e48f2b044e 0x16c60f5895514c9 0x2f72322c23b1059 0x131c2864b3786c2))))))) (q (q (q (q (w 0x2d561138eb902c2 0xa4448b8cf90da9 0x156c47886468dab 0x2d66046811891e3) (w 0x331675c8b7b1e71 0x1401983bb1969 0x156450284a3085a 0x186c5dc8375063a)) (q (w 0x2d5479c8227198a 0x21ac33f8840996b 0x6e00d833290d7 0x156465a80f30012) (w 0x28141ba837d063a 0x3ce430d8cc51772 0x16265ac22716aa 0xdf457082bf0112))) (q (q (w 0x1744538822280b3 0x36542d2865711e2 0x251c1f78f390ab2 0x2d5475c8227196a) (w 0xeec4ea89fa998b 0xcc02c8cc50936 0x191c09a801f0446 0x174400d806311e2)) (q (w 0x15642d286570b2e 0x13342678d9507de 0x18745aa8cb5128e 0x3ae479c82270c3e) (w 0x260423f81608037 0x131c1aa850e8067 0x197202cc01b1d72 0x260c75c80638c76)))) (q (q (w 0x1f0a113c01b00b2 0x187404888ad0e96 0xd84032858503d6 0xc644628ab507da) (w 0x89c30f849b069e 0xd542e580591306 0x6c1ad80331356 0x310402c89830c36)) (w 0xc641a780330c5a 0x19c01b1d72 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,74961887142613322904313953),(12,130868802688602808906743815),(13,972891331851583617),(15,574473699432974587808892387495),(25,932355636670365825),(26,12953510016),(35,9150512881256066572303),(37,1035941724151701638),(39,8633913992795529773222),(49,139104932823257),(52,12322888955985366491143),(56,2877773149089082458118),(58,7342831510231565632045059540516911),(59,936862535235281035),(83,113809789468811),(97,120410080764051),(99,99516339609744),(100,8043483056850581823504),(101,1053939631262097546),(105,9262120979),(111,1824007880823758854),(119,4722659247634904252433),(125,70730241049204429214081162),(131,386576056749472643801173466243810168381466),(132,37782510927659966860230685),(136,123154966519841),(137,123709353599116),(144,85771571437601),(150,222104838832168),(157,31131758528153741401669642),(164,10847144907794660253719),(165,50180425800181940729301195231133532202),(167,1085463728806281351),(175,1035941725024346262),(176,131956429291649),(178,8782600290678451883182326737420302),(187,62871669594184056575180936),(189,9150620989088540393569),(190,1085481872359063724),(199,32038452888361113923944458),(210,76473450479738993033724076),(211,8634112168222302503083),(215,32038452901873012317683722),(219,1058448728716075162),(224,114363102445614),(230,3288653839),(231,9150639026582431858895),(239,516155),(257,33851841631294956146851856),(276,8634112159971199967296),(277,9187564045975697391823),(288,1558330689328922698),(289,34456525915544702910005266),(294,133603213631627),(303,869290946491195534),(306,126034796609696959604080660),(312,13892763793),(321,102266997989527),(322,12282183818),(336,12322934004626023915534),(337,827018908129880225243970019375),(338,824256598410469415),(341,16443187382),(346,1414163272303001642),(347,1414163272303001626),(348,1414163272302936090),(349,576493191252230170),(350,9298140883638609731611),(351,114363102224523),(364,15089729419808250069021),(368,12765561280206010277917),(369,32038674276311596202786826),(370,37478951172067865624117276),(371,1058472370161959051),(372,544988887400448062),(374,100615649910926),(375,8486484144393913065499),(378,1035941176878358592),(387,120406322323590),(394,216059672625224),(401,67797402372312750923445173886997069834),(405,34759974995184208725999622),(407,103375185313602399072010312),(408,102816082665619),(409,1085481323139809415),(412,569514685130430389350961315975),(425,936858133631975564),(428,128657693171867),(431,2698708711537492012519158919961380782290173999),(433,27506161805062804009533446),(440,32039633637626512138633243),(441,13893034119),(449,1053963823470985419),(459,579421832554398342737652990090),(468,120410617364573),(471,1504246261309063238),(472,1504246261309063182),(473,1504246261309030414),(474,1504245711217672206),(475,73450877631245545411035336),(493,124524082295749764014538784),(495,1824019977129828369),(499,1035951072483483750),(502,1053965470992965738),(509,123709286916241),(512,123709555286161),(517,109412029908202684592807978),(518,12987016787981905813536),(519,72543814313632103021019278),(523,842273747646120104),(526,3357681263619953197062),(528,32342566118351713591754831),(529,103375628089504463544025158),(530,1116998272918487097),(532,1094495670428213395),(541,7627107077052457967525339045756980),(542,911161652310523858267926855728),(551,74962256289190918019350625),(552,13651108587333000847410),(553,7464540824947335925644485429248047),(554,17833685210873310782750726),(557,91277847263391892178780174),(559,96768433111086),(561,188022394601542),(562,1540279456575832086),(563,188022394601494),(564,188022394503190),(565,188021991850006),(576,927837190817448070),(578,71031291808897980798419078),(583,1558296054712647754),(584,1558296054712647706),(585,1558296054712582170),(586,1558295504352788506),(595,990912328102002771),(609,1085491220087267537),(619,136904298856605),(624,9298240005718076661856),(625,12987016787981636993041),(627,8486430074260350001227),(628,7140032177226189398194074076061728),(629,8929210522808490254475),(630,4243124977508542398470),(631,856689267197407851383156326406),(632,38689869460746877066993711),(639,12987084341976316444752),(640,12987084341976316444704),(641,12987084341976316379168),(642,12987084341976047943712),(643,109412029908191688335450154),(654,113809789468807),(666,8892380109248801398926),(672,13577312604388663763017),(679,36271648864101102147436584),(681,1121528814205984944),(686,76473450479738445022986409),(705,1058470171944280203),(711,37783101318056363772248104),(712,33853944816841031007174696),(713,37480722275694266527842348),(717,9150670557278186627245),(720,1914086471850647566),(723,1121528812594897041),(725,9298244509316563935374),(728,8855369493971603038257),(729,1139547061408899245),(737,626472924513770024006822985912),(749,7708172398800220013494626989596701),(772,139104933011692),(779,594281947880267333963476230187),(790,1085484072322023622),(800,1121528813467689153),(802,8855274888140710928435),(818,129207784128651),(820,69520134529876093897367686),(821,28455206974),(832,213856219643910),(833,1035941727305842822),(834,216055242899462),(835,164380478373928),(836,213308745809960),(837,213310893555784),(838,222652312666118),(839,224851335921670),(840,224853617901608),(841,9150639008432972570679),(842,1896072624640409638),(843,3481969),(844,4722803382616404246560),(845,3547451),(846,828762947891413043),(847,139104060121269),(848,1612416766616289318),(849,76473708761179823164465352),(850,3186971),(851,3514653),(854,28992077886),(855,216057524879400),(856,3187043),(857,120960977592459),(858,3187015),(859,120960977100942),(860,3186983),(862,1878064824006098994),(863,6774587278111916776881606179225670),(864,164378196393990),(866,38689426536200734379425806),(868,3547439),(869,921139219441970303187357958226),(870,138555110064257),(871,11745312907),(872,3219829),(873,8043708236831950323793),(874,2698708711537492012520369912095586184611168368),(875,3449143),(876,96768767647783),(877,3547447),(878,2892091),(879,3416379),(880,14020088512500852293692),(881,1085468127255675049),(882,130307833077937),(884,3088705),(886,3547457),(887,218258695880776),(888,3099395317538511470598),(889,3285347),(890,3285353),(891,222656742391880),(892,224306009833544),(893,11806479192865622130736),(895,8634112168221497196715),(897,3383631),(898,16644833369),(899,3039567),(900,3481935),(901,3514703),(902,186372858675272),(903,91282533105685083189534734),(905,85766269542459),(907,3514711),(908,9150666048179390709904),(909,3416411),(912,3514715),(913,911181903773496907051444265040),(915,8670951612624504545455),(916,8117553800061904306330),(917,5111781311527983705351631355232316),(918,8855274904080005603375),(919,7674777889749484298379),(920,4612122917624927993888),(921,222659225526348),(924,136355549028477),(925,12282183827),(926,3449191),(927,3481959),(929,7464483870335431241857682461565031),(930,8633913996085943459883),(932,8929237562552559018196),(935,1089973926577488042),(940,33853944816845430664527916),(942,12322906983029065515087),(944,103371422700243763445039126),(945,792320315233275877970132860945),(946,134702725243050),(947,12550848575),(948,12214976646),(949,14698340499),(950,2353044269853599608671035514503206),(951,35063092006408789468790858),(952,41376968022172886036566527798085025839),(953,8486322025807343861928),(954,623996742093032377856596467912),(958,11585118278274758623261),(960,1139544861915750605),(961,8486430115490425069607),(962,309521584107542002496432513086),(963,792320313167227029267520159773),(965,4612231017210392854588),(966,1085496717645291693),(968,32644945066125572801159182),(970,1080969473349263407),(971,1823996883291488266),(972,4722929496601989447742),(973,28186771518),(974,36573880323514957748928556),(975,38689869442725882091921470),(976,100065692762255),(979,76473708761182573151494313),(989,1089991519904424075),(1006,96768432914478),(1016,120960977641619),(1018,103371644061172647422713878),(1019,864791193610469439),(1020,842273747041992855),(1021,105565331505215),(1022,76473708761182573487063239),(1023,8117553795113699328134),(1025,139102986346675),(1026,626472622208528154501192302766),(1028,129206576603275),(1029,73148646149313139567640714),(1047,13577857549290095378480),(1077,1089994268011929714),(1082,129205167022126),(1092,842273747176341672),(1093,11437814574651831443511),(1095,8855446057364291846193),(1096,11142315338119512449038),(1097,12322934004627232383050),(1098,14832836817),(1099,13872496542763753201720),(1100,1053937981860438171),(1101,2941249),(1102,9150621011627119288416),(1103,4722659250934311682080),(1104,1058459725644046478),(1105,3449209),(1106,4722830383871055749134),(1107,12987052816778052313120),(1108,91268994965550),(1109,139103322202320),(1110,1532058),(1111,27717009470),(1112,1058466873409667279),(1113,576493741612089370),(1114,4722911482202137542712),(1115,4722803382616941117472),(1116,4722803380417380991008),(1117,8855473062466563088465),(1118,38689869460746876463071270),(1119,4464634545523806371902),(1120,1117024664621293736),(1121,119311240405195),(1122,977397681265098894),(1123,38689795660246588066226193),(1124,116562259992721),(1125,1058448728514674830),(1126,37480722275684918531293224),(1127,91277699689437103546294314),(1128,11806425149669892284448),(1129,8855419025868775497821),(1130,28723642430),(1131,8855301932278463569979),(1132,1089991520239968395),(1133,8486322025257252274310),(1134,1085495068646342832),(1135,1504258905759932430),(1136,911162559004888571988586995760),(1137,1094477525801844870),(1138,11437526296992653131814),(1139,133055135768763),(1140,13577348635934796931113),(1141,837771247731761298),(1142,41377110008945446481895113736093778049),(1143,220455571390504),(1144,9187577559522083471529),(1145,1139543212648366288),(1146,7490080713748104462364),(1147,123709823869082),(1148,1139543212648317130),(1149,842269349062525062),(1150,842273747377537158),(1151,1139544311488717007),(1152,132506252411087),(1153,13892968602),(1154,96718788228420168709439520),(1155,3514721),(1156,2892097),(1157,29319845686888028321480733),(1158,106114751733806),(1159,132506252411081),(1160,15033958529),(1161,198094285300995605387404460046),(1162,4722659249284238802973),(1163,1008911882130563130),(1164,1103505066894467201),(1165,1008926176184377434),(1166,38690238436154151035953181),(1167,8265069192107898028065),(1168,10537361542),(1169,3099395317540793450536),(1170,41376967999888152826243067733848973441),(1171,139103322177743),(1172,1794235),(1173,139103322218696),(1174,1135039063399211201),(1175,139102986444973),(1176,76473081472792229632860314),(1177,3481903),(1178,113811735634063),(1179,123709286916303),(1180,85771571175457),(1181,14698111110),(1182,3449175),(1183,8486511180284925698087),(1184,11409768506),(1185,34760417753075722912129038),(1186,12953444525),(1187,139103053766856),(1188,2892119),(1189,3416445),(1190,9150593972441799458873),(1191,8929210522810436501638),(1192,13893066891),(1193,106114953126063),(1194,113811266068650),(1195,96718677800160054565314592),(1196,120409073827982),(1197,102814740201606),(1198,12550627462),(1199,93696215650149293718151206),(1200,102816082477195),(1201,864771402401169472),(1202,113811198787734),(1203,132504104665134),(1204,1523775),(1205,986402131471908998),(1206,126451555590243),(1207,842272648134213766),(1208,842273747645841542),(1209,1094504467595583658),(1210,120406926246022),(1211,1008908579233275962),(1212,96718788498638895130804256),(1213,1139543211977187537),(1214,936862533691826311),(1215,136355549806721),(1216,136355549544577),(1217,136354475802753),(1218,123708951339183),(1219,16174817453),(1220,132504104632488),(1221,16174817463),(1222,16913399937),(1223,1040432130981970062),(1224,124526480440048736245997648),(1225,1035947768780996691),(1226,1089997568291422291),(1227,1135009371148263485),(1228,4611978786491248934941),(1229,8486340029205837258813),(1230,1089990969476669504),(1231,9298212941231439749181),(1232,13208413754460270542886),(1233,8634085096041432768608),(1234,100065894056075),(1235,76473745654661373580927152),(1236,9150670557827942449320),(1237,132505715417264),(1238,1135030266030686301),(1239,113813011087535),(1240,1080987070167130256),(1241,562985691509030944),(1242,1040445877024571527),(1243,136351858475181),(1244,96718788228417968880746513),(1245,1089973926376145066),(1246,3449203),(1247,8634058125027579388042),(1248,8634058125027579117706),(1249,9298244509318241452204),(1250,76171219020309195453202601),(1251,4612194984014522073136),(1252,623996742093032377854448730280),(1253,623996742093032377855052742828),(1254,8634062630277010899082),(1255,70730204164734479723225270),(1256,8486484158686758821927),(1257,4722911475605067776056),(1258,102816753819802),(1259,98967926169768),(1260,1163287),(1261,101716906614956),(1262,869296994879168658),(1263,1918659564040838266886),(1264,32340684347767820887670790),(1265,8043645193034236928064),(1266,842258352066740240),(1267,3416435),(1268,13892706350),(1269,129207382007947),(1270,986402128183541899),(1271,12550791307),(1272,12282159242),(1273,14698127502),(1274,936862532081139847),(1275,14698537099),(1276,13651153631026661179442),(1277,8633913992245169733770),(1278,1630433364417462346),(1279,136343804387383),(1280,102261762416683),(1281,120960977617083),(1282,132505379938511),(1283,911194596387658596399815712833),(1284,1261591),(1285,14161232019),(1286,13355827335),(1287,13893189767),(1288,13208332681418425950255),(1289,13892763783),(1290,129207784136843),(1291,129207784259693),(1292,1058466322848465038),(1293,72846488503903778604712080),(1294,8892195431967533416464),(1295,792320315233275877971072516128),(1296,12765845015779298992207),(1297,1139543212648317098),(1298,8560329705973257265287),(1299,60152475731816986838331812956406120495),(1300,1058448728581857422),(1301,16980344949),(1302,1139544862318485724),(1303,123153356161078),(1304,11745247375),(1305,102266259734699),(1306,2040035),(1307,1859767),(1308,1139531116342493384),(1309,109411541598346),(1310,1117027414004408500),(1311,1058472370162229387),(1312,3481963),(1313,96218677321870),(1314,8486322025257252348046),(1315,9298240006267967209642),(1316,8633913992245169840270),(1317,11585073225236054728730),(1318,109411771653779054783848495),(1319,3416427),(1320,4464548963385447268384),(1321,139102919499930),(1322,1103514961828012178),(1323,132504104632497),(1324,4722848401019082522671),(1325,1085497268072218825),(1326,1117027414004564148),(1327,9298276038911934242894),(1328,123709756735695),(1329,1085491220020134095),(1330,1080959577744744497),(1331,8634112112688173015079),(1332,14020088508102268911676),(1333,13577366650333239574576),(1334,7084252354570109820987),(1335,136354543042760),(1336,114363102478511),(1337,8855301946026721869968),(1338,9150670557827942711496),(1339,134704738697416),(1340,136904298930380),(1341,995414828620832910),(1342,7084387452663326171179),(1343,264950300866598327018450124818),(1344,123709890977992),(1345,129204361674891),(1346,1914089222441615402),(1347,9150666030585593839760),(1348,17833685210871661313736710),(1349,8855473083357954695207),(1350,136352395346100),(1351,132506252378321),(1352,23287824446),(1353,15101264077),(1354,16644841677),(1355,14757935755252007075892),(1356,10403078286),(1357,1204366),(1358,1013426478418329745),(1359,13577672901705373409360),(1360,1094477526070542490),(1361,15101296841),(1362,139104060383445),(1363,126447528566823),(1364,126455514587175),(1365,116010691780742),(1366,4243165518151660650518),(1367,119310837670022),(1368,1085497818096238760),(1369,792729753094414482),(1371,139104597319899),(1372,16174817455),(1373,123709823754385),(1374,4612231017210124419128),(1375,4722780864068645797914),(1376,38689574245281106435366974),(1377,4612122917624525439038),(1378,8634067138824709456076),(1379,1135037413930541228),(1380,14698373298),(1381,7505387856700126030729720984199195),(1382,132503030833198),(1383,8670992152169519997106),(1384,9335137998015349399721),(1385,13356005721448725102666),(1386,1008911881862127670),(1387,3357681261970483920902),(1388,132505110650929),(1389,9298244509318241820880),(1390,86322065784966),(1391,12765709902292852490266),(1392,114363102093451),(1393,16174817326),(1394,1139539913509396685),(1395,1139539913509298381),(1396,136902151184556),(1397,27918336062),(1398,8670987639222433071242),(1399,38690238350584107506073629),(1400,1035948324778795213),(1401,15200693646216236204092),(1402,316941969902739739749866799121),(1403,1040437628540108969),(1404,4722645736836559159318),(1405,114363102478471),(1406,827020116169976890161529176111),(1407,932356183876026503),(1408,12953452601),(1409,1085491219147604103),(1410,1035942277397692616),(1411,111225344855148633803726895),(1412,123708950847630),(1413,13208413754460270772294),(1414,1139547611231781084),(1415,1058472370229600461),(1416,792343891906466246480739303456),(1417,1058469622188753101),(1418,1261583),(1419,61147003124512628533347499552801423432),(1420,36272091640008665385730100),(1421,891425031574052344718489616454),(1422,74962293209726507833467080),(1423,9150670554528803823816),(1424,1612416766616289350),(1425,1139544312226996437),(1426,8707921672962785788108),(1427,1139544312227045589),(1428,1085473625149415592),(1429,15101239504),(1430,27717009467),(1431,12550815901),(1432,136902151102633),(1433,896306371543924372040243961903),(1434,98416425255046),(1435,1558357079218675738),(1436,1228939),(1437,8634058125577939419334),(1438,1842040971433844776),(1439,8855419053355559501905),(1440,4206335084793312657414),(1441,123708816728209),(1442,1053937981860438159),(1443,544971292731113504),(1444,4888645085047202400040100240490528),(1445,981886983818403975),(1446,264944558653512676857186967592),(1447,120960976576539),(1448,1581105),(1449,1581113),(1451,579425459663903088503338655944),(1452,13892796551),(1453,12322906976431257542726),(1454,11585118260682304167978),(1455,9298240006267967471818),(1456,3357685767219580559378),(1457,198463056855046),(1458,76473450479738995181469900),(1459,63140926257732844179407098236942032968),(1460,33853797224871843798024232),(1461,3911169165215450349574),(1462,34760602292582301121052751),(1463,12282110087),(1464,1008927827197239452),(1465,15101296721),(1466,124526480408516941180502096),(1467,4612194984016132833342),(1468,111225787599529900205940815),(1469,139104932823253),(1470,9335174027361318961352),(1471,16711688337),(1472,3039579),(1473,128457260727661745998151750),(1474,1062978719844114637),(1475,4169401060405654708286),(1476,139103053611165),(1477,9335137998565104918673),(1478,37480832969660159670714408),(1479,114852565094406983399596124),(1480,16174817425),(1481,111838699712602522761609266),(1482,132506990485703),(1483,132506990485680),(1484,12550750355),(1485,1504253408134668358),(1486,123624987840968476690931730),(1487,130305953980587),(1488,1040442028197036170),(1489,116008611299462),(1490,222108463186019),(1491,1085496717980950733),(1492,1630361895557636173),(1493,198465338834984),(1494,12953493683),(1495,109412398870107956041179215),(1496,132506990739537),(1497,1139543212648243401),(1498,124524082079557739037982752),(1499,111225640025575109828288529),(1500,1089992070801293514),(1501,1090000317541212365),(1502,132506252443860),(1503,96718677800186443045756969),(1504,1117012567241269338),(1505,1085463728604979342),(1506,12618090917005437370447),(1507,63144820480378256494233441151901745212),(1508,13577366650333038387277),(1509,13577366650333038239821),(1510,9298244509318174744777),(1511,1139543212648308937),(1512,131949516365927),(1513,73148646153823889913397452),(1514,76472675234545006165868600),(1515,116008611340426),(1516,1139544862318362829),(1517,132505379938449),(1518,1558308699096301594),(1519,1139543212648112304),(1520,31132791689943105130586126),(1521,11806479192865622065184),(1522,139103993299117),(1523,139104932823221),(1524,986391133134340230),(1525,4722888963654916128830),(1526,7084346957107501006992),(1527,9335137998015416770772),(1528,132502963167313),(1529,225330477507074489898825342982),(1530,8892393620597372199057),(1531,1058466322848104590),(1532,562985691509047338),(1533,139104597450925),(1534,76473745663681217957617864),(1535,195166803951656),(1536,13892796561),(1537,1035947225267167434),(1538,1058466323519676623),(1539,1103511116020621519),(1540,129757137600641),(1541,856725237389638869256136818714),(1542,14315218372491477352488),(1543,1842034374364004401),(1544,13208413748962376736809),(1545,819750800968704143),(1546,1013429227130282184),(1547,63140926257734053179022696360545189960),(1548,8043428983966091452445),(1549,9187564039927175438539),(1550,1139543212648243404),(1551,205064556347464),(1552,963221926042033300959301853199),(1553,123158188392481),(1554,13355924648406880313355),(1555,139104395952333),(1556,264937001981570260300321669126),(1557,100067437764751),(1558,76473708765688922161709228),(1559,2596448044912654345107853088849952),(1560,70730204164734479723012267),(1561,123708951306375),(1562,1540294300586934294),(1563,86321730314382),(1564,1540294300586934342),(1565,111225898316026437949849648),(1566,3394610782213591580694),(1567,1135030259722166361),(1568,9335137988668561154249),(1569,139104932864208),(1570,139104530170037),(1571,139104530301109),(1572,576493741612023834),(1573,8892375600151817486536),(1574,139104932995265),(1575,70730278001255868624650444),(1576,70730278001255868154872008),(1577,1121520016837714127),(1578,205060126621702),(1579,9335137992516986142927),(1580,76473745654662473696542925),(1581,16443252917),(1582,1139544862251368625),(1583,12323339334091656667215),(1584,37783396502006285545832488),(1585,1747432393037717551),(1586,123709890822301),(1587,1819489987075645487),(1588,120410617757883),(1589,139104060448981),(1590,792320314938127972792055300143),(1591,792729753027223687),(1592,932356186829086859),(1593,1085463729074946187),(1594,119861331779730),(1595,120960977551507),(1596,9187564045425740357849),(1597,114363102445743),(1598,74962403881183749829214386),(1599,133603213615274),(1600,136355885293768),(1601,8670987648019868237962),(1602,12953428113),(1603,133603213394067),(1604,109413622153383),(1605,139102986313901),(1606,109413622014098),(1607,1049465169229701254),(1608,96218677100583),(1609,1139531116342476954),(1610,1085481323207401670),(1611,1062962225625956481),(1612,15975159617400802197518),(1613,896344759033901351275193958474),(1614,106114953109672),(1615,50179614501320403205255507223513284614),(1616,67707557569739948162424879),(1617,792356585258650822265140543520),(1618,1121502422168338577),(1619,14698029195),(1620,13651113095329869160503),(1621,129204025663563),(1622,4722645732437975711782),(1623,11437499272096421175334),(1624,132504104665261),(1625,96718677547955175890878481),(1627,139102919409821),(1628,12215050379),(1629,133055739748498),(1630,71032730812578761746538634),(1631,127007553347719),(1632,1013431426153570446),(1633,15101190289),(1635,1121520017039106255),(1636,9298086840439994327101),(1637,8634058074443668545626),(1638,128108541304966),(1639,126458401448070),(1640,13651113095330943262770),(1641,1121528814205796553),(1642,13355924648408021327914),(1643,13577312602188029632529),(1644,111225898279992691517685777),(1645,8264843975289668640829),(1646,12550643862),(1647,871585958027251672001020698656),(1648,138553095626845),(1649,106390195055573522660458525),(1650,37783101309046415067316241),(1651,11745280135),(1652,12550750347),(1653,6490834115640004345507510917464096),(1654,102816149790893),(1655,133055739748507),(1656,1139547061408850093),(1657,1094477525533655194),(1658,96718788444595699669393440),(1659,1094480267869478976),(1661,9003105606939358675099),(1662,6862977020473640075402),(1663,9335169526511208620205),(1664,102816753819818),(1665,1080977169931051089),(1666,1135026963334570077),(1667,1008891537675518010),(1668,16644055165),(1669,12550594707),(1670,8264979100320718872634),(1671,139104395952301),(1672,8486322008206566809616),(1674,8855473062466562695215),(1675,1053962723153797263),(1676,1053944578930204827),(1677,12885418031),(1678,12886327359),(1679,14698373290),(1680,76170370064718250629636177),(1681,9150512881256066981969),(1682,5111736710019457214804648511569964),(1683,896344759624742151614636867626),(1684,9298248963432396005392),(1685,71335294263840300300902575),(1686,73146911988722732079726738),(1687,101716906614955),(1688,8486321992267675230262),(1689,53199082445646305766228104),(1690,6715263404610951700495),(1691,1139544862251368620),(1692,139101174456495),(1693,1139531116342124698),(1694,842272647530365075),(1695,74962403921718345498804402),(1696,16443252918),(1697,98416626581638),(1698,12550561934),(1699,128657558978707),(1700,1135030815786868892),(1701,106114617532559),(1702,138554573062273),(1703,1040445325188653191),(1704,96768768532615),(1705,1085466478122492072),(1706,132503232192687),(1707,139104060317896),(1708,13577348635934797389872),(1709,111225640025577860217970735),(1710,12885418039),(1711,139104396075228),(1712,9187564045973885362352),(1713,139104932954293),(1714,1085491220020134100),(1715,139104597450987),(1716,1139547610761887925),(1717,12765628834750780792858),(1718,11585037196439035723823),(1719,1117024664621359272),(1720,13355929156955920621615),(1721,15975362285431414972430),(1722,104581417940117910008225818),(1723,15053101674829869383732),(1724,9335169526511544615112),(1725,8670983144970063831185),(1726,1080981022584717456),(1727,1058472371437559947),(1728,76473561182725834091962540),(1729,233104854622267),(1730,128104850071694),(1731,8634058125027780444298),(1732,9298280541963685331113),(1733,102814404690054),(1734,123709756252314),(1735,1139545409590984885),(1736,12214345791),(1737,10134642742),(1738,1121528814205788361),(1739,38688983890914605919617038),(1740,1080994218401956011),(1741,12322888965331215573009),(1742,1139543762806513837),(1743,11208343687),(1744,13208386729564038815782),(1745,9298086833846011830353),(1746,7600761199081552486428),(1747,130305752514731),(1748,100616522383502),(1749,13208337187767436369967),(1750,981899631557959818),(1751,36271907132035531643879464),(1752,1135033563760001095),(1753,12282208403),(1754,579425459663898580501503492230),(1755,579425459663898567307363958918),(1757,96768768565387),(1758,7505115550093248009750285254524978),(1759,9298276032309361516649),(1760,10537255051),(1761,1058466873409658961),(1762,132505044328583),(1763,11745280145),(1764,8265069165717538734161),(1765,12282085511),(1766,100615112999050),(1767,9150639029324163661929),(1768,9150566931049000927325),(1769,891425031574052344718489354278),(1770,129205167063215),(1771,1085491219214639249),(1772,63145347830456800377835441619514777626),(1773,76473708765688922161709233),(1774,1139547061408858292),(1775,111225787599529898527817745),(1776,9298240006267967250602),(1777,120406858768467),(1778,8080516174183870578843),(1779,11437499272096421175318),(1780,12987052816778924777545),(1781,1491007),(1782,1892466),(1783,8265123242997524987979),(1784,136905372475561),(1785,70729023428980979902038154),(1786,70729023428980979902242951),(1787,1630433370859986986),(1788,85768014356507),(1789,9150620988537844391975),(1790,1085495067438088337),(1791,4612194960923368480800),(1792,10335936647),(1793,38689869460746876731506730),(1794,93694038682141518159069203),(1795,1819518574713471015),(1796,100953940049925979601756174),(1797,747786514375139103323181146126),(1798,792357796103220073476047437872),(1799,38689205305888334693007386),(1800,12953444497),(1801,132502896590993),(1802,106393072833234457305251872),(1803,93469830922286),(1804,3578961118364252373021),(1805,4464621008333423632416),(1806,297140974715081595626671513649),(1807,6126025544605040431963892701560870),(1808,1837537373954220104),(1809,36271648864101102483046444),(1810,1842038771873669164),(1811,1117024664016519257),(1812,63145794043468081231188187460934246448),(1813,1532061),(1814,13208337187768711438383),(1815,1040445877024596103),(1816,11745312913),(1817,1058442681200550027),(1818,1914089222441812010),(1819,106390084321065885076029457),(1820,10537279627),(1821,508942496047685664),(1822,986402681496125579),(1823,8892389113150192607367),(1824,123709555335313),(1825,1085466478122492076),(1826,123709554925713),(1827,9150670557827942711495),(1828,96718788228417418722279441),(1829,4722884429816101527578),(1830,100065961238662),(1831,37782510950181812616658984),(1832,38690090848697359949873208),(1833,1058472370161983627),(1834,921139219441970303187357696050),(1835,162181455118376),(1836,136905372737756),(1837,8043618185734083797143),(1838,132506252345520),(1839,136189122091238943172161781766),(1840,132506252337328),(1841,1117015865373171770),(1842,1121520017106231513),(1843,2176963526717933445159),(1844,139104530211029),(1845,16711688373),(1846,136902151078056),(1847,9150566911255912357917),(1848,1121528813467566281),(1849,136904298856652),(1850,1121520017106133149),(1851,9335174032310597722319),(1852,61479310120983581885907971940762877992),(1853,8195009592078595304595239553302568),(1854,91276187042908412123127846),(1855,139104530170069),(1856,1139543212648169648),(1857,626465670110194018049816928398),(1858,132506252443793),(1859,195612359892300956744911486991),(1860,1085489020795486384),(1861,139103322177736),(1862,1139539363686260893),(1863,309514329703889416103032922159),(1864,129206173704365),(1865,12322934004627232382990),(1866,626472924402976965725456310443),(1867,38689795628726339617931296),(1868,139104396083376),(1869,38690090848697359413002288),(1870,1085497268072161425),(1871,13429788193594314154028),(1872,1085494517279621265),(1873,936862535235256395),(1874,1010270902270517682980094640178),(1875,1228815),(1876,15975555966604409176111),(1877,1139547610761887961),(1878,299616854461565931802300153900),(1879,7261399777570449922909246547361830),(1880,9335174030111037685965),(1881,1139534415615631505),(1882,123709823868955),(1883,9298276025712023183453),(1884,16913006721),(1885,932341891634348167),(1886,96768164479022),(1887,235851150311446),(1888,15435685959),(1889,132504104607790),(1890,12322888955985366753319),(1891,13208332681419029930031),(1892,932341341542989959),(1893,53174150319632040882461218977415028768),(1894,8486150848334338334799),(1895,871584749912737490003191660561),(1896,2039922),(1897,6369300608055669179713394143805487),(1898,1121528812259319953),(1899,136351656190009),(1900,136352327213111),(1901,8043428987816060264527),(1902,824254950418817166),(1903,8486340029207381065789),(1904,1085495618402189489),(1905,84672462856331),(1906,1062978719373934731),(1907,7600923328665922953231),(1908,9298140877039728304144),(1909,9298239962829606625341),(1910,102816619249798),(1912,297140974715045566830726447156),(1913,1540350927046230038),(1914,100953940049995798590119950),(1915,702640713217089569),(1916,2170443156859309931684232843091982),(1917,13872496536165609381943),(1918,1612345298024783910),(1919,8855491110951476633678),(1920,9150512902143969075257),(1921,139104060399773),(1922,13651108582384392953911),(1923,9335174030110903509197),(1924,106390194929469433955590176),(1925,37783396483980339681173563),(1926,25569525822),(1927,4722848400468722704410),(1928,108203104088588605979025455),(1929,827000166606372321210824867887),(1930,9150639005135377129515),(1931,1139544862251368629),(1932,792320315381066004991593152541),(1933,8855491099955487432747),(1934,1058466323519627465),(1935,8855364976073895190575),(1936,614087779804550414239657631808),(1937,4722884447410435112986),(1938,76473745654671269923790993),(1939,1080990361922953287),(1940,79171347423311),(1942,79170139185167),(1943,16107700353),(1944,138548934877277),(1945,9298086840441269624910),(1946,132503030800430),(1947,9298239962829606887517),(1948,16644571265),(1949,995415378242396298),(1950,131955220553809),(1951,100615649837190),(1952,8855364950236311781438),(1953,10403012636),(1954,134156257853569),(1957,8670987648569691291822),(1958,111225787599529899735777297),(1959,1499250),(1960,128650578813027),(1963,13892821131),(1964,12282208401),(1965,120408805351558),(1966,14698340497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197202ccab30f85 0x112475c8227928e 0x6c0198375063a 0x1d2e30d886a86eb) (w 0x2ee2559c1e90f85 0x584263847d0c36 0xdd475c801b1302 0x11045fe842c956b)) (q (w 0x6c4a38a3918ee 0x2ad41ba8eb90066 0x131c58187fe96ab 0x2ad45aa898307e6) (w 0xc721baceb906ea 0xfcc23e8b051e0e 0x6c0198f391222 0x5823ffcf2f1d72))) (q (q (w 0x307418e898108fa 0xcc00d8eb906ee 0x1a8c5ab4ab58ffe 0x260c4c083f3156a) (w 0x1ffc1ba80331d72 0xdd460d801a86eb 0x1f2433e87d50ffe 0x18744c143759222)) (q (w 0x2caa488c3750fff 0x6c23e898107e6 0x120c00d49119222 0xdd430e89110066) (w 0x4d448c865c8037 0x58476a8c090b4a 0x3ae400d850f1306 0xfdc1fa81608067)))) (q (q (q (w 0x1bfc3b843758036 0x195c10986470f86 0x169c30e85d111e6 0x251c26585591b2a) (w 0x260c1ba801b1d72 0x191a488c1610b5e 0x165c2e289250ee2 0x187410987c30b5e)) (q (w 0x269c10c81351232 0x3b5475c83751222 0x358c4c181610036 0x24444d38219026a) (w 0x3b541ba80331d72 0x24464c1801b02c2 0x243c88d3d122d 0x126c032807d168a))) (q (q (w 0x18b4462807706c2 0xc741f6834f1882 0x3ae42c285a30b2e 0x111c2d3813503d6) (w 0x84c3e189831daa 0xdd401989111d12 0x172a03bc1610036 0x58448880770c7e)) (q (w 0x100203bc3751306 0x1dc49584c71882 0x3ae400d83750066 0xd4459d401b9e5e) (w 0x1de3908d6a8067 0x6c41a867f1091 0x16145c1871480fb 0x14541938b6d178a))))) (q (q (q (q (w 0x1b2c21f876e86a3 0x15ac3a689bd0916 0x584236835086eb 0x260c48d874b00fa) (w 0x251c62c8c5086a3 0x22447638d348917 0x1d4c3a686c90e7a 0x87c10687c3144e)) (q (w 0x1454157807d02c2 0x7ac1f683e710d6 0x3c20f8b628c5b 0x74c2318b1b00da) (w 0x1b2449e873d1122 0x62451387530e9a 0x16bc4c186290cce 0x21ac28a82af02c2))) (q (q (w 0x1f41f3832707da 0x33468b811a8d97 0x1d040c286ae8ea7 0x14c458d856d02ce) (w 0x1c5439f8a410a56 0x4d412b875308d2 0x16bc314861f0c5a 0xfb4435851502c2)) (q (w 0x6c03e83e7064e 0x7ac4c186cb0f86 0x16142d2846d067e 0x186c24589ab19a6) (w 0x6c75c83ed06a2 0xd461f381611306 0x3ae41a8863f11e5 0x3d121a8c1611306)))) (q (q (q (w 0x165c479862d8c86 0x1b2e0b089831d72 0x5844c1862d0b95 0x246c5b6874a8c5b) (w 0x1d2e03e898308da 0x59c3a081830d5d 0x14ac2988b1b0ada 0x25620b3c73f1482)) (q (w 0x11a40668d1f168a 0x59e3e181670e2a 0x1b44160822d1ca9 0x2c6c2b6874102fe) (w 0x1c4439f8a4113ce 0x59c3a984690e2a 0x11b400d864904ae 0xc9c0b085af0c52))) (q (q (w 0x145475c833f00fa 0xfb44c1861b10d6 0x6a402b87ba82cf 0x59c09a89bb041a) (w 0x16942c2861f0c36 0x26ac4c18eb902c2 0x18b42c2874b0916 0xd4448b86cb07da)) (q (w 0x260c00d8eb907ce 0x59e4c1861d02c2 0x199c0a0823b0ed9 0x3b9c33f87b286a3) (w 0x122e03e801b00d6 0x3ae444a85c71d55 0x18b60b3898302c2 0xf9c43589431235)))))) (q (q (q (q (q (w 0x3ae42a98b0d1e4a 0xf1c03e81611306 0x1b2e30e83e68aa7 0xff460e83ed0e96) (w 0x260c2a985851d72 0x58423688950c5a 0x110460e8ac502ce 0x6c75c8bdb07fa)) (q (w 0x154e0b3889502c2 0x6c20383a31aad 0x59c1aa85531d72 0x16145b686ca8aa7) (w 0x246c1f6807d08da 0x22541fe8c1d158a 0x110430d886b0036 0x260c0b0816717b6))) (q (q (w 0x59c5ed8aa51d72 0x122c03ec1611d72 0x35a409a43fd8aa6 0x260c75c8207041a) (w 0x190c5ec455382c2 0x101c1d185530b9a 0xd541fe87c300fa 0x260c0b08167112a)) (q (w 0x3ae203ec01b1d72 0x112403e85090cba 0x58603e8509177a 0x59e2f88a371a7d) (w 0xd560dd81b30571 0x2f4a1feced70849 0x13546134425898e 0x1f453c8f388a13)))) (q (q (q (w 0x1b2e7a887d08c5b 0x3ae426a816118b1 0x1f603e8f390c5a 0x3ce20b0c01b0f95) (w 0x1f4797462d9da2 0x1b4626c850c80fb 0x1f0a38ac4011d15 0x243c74547419196)) (q (w 0x18b620d862c8e97 0xe6c562859718d5 0x131c24f8d650a16 0x6c75c89831782) (w 0x1d2c797475380fa 0x1f323b6ceb900fa 0x165c562476f898e 0x3ae400d8c090b46))) (q (q (w 0x1eee2458be08f23 0x3ae448c869f0c8d 0x1eec1f348c580fa 0x8343ddc7c30c3a) (w 0xd42488c1eb1e5e 0x18740c483e70a2a 0xd463e1886b07da 0x1c1e2f087070761)) (q (w 0x288c2c0851306c2 0x196c24585f306a2 0x4d410381bd0f86 0x100c0f5823b1222) (w 0x334c5cb8ad5078e 0x186c43589170c3e 0x1e444a38559118a 0x1d4c3b68eb91236))))) (q (q (q (q (w 0x246679784110c5a 0x347c02b819b1399 0x34b2492c0f90952 0x24424a1c00700ae) (w 0x23cc5ef83c70806 0x187c56a8943139a 0x3e42548925026a 0x186c00d88c51232)) (q (w 0x246c3c889470ab2 0x104431687530eda 0x1f0a48cceb91e5e 0x1dc408e8959948a) (w 0x126c1c3805700a2 0x187c75c84cd0036 0x171c00f81e89303 0xd7c47687c31462))) (q (q (w 0x3dc48b86d50356 0x260425480f301f2 0x1874323861f0522 0x24642d285970cae) (w 0x1e444a385590c36 0x1d4c314876d1236 0x1f475c84110c5a 0x27ea1afcf2f0b5e)) (q (w 0x1f0c2e3801f1462 0x1dc4476861f0daa 0x195c0d5861d0c8e 0x186c31485af0b4a) (w 0x3ae44c1807d0ab2 0x196c2f98350803f 0x7ac4888135040e 0x2e5c56a83c70806)))) (q (q (q (w 0x7c462861f19a6 0x1e444a385590c36 0x3cc75c89831e5e 0x7e07c891701ee) (w 0x165c316ca350af5 0x260c79784a9003e 0x144c383401f9d72 0x288c2f9823b0916)) (q (w 0x6f432d89170f86 0x244409a8925040e 0x187c1e3840315aa 0x165c4798bdf118a) (w 0x156430d886b0036 0x260c7978791128e 0x1b5600f83611d72 0x100c0f5848b1225))) (q (q (w 0x6246698b97078e 0x1e444a38667122e 0xd8475c8f2f1306 0x122e36a83ed003e) (w 0x126c30d861f1285 0x1f0a383c9830f22 0x122c5cb87539aaa 0x251c2ac88c50e0e)) (q (w 0x1e4426686d5070e 0x6c75c8f2f1306 0x2604323448b803e 0x1b5424586570c3a) (w 0x1e444a38559003e 0x3cbc2d7807d1d72 0x251c5bd401f9306 0x122e75c8983063a))))))) (q (q (q (q (q (q (w 0x2f4c2168cef1415 0x260c30d85970036 0x3ae42d1848b0632 0x3ac2245c01f1e5e) (w 0x260c2ac8b7d128e 0x133432f46d59d72 0x3a441a847079d72 0x2e5c56a81eb040e)) (q (w 0x125c32d85f30c3e 0x186c3838b7d1812 0x1c1e48b8eb91306 0x7ac106862d06a1) (w 0x125c32d8b970be6 0x187c56a8917128e 0x231430d8707026a 0x1b5432f89831d72))) (q (q (w 0x3ae4797801f0916 0x7ac2a987ba86a3 0x172c2e683c717b6 0x3ae432c86111e5e) (w 0x1b5430f8ad51306 0x122e4c1848b1e5e 0xd4424584cb11cd 0x260c75c801f0c36)) (q (w 0x1bd41a38b1a803f 0x1ddc5b683270eba 0x1c8424a848f06ea 0x1d343a8873d0e16) (w 0x16bc32485150ad6 0x21ac1b386291e5e 0xd4675c89830c36 0x3ae42bd8c9716c9)))) (q (q (q (w 0x9e4517401b8036 0x30e429885e509f6 0x30f439f893d137a 0x1c7c38e83270842) (w 0x145460484ab091e 0xd7c00d83ed06ce 0x14841f3891b0c52 0x260c76885d50ffe)) (q (w 0xfb200dcf2f003e 0x6c2c2859706a2 0x7c48d87ff07ce 0x1d2c1af8f2f1d72) (w 0x6e75c807d1e5e 0x36c2f18b810921 0x6c0b0401f845a 0x1f64578bb48037))) (q (q (w 0x382c41488a51019 0xd4620d849082c3 0x269c31c85c50cb5 0x2e64499816086bf) (w 0x2343e180090cd6 0x1943fb8091010e 0xf021bac1eb0036 0xf9e6188375139e)) (q (w 0xf9a1f6c41b08d5 0x172c2d189a70c3e 0xd7e30e835f11e6 0x4d435b865711e1) (w 0xc7430888f087cf 0xf9c0048333026a 0xf9e57883c106fa 0x4d42ad83750ba1))))) (q (q (q (q (w 0x187c1f380910dfe 0xf9e2cb835f0c3a 0x108618e89470fe1 0x27540d583750231) (w 0x10842ac85d10c8e 0x2bc430f800901e6 0x184c2cb861d06be 0x21c71e437587ce)) (q (w 0xdd46e282268843 0xd7c21083e70c26 0xdd66ca8b7c844f 0x2bc41ba85a5044d) (w 0x1fa2113c61d06be 0x6c41c88270f0e 0xc0445786e686bf 0x328477b869886eb))) (q (q (w 0x245cc807502c2 0xf1c0328087011a 0x2bac52786ad0d92 0x3fc57f40758036) (w 0x29a1f3c3890012 0x122e001804b1972 0xe241f380050d05 0x161403a874f0916)) (q (w 0x251c5c48d570b86 0xfbc3fd87c31cee 0x187c1fb83f307d2 0x1d630d85211446) (w 0xfbc4aa85c71aad 0x165c6ab407580ea 0x5c464489c087cf 0x3a542e181e70916)))) (q (q (q (w 0x187c0488e77128e 0x1bfa0b8c3ef07ce 0xf9c0b88e7717f6 0x197203ac3ef00ea) (w 0x1d603a81719cee 0x1d603a84ab02e1 0x5c609081111071 0x1d630e8075044d)) (q (w 0x89e2bd839b1649 0x197a245c20719d9 0x1f2a24bc5a50f1a 0x16146ab407580ea) (w 0x154e780883489f7 0x23822e1c2010b7d 0x1716335807d0d2e 0x11aa316c201168d))) (q (q (w 0x7d403e46398e2e 0x1ade35e8aea8c8f 0x124a35ec3f70b9d 0xdec25446d586c2) (w 0x1c1e542866a8deb 0x17423a6c4b10a01 0x9c19d47518aae 0x1db6520866a804f)) (q (w 0x161c33788af15e5 0x1e361f285028ee3 0x6f40e186090e9d 0x1eee05882428f23) (w 0x14123f8c19f19d5 0x56c76447f787aa 0x4cc3098d368ff7 0x21ae1008f4c8fff)))))) (q (q (q (q (q (w 0x23723b2c7650cb5 0x231649584d10aaa 0x9a46ec16b16d1 0x1d440f3853b069a) (w 0x374a013c55702a2 0x1c2c46a455784e6 0x239e0f9889e91c3 0x23b629d8c2b0785)) (q (w 0x2262478c0810785 0x1a7c68089d50b2e 0x244e4db8cb09223 0xb02383c3670e0d) (w 0x10aa44cc2c31132 0x30622184990182 0x125224cc99d1815 0x204440c841b06ce))) (q (q (w 0x3c3432a49179026 0xce18b80329233 0x246e18e8a81189d 0x246e48d8a810a19) (w 0x2496582839d16ad 0x1cb21dec39d0779 0x185e0eb81d90c2e 0x1be24a1cb0b1075)) (q (w 0x1d724c0c46f08e6 0xf2c37c498391c2 0x34bc185499d87a2 0x361446049a7861a) (w 0x273630e853b0b92 0x273e33884bf0d31 0x24446d853903d1 0xb3c00d889e8a73)))) (q (q (q (w 0x2352513c2f3023e 0x29161938a2f9d7e 0x22e2542c2011365 0xb4448c4ab583be) (w 0x2b562fa87989233 0xc040fc81fd1819 0x2b5c2314af18606 0x146c0a1853095af)) (q (w 0xb2614482c895e7 0x2bfe44084b90fd9 0x20823b6c76d0ae1 0x1642581c8310532) (w 0x68c16243998732 0x17a62f482c29637 0x1782156c2ad0611 0x16944d44b458bea))) (q (q (w 0x1dcc3e14b55825e 0xaee11d82ba96af 0x14ea0e9c1f503a5 0x15d41604335866a) (w 0x179c2f7851f0cb6 0x307403a45ef8c42 0x8ae2cc822a96c7 0x2464328843f0c05)) (q (w 0x180e457878905a2 0x28b25b4c61d0e09 0xfbc5028947180e 0x2dee4a38d5e96db) (w 0x2e06740817911e5 0xb1418589d5134d 0x5bc4654b8381d2 0x26020b7c19f03ca))))) (q (q (q (q (w 0x68c6744bb58d22 0x2f1644a8e889783 0x9143718d5303c5 0x2fee1ea89c6848b) (w 0x214442684511095 0x268c4324bfd908e 0x22dc6f184669347 0x29aa603c79b127a)) (q (w 0xc9c1f64c0983ea 0x249c6298c4287db 0x131c26a83889817 0x217c668885a981b) (w 0x306e66887ec90bf 0x30ae00d8d1b11a9 0x217e2f1841b10bd 0x1a62618c7f5108d))) (q (q (w 0x7d44224c3d8966 0x336c41c4c4f910e 0x340c6e4886898a3 0x325e0f5807c98ef) (w 0x135a658c2df0f49 0x2a7265ac4d307f6 0x32d4286850f08fa 0xd247114a9d9686)) (q (w 0x208c6348846996b 0x33161378dea98d3 0x2a660488a991205 0xd2668c02d1381) (w 0x1f0c3e28d1b0cce 0x6844c74cdb998a 0x28fe04889f1147e 0x35c4f886250095)))) (q (q (q (w 0x37ac04881190236 0xc0254cdb99b6 0x14c4c7804a99d3 0x263e66d87ca8097) (w 0xf0a66dc6e51aad 0x1f621cdc3c50736 0xd4675c7d50cea 0x143c620892a806b)) (q (w 0x31061f989271156 0x1f6a677c66d10a5 0x36ec3e14cf99a12 0x210422888369a07) (w 0x26ea420c83d1076 0x26ac6b24d098266 0x34242d449ab863a 0x11d428045a99b32))) (q (q (w 0x345e23a85049a27 0x4722adc55b0ba1 0x34b607c808b01ae 0x112628684490e91) (w 0x3c6a3a4cd0b0239 0x313403a4d2f83ea 0x338e3388ce29a6b 0x27c2266c4cd184d)) (q (w 0x19cc4bc4d3d9e86 0x33d633e8cf492f3 0x6a69fc4d90a1d 0x65463946418c82) (w 0x233e17888ce832b 0x1d323c6c67b0f19 0xd5c019474d8ce2 0xd5e33d87f68067)))))))) (q (q (q (q (q (q (q (w 0x3c6200ac6770029 0x19ec1ed467d8cfa 0x3ee00380fa87b7 0x74a3c3c1df0f0d) (w 0x19e43b141d385d6 0x1fde0ef8e188ec7 0x3be258fc317163d 0x6c7904c7383be)) (q (w 0x289e0ef8a269aa7 0x244248cc1df1231 0x31345b149118266 0x12e026804a96c7) (w 0x2bba6aac0911b6d 0x19d474d4aef8ce2 0x253e07a894e9ad3 0x9a175c2eb1d95))) (q (q (w 0x19fc6174027841a 0x26463378990985f 0xf0233cc67917a9 0xc0a5eac3f50102) (w 0x333a181c2f30036 0x18a400a4db78056 0x36e633a8e50802b 0x2b52178c2f10d89)) (q (w 0x19cc48c46c58cda 0x12e001804a8ce7 0x3a5a07ec0fd09d5 0x17a42f844eb8cf6) (w 0x7ac4aa87c28bd3 0x2b5606684669233 0xb0c32e85ef19f5 0x36ee0f688dc8bdf)))) (q (q (q (w 0x118a1cfc39f0cbd 0x30745624dc99d82 0x22ac5de83f90882 0x12542ee8cd487f3) (w 0x218433688629ba7 0x1efc33687bc9bc7 0x386650087d29c17 0x38f6418866d1065)) (q (w 0x37415e866d0fe5 0x374444642bd9bc6 0x217415088589ba3 0x1c6c1704e518f62) (w 0x39de575841b0956 0xd630f898b0069 0x1f0a4c5c46d08d1 0x1ac3dc414d829a))) (q (q (w 0x3a2e52287d09d13 0x3a563ed89cf0f81 0x3bd2150c8e10541 0x16843354e9791c2) (w 0x3a6e0f987a28b43 0x2652755c1f30f65 0x217e35b89e710be 0x140a4cac0350f91)) (q (w 0x200c09a4eb199c2 0x16b62d68b249d73 0x1dca0f2cde103c9 0x13843834197832e) (w 0x353442b884910ce 0x2c0e581880c9a9b 0x206c41f82991109 0x3b2e27588849d7f))))) (q (q (q (q (w 0x335276ac29912f1 0x80444f4eef8312 0x211c25888549def 0x3c0619384629df3) (w 0x12a62528cbb0951 0xfd45ea8c151c81 0x369c2e643f59a92 0x17360488a2912aa)) (q (w 0x76e2bc81db1399 0x76c0f485370af9 0x14d44d785cd0b8e 0x213a0edc09118f6) (w 0x50455945359e4e 0xa9c18445cd826e 0x22546254309841e 0xf5441a4447888e))) (q (q (w 0xf544164c15907e 0x156e106855a9897 0x227a1c7c38f0d7d 0xf3c71046bf94ca) (w 0x6ba63dc5010a0a 0x6be15b82b50082 0xc72083c347020d 0x29da65dcb89184e)) (q (w 0x29de26c86d11546 0x2f826d3c0350f89 0x27025f0c06b03ee 0x287c43f4e218006) (w 0x210a50fc83d1032 0x6c41f883b1876 0x374162882a9877 0x18243eb4e4181b6)))) (q (q (q (w 0x196a786c1c31e0f 0x18f618581c30c7a 0x3c6664584d90f81 0x3c643e681df1ced) (w 0x131c786863d0036 0x1dbc645463d9916 0xd9c2c08e408edf 0x3906248848f06c2)) (q (w 0x178c11682c10f8d 0x263c720871d137a 0x2afc06d89408bc7 0x106c01a801b0bc6) (w 0x17cc25581bd0ede 0x178e0e18c8b0cb6 0xb14160841b003d 0x6f42f187e10fce))) (q (q (w 0x17cc26384d90956 0x7e0e18c8b0cb6 0x70c30481bd1a11 0x3c3431e801f0f8e) (w 0x20d41ec8c3a803f 0xec22f1c83f0f5a 0x1454585460986ce 0xb3c41a463d864e)) (q (w 0x2a4424c471d8fca 0x62462444998036 0x279c5158ca88edf 0x2a4676e87c29283) (w 0x157261dc0351519 0x3afa2aec597164e 0x322e00d830119ea 0x170a0b7c16f0f85)))))) (q (q (q (q (q (w 0x6fc68f45c387b2 0x11444394e418cbe 0x220c73bc85d10f6 0x3c360fa85be9dbb) (w 0x19ac4de86971dba 0x1f0c3e48d1b0f36 0xd400d8ced0c4a 0xb0411681c30b0a)) (q (w 0x197c2d28be5037e 0x187c51e850b078e 0x2f9672081330cba 0x16fc1e38c030a21) (w 0x210476e8bd50b62 0x1e6c33589bd0d2e 0xeac4c780350036 0xb14160822d06b2))) (q (q (w 0x131c3128585037e 0x187c6ee45b197ca 0x16c609985b119db 0x16c46eec61f19e1) (w 0x33b60998cec8b63 0x263c6348f2310a1 0x21c40a1832a90a3 0x35ac24981d710fa)) (q (w 0x21044f281f5157e 0x1b244de83d907a2 0x1e6c3e18e970e42 0x36c00d88d50d5a) (w 0xd408d8d1d00ca 0x201c68d8f228287 0x21440a1888310ba 0x6c145828903c6)))) (q (q (q (w 0xe0c25582af006a 0xb1406d82c1045a 0x216c31e88588287 0x10bc0a141e390c2) (w 0x33b40e181bf1732 0x37745f284c709a2 0x35820a1c6250b62 0x7c268892b151e)) (q (w 0x2f940a185b30b4a 0x230428841438c46 0x1e546ef41bf9ade 0x19720e1c83f0f5a) (w 0x3b2c436428984da 0x4943de428b90a6 0x12cc369432b90da 0xe0e45b88b91b4a))) (q (q (w 0x1a22217c3430df1 0xa4c14b8c631cfa 0x61c03682f08b63 0x201e0678e048da7) (w 0x21461c683950ad5 0x39fa115c31b0455 0x9cc37d44db89b6 0x22bc52c8cad0dce)) (q (w 0x1f2243ec2d10312 0x220e3e087cf0246 0x279641585151051 0x22e25f2cd311031) (w 0xb47104c6988ea 0x33b604881e911b6 0xc72698c189119d 0x1f0a602cc051e3a))))) (q (q (q (q (w 0x319428741dd83ba 0x35be57080a69ac3 0x88a6d2c70b0769 0x3b1a6eece811702) (w 0x1e6c2b48ddf8e7a 0xc9c47083b505e2 0x388604787c29c0b 0x2e162cb8b8516c9)) (q (w 0x38944e9845d04fd 0x1cfc296851b0e6e 0x389635686db0cd6 0xba21bfc37f18e1) (w 0x38044f94e418962 0x1e545354e0181d6 0x35c28e4e7d907e 0x219c4d18c9a9cff))) (q (q (w 0xb7c3f54c9b90d2 0xd6c4804ecb90f2 0x14322afc55f0ac2 0x314e26b8e7518a6) (w 0x1eda42fc85f15d5 0x270273ac7b508a2 0x345c4324edd8056 0x299403e4d1790ee)) (q (w 0x3c666ff87da94cb 0x1eca4fac02313e9 0xb444734f1d81de 0x239e3e387db0f46) (w 0x956147862304a9 0x188e05e80b90de9 0x22600180890cd1 0x26cc34c85b70ce5)))) (q (q (q (w 0x19a60988a728b6f 0xbcc68d85c514a1 0x10e432745c583ea 0x2cf437c85fd116a) (w 0x22bc3c486e705fe 0x22bc3af85bd0a92 0xbfc2da86508c9f 0x234448483568deb)) (q (w 0xd9c06e8bdc94a3 0x3b8e0738ee294e7 0x20f2484c90912f1 0x1eda790c7b70402) (w 0x1e8a792c84d00d6 0x36443e44f278402 0x35c07a88fc9e57 0x339c77648fd93e2))) (q (q (w 0x3cac47e896111fa 0x37aa47ecd1d12d2 0x148247ec8fd006a 0x8444a981e518fe) (w 0x3620f2c19f1452 0x25a654d811b006a 0x28a633884b10d31 0x1764301c77b0c05)) (q (w 0x2d742b68bf9181e 0x1a6c6c18a410b0e 0x77c16887710d5a 0x77c60786029ddb) (w 0x176477885bc8c07 0x2d742b68bf91dda 0x1a6c6c18a410d2e 0xb443b8843f0d5a))))))) (q (q (q (q (q (q (w 0x161c339839303be 0x17641a48b4c8bb3 0x271c2de82970726 0x1bb46c186970df6) (w 0xb443b8843f0d5a 0x17662c3867303be 0x175e38b85d708c5 0x1a341d9800d08d1)) (q (w 0x2b4c24480b706de 0xd141a585d70bca 0x235438b870b0df2 0x2bac4f38d831482) (w 0x1dc421f85af0e72 0x161c33981df05a2 0x6363808831031a 0xc445d485150a9d))) (q (q (w 0x360c52085b9031a 0x161c3018c0f0ce6 0x4b441885af0e72 0x214a0c6c1ff03f6) (w 0x6345bb899d12aa 0x1f0c0bf823b1496 0x7d47768c0f0c06 0x1ab434d85d903d6)) (q (w 0x1dc421f85af0e72 0x161c33981df05a2 0x45a0c6c83110fe 0x22cc1b7c0cd01b6) (w 0x634149822f04fa 0x16bc39c86ad0db6 0x63641882d103be 0x29dc089805b1b01)))) (q (q (q (w 0x13642878b4307f6 0x67c6f08dd480b7 0x16e623a8ce28a9f 0x175e2868abb14f1) (w 0x2be2380ce6b134d 0x7540eb8e6716a6 0x1ce65a886ad0d92 0x39642628e711501)) (q (w 0xc9c23a846892ab 0x271e2d98ddc933b 0x41a53bc36115bd 0x2bbc4e783750d4e) (w 0x36ba083c4bf11aa 0x12fe0b6834b0c5e 0x26d41e285791399 0x353c19b815b0ff6))) (q (q (w 0xe54466408f811e 0x1a9e07386ce872b 0x1fee01480231195 0xf9a360c0b10d81) (w 0x50c68443e797be 0x12241d748cd8326 0x2e745cd8980939b 0x11741d949cf88ba)) (q (w 0x30f222ec4eb07aa 0x15c4e04abb8246 0x15c6c34aef878a 0xdd25a1c33d0d06) (w 0x525a6cb3d0532 0x3a020acc15702b2 0x243c63243e787ce 0x3743f1490f978a))))) (q (q (q (q (w 0x2f163ca8890973b 0x1bbc11b84190bc9 0x2e343aa87570d02 0x6e40b585b50b2a) (w 0x32b41a2803f0022 0x1ab43648da103b2 0x2bac4f3866b0e7e 0x8de28a876d0722)) (q (w 0x1f0a20cc2d70f15 0x17d43b8459593f6 0x1d564708b5a8ddf 0x1f6a3abc9730fad) (w 0x1fec3e148e185a2 0x19bc16b88b292e7 0x2ecc55284828cdf 0x18843e84b5b8b2e))) (q (q (w 0x1f0c2c28a4c987b 0xc3454682110d3e 0x2bac00d80350616 0x35ac38f871b1482) (w 0x12ac26c87c101ba 0x1f540ef87cd0a1e 0x1f2c5ad88ab0fa6 0x135462c471f8faa)) (q (w 0x1c7e3ea871f14f2 0x1a6c65786d90569 0xeba36cc23b0db6 0x11ac23984fd083a) (w 0x1c5c3858327148a 0x11642484a4d91aa 0xbec656449189ee 0xca41d94c599892)))) (q (q (q (w 0x13dc247836300de 0xca623984fd08de 0x12be25684af0d15 0xca423580af0921) (w 0x2932248c3271e02 0x13f422c88df00de 0x1c2c38b87210922 0x273427f449191aa)) (q (w 0xd9c579841c939b 0x1a2c3588c21076a 0x27341e783c909f2 0x19ac39089070e7e) (w 0x104c20d8d1b1856 0x2c526441d864e 0x1f1c00480cd03be 0x1fc07480e50236))) (q (q (w 0x220c33f86a71c62 0x77e08887cf05e6 0x1f0c615870b0839 0x1f3c179867f03be) (w 0x1f0c68e8490883b 0xbcc33f841d03be 0x32e477141df8f9e 0x1f5c0ef8c3c883b)) (q (w 0xca423341df8836 0x2b438587170e42 0x33403c800911aa 0x3d646f581170232) (w 0x38e433f8e310f86 0x13dc56a811a8653 0x19fc46a8abf0e2e 0x2403c8f591bd6)))))) (q (q (q (q (q (w 0xca406d80e701ca 0x1f3c179888303be 0x1741a941df8222 0x1f6202ec3eb0736) (w 0x1f441928b170c36 0x1f5c27b862108d2 0x2f742498adf0aca 0xd841c487d50866)) (q (w 0xf141e383f71192 0x334243805d13ea 0x36c07280090056 0x1c8471c8c010236) (w 0x22bc46a875f0e2e 0x19fc0ef87cb0102 0xbcc4418f591bd6 0x300202ec1110f9e))) (q (q (w 0x220c02e87cd01d6 0xad20efc11105e6 0xc9611d8caf0392 0x13f430e85a10fa1) (w 0x187474543298f96 0x3343e58deb0652 0x1f5c3108e8a8653 0x1f643828ed9157a)) (q (w 0x37ac3e2867f0652 0x27cc03281df0f96 0x2f469d87db019a 0x3d6420e8e010012) (w 0x1f3c07581170222 0x1743e682f31106 0x446267810e80bb 0x19ec3ec8c4d0fa9)))) (q (q (q (w 0x2d3c35b41df8cee 0x1f6a194c23b0576 0x1f0a0efc67103be 0x19ec34c435391b6) (w 0x1f3a1f5cf3d0faa 0x1e4454641df83be 0x4cc01a830b061a 0x1ef4767886c883b)) (q (w 0x22dc3e7446992fe 0x13f638082c08923 0x2eb401a89a71375 0x212227ec61b09fa) (w 0x20543d9886917c2 0x168663b880110ca 0x189a30dc035150d 0x2a3413682670bde))) (q (q (w 0x17be27e80350616 0x1402310c6770a09 0x2b22064c4e30192 0x13f401a8a8d04ce) (w 0x323451246718616 0x158c00480790236 0x5d45c180f116e2 0x15d432e89110c36)) (q (w 0x2754029830d0196 0x2a3434f8d0104da 0x17bc338830b006a 0x24aa2b1c4fd1a72) (w 0x367c0ae46719742 0x3c4338853b1826 0x19742ba8563037e 0x275434f80530196))))) (q (q (q (q (w 0x34040ba891104da 0x17bc185830d151a 0x32e69c803509fa 0x5762698a8f09ad) (w 0x131c62083f90e95 0x32e4011809284db 0x8e01a81170232 0x8c5a58e4d0901)) (q (w 0x107409a43f9806a 0xc343a7824902ea 0xd470c82c10616 0xc2a20ec17f0036) (w 0x2712240c01b1a02 0x1b344c38135043a 0x262400d44d38036 0x120426982a9131a))) (q (q (w 0xaa60bf841d0036 0x10742408a571319 0x6c154830f02fe 0x107667788548553) (w 0x2802240c30b0035 0x6a154c7d30552 0x19b440e41df83be 0x2fc08b44d3903e)) (q (w 0x2fe01a828311d6 0x2fc27e8c3b0035 0x2fe00d830b04ce 0x3a8a141c30d0035) (w 0xd426944fd863e 0x19b443b44d38036 0xfcc1e0456390f2 0x85c10e8e6c8aeb)))) (q (q (q (w 0x21fa2f7c01b0506 0x2262336c8810cda 0x85c05f8671838e 0x143a33bc01b0506) (w 0x157e1f9855f15b6 0xed61b383270769 0x19ee28783c711bd 0x144433fc35b0b95)) (q (w 0x19ec2618a81158e 0x107403583b51bc6 0x233c363870b0abe 0x77c0f5821d0ac6) (w 0x382c10b84d30552 0x19b400d82830442 0xaf46b543b58bde 0x12ac5408c651bc6))) (q (q (w 0x134e5b98c72857b 0x134c6f18a951235 0x754361871b057a 0x7ac33383ab00d6) (w 0xa0c1108e0b0552 0x19dc71e866d0036 0x77c1da8bcd0bde 0x10741f98a6e8553)) (q (w 0x17bc1da8bcd0552 0x1f2c62082a983be 0xd415642bd83be 0x311c00d8c4d0036) (w 0xab600d8c471652 0x59c21580c11415 0x18346228ab709a2 0x77c00d8c4d017e))))))))) (q (q (q (q (q (q (q (q (w 0xab42d281350552 0x34fc1fc40c18552 0x2fc44c86e50756 0xa0c11085a5038e) (w 0x6c15482bd03be 0x2adc30a8424817f 0x16942d18135017e 0x77c15e83ab0552)) (q (w 0x1a7c18540bf8182 0x3134635865b0c32 0x30400d82a903be 0xedc3eb40bf817e) (w 0x2fc10e82828183 0x2a2415a40bf8036 0xab62ee8ed08553 0xc2c0ba801f0449))) (q (q (w 0x71c05f81df0036 0x85410d8e6c803f 0x7e141801b003e 0x8566218eb30bad) (w 0x33aa15ec60d1e2d 0x2fc4c680bf003e 0x2a6c07f8118803f 0x2c941538ab0817f)) (q (w 0x37c44808a930902 0x1874290801b0c82 0x31e21daced10baa 0xed600f83b50c7e) (w 0xf1c3d18be10f95 0x310c10a8c0b0fa2 0xed43ea898d0c3a 0xed600d80350f8a)))) (q (q (q (w 0x33e21dbc9bd1cf1 0x2a3c52d43f9876a 0x311c635892b0a42 0x1f540d285971abe) (w 0x71c3ec86750196 0x6c00f8133076a 0xd41da8a8d07f2 0x12ac4a0401f8036)) (q (w 0x7e00f81de876b 0x33aa0efcd390f85 0x7c3e182830422 0x11b461a42838036) (w 0x6c574828287f3 0x7c3e189450902 0x179c3eb401b8036 0xa0e07b86ce803f))) (q (q (w 0x46c07a87fb1db9 0x1c6404889030ed2 0xa9c1338ac91a92 0x814107830b026a) (w 0x2f82104c0350412 0x1fc08e426787b2 0x10960cf82c4883b 0xf442e082fd13a5)) (q (w 0x6c457875f0a92 0xa7c2c78e2887a3 0x303c00d82ff053a 0x6dc3e144818df2) (w 0x156e2ad87c289a7 0x20b22afc05d0f91 0x20cc415882317f6 0x163e00d8c6c8ac7))))) (q (q (q (q (w 0x21ea2eec01b11a9 0x17d45f545e79b9e 0x1e622f7c01b0836 0x163600d84b70b1a) (w 0xec230ac943107d 0xa4c0d7461996c2 0x1f2a0b4c1690476 0x33457c41af9e5a)) (q (w 0x1ac3c146418036 0x3a2442746679a22 0x92612487d68cdb 0x1f5a307c60f0fad) (w 0x17c43eb460d8c1a 0x19d647187d68be3 0x1f5a291c5d50a45 0x17ac3eb45ed8bda))) (q (q (w 0xc1600d83048bd7 0x94a17fc01b05fd 0x6c28242538baa 0x140600d85008a0b) (w 0x18d2305c60b0fad 0x6c31b46358036 0x18c600d86308c6f 0x10b2319c01b0c65)) (q (w 0x1754218442d8baa 0x16fe00d85be8863 0x19522ddc01b0b75 0x6c2de46558036) (w 0x194600d86508b7b 0x13fa281c01b0a05 0x6c32944ff8036 0x189e2ea86268ca7)))) (q (q (q (w 0xc02127c24f0fad 0x6c2e043018036 0x19de00d89048b83 0x28f2290c5d50a41) (w 0x6c45b467b8baa 0x1a7e00d8af88d17 0x1f5a361cb0d0fad 0x39a43eb46c7964e)) (q (w 0x1da600d88ae8d9b 0x22d23c8c01b1239 0x6c35647998036 0x1e6e00d879a8d5b) (w 0x19aa400c01b15d5 0x6c560466b8036 0x226659187d69107 0x305a2edc01b0bb5))) (q (q (w 0x17545e948af8036 0x22de2ea8bb8916b 0x1e7a46ac5d51775 0x6c596479f8036) (w 0x10a621487d691c7 0x297245cc01b1171 0x33ec3eb48eb8baa 0x22f600d88bc920b)) (q (w 0x2faa488cc870fad 0x6c66c491b8036 0x250e67b87d6923b 0x24524bfc5d51a51) (w 0x6c34c49158036 0x16ce2ea85b28d33 0x376a4c6c5d51859 0x6c45949c58baa)))))) (q (q (q (q (q (w 0x273600d8d969167 0x29624eac01b1bb1 0x6c44f4a018036 0x10ee00d843a913f) (w 0x32b2505c01b1c05 0x6c4dc4a258036 0x229600d88a49373 0x383a51ec01b16cd)) (q (w 0x6c6244a4d8036 0x296600d8e4894af 0x13c2274c01b09d1 0x6c70a44f18036) (w 0x2a1e00d8e4a94bb 0x1caa463c01b118d 0x1754678472b8baa 0x2b062ea8d9c9563))) (q (q (w 0x36f2563c01b19bd 0x6c4e94ad58baa 0x3f62ea80fc93a7 0x113a077c01b01dd) (w 0x1754402444f8036 0x5ee00d817a900b 0x23624a7c5d5129d 0x6c57a48d98baa)) (q (w 0xbc600d82f095d7 0x1f5a579c01b1945 0x33cc3eb424d849a 0x2afe00d8abe95eb) (w 0x3c2252fc5d514bd 0x6c7914af98036 0x2a8655087d6961b 0x1d3a405c5d51015)))) (q (q (q (w 0x17544dd474f8baa 0x1f600d807c9377 0x5820b2c01b02c9 0x59c3eb41618036) (w 0x29562ea8a5482cf 0x1e1a15dc01b0575 0x6c17547878036 0x2bc600d8af085d7)) (q (w 0x1db2522c01b1489 0x6c383476d8036 0x1fc600d87f08e0f 0x260a55ac01b1569) (w 0x6c68949838036 0x2c9600d8c069647 0x28ba2d4c5d50b51 0x6c7584a2f8036))) (q (q (w 0x21062ea8840964f 0x1122594c5d517f9 0x6c35b44498baa 0x17a62f487d68d6f) (w 0x12a2150c01b0541 0x6c74b44a98baa 0xe0e00d8382965b 0x1f5a24cc5d50931)) (q (w 0x31143eb455d8aba 0x1afe00d86be969f 0xdd25b0c01b1ded 0x6c2e143758036) (w 0x2d9e00d8f0e8b87 0x287a5b8c01b18f5 0x6c3694a1f8036 0x2dce00d8c968da7))))) (q (q (q (q (w 0x239a26dc4db0fad 0x31fc3eb48e78036 0x1dbe00d876e9743 0x345a5d6c01b1e39) (w 0x6c3234bb98036 0x299600d8a648c8f 0x38122dbc01b0b6d 0x6c2ec4bbb8036)) (q (w 0x271e2ea89c68bb3 0x217a2e2c01b0b89 0x1bd242fc5d50036 0x6c78646f58036) (w 0x193e00d864e97a7 0x1f5a39cc01b0e71 0x6c43e48ff91fe 0x180e00d860290fb))) (q (q (w 0x3892083c01b020d 0x17544664be18036 0x233600d8aba8bab 0x31a255dc01b1699) (w 0x6c11b4b4d8036 0x1d5600d8754846f 0xca25f5c01b18b1 0x6c24843298036)) (q (w 0x6e00d80c88923 0x1f5a064cc470fad 0x235c41642bd857a 0x20407281708faf) (w 0x21b2072c11b022e 0xd9c6e948d79cde 0x1cae47e872a97fb 0x244648888fb0589)))) (q (q (q (w 0x1e22603cdef1935 0x1dc2ee4c138ed2 0xdd203bc8fd0972 0x305e1fe87c91b22) (w 0x12e416b89d50571 0xf5c34c49d581ba 0x2140d088da9843 0x308441a48db8006)) (q (w 0x30b676b807c9843 0x197c32e85a31b1d 0x19ac28a8e348b47 0x215c23a8860987b) (w 0xae436e8502988b 0x1b7606e82cf0966 0x311e41588bd1051 0x3682624c8910fa5))) (q (q (w 0x31543034c598a7e 0x16fc65a85bc8c0f 0x31a66078ea498ab 0x20ac4148f111019) (w 0x31b6788880e98d7 0x20f2639c7771ca9 0x208a636c83b18da 0x31e6416882709d6)) (q (w 0x2d9a63dc23b0d3d 0x17cc3cc4c7f8476 0x37a4277416782ce 0x13be2ee8721120e) (w 0x22da643c0dd1619 0x43a45bc49f0882 0x432087c31d074a 0x24f43cd410d8896))))))) (q (q (q (q (q (q (w 0x1c9428243a5986a 0x325e0758d8c8897 0x26041818a5905b1 0x11d43f988430f7a) (w 0x5c43b4868b0dce 0x1a6443642d989e6 0x32b63b486e69947 0x1a2a65acb471071)) (q (w 0x32d66ae8cb508ea 0x210c48a8d1f1061 0x275c0b88cb50fe6 0x4cc0f58219042e) (w 0x131c26784ab025e 0x32d64a385a5172e 0x197a5aacded16a9 0x32d676885a5196a))) (q (q (w 0x336634c83c719a5 0x2292669c5a519a5 0x81c3e18cdf80d6 0x1ecc74c8ce383d6) (w 0x33644328cd317b6 0x131c4a384cb1a6a 0x2b046ae85a50956 0x14043e744cb996a)) (q (w 0x12ac26384cb08da 0x2b046ae87690e4a 0x100c5fa44cb996a 0x100c0b884ca8807) (w 0x131c2d289470ab2 0x187465a8ac1099e 0x32d42d985a50cbe 0xcae19588428997)))) (q (q (q (w 0x1ecc6718ded10c9 0x1e6c451863508ea 0x1e622acc2171aba 0x1944524ac188ea) (w 0x2e541e1886517eb 0x2b0418e8a0514b6 0x182c2f98559123e 0x7ac2d985a50cb6)) (q (w 0xcac10387c31aba 0x169432f84dd042e 0x261c0b885b316aa 0x5c410c8b5482e3) (w 0x11b43cc41718b66 0x5c43ec8a8f0a22 0x17cc30589871aba 0x5c62d985a50cb6))) (q (q (w 0x5c60b889871db1 0x85e72c897b1885 0x85c0b88c4d0abd 0x136432f417182e2) (w 0x334c5c4432b8b4a 0x1d7443244dd9a1e 0x1a64384885710ce 0x3c1c2908b850cd6)) (q (w 0x34d41d584ab0b4a 0x132c26e83c70c3a 0xcac6268d5d02e2 0x11b424844dd9a1e) (w 0xcac68784ab09ba 0xcae0b88c4d1aba 0x21da248c41b0d6d 0x16ca26ec8311a62))))) (q (q (q (q (w 0x2dcc5aa45598656 0x15640b887c90532 0x36aa3aec32b1aba 0x1af420188530a7a) (w 0x34c417244038432 0x26e40f98a590526 0x1cf420182eb0f7a 0x1ab43cd86ed0d92)) (q (w 0x210c43f88771976 0x192467f87c30eba 0x4040b881ad04de 0x16942ac84db0656) (w 0xf1c65146bd9aba 0x12ac26d8cbb14b6 0x1d762d2865f09b2 0x7ac5a386991071))) (q (q (w 0x357452d8b97078e 0x5c435e875d1976 0x136425584db0656 0x35742d285590cbe) (w 0x20e461087ac8d7b 0x20ea3aecd5d168e 0x1e6c5a3873d1c5a 0x28142e5853d1aba)) (q (w 0x1d7628987570eba 0x247e296873f0cd5 0x214c50285cb0a7a 0x21b43de8dfb15d6) (w 0x1d5c289875d10ee 0x275c1b087c31446 0x3a440f58219040e 0x9bc6ae86bd07ce)))) (q (q (q (w 0xcac0b8812f0266 0x197c26c84ab09b6 0xcae4c385a50ab2 0x15661378c4d1225) (w 0x357403e82d91071 0x1d5e46b87f28d7b 0x1f023aec699169a 0x155c72a49138f0e)) (q (w 0x23bc34887770e8e 0x3a622abc293052e 0x19242d7855716e6 0x1cf40b885a5035a) (w 0x15646ae879b137a 0x26e60f78eae92f7 0x1dce09781930ee5 0x125c5b283ab16c5))) (q (q (w 0x190c6ca8446892f 0x190e2d28d35109a 0x3a642d38ce30f6d 0x196c30886430b4a) (w 0x16944bd85150cbe 0x132c29084970c52 0x33540bf89ba8b4f 0x22542e54611907a)) (q (w 0x31b429e86111a6a 0x197c28a848b0f86 0x169c41b8821107a 0x1694099826f092e) (w 0x29043cd873d0a42 0x132c2ac8d5d0cd6 0x2a1a245c5b30fa2 0xbbc3f5883b059e)))))) (q (q (q (q (q (w 0x288c66585568b4f 0xad414c80dd02fe 0x16bc16787871496 0x14840b881ad0c92) (w 0x1ab434d86ed0476 0x35743cd89bd0e7a 0xcac2ac848b0b4e 0x18462ac87c90996)) (q (w 0x16cc2f984971835 0x169c30885a50cb6 0x122c11d879b137a 0x15646ae832b0a42) (w 0x25341af448b8996 0x169e5ce8836892f 0x16ca308c0dd10c1 0x1fca245c48b0c3a))) (q (q (w 0x3bc3de46118c22 0x1cf442188770806 0x1f22201cd5d0f36 0x18cc29e85d316e6) (w 0x5c43cd88a30806 0x33fc3e185f31aba 0x1134547892b14b6 0x1694783865f0cb6)) (q (w 0x156476c85590916 0x100e2d2848b1e0e 0x12ac6ae81ad05b1 0x9bc4a681eb0716) (w 0xe842e785590432 0x100c32d844d09be 0x3c1c195865f0996 0x86435e848b0b4a)))) (q (q (q (w 0xe2c1d085cf03d6 0x12ac226840309be 0x122c32f865b1e0e 0x132c0b8832b0ab2) (w 0xf9a0b8c1ad0b4a 0x52413d42198422 0x11d46dc414984fa 0x2c341b7869e84fb)) (q (w 0x8ec01a8deb0f9a 0x23c00442d98f8e 0x1f1414882d88657 0x157c5c180350616) (w 0xb6626784d90956 0x17dc24783630f95 0x1e6439080cf01a2 0xe2e20d85dd074a))) (q (q (w 0x28c65c80490229 0x2041c543a182ee 0xcfc6ae826f0742 0x1444236862914de) (w 0x39cc76b87d906ba 0x9bc49c855f0a22 0xe8606d8b0c8717 0x5dc05180490231)) (q (w 0x34741d0873a8093 0x124039807f0012 0xfec1c587c516de 0x24e42af871506ba) (w 0x13543e4892b0f9a 0x12ac2af84d1098e 0x321c3e3404985b2 0x1f3466287c10196))))) (q (q (q (q (w 0xd43e282d90956 0x3d02051c4c70092 0xa9c066870504e2 0x86c14881350d3e) (w 0x1f3c186830b1722 0x1f1c11d80351bd6 0x1f142558c850196 0xe2e02480a3006a)) (q (w 0xe2c1d0c1210f9d 0x246a051c2d90146 0xcba16cc415087e 0x100e25786b50836) (w 0xbe40bf8c9104f5 0x1e6c36b8a4b0576 0x105611d88010dbe 0x17d455e82750d6d))) (q (q (w 0x1f6c3ec841b074a 0x1f0a245c7c50f9a 0xf1c59344cb928a 0x13561668e7889a3) (w 0x137e045815b03d1 0x21b22acc1f3144d 0x137c00445a59d6e 0x2e640f087488ba7)) (q (w 0x190e00481e181e2 0x6da35ac15b13de 0x244f780f11a86 0x6de4f7819f09be) (w 0xb0a35ecb470f91 0x34dc4c6826912b6 0x256e4b782c284d3 0x27bc09a802704d1)))) (q (q (q (w 0x256c048808b0a46 0x9e4f7808b12ba 0x1f12134c2990601 0x79c0f586250d7a) (w 0x390c4e246bd8d6a 0x6dc01386bc92b7 0x6fa35ec0cb0c3a 0x24e42af853b0426)) (q (w 0x12644ad802b0262 0x36c07c80e912ba 0x79c29181190236 0x1af4616884292b7) (w 0x79c0f58d5d12b6 0x18743e281b7004e 0x1af606586250d6a 0x14ec2e481791181))) (q (q (w 0x23ea0bcccbf066e 0x79c35e81791a8a 0x6dc291802703d2 0x9e3e1861d0d6a) (w 0x5e20dbc6e10fb5 0x2a640048d4f02b6 0x5e64f7861d0a46 0x14e429b81db0a9d)) (q (w 0x2440cf88cb09be 0x25820bcc1790c4a 0x1c1427f41db9972 0x18746a68c77135a) (w 0x137c392817f0412 0x844107895d0ed2 0x3e407480350ece 0x1fec4ae42098232)))))))) (q (q (q (q (q (q (q (w 0x82608c811b0412 0x8220f0c1e10ba5 0x362013c02702f2 0x79c0ad8d8b1a8a) (w 0xc2a013c027006a 0x9c6a580350e9e 0x22c4ae88ac804f 0x82665682fe82f3)) (q (w 0x67c4658bc103c1 0x76c0ad8642833f 0x21841168ac882b7 0x14f43e289d30d3e) (w 0xe94517831f0a76 0x3cac1fe870503b7 0x6fa0f0c19f0a46 0x3bcc18f853b1dc2))) (q (q (w 0x1f1434f822d1592 0x24f41fe81db08da 0x148c79581e10f36 0x3340f38131033e) (w 0x28ea0adc15b0236 0x14ec0ce811b1a16 0x4d40a88d851486 0x5e40cf852302b6)) (q (w 0x29b44224027804e 0x12e41a84151932e 0x2c3432686b682b7 0x5e611d841b150e) (w 0x30f20cfcc1314d1 0x12ac33141db8b0e 0xa6423a8c2e83c3 0x3d3c46c84308973)))) (q (q (q (w 0x20b432388208a6f 0x174e2188f4e8a9f 0x223231cc6390bb9 0x265c4104643987e) (w 0x27d4004415182a2 0x1af624a87cc8d6b 0x24dc22084430a19 0x1d3c4fa8aaa8e9f)) (q (w 0x110c2168f4e8ecf 0x1fee3b380bd0a16 0x36dc4b58935077d 0x31d4220842d1bda) (w 0x1d9c06b80bd0ff6 0x27b4215474f8e9e 0x3d3c35984308ecf 0x110e4648443017a))) (q (q (w 0x26c421580f70ecd 0x21c3a780bd0886 0x2524232442b93e2 0xc7c31c44438a0a) (w 0x263c20880cd0786 0x27c421580870756 0x1c1403a88e68857 0xf1c50285050882)) (q (w 0x25401a83ab131e 0x2b8408c4075824a 0x1da43924465810e 0xeac4c7846500ea) (w 0xfdc3d140758a6e 0x119421085d288cb 0x10864f8842b017a 0xdf40bd84311da1))))) (q (q (q (q (w 0x110a1bec3c50c4a 0xdf418f833d16d2 0x1d9c18c872f078e 0x49403a87c30096) (w 0x35c3a78411019a 0x2f44f880870856 0x1f3c01a87c90842 0x240c3e1404b8e9e)) (q (w 0xcf624e811880eb 0x204c3ef84b30f19 0xdf640a881b0f52 0x1c12210c23b13f1) (w 0x1af2215c74f1da2 0x1c4438d811901b6 0x1044066842b08ce 0xd8405e8431011a))) (q (q (w 0x23401583c5067a 0x12c65c433d9746 0x1b24356404b867a 0x18dc2fa8642867b) (w 0x2b1c3e7442b8c66 0x1ab43338c988863 0x23f42454443944a 0x31e063800888cb)) (q (w 0xc6c18b8c651779 0x127606d876e8917 0x387229bc36114e1 0x67c1ba889f087e) (w 0x18641d9419f8ee2 0x174e13b807c8767 0xf9a30cc2d104d1 0x199e14c830503d6)))) (q (q (q (w 0x3592171c1b105c5 0xc6618c84c71766 0x55c2c18be90909 0x160e32b850a890b) (w 0x173a32bc937044d 0x17e446e46b397b6 0x47231bc6370c6a 0x1c0c22546bd80f2)) (q (w 0x126c32f444b8762 0x1c4640182528e07 0x221a097c12f032d 0x1414398868b1a42) (w 0x1f0a0cbc7690e4a 0x82c3e1472f809e 0x7d40f78b8c8417 0x12cc59f474f8372))) (q (q (w 0x20b23b3c68b1172 0x20fc40d88850c32 0x1b9c6454619910e 0x191a3b8cd1b0ed2) (w 0x191a3fdc84f0aa6 0x1a02401c2f307fa 0x20b2460c06f00da 0x7640bf82b10582)) (q (w 0x2c412c8c631182 0x9fc13d8b47045a 0x206c54588851d7e 0x1e6c36b87fb1006) (w 0xbcc3b8866b1266 0xbce1e38ea284b3 0x151429583430c61 0x15165c28d5e8687)))))) (q (q (q (q (q (w 0x1bc20d1c1a31445 0x123c24a803b1736 0x11dc2388363139a 0x247a24ac8fd0836) (w 0x3ca474a46f191fa 0x11d431047fb91fa 0x23f45a688528c43 0x177647e85dc9007)) (q (w 0xd8a356c8fd0d59 0x37c5d2436388de 0x1f5c1ba48d99e0a 0x1532473c8fd107e) (w 0xcf4448491f8e8e 0xcf647e87c310f6 0x24d6427860910f5 0x75a4a4c2ab0be1))) (q (q (w 0x23f40ea41d791fa 0x76647e81d883ab 0xc0a182c8fd0609 0x23f417f430391fa) (w 0x9fe47e827e85ff 0x9ea180c8fd0601 0x23f4140427b91fa 0x256e47e89988503)) (q (w 0x2b0a345c8fd0d15 0x23f455e496b91fa 0x1cc647e873092df 0x1da234fc8fd0d3d) (w 0x23f43cc476991fa 0x1e1647e87848f33 0x1e6a4bdc8fd170d 0x23f4400479b91fa)))) (q (q (q (w 0x19ae47e866a9003 0x2d22441c8fd1105 0x23f45e3498d91fa 0x1e7e47e879e931f) (w 0x22e24abc8fd12ad 0x23f408448b991fa 0x265e47e8b768213 0x246a45ec8fd1179)) (q (w 0x23f434c491b91fa 0x22fe47e88be8d33 0x327a4ccc8fd1c3d 0x23f43c549b191fa) (w 0x271647e8ce48f17 0x282a44fc8fd113d 0x23f451249cd91fa 0x27be47e8a4c93db))) (q (q (w 0x231a505c8fd1b71 0x23f44e948c791fa 0x289647e8f4093a7 0x35a2275c8fd09d5) (w 0x23f433c4a2f91fa 0x290e47e8af28cf3 0x2c32525c8fd157d 0x23f40a54a4d91fa)) (q (w 0xba647e82e88297 0xd7a03ec8fd00f9 0x23f430b435f91fa 0x1b1647e86c48c2f) (w 0x2bc23b1c8fd0ec5 0x23f45224a5991fa 0x1db647e876c948b 0x1fc2383c8fd0e0d))))) (q (q (q (q (w 0x23f44c147f191fa 0x296e47e8b249307 0xa8235bc8fd0d6d 0x23f459642a191fa) (w 0xe0e47e838294d3 0xfaa145c8fd0515 0x23f435f43eb91fa 0x29b647e8b608d7f)) (q (w 0x201a1bac8fd06e9 0x23f450f480791fa 0x16c647e85b0943f 0x2992323c8fd0c8d) (w 0x23f42db4a6591fa 0x2aae47e8bba8b6f 0x390242fc8fd10bd 0x23f437a4abd91fa))) (q (q (w 0x193e47e864e8deb 0x21f239cc8fd0e71 0x23f4083487d91fa 0x2afe47e8be0820f) (w 0x2fea466c8fd1199 0x23f42c64ac191fa 0x2b0e47e8bea8b1b 0x158a11bc8fd046d)) (q (w 0x23f4240456391fa 0x190647e86408903 0x1d52194c8fd0651 0x23f42f7475591fa) (w 0x117647e845c8bdf 0x1bba564c8fd1699 0x23f42c746ef91fa 0xf4647e83d08b1f)))) (q (q (q (w 0x1d7255dc8fd1575 0x23f4616475d91fa 0x110e47e844295d7 0x9a225cc8fd0971) (w 0x23f413e426991fa 0x2bc647e8c2084fb 0x10620edc8fd03b5 0x23f431c441991fa)) (q (w 0x2bce47e8c7a8c73 0x10521d2c8fd0749 0x23f463c441591fa 0x28a647e8a28961b) (w 0x321a277c8fd09dd 0x23f461e4b2591fa 0x59e47e8166965b 0x311a22dc8fd08b5))) (q (q (w 0x23f41044b4991fa 0x52647e81488413 0xb620bcc8fd02f1 0x23f42a742d991fa) (w 0x67e47e819e8a9f 0x199a2e9c8fd0ba5 0x23f424c466791fa 0x125e47e84968933)) (q (w 0x1d9a0cbc8fd032d 0x23f430c476791fa 0x96647e82588c33 0x9fa248c8fd0921) (w 0x2a2c47ec6ad0db6 0x27725a6c81b0f86 0x253c12649dd806a 0x5760ae8e58849b))))))) (q (q (q (q (q (q (w 0x1ca2027cdf5009d 0xf1c34c4729912a 0x112e035844a912b 0x253e0f9806b03a9) (w 0x2d566d0873f0cd5 0x2c124e7c0cf139d 0x39c0a84b05992a 0x1ec5e140e781ea)) (q (w 0xadc148869c80f7 0x276c12a469d8602 0x371c334425583ce 0x140018cfd04aa) (w 0x22c46581e7006a 0x1f43e4466982ae 0xfcc2e3822693b7 0xd741a7802e844f))) (q (q (w 0xd3e2888a6f005f 0x1484113802f0a21 0x19a47a781e70c4a 0xce2017c1570116) (w 0x4c40178037806e 0x1ec0018cfd04aa 0x232c00286690c4a 0x29d2017c1570116)) (q (w 0xbc2ba83330aee 0x187c0f38521044e 0x7a43348f4f0c4a 0x29d2017c08b02ae) (w 0x142c45b85770cfe 0x79c1ff803683cf 0x189403d813103d2 0x9540178e3f0c3e)))) (q (q (q (w 0x232c002800319fa 0x19a47a781570116 0xdc261834e806f 0x22c334861f005e) (w 0x26cc3ed402f82ae 0xbe06b802e806f 0x309203dc7170bb9 0x8cc13241e786d6)) (q (w 0xb2c14e8601018a 0x1aec34283150d5e 0x10415b40c5828e 0x26f42ab41e9856a) (w 0x1f428a82cd0e7e 0x26cc44f866b0f36 0x20f2113c87b168e 0x15cc207423394fa))) (q (q (w 0x42c48280090116 0x1e8a085cf5700be 0x241c27f83d71722 0x157c4bd87d50bba) (w 0x1f6c3e684b109e6 0x9966cf800884ab 0xad218aca990655 0x1b5c34d8de705f2)) (q (w 0xcae11d879b0d5a 0xfb219cc2371659 0x41c44f434f819a 0x1614596410785be) (w 0xc9c6d285dc85bf 0x130e0688ad6881f 0xaec06d8d4b0231 0x131c5a7450b82fe))))) (q (q (q (q (w 0x6860d08ee48c03 0x388a322c6451035 0xd5c12e834b8696 0x1b9c3928303060a) (w 0x14a629485e08cd3 0x19e233fc8dd0c65 0x87c3a846bb8956 0x16fc0dd86688ea3)) (q (w 0x12c4362481b8b82 0xa261448c3a8d8b 0x28e05188cb8616 0x1a7a53ec14104fd) (w 0x2cb611d8ad796a6 0x295a5b0c6db0501 0x1ab434d82b708aa 0x24fc5b086ac856f))) (q (q (w 0x2d86066827e88ab 0x27b25b2c1370501 0x35cc3564b69927e 0x21925b9c867104e) (w 0x2dde41d87b5024a 0x1e525c1c151150d 0x1f0a5c2c1eb0b9e 0x6344464b879c26)) (q (w 0x2a1c17c8af2831b 0x2e3637686ac95e7 0x20e25cbc0db0575 0x17d4362865105a2) (w 0x2e7610987c28d8b 0x1b0a37ac6f50c65 0x1a543cd46c38b3a 0x6d432a4695957e)))) (q (q (q (w 0x16ec2de812d09f2 0x17f45e48c610dee 0xba432585ba89f3 0xa5431884f907c2) (w 0x252c3af877f0536 0x11d4400876913a6 0x38bc19b839687c3 0x9cc15a43978006)) (q (w 0x230434485b10302 0xa5c14982f902ca 0x1f0a139c6c905fa 0x12c08d44f99532) (w 0x274a2fec0910b7b 0x25aa325c8b917e2 0x6042c9437186e2 0x3c00888bc8b27))) (q (q (w 0x104021876c8023 0x218c08488568083 0x1f1a021c7e7106e 0x64c3e141098476) (w 0x2afe4608c628327 0xa02590c5131641 0xab60a08ec7055a 0x263235dc6bb0d15)) (q (w 0xb3433b498d878e 0x2426484874c8cef 0x1f0a5d2c4cf0fd1 0x1cc43ed4425884a) (w 0x2eee25c87d49767 0x232a5e0c8e30e49 0xff434f4bc78956 0x1fc63f887c29793)))))) (q (q (q (q (q (w 0x100a5edc13704fd 0x22e438b8c390682 0x108a1a0c5dd0d16 0x2e6c25d83cf0e1a) (w 0x1a2c45c893d0e12 0x30c2201c79b0cd6 0x8140974423874a 0x100c3ed412f806a)) (q (w 0x5a617b8168840b 0x1cd437b80df13dd 0x20044f38f050a2e 0x12ee26a83028807) (w 0xe3e2378473071d 0x224c193840d07aa 0x20a44118b0d0e1b 0x1cc441949ef905a))) (q (q (w 0x1cc25f0c8251cc6 0x1e7c76d4be988ea 0x81e103877297d7 0x1dce42584eb10e5) (w 0x214c43f83671125 0x2fc623a8e27188a 0x20044f386451ced 0x26cc0b489788c8b)) (q (w 0x200436f87690dce 0xe925fdcdff13cf 0x398c5864c1388da 0x1e4620d87909837) (w 0x2ee2610c4ed0c71 0xb440cf4c259176 0xf8629f83e0833f 0x260a616c60d1acd)))) (q (q (q (w 0x221443b887f07aa 0x1aca617c85310c2 0x2b0458842138426 0x158e35686ed0ac6) (w 0x1ace2068b2310a5 0x75a0a4ce570291 0x1dba560c1d91a5e 0xeb42494b1185a2)) (q (w 0x4c411143ad8d32 0xf9c6b38b8b11d6 0x19fa098c5970b66 0x136c65d45b385ba) (w 0x23ae0b181488cff 0x20c4581896f1065 0xef61de8b3a9717 0x2cee4138e630e99))) (q (q (w 0x14f45f186e90c61 0x17d42e785cb03d6 0x2f8c56c86308b97 0x1e4c3c786ed1146) (w 0xb442e585850ca2 0xd2431b45cb8bea 0x311477d86210c63 0x18de430829910ae)) (q (w 0x17020a5c1890295 0x140a334c3d50cd2 0x19421e4c3c9097a 0x16ca25ec78b0732) (w 0xdd43bf847b05b6 0x17d458187691716 0x19a22d9c8311066 0x7fc0a446698ebe))))) (q (q (q (q (w 0x220a4c2cd0596 0x19dc33444298852 0x251c45846698dce 0x2c8c413467796da) (w 0x1acc44246e99062 0x26045b846b39646 0x20342d98b468f1f 0x52413445b3904e)) (q (w 0x1be423c8b708293 0xad237cc3c9114e 0x23b42e84793830a 0x281418e89310aaa) (w 0x3b60768d3b084e 0x36c1b0850716cd 0x10440c48c931472 0x3b626680ec884f))) (q (q (w 0x27d2283c8dd13a5 0x21522aac009078e 0x112432e48a39bfe 0x23a43274449898e) (w 0x30242c382f90796 0x20b441981f50dde 0x1d7c41188311056 0x23fc45543cb8ed2)) (q (w 0x3afc14c818c8c9f 0x215c6f78bdc8ddf 0x199a474c8671163 0x24c641888ed971a) (w 0x2b22194c5f30651 0x1a8c1c483c1078e 0x2c5a1e0c0030666 0x13ac20688a708f2)))) (w 0x94787aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(8,517972787932028935),(10,1035928528602734689),(12,130868802688602808906743815),(13,871575679870109442291643645984),(15,16443531378),(17,927847637788606608),(19,614088081851533396103169728558),(23,1058469619772547207),(25,1053970420540760265),(26,1581239),(27,1134942844185083936),(32,58830448975883),(33,623989487689375270816709279792),(35,9150512881256066572303),(36,1139532214645448737),(37,14161666199),(39,8633913992795529773191),(44,792727003308638254),(45,9335133493865563267217),(46,15032918049),(49,139104932823257),(52,12322888955985366491143),(56,2877773149089082458118),(58,13892796462),(59,4612167953620597448730),(61,343),(62,35737886392352),(68,8486434621845811880075),(71,1058472919918043271),(81,1139547058119532577),(83,113809789468811),(95,981886983818297482),(96,70730462468694406227099762),(97,120410080764051),(98,38091735721478972322813673483535752210114934816774),(99,815237853881647238),(100,139104060088434),(101,16980123835),(105,9262120979),(111,1824007880823758854),(114,8265073695707928616993),(115,1135012669616644157),(118,5132046386646613168019437572563091),(119,292764765259038737),(125,8634062628076712550547),(126,986391132329042035),(131,4612122903327518466074),(132,102262299353139),(133,12254373960559955087875172556066822810249297393836624140435570),(134,990911229328597146),(135,8117522270465593417882),(136,1139531112785330316),(137,123709353599116),(144,85771571437601),(150,222104838832168),(151,1058472369222705325),(152,5132063720829809807808134523363443),(157,31131758528153741401669642),(161,1139534413333717165),(164,29233489526839273614802042554935602216717250838560),(165,50180527311265766704083018114509692972),(166,100616656707630),(167,1085463728806281351),(168,1135012671697158205),(172,824254950284402785),(173,12765709912188456771610),(174,136905372737693),(175,1035941725024346262),(176,747786514375157185341655736334),(178,1072075721242671580855396352014),(179,614088989394430290376474165304),(180,6368961373794592712843636861444142),(183,1058448728111824942),(184,139104395567159),(187,62871669594184056575180936),(188,4612203982416274448410),(189,1117019163707097185),(190,1085481872359063724),(198,623996741834561727563032961079),(199,32038452888361113923944458),(201,102815948431406),(202,132502896615563),(203,623994323392437524115768410144),(207,309521281802300121991927521312),(208,1062978719373975691),(209,9335137998015013806219),(210,76473450479738993033724076),(211,8634112168222302503083),(215,113259361722383),(219,14020660469653528346684),(223,1117024664621424808),(224,114363102445614),(225,7464521003396424265348751385165871),(230,3288653839),(231,9150639026582431858895),(233,11142342363015744405542),(234,1360113478899417102),(235,1360113478899384334),(236,1360112928808026126),(237,4612203994514123972650),(238,97318255845422),(239,139101174456366),(240,139104597409885),(241,7261716727097430491967127309467727),(242,76170997641370311213834382),(243,13355924648407215857675),(244,1414163272303001611),(257,33851841631294956146851856),(258,623956237764764398130567888928),(259,8892366574258851537069),(260,35738154893360),(261,97318121644078),(265,1085497266796880017),(266,139104932864145),(267,139104932995297),(268,1139543212648046767),(275,39881586242154793436902133908132724768),(276,8634112159971199967296),(277,1121528814138679501),(281,8633941019883402027051),(283,2515303550009019421672902249234470),(288,1558330689328922698),(289,34456525915544702910005266),(290,72844680538322124993282214),(292,102816485367922),(294,986391135013396614),(295,102816350888050),(297,819754100241612915),(298,9298140851200600956961),(300,614090803521155609590000640032),(303,869290946491195534),(306,91819019976842),(307,4169428074854378496017),(308,11806461178467179749408),(310,139104395993307),(312,13892763793),(313,71950834144088291674063033848939421714),(317,1396146674501828646),(318,544997684231807032),(319,1396146674501730326),(320,1396146124410372118),(321,14698274955),(322,12282183818),(324,1139547059932111033),(325,74962256262181963698995232),(336,508963388043436046),(337,827018908129880225243970019375),(338,824256598410469415),(340,6368825186185023938097789209231366),(341,16443187382),(342,7261870236191087621675607182925846),(346,1414163272303001642),(347,18136064257743956060880902),(348,1414163272302936090),(349,517946396431958042),(350,1139542662825025650),(351,114363102224523),(356,842273747042099354),(364,63228496027733),(367,1067416340786896938),(368,12765561280206010277917),(369,32038784983802034270830602),(370,37478951172067865624117276),(371,1058472370161959051),(372,66526963794000),(373,792356585258722879859044245536),(374,100615649910926),(375,8486484144393913065499),(376,463901001343385614),(377,932353984046964811),(378,1035941176878358592),(383,1441187618913452080),(384,1441187618913452064),(385,1441187618913386528),(386,1441187618644951072),(387,120406322323590),(388,1121502422235472017),(394,1058472919918043274),(396,9335137998014946959561),(401,67797402372312750923445173886997069834),(402,6369444173129812637842476311650351),(404,74054824005140013426073642),(405,34759015656392788417978390),(407,103375185313602399072010312),(408,102816082665619),(409,1085481323139809415),(410,8560329705973458714759),(412,307043890308155370335036063782),(414,72544183036792158325964814),(416,34760380886610823061553184),(417,113652235457531251960594505),(421,36271648864110448331882540),(423,12618253053189897805903),(424,1558308699163549722),(425,8486322022506594091054),(426,1414190210337841178),(427,12987016787981637378080),(428,128657693171867),(431,792349332072929274772731658272),(433,240187873967636276871535149062),(439,221207),(440,20771337609745171374369273957776424987),(441,13893034119),(442,35738154893344),(446,7140002459412134470337658932871200),(447,1058459725174530187),(449,65894057930196371574030368),(453,1139532211491332129),(455,55497418999626703238283494254405312582),(458,37480722275687667310362664),(459,70730683825116388485349511),(460,33853944816850376856010792),(461,113813212414094),(463,139102986543307),(464,123155772473377),(466,63228026224662),(468,120410617364573),(470,856683827031219585549185794063),(471,1504246261309063238),(472,1504246261309063182),(473,100948663623589305692340238),(474,126039851265291479041925175),(475,69953138594112420575669741950050074664),(478,8634071641874446803142),(480,2821381867769849424746181357242537023934046240),(484,12987070831176561827872),(485,343045836792533026644470498924601765388321),(488,36574175403863393710907425),(493,15200626076826045120544),(495,1824019977129828369),(496,37783396483986388672765985),(499,139104396075184),(501,1080977166776893472),(502,12618090917005437296662),(506,9298172442926432616593),(508,1540350377290588182),(509,123709286916241),(510,136352328237113),(512,123709555286161),(513,156547503123621810774721815406921537290246),(517,109412029908202684592807978),(518,12987016787981905813536),(519,56630151036942),(522,433321934859523318918655778842),(523,842273747646120104),(524,4612231017210392829981),(526,96217603424401),(528,111830250545370408382062647),(529,103371644061222677013790742),(530,129205166882862),(531,7342858740377850935391221648416815),(532,8117553767071521751154),(533,931007081019835621766788350008),(534,116562393710707),(535,1837517581872365639),(536,106394770294026694112182304),(541,931043344219167655751412285492),(542,911161652310523858267926855728),(545,69520835506133846121111594),(547,1085495068377948360),(548,139103322202227),(549,240186966941230172021448769553),(551,9150666050926625734753),(552,13651108587333000847410),(553,7464540824947335925644485429248047),(554,569520124632220564321810636822),(557,11142315338119445266446),(558,100949475338874791158538254),(559,96768433111086),(561,188022394601542),(562,9298276025716184080472),(563,188022394601494),(564,871584749913169861407822020640),(565,188021991850006),(576,4237642536536581450522740695042061408007585844),(578,71032730817071915745009831),(581,132506252320925),(583,1558296054712647754),(584,63779392675890),(585,1558296054712582170),(586,57495885442121480643095486070796730374),(587,6490985159134950370192605347315744),(588,70730204155719028157448218),(590,698116770141528111),(595,990912328102002771),(596,986399379404505203),(599,1747449987975569480),(604,4464621025926280831008),(605,276896101591522423837693441029671919413272714743709728),(606,517249969361719402666559716810647616716840),(607,4132543599405718667321),(609,6936809416135193485118697044631562),(613,12953428014),(614,139104395944141),(616,12987642854858415677472),(617,1058448728715903022),(618,4125806661722910743014262085153365794906062888),(619,136904298856605),(621,139102516387954),(622,6125901788082387373775800200724527),(623,127005338452103),(624,9298240005718076661856),(625,12987016787981636993041),(627,8486430074260350001227),(628,871585959134056323021737304096),(629,508960090113040416),(630,4243124977508542398470),(631,299616249703458678612812840966),(632,4243233078743476396079),(636,13892739118),(637,139102248304749),(638,936862531476611143),(639,1585320401323098192),(640,1585320401323098144),(641,1585320401323032608),(642,1585320401054597152),(643,2454448891441507397899174631841836),(644,139104395993293),(645,7121231436402638938167),(654,113809789468807),(656,15436898419),(657,15705333875),(660,111829918476949987696984103),(666,1080990368231456839),(667,114363102257227),(668,7637848362908904669318),(672,13577312604388663763017),(674,9335137998015014060238),(679,72542633564303475236790304),(681,9150512907648506642489),(682,932328145792614481),(683,4126125166683064173642484422395012804478689324),(684,292766414526455825),(685,1121528812326428718),(686,76473450479738444485828722),(687,15033958433),(689,2810220604971200145270761616913607527751876640),(698,1085491219147604110),(705,9335156013512968044752),(710,563013732679770189),(711,11806425149670160793647),(712,33853944816841031007174696),(713,2515288693821337037996725352390699),(714,8633913987295756763182),(717,9150670557278186627245),(720,594280740356679559741478928480),(721,1139543211641471157),(722,9298276029017134923869),(723,8043645193032022056987),(724,72544293987523164351414387),(725,9298244509316563935374),(726,623994324019996184319509495980),(728,960732746783178471124440047654),(729,23021416385291244765016120816240481797694198071328),(731,37783101264017565820608544),(732,12987070844371908952093),(733,1657386792527921232),(734,14161666190),(735,1657386792527724592),(736,1657386792259289136),(737,13577312604387052888081),(738,36574175444396339576037408),(741,4888575735319791783350985038454816),(742,765690008891220007),(745,2398324453952643661847),(746,9335065914029274144883),(747,136904298954897),(748,2535598340221989594370845293576240),(749,940939013525403965817992208413),(750,428),(753,7464540824947335871627681333772336),(755,9150666053128802877545),(756,8338874180054748971122),(757,134705409843314),(758,134705409581170),(759,563016481593114715),(760,1099002567986659442),(766,14161666223),(768,1139534415481184370),(769,2535598340524442603861469882122289),(771,307045401834279191255468556294),(772,12322906976431257542670),(773,139104664330354),(774,139104664068210),(775,134704470073458),(776,9150566931048664883227),(778,886437612163876186140134916160),(779,747788327911460538984306098190),(780,6490995069910590485377454237941792),(781,1117024661936652432),(784,1585333595798110240),(785,1058466322848080019),(787,136354878374003),(790,4464621008333423509521),(792,511804786755282130628301400631031204552748),(793,1693419988130267192),(794,1693419988130136120),(795,281388759007465396295782325568666292122639438541324320),(796,5503500310),(798,108203325485551235583762511),(800,83016886444082),(801,1135043460572610649),(802,594281949503914148650256588912),(803,508942495779250208),(805,72844274430684240670031904),(807,1139534415481397362),(808,1711436585663037500),(809,1711436585662906428),(810,1711436585126035516),(811,71335294344914990272250065),(818,129207784128651),(819,792358098593123057195991621664),(820,68457675951880885720917222854052151328),(821,424),(822,8855364976076176875535),(823,4612194957624229470234),(824,1053945129088679983),(825,563009333223759931),(826,842271545871089778),(827,9335137998014544208072),(828,9335043359741414219832),(829,1117027412326383731),(830,96718677764131256539545629),(831,1139543210298941554),(832,213856219643910),(833,1035941727305842822),(834,216055242899462),(835,164380478373928),(836,213308745809960),(837,53332488683552),(838,222652312666118),(839,224851335921670),(840,224853617901608),(841,9150639008432972570679),(842,299615947804099218073278840870),(843,3481969),(844,53332488618016),(845,3547451),(846,53175488961148411874944578649900449818),(847,30790016974870),(848,1612416766616289318),(849,76473708761179823164465352),(850,3186971),(851,11745337483),(854,432),(855,216057524879400),(856,3187043),(857,106394622792125094088638496),(858,936862532081172618),(859,63779392602162),(860,3186983),(861,76469022639588679740751904),(862,84672462856327),(863,8855220860884947009568),(864,1346604327673872390),(865,9335174026811630264434),(866,7707870304558286183982522149068859),(867,1139540463198052466),(868,3547439),(869,128658296430691),(870,139103322153074),(871,11745312907),(872,139103322177693),(873,3800385095994014294027),(874,1558357077675171866),(875,3449143),(876,1072109273214080734491128037431),(877,3547447),(878,240187873635531824351873859613),(879,3416379),(880,14020088512500852293692),(881,1085468127255675049),(882,130307833077937),(884,106394622720056504598609952),(886,3547457),(887,41875712499088503712552542970529128503),(888,57181517660198),(889,3285347),(890,63145956778113885530151118148204986424),(891,222656742391880),(892,123323420671536547729367072),(893,11806479192865622130736),(895,8634112168221497196715),(896,16711688363),(897,1139540462795317403),(898,16644833369),(899,486447589735653418),(900,3481935),(901,3514703),(902,58492806419150407278871016666615636000),(903,91282533105685083189534734),(904,9335043393282626437235),(905,85766269542459),(906,139103322177681),(907,3514711),(908,9150666048179390709904),(909,3416411),(910,7600923335263932358715),(911,76472860102853946772422715),(912,3514715),(913,911181903773496907051444265040),(915,8670951612624504545455),(916,8080651302515938771098),(917,623996741465770981068261556284),(918,8855274904080005603375),(919,8633913992795328397358),(920,563003285842886688),(921,222659225526348),(924,7120708955069625843726),(925,12282183827),(926,3449191),(927,3481959),(928,1058448727910498350),(929,7464483870335431241857682461565031),(930,8633913996085943459883),(932,102814673166478),(933,139104395993304),(934,12987070831177367224352),(935,37480722140570882396266543),(936,1085494517749325969),(937,132503232192558),(938,481935193277063238),(939,9150593986733705986141),(940,33853944816845430664527916),(942,74961665939322517894856736),(944,103371422700243763445039126),(945,11806461178465904492561),(946,1139540460647653546),(947,72543592885088743304986653),(948,413),(949,14698340499),(950,58830449360938),(951,481918149437284378),(952,614090802119094909275252056096),(953,72544035606949261717733408),(954,623996742093032377856596467912),(958,11585118278274758623261),(960,1139544861915750605),(961,8486430115490425069607),(962,37783396497502685851615297),(963,11806208973589243494429),(965,563016481593065532),(966,12987016787981905428497),(967,123323420671523352381849632),(968,4612208499212188868637),(969,11585037196439035723821),(970,1080969473349263407),(971,1823996883291488266),(972,66528238829624),(973,420),(974,36573880323514957748928556),(975,517970588104065103),(976,100065692762255),(979,76473708761182573151494313),(989,34456525915544702910005271),(1003,8855301948774091194429),(1006,96768432914478),(1016,96722736381093845670412320),(1018,103371644061172647422713878),(1019,436884901942657053),(1020,842273747041992855),(1021,9297861653862831218720),(1022,76473708761182573487063239),(1023,1139547611030438069),(1024,416),(1025,9150512855414859218976),(1026,626472622171607639805522198643),(1027,1396148323769171987),(1028,129206576603275),(1029,70730241049186286936604787),(1037,4594454426482128090202614201080816715860148256),(1047,13577857549290095378480),(1056,916146359718113023418067058738),(1064,1630361895557537869),(1071,8634112174264918368306),(1077,111225787599529899735916561),(1082,129205167022126),(1086,37782879758955350617096239),(1089,481935743771099215),(1092,842273747176341672),(1093,11437814574651831443511),(1095,8855446057364291846193),(1096,11142315338119512449038),(1097,12322934004627232383050),(1098,114905475416096),(1099,13872496542763753201720),(1100,1139540462795399282),(1101,2941249),(1102,9150621011627119288416),(1103,35738154827808),(1104,1058459725644046478),(1105,623984043648857289119037251616),(1106,463901001410535438),(1107,12987052816778052313120),(1108,91268994965550),(1109,139103322202320),(1110,1532058),(1111,7707625170669437038695704552898632),(1112,856722215075089790353680367642),(1113,32989308665882),(1114,70730278001253119375802483),(1115,990912329109028979),(1116,53332220182560),(1117,8855473062466563088465),(1118,517972787932479526),(1119,544999334170386520),(1120,1751943688910684175),(1121,119311240405195),(1122,9335137995815923720368),(1123,508963937799495697),(1124,116562259992721),(1125,139104865714369),(1126,436899197003243549),(1127,11142297321521979711530),(1128,11806425149669892284448),(1129,8855419025868775497821),(1130,1058469622188712051),(1131,9150593986731289845789),(1132,7504776311600451459762425027584006),(1133,1058472368484507787),(1134,33853797224871843798065196),(1135,1504258905759932430),(1136,138542827675707),(1137,3383355),(1138,11437526296992653131814),(1139,72542633564357355064721440),(1140,856725237611053849034976133146),(1141,51509653781110971594074648733632790567),(1142,76473450479681260552118304),(1143,220455571390504),(1144,114363102445713),(1145,1139543212648366288),(1146,7490080713748104462364),(1147,123709823869082),(1148,1139543212648317130),(1149,842269349062525062),(1150,30790016876566),(1151,1139534414810308722),(1152,132506252411087),(1153,13892968602),(1154,9003029042994028437618),(1155,3514721),(1156,309514329630174497402702463008),(1157,29319845686888028321480733),(1158,106114751733806),(1159,1085491220086915229),(1160,842269347921576050),(1161,11806618804454070616096),(1162,292766414593589277),(1163,856725237389638863760793190426),(1164,113810862383150),(1165,63779392733266),(1166,13577312602188029493265),(1167,15053047625036465766440),(1168,10537361542),(1169,3099395317540793450536),(1170,70730646945145091490701512),(1171,139103322177743),(1172,1794235),(1173,139103322218696),(1174,1135039063399211201),(1175,139102986444973),(1176,5132063720829809605076324517863456),(1177,3481903),(1178,827016490425814930981164548110),(1179,123709286916303),(1180,85771571175457),(1181,14698111110),(1182,3449175),(1183,8486511180284925698087),(1184,126039851738181534543732791),(1185,864753805920100416),(1186,12953444525),(1187,61151627521332319459823603763085172768),(1188,8338874178955505975410),(1189,3416445),(1190,9150593972441799458873),(1191,11142189240628413808657),(1192,13893066891),(1193,106114953126063),(1194,136905372737755),(1195,11806479223652350337056),(1196,8486322022507198136366),(1197,562985690770702365),(1198,12550627462),(1199,93696215650149293718151206),(1200,102816082477195),(1201,864771402401169472),(1202,113811198787734),(1203,132504104665134),(1204,12953174150),(1205,563003285842837578),(1206,126451555590243),(1207,563016481593032760),(1208,842273747645841542),(1209,1058448726903808046),(1210,120406926246022),(1211,1008908579233275962),(1212,11806479192865622130720),(1213,508960090381549647),(1214,936862533691826311),(1215,9297807598024261525520),(1216,224306882355276),(1217,481941791085035599),(1218,123708951339183),(1219,16174817453),(1220,132504104632488),(1221,188031051546646),(1222,596758430023418982762189094944),(1223,7708107968796173888456230609363004),(1224,15200986380191813951568),(1225,1035947768780996691),(1226,1499200),(1227,563012083009781840),(1228,747805852612901954708832616486),(1229,8486340029205837258813),(1230,12618117938603604172822),(1231,9298212941231439749181),(1232,13208413754460270542886),(1233,8634112177563386011744),(1234,100065894056075),(1235,12953485483),(1236,9150670557827942449320),(1237,8892344074404670046384),(1238,1135030266030686301),(1239,113813011087535),(1240,6125438744705404038538038238920710),(1241,562985691509030944),(1242,1040445877024571527),(1243,136351858475181),(1244,487304290122605574295806762269036482232358),(1245,842273197957398643),(1246,3449203),(1247,8634058125027579388042),(1248,8634058125027579117706),(1249,9298244509318241452204),(1250,4612194984014454849553),(1251,5132063720829809704225343093735539),(1252,623996742093032377854448730280),(1253,623996742093032377855052742828),(1254,517972787932512298),(1255,826973266125254940452681342999),(1256,8486484158686758821927),(1257,66527433523256),(1258,940939013525403961419945697309),(1259,98967926169768),(1260,1163287),(1261,105556874756128),(1262,106115355795602),(1263,1918659564040838266886),(1264,32340684347767820887670790),(1265,8043645193034236928064),(1266,8634112156672665083962),(1267,309519770349661499355042267168),(1268,13892706350),(1269,129207382007947),(1270,26391433527334),(1271,3925385812065101429113193698000107013702893600),(1272,12282159242),(1273,14698127502),(1274,114363102060679),(1275,14698537099),(1276,13651153631026661179442),(1277,8633913992245169733770),(1278,1630433364417462346),(1279,136343804387383),(1280,481918149437308975),(1281,120960977617083),(1282,132505379938511),(1283,911194596387658596399815712833),(1284,1261591),(1285,544997684231733304),(1286,13355827335),(1287,13893189767),(1288,13208332681418425950255),(1289,13892763783),(1290,129207784136843),(1291,129207784259693),(1292,1058466322848465038),(1293,72846488503903778604712080),(1294,8892195431967533416464),(1295,792356587177400500631468638240),(1296,12765845015779298992207),(1297,1139543212648317098),(1298,1080977166776893528),(1299,292766414593564689),(1300,563003285842821152),(1301,16980344949),(1302,1139544862318485724),(1303,544997684231667760),(1304,11745247375),(1305,102266259734699),(1306,2040035),(1307,1859767),(1309,109411541598346),(1310,7707625169460437423097580949741640),(1311,1058459724167897239),(1312,3481963),(1313,11807033199941621514272),(1314,56630755057686),(1315,9298240006267967209642),(1316,8633913992245169840270),(1317,50583642456090),(1318,63228093358106),(1319,3416427),(1320,279803768576604373966018437152),(1321,139102919499930),(1322,1103481976277581939),(1323,32989308600346),(1324,117277610963797497126060049),(1325,8080367511959618453526),(1326,12987435648586110173216),(1327,9298276019114752237646),(1328,123709756735695),(1329,1085491220020134095),(1330,8855220860884946976800),(1331,8634112112688173015079),(1332,8634112174262502154254),(1333,13577366650333239574576),(1334,508942496047562769),(1335,136354543042760),(1336,114363102478511),(1337,104576326629737570018746397),(1338,9150670557827942711496),(1339,12766061198457352970266),(1340,136904298930380),(1341,995414828620832910),(1342,11437445227251558113302),(1343,264950300866598327018450124818),(1344,123709890977992),(1345,129204361674891),(1346,4612194960923368357905),(1347,517946946456313882),(1348,17833685210871661313736710),(1349,8855473083357954695207),(1350,136352395346100),(1351,132506252378321),(1352,824251650273296430),(1353,15101264077),(1354,16644841677),(1355,14757935755252007075892),(1356,13892968595),(1357,1204366),(1358,136904298438801),(1359,13577672901705373409360),(1360,842273747041992818),(1361,15101296841),(1362,139104060383445),(1363,126447528566823),(1364,126455514587175),(1365,3948067145969863876622),(1366,4243165518151660650518),(1367,119310837670022),(1368,1139547060938580083),(1369,93469629595694),(1370,436897547735752736),(1371,139104597319899),(1372,16174817455),(1373,123617277286585553232658464),(1374,563016480385097808),(1375,23878683248332630254567439),(1376,747788327911460495553596801038),(1377,19647221496230696597069850),(1378,8634067138824709456076),(1379,106394770266998495117058080),(1380,66526963695648),(1381,7505387856700126030729720984199195),(1382,132503030833198),(1383,8670992152169519997106),(1384,9335137998015349399721),(1385,13356005721448725102666),(1386,7505115550093174195750185911320626),(1387,106106563477526),(1389,9298244509318241820880),(1390,86322065784966),(1391,12765709902292852490266),(1392,114363102093451),(1393,16174817326),(1394,1139539913509396685),(1395,1139539913509298381),(1396,136902151184556),(1397,1116992767508480032),(1398,8670987639222433071242),(1399,8634058125027579355278),(1400,62266763696777452650233873),(1401,34759015656392787813941270),(1402,842269348861263986),(1403,1040437628540108969),(1404,12986944727088460570656),(1405,114363102478471),(1406,827020116169976890161529176111),(1407,9298212941231439978587),(1408,12953452601),(1409,9150449853955188408377),(1410,8892366585805401571526),(1411,111225344855148633803726895),(1412,123708950847630),(1413,13208413754460270772294),(1414,72543814246066556087255072),(1415,1058472370229600461),(1416,4612167939325604257818),(1417,1058469622188753101),(1418,1261583),(1420,36272091640008665385730100),(1421,129205166882955),(1422,74962293209726507833467080),(1423,1117025214175879373),(1424,1612416774937829446),(1425,1585333595798208544),(1426,517964540789874717),(1427,12987642854850899345440),(1428,916146359718113031114648567858),(1429,15101239504),(1430,869257953960976406),(1431,12550815901),(1432,136902151102633),(1433,896306371543924372040243961903),(1434,98416425255046),(1435,1558357079218675738),(1436,1228939),(1437,871584749322702903815969390624),(1438,1842040971433844776),(1439,8855419053355559501905),(1440,4206335084793312657414),(1441,579425459663898580503449682054),(1442,13651153631026661310514),(1443,544971292731113504),(1444,70730646787462470421659686),(1445,981886983818403975),(1446,72544035498902454085812246),(1447,139102986346610),(1448,1581105),(1449,1581113),(1450,517972787999858726),(1451,8486322025807008301102),(1452,13892796551),(1453,1139547061341741273),(1454,11585118260682304167978),(1455,9298240006267967471818),(1456,1396198901371297830),(1457,9335174030111171772494),(1458,1396207697397170198),(1459,481917599077490714),(1460,69521499588894111385903146),(1461,3911169165215450349574),(1462,9335137998014544224463),(1463,12282110087),(1464,123323420671523352985853984),(1465,70730425426523139070091278),(1466,124526480408516941180502096),(1467,8486511185785705512993),(1468,111225787599529900205940815),(1469,1139543212648259784),(1470,9335174027361318961352),(1471,16711688337),(1472,1139543212648169641),(1473,623979815102064580937245974554),(1474,8707800057076181770287),(1475,132502560841774),(1476,139103053611165),(1477,623996740285035259456425492538),(1479,114852565094406983399596124),(1480,16174817425),(1481,111838699712602522761609266),(1482,132506990485703),(1483,698121168120897578),(1484,12550750355),(1485,1504253408134668358),(1486,132503030603822),(1487,130305953980587),(1488,102816485294194),(1489,116008611299462),(1490,9335061429124296605724),(1491,1085496717980950733),(1492,1630361895557636173),(1493,198465338834984),(1494,67705158993093764248363040),(1495,109412398870107956041179215),(1496,132506990739537),(1497,1134960438518939680),(1498,3579069212451420864552),(1499,111225640025575109828288529),(1500,106394622747098993755029536),(1501,8854982144266173079584),(1502,132506252443860),(1503,96718677800186443045756969),(1504,2891835),(1505,1085463728604979342),(1506,747788326361744865268194467854),(1507,139104865493085),(1508,9150449851747642261526),(1509,13577366650333038239821),(1510,9298244509318174744777),(1511,1139543212648308937),(1512,131949516365927),(1513,13577312604387119996975),(1514,123708951314577),(1515,116008611340426),(1516,1139544862318362829),(1517,1396207697464320022),(1518,1558308699096301594),(1519,1139543212648112304),(1520,623996741465770997559727702048),(1521,11806479192865622065184),(1522,8634112154473641828406),(1523,139104932823221),(1524,563016480385097760),(1525,539785382701146987553343807567),(1526,7084346957107501006992),(1527,9335137998015416770772),(1528,55500299455883892590552314440579817561),(1529,225330477507074489898825342982),(1530,644071375254192175),(1531,1058466322848104590),(1532,562985691509047338),(1533,309519770608100567270501572640),(1534,7343088965789655503642497999257626),(1535,195166803951656),(1536,13892796561),(1537,1035947225267167434),(1538,1058466323519627468),(1539,492770742851743850281249112283767907377248),(1541,139104932864207),(1542,9335106467319728660618),(1543,1842034374364004401),(1544,13208413748962376736809),(1545,119304729878550),(1546,8855365002463449587776),(1547,1116998272918454304),(1548,8043428983966091452445),(1549,74962256262181968127934496),(1550,1139543212648243404),(1551,205064556347464),(1552,34759421543317450178772998),(1553,123158188392481),(1554,7140022271288909225882927508496416),(1555,139104395952333),(1556,264937001981570260300321669126),(1557,28724166703),(1558,1139543212647948402),(1559,614090803668837668371406192737),(1561,123708951306375),(1562,1540294300586934294),(1563,86321730314382),(1564,1540294300586934342),(1565,16644579508),(1568,139104395993295),(1569,139104932864208),(1570,1117015867520663641),(1572,11142887295272188502030),(1573,8855274878243026100282),(1574,139104932995265),(1575,9298239982621621100591),(1576,8265006121920630620221),(1577,136904298848413),(1578,7464223873909382567510261274902572),(1579,9335137992516986142927),(1580,108203325485551235583762470),(1581,16443252917),(1582,1139544862251368625),(1583,12323339334091656667215),(1585,1747432393037717551),(1587,1819489987075645487),(1588,61479310120983582144144381721146966065),(1589,7261682063565781206096727329161263),(1590,7261682063566002567025611843829807),(1591,792729753027223687),(1592,932356186829086859),(1593,990463861641951598581708652594),(1595,1080987069696835665),(1598,74962403881183749829214386),(1599,4243233054552609906714),(1600,136355885293768),(1601,8670987648019868237962),(1602,12953428113),(1604,109413622153383),(1606,109413622014098),(1607,1049465169229701254),(1611,15101288605),(1613,7342856270845887814182767992504394),(1614,106114953109672),(1616,67707557569739948162424879),(1618,1121502422168338577),(1619,14698029195),(1620,13651113095329869160503),(1621,129204025663563),(1623,11437499272096421175334),(1624,5756032738067560767504),(1625,96718677547955175890878481),(1627,139102919409821),(1628,12215050379),(1630,71032730812578761746538634),(1632,1013431426153570446),(1633,15101190289),(1635,1121520017039106255),(1636,9298086840439994327101),(1638,128108541304966),(1639,126458401448070),(1640,70730204160208885702017159),(1643,13577312602188029632529),(1645,1139539362612576433),(1646,12550643862),(1647,3800385093794521276433),(1648,138553095626845),(1651,11745280135),(1652,126457729998987),(1654,70730646931628243549544618),(1658,11806425149670160719904),(1663,9335169526511208620205),(1665,96767426256942),(1666,1135026963334570077),(1667,1008891537675518010),(1669,12550594707),(1670,8264979100320718872634),(1671,139104395952301),(1672,8486322008206566809616),(1674,8855473062466562695215),(1676,1053944578930204827),(1681,9150512881256066981969),(1682,5111736710019457214804648511569964),(1683,896344759624742151614636867626),(1685,71335294263840300300902575),(1686,986391135013691527),(1688,91277847448039477437923375),(1689,53199082445646305766228104),(1690,1139547611097399374),(1691,1139544862251368620),(1693,1139531116342124698),(1694,100615717052444),(1695,139103322112157),(1696,16443252918),(1699,128657558978707),(1700,1135030815786868892),(1704,96768768532615),(1705,74961887183172657987985472),(1706,70730646931628243079479430),(1707,139104060317896),(1708,13577348635934797389872),(1709,111225640025577860217970735),(1711,139104396075228),(1712,123709018407069),(1713,139104932954293),(1715,139104597450987),(1717,12765628834750780792858),(1718,11585037196439035723823),(1719,114363102052491),(1720,13355929156955920621615),(1722,104581417940117910008225818),(1723,15053101674829869383732),(1724,9335169526511544615112),(1725,8670983144970063831185),(1726,1080981022584717456),(1727,1058472371437559947),(1731,8634058125027780444298),(1732,9298280541963685331113),(1737,10134642742),(1740,1080994218401956011),(1741,12322888965331215573009),(1745,9298086833846011830353),(1747,1581110),(1748,100616522383502),(1749,13208337187767436369967),(1750,981899631557959818),(1752,1135033563760001095),(1753,12282208403),(1754,579425459663898580501503492230),(1757,277330306866150151540777033775),(1759,9298276032309361516649),(1760,10537255051),(1761,1058466873409658961),(1762,132505044328583),(1763,11745280145),(1764,1540357522304155727),(1765,12282085511),(1766,100615112999050),(1768,9298276025714439290973),(1771,1085491219214639249),(1775,15532622434706433433647),(1776,9298240006267967250602),(1778,8080516174183870578843),(1779,11437499272096421175318),(1782,1892466),(1784,136905372475561),(1785,70729023428980979902038154),(1787,1630433370859986986),(1788,85768014356507),(1789,9150620988537844391975),(1790,1085495067438088337),(1791,4612194960923368480800),(1792,14698127495),(1795,1819518574713471015),(1796,100953940049925979601756174),(1798,792357796103220073476047437872),(1800,12953444497),(1803,93469830922286),(1805,4464621008333423632416),(1808,113809051148334),(1811,1117024664016519257),(1813,1532061),(1816,11745312913),(1817,1058442681200550027),(1819,106390084321065885076029457),(1821,508942496047685664),(1823,8892389113150192607367),(1826,123709554925713),(1827,9150670557827942711495),(1831,37782510950181812616658984),(1832,827016490278295039179135508494),(1833,1058472370161983627),(1834,921139219441970303187357696050),(1836,136905372737756),(1837,8043618185734083797143),(1838,132506252345520),(1839,136189122091238943172161781766),(1840,132506252337328),(1841,1117015865373171770),(1842,1121520017106231513),(1845,16711688373),(1846,136902151078056),(1849,136904298856652),(1850,916146359717779714712833245200),(1852,61479310120983581885907971940762877992),(1853,8195009592078595304595239553302568),(1854,7464521003396424265348751452274735),(1855,113811735658631),(1856,1139543212648169648),(1857,626465670110194018049816928398),(1858,132506252443793),(1859,195612359892300956744911486991),(1862,1139539363686260893),(1863,309514329703889416103032922159),(1864,129206173704365),(1865,12322934004627232382990),(1869,79169199677487),(1870,1085497268072161425),(1871,13429788193594314154028),(1872,1085494517279621265),(1875,1228815),(1876,15975555966604409176111),(1877,8264789916149141086255),(1878,299616854461565931802300153900),(1879,7261399777570449922909246547361830),(1882,123709823868955),(1883,9298276025712023183453),(1884,1139531664017686696),(1885,932341891634348167),(1886,96768164479022),(1887,9150666030035837517881),(1888,15435685959),(1889,132504104607790),(1890,12322888955985366753319),(1891,13208332681419029930031),(1892,932341341542989959),(1893,9298194926832661831741),(1894,8486150848334338334799),(1896,2039922),(1897,6369300608055669179713394143805487),(1898,96718677800160054364004384),(1903,8486340029207381065789),(1907,7600923328665922953231),(1908,9298140877039728304144),(1909,9298239962829606625341),(1911,109411734719758510718410799),(1913,1540350927046230038),(1914,100953940049995798590119950),(1916,9298140911124588765262),(1917,13872496536165609381943),(1918,1612345298024783910),(1919,8855491110951476633678),(1920,1540287703315791951),(1921,139104060399773),(1922,13651108582384392953911),(1925,37783396483980339681173563),(1928,108203104088588605979025455),(1929,827000166606372321210824867887),(1930,9150639005135377129515),(1932,9297667955645594591264),(1933,8855491099955487432747),(1935,8855364976073895190575),(1936,8633940996796946661425),(1938,8634004047191259602959),(1939,79172421034033),(1944,138548934877277),(1945,9298086840441269624910),(1946,132503030800430),(1947,9298239962829606887517),(1949,995415378242396298),(1951,100615649837190),(1957,8670987648569691291822),(1959,1499250),(1963,13892821131),(1964,12282208401),(1965,120408805351558),(1966,14698340497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c211fc23f0275 0x386c0a4414b8296 0x205c11d8b470532 0x1b5c3b486e710e6) (w 0x11e451e41498f36 0x12c45148731114e 0x20cc41288230bea 0x1da43c487251062)) (q (w 0xa3c09b8efc9473 0x11e423d8a3c95b3 0x1e242588a290e62 0x162c2b644798ed2) (w 0x3a7c3b6447b830a 0x1dec72a82b10ada 0xb2c16686910eb6 0x15b22c5c79b137a))) (q (q (w 0x2d520c2c1850372 0x1f42c5816b02c6 0x39120b1c51506ea 0x7f44e987bf08da) (w 0x4c52241b98a8e 0x22f429581470c5e 0xe520a3c515064e 0xbdc6ac85c10376)) (q (w 0x7f629f829d053e 0x1f5a1cac7d50fa2 0x15941ca456d83fa 0x1ccc2f988be8eb7) (w 0x13642c285890cc6 0x1f443e08d59025a 0x21ea331c7d30faa 0x16ea45fc5e70b82)))) (q (q (q (w 0x35e22c4c8510b12 0xd1c51e43198632 0x1572281c5030a02 0x7f4323455d8f4e) (w 0x2a8c53745bb9c76 0xf0a3d3c4d907f6 0x131c5d24a3d940a 0x1c8425983ac962f)) (q (w 0x1dec21d43ad8bba 0xf1c53a443b8d22 0xcce00a86210666 0x19e21e0c3c10029) (w 0x2c84479467988da 0x11b45054b218a8a 0x84e10987c296ab 0x2c8c31084ab1b85))) (q (q (w 0x16ac3ba8574971b 0x182c51645ab87e6 0x2e045ef8a051712 0x8366168135041a) (w 0x19dc5b68b951609 0x103a1bdc37b0b2e 0x32ac32a460b86ce 0x11dc1e846558926)) (q (w 0xa742ff86f487a3 0x1e042f58ae488ef 0x7fc18245eb9626 0x20945148832860b) (w 0x1bd662588228cef 0xf9a182c2970609 0x69651181a5037a 0x6f62cb8ae51435))))) (q (q (q (q (w 0x14540b181850aad 0x2b964f388808f03 0x227a582cbf910f1 0x206e3b4875f1036) (w 0x17823c0c781044d 0x10045404a2b9456 0x27543f244018a1a 0x1d3459f4b13909a)) (q (w 0x17d443045058a0a 0x73a5b6c5e110c6 0x1b7c5894b8187e6 0xe9236fc94b0e36) (w 0x331a4a5c8251cc6 0x1ada540ca611502 0x39942eb46b78be6 0x2a8c20445d78802))) (q (q (w 0x2c0413f44098a1e 0x2c4e698814103d6 0x8d611a82d31401 0x8c453f81db0671) (w 0xa045a48543047a 0x2034414814118d6 0x1e6c39e86d71056 0x15ce2b985f085a7)) (q (w 0xd426c8b4f1519 0x2a362028dd694ff 0x20a441283ed1045 0x1eaa03dc07b1713) (w 0x2e96414882304ce 0x143c537835b15b5 0xfcc530895504da 0x211c36f885486b7)))) (q (q (q (w 0x33041dd8c028dbf 0xfcc480850f077a 0x3445b58f048777 0x2dae06d8c00877b) (w 0x20c10789451be5 0x302625586988107 0x2043118a3b1431 0xaea51dc9f704e2)) (q (w 0x2d4c13f4c2d830e 0x20a461ec1411863 0x38443e18271019a 0x37b430e894a987f) (w 0x1ab436d8c3f1297 0x28ee13880cd1476 0x1ad626d88c90d69 0x394c61e85551771))) (q (q (w 0x28ec5968ded1da2 0x17744838e110f86 0x2e406686ad0db6 0x209a2aacc0104e2) (w 0x35042f84a3b97c2 0xd428f87c718fe 0x27dc04187c30fa6 0x3cc4ee82710096)) (q (w 0x31fc3e34c3d9802 0x20c3e18c3d1bda 0x15543e98b6b13ee 0x30f670887c28107) (w 0x24845708d0d1129 0x50441483970012 0x2094185829104fe 0x30f435686db104e)))))) (q (q (q (q (q (w 0x300405c80cd0102 0xd545ff439784e2 0xfc3b6856f0a32 0x27b400780710272) (w 0xc3458981eb1122 0x6245b3822f0472 0x9c4066839718fe 0x1b241d58083187a)) (q (w 0x293c356869b0db6 0x1f4c5b580951002 0x241c591403f8aaa 0x188c08b40718bba) (w 0x323450c408381e6 0x20c0048a13011a 0x2922041c9f7006a 0x240c0488a9904ca))) (q (q (w 0x21dc23a816684cb 0x224469880650b7a 0xc3418581eb0522 0x1f0c35686c90f8e) (w 0x27744fb808304ca 0xc2a1aacded01e6 0x31fc06d81171116 0x1b6c2aac7c7072f)) (q (w 0x1f0c2dec7d30d5a 0x27dc04182650c47 0x19417887d09117 0x3b441aa48958232) (w 0x1f4c3e38189112a 0x37b44fb82650f86 0xd563e7888b0106 0x189a11bc2371421)))) (q (q (q (w 0x35444a9830b054e 0xd44a588db0012 0x14dc56f42a7819a 0x209433b8833078e) (w 0x15429c8c708a6f 0xa9c132800300a6 0x2a6408d80cd165a 0x15601a89030122)) (q (w 0xa9e0bf8a170b7d 0x1cb441688cf07ca 0x1f0c2908829034a 0x398c1a0488b8f56) (w 0x209444585250c3a 0x1da43af86ad0d92 0x225601a86269117 0x233c2df84730b25))) (q (q (w 0x1e340fb84e30872 0x21643d8885d07ca 0x17cc255865c8873 0x10e420d8ca9091e) (w 0x6946bf8aed06c2 0x177448387210a42 0x1da43af86ad0d92 0x15943e1879b137a)) (q (w 0x357c42e44398c92 0x311403884e30956 0x177448388610f62 0x1ac4257846880e3) (w 0x145c2398475034a 0x1c478283410a26 0x222c21c85250c3a 0x26f42ee89070756))))) (q (q (q (q (w 0x1c62b280550f36 0x3344478bf50235 0x14844328455034a 0x10e6413823b0f86) (w 0x21a444783df0b7d 0x15f40d287350b0a 0x28cc2fb85130a2e 0x2ac44368f051952)) (q (w 0x1ecc21c85250c3a 0xd4038882710ae 0x1e6c4de87690ebe 0x11e2038c56500aa) (w 0x106c4b543df8bea 0xf1c4048aed06c2 0x148441286771066 0x2a2c71b887888ab))) (q (q (w 0x32ba234c1411a22 0x16bc1ef447996a6 0xd43e68dfb08d2 0x50443c85dd120e) (w 0xf7e35686db08f2 0x11a46f889871cd9 0x115423c83df13a2 0x1b6c2ee8907006a)) (q (w 0xf7e2b287c30d5a 0xd0222ac61d1475 0x14941d584b10c86 0xd1c237840288d3) (w 0x1f34234868b0d32 0x11e409f861d0a4a 0x1ab436d83df08aa 0x1c42b280550f86)))) (q (q (q (w 0x5e21efc03f06aa 0x11e40a0813f11b2 0xf7c413885710de 0x1ab436d856500e2) (w 0x1f0c01f879b137a 0x188a038c35500aa 0x1561aa807100aa 0x324135839b0215)) (q (w 0xc2c10c82ab1196 0x3fc6a889530056 0x236c08d89dd0012 0x240c0488a99025e) (w 0x1c67688ded006a 0x2c8a085c7051171 0x9ae2ee8907178e 0x9ac3de83e51109))) (q (q (w 0x165c00f865a84d7 0x9ac1cdc1a50557 0x1c43e78ed10216 0x1c602a8355007e) (w 0x46c00484d112f9 0x9ae0488a9911b6 0x389c23a8e370f79 0x241c22981970c86)) (q (w 0x65e3b4875f0bba 0xf7e4128b3b1065 0x1d62201c4751765 0x140c4578b190256) (w 0x1a64237847307ba 0x3adc44687bd0d16 0x1da43c485dd120e 0x65c2d787cd0806))))))) (q (q (q (q (q (q (w 0x241c01a826b0f86 0x1c43e785650bba 0xd5401f8ded1da2 0x33a4132407180aa) (w 0x334618412b9206 0x185c032811b032f 0x9ac0a08c2484d7 0xf1c5a7817c84d7)) (q (w 0x5c45918ac90956 0x5f45a884dc82fb 0x1ab436485dd120e 0x1774483826b0f86) (w 0x1f4c35686db0d92 0x1c401f812b0f86 0x37b476887cf00aa 0x14c132417d80aa))) (q (q (w 0x272a135c90319da 0x34c40f5830f136e 0x186c3e387d1006a 0x1f0c3e986ad0d92) (w 0xf76768803504d6 0x27b2063c0c70269 0xf72201c18916a2 0xd5402a80711bda)) (q (w 0x2201fc17d007e 0xdfa02aca9911b6 0xc5404780530a72 0x354408d40539206) (w 0xd404880550422 0xae40bf865480e3 0x21644148edf05de 0xfe01f8da6811f)))) (q (q (q (w 0x1774483870b13dd 0x1f5438687d08123 0x32920bec4870f96 0x5f445c8c770612) (w 0x159401a89450c4e 0xfc2ee89070e16 0x1b6c04884791552 0xfc24385650d5a)) (q (w 0x45c673893a8123 0xc2c148869f019a 0x1b6c23c893f0f86 0x244413823b0d5a) (w 0x1c043134091806a 0x27ac63b8c0882fb 0x2a9c23c4211994e 0xd5638284ea8613))) (q (q (w 0x1f1a1bfc7d50f96 0x1f0c35686db0612 0x45a048c0911572 0x4cc5194309972e) (w 0x285433243dd934e 0x97e03f825e88a7 0x148401a817d1905 0x20944e8847882fb)) (q (w 0x115635686db006a 0x12ac185892f15d1 0x177439080db06a2 0xf74641446988aa) (w 0x1484229817c895f 0xd8a048c03f0122 0x1cc44b580d1019e 0x19dc4198b89079e))))) (q (q (q (q (w 0x106c2ee87171046 0x138e1eb8a2889a3 0x42e12f8c770215 0x1a3432e87351725) (w 0x2cb415d80cf030e 0x140e11d879b137a 0x45c08c8bd70945 0x1f0c09f850301b6)) (q (w 0x306c23c81370216 0x241c36d86b30956 0x159410885dd0d5a 0xfc048861d0a4a) (w 0x3cdc22e8f328217 0x46c0758065165a 0x8462ee870b022e 0x84422ec0cd1659))) (q (q (w 0x1f1c2ee89070d66 0xfc048861d0216 0x316c6b3410b8f9e 0x8460b88ad1026a) (w 0x140e08b80cd14b5 0x1c14004853981e6 0x38045c884e88b27 0x3dc1c084a88c47)) (q (w 0x188c2c940f7800e 0xfc07b85dd120e 0x24408582110c3a 0x250459f410b8f9e) (w 0x2b5a1c0c4ab1002 0xe0440188b9139e 0x177438589070d66 0xe0630e8c1b0476)))) (q (q (q (w 0x1f3a257c453095d 0x13ac44343818702 0x3be42d284750a0a 0x2f845e085058d66) (w 0xfc048810b0702 0x169665c8b388b27 0x164e048861d0b25 0x195611d85f50921)) (q (w 0x21bc32a861d10d9 0xe042c9882710ae 0xe060858091007e 0x164e11d8f0516d9) (w 0x12ba32ac4531905 0x26f42c985131572 0x16bc2b2879b1472 0xe04085803f0422))) (q (q (w 0x24430e87cf0122 0x42e4a28d368123 0x349c23d85fb1851 0x17cc20f810b10aa) (w 0x5143e185e10bca 0xe5c23c8515027a 0x1b6c411884b0476 0x293c3cd89bd0d5a)) (q (w 0x44610410b9002 0x11cc4e78b9b06d6 0xc9c4498e93081a 0x20a44168b0d0dea) (w 0x4f62ee89070e16 0xf5420689cf1659 0x1774483870b09d6 0x42c09e87d506d7)))))) (q (q (q (q (q (w 0x4f6048803f0fa6 0x1f3a11bc2371ae1 0xdac713413d827a 0x97c63b88031172) (w 0xe5c23c87c3026e 0x1f4c3e386ad0db6 0x4f430e8091007e 0xe5c571413d8f9e)) (q (w 0x1f4c35686db0f8e 0xdfa048c13d0122 0x13aa09ec7cf007e 0x1c2c3ea825f8e1a) (w 0x18e21b5c5dd120e 0x201c5a080d1055a 0x5041938ec70da6 0x1cf435686db0aca))) (q (q (w 0x3b4409e437f8f36 0x8641cd413d8122 0xaae15585448433 0x3ccc1c0c9eb0851) (w 0xe6e4298b230956 0x121c76887050409 0xe043f54205864e 0x21dc59185b90956)) (q (w 0x188c1cd820510f2 0x3b446f685dd120e 0xfc048813d0432 0x3be459142058f9e) (w 0x144c32a438190a6 0xe6e3e183dd1d8e 0x21e443b8be910b1 0x241c1c08ab90736)))) (q (q (q (w 0x1f3c3cd873d0bba 0x37b47688219040a 0x816048803f027a 0x45a1c0c1eb0885) (w 0x12be075842981b2 0x100a2dcc0351c02 0x2d3c61d46558282 0x3134382868b0956)) (q (w 0x12be01a84ae8ccb 0x188c257830709d1 0x17744838ed1007e 0x4f43e786651a8e) (w 0x81601f8091040a 0x2b1a183c6df1045 0x1f3c2ee89071722 0x4f410287cf0cca))) (q (q (w 0xd43e28091007e 0x24653887c2807f 0x1ac0fb814103ad 0x1f943f787a50fd6) (w 0x7de7988a5c827b 0x8163e085db0f99 0x1fec3e544af8fb6 0x1e944ea87b089d3)) (q (w 0x37243e546238f7e 0x32bc29486328ccb 0xa22294c23b0bea 0x1f1a144c30b09b2) (w 0x1b52319c14108f2 0xf1c2878c030956 0x1f3429f80dd16ea 0x1da423687d50f82))))) (q (q (q (q (w 0x1f1c3ec85dd0e42 0x1545a5890281bb 0x29fc06e87d08d67 0x37644a8083124e) (w 0x2a942208573093d 0x17ac128831d1902 0x143455188f701e6 0x94601a84c70c02)) (q (w 0x144423684c31489 0xf1c1c68369067e 0x237c728840f0e32 0x236c05f806500fe) (w 0xda63e58327006a 0x5043ec89a10fa9 0x1f2c19383690f86 0x1e6c38587170e7a))) (q (q (w 0x94453f87d10bba 0x193a128c89501ba 0x299c23c43698892 0xe3635686db072e) (w 0xda413587c30f8e 0x23fc0e744c3806a 0x2e920e7c3690986 0x35ac43844c3871a)) (q (w 0x2c9444187ec8ae7 0x1f1c28686d10956 0x78c20d8dc908da 0x1c5c22486450f96) (w 0xd43cd873d0bba 0xf644c141e3839e 0x100c79286168bd7 0x15ca300c6ad0d92)))) (q (q (q (w 0x29322b9c85905de 0x235436143b5876a 0x193e2eb84c70812 0x35f4204859d0cad) (w 0x236c3808c828caf 0x36c52646c3806a 0x1f0c36ac02308aa 0x148432b84ab0d86)) (q (w 0x8546218c0b0c9e 0x25043e6464f9da2 0x17342b946578f8e 0x200474686570956) (w 0x142c36d84790e42 0x191426187c30d5a 0x2ca477a8065006a 0x26f410a87c70476))) (q (q (w 0x302c76884490f36 0x17743858c43078e 0x24b42be44c38c9e 0x208c29f8daa8b9b) (w 0x193e41688291062 0x1f5429f891d0f45 0x1f2c0f587d90caf 0x1da43af8e11061a)) (q (w 0x61c22146c38106 0x1bc41968f1f1682 0x1cf429f89a11b56 0x1b6c0a088070f36) (w 0x34400c46df8d5a 0x237c4528b410136 0x19b43dc86d31d8e 0x504403884f0a6a)))))))) (q (q (q (q (q (q (q (w 0x99c3de40198db6 0x1ab400c86df10a6 0x1e6c39e85dd0e16 0x29140688b408033) (w 0x11b404dc6d31d8e 0x201c00c84010f96 0xd436187c30282 0x1cf435686db0aca)) (q (w 0x20c44a87c70f36 0x44c18e44018fa2 0x26143598c3300be 0x384402a812f11b6) (w 0x2f443ec4535806a 0x1cf40a0852d0d87 0x1b7e28987d10f36 0x21dc4c9842110f1))) (q (q (w 0x1b0c29544219052 0x16b428987d1064e 0x50420187d28b5b 0x3b7c24e81188807) (w 0x100c032887110f2 0x1f1c18681eb02c2 0x1b240958c970f86 0x186a095c0350d5a)) (q (w 0x2f5430d449d87ea 0x12747ab8a950712 0x4ae01a812b04d6 0x180224ec3d9132d) (w 0x27143de46018282 0x195e32b8885111a 0x100c107c20f0f85 0x1f4c18681eb0cae)))) (q (q (q (w 0x1da43af87c70f96 0x1eaa095c7d10256 0x12764198823093a 0x36c443183d90ea9) (w 0x337a32bc7bf10aa 0x11e441187ab0e5a 0x1fc05f46c38282 0xe742bf40bf953a)) (q (w 0x1734739850f074e 0xe9e29087c70a16 0x1b6c1d386330f85 0xe9e3e88ed10d5a) (w 0x11fe530847f1501 0x20ac3d583d9153d 0x15fe41688331046 0x22da085c10b1099))) (q (q (w 0x1434287847d1186 0x237c03289fa88fb 0x11f42628e73078e 0x1f0c09b82830216) (w 0x1774385838d08f2 0x11fc2bf86ad0db6 0xe9c3b4875f0bae 0x11f65808de68217)) (q (w 0x42e768810b0fa1 0x19456982f3153d 0x20cc41589e5063e 0x11e45a48617105a) (w 0x1ab436d86c91da2 0x200452787690ebe 0xbce01a826b0f86 0x21c443c89d50fd5))))) (q (q (q (q (w 0xbcc0a089d11052 0x314c13583f50f86 0x1a6c2ee8721006a 0xe9c3b487890d5a) (w 0x32e46e342f38216 0x1f0a05fc035017e 0xe9c3e380bf0806 0xf641d740bf8216)) (q (w 0x1eac1b38baf0a4e 0x2094411882b093a 0x327223fc82d1066 0x216a24ecb311cd6) (w 0x131644087ed0efa 0x25a2293c657110d 0x1f0a2bfc1191696 0x11fc300849d893a))) (q (q (w 0x293c2ee870b017e 0xbcc08583a71002 0x21e4599849c817f 0x21cc42c884b10e2) (w 0x42c17980bf1052 0x2fe1d38801149e 0x1d2c5e78b1d1839 0x100c3e3410b8b2e)) (q (w 0x31a179cab90f86 0x29ec10e84e5011a 0x2024595850f161e 0xfcc4808e61130e) (w 0x229210eca8d0106 0xc343e181eb035e 0x1f2a0d7ca8d1572 0x8740d7439b8736)))) (q (q (q (w 0xd6c1dd41af8fa2 0x2aac06d8b148777 0x100e412882b1ad6 0x39ca179c2f30fa1) (w 0x12ac36a83f30456 0x25545468ed10f86 0x20a2115cab91cb2 0x104c54b44038806)) (q (w 0xb8411786f30ca6 0x216c262851b05ae 0xe3476388810fda 0xc1c20185730caa) (w 0x1f0c34d87890e7a 0x1da43cd88010e42 0x12ac2ee8ab90d5a 0x57472c83bb12aa))) (q (q (w 0x8ae62686290456 0x330c01a80530c35 0xb5e2248dec80a7 0x106433784ab1d69) (w 0x1f6411d87d50fb6 0xb5c64b87c10f8e 0x37e41da42d79bda 0xb8640087c70f9a)) (q (w 0xa2616b8ded0512 0x1ccc4b782751869 0x163424885170e6a 0x20c441285f50bde) (w 0x177438b882d1066 0x100e28583dc871b 0x164c28984531906 0x14943cd89bd071a)))))) (q (q (q (q (q (w 0x37b416b80530aca 0x55c3e142898512 0x22e04587c282af 0x6a2049c1c70125) (w 0x71c11141a9838e 0x6760ce87c28447 0x1f0a042c0850f85 0x71c112407f80fe)) (q (w 0xb5e0e38722844b 0x1f0a1c6ca490f85 0x2a0c3e14413935e 0x13160e3874288ff) (w 0x1f0a285c1c715d9 0x33fc3e1451b937e 0x163651887c28ae7 0x1f0a2e6ccbd0f85))) (q (q (w 0x35443e145d792ca 0x18066e387c28bdf 0x1f0a319cd550f85 0xcc43e1404f809e) (w 0x195e6f287c28663 0x1f0a337cd7b0f85 0x34ac3e146d59d92 0x1bce0e388048de3)) (q (w 0x1f0a37ac1c71e95 0x1b3c3e146e38dc6 0x6960e381a48d9f 0x1f0a2cdc59b0f85) (w 0x25843e1470d9c66 0x1cb657a87c28e47 0x1f0a399c1c717d9 0x1c9c3e147439c62)))) (q (q (q (w 0x1bfe0e386fe8e4f 0x1f0a0cac1950f85 0x34b43e1414f829e 0x91612287c28eb3) (w 0x1afa3c6ca3f0f85 0x31bc3e146bf838e 0x1fee0e38a648f73 0x1f0a401c1c7138d)) (q (w 0x2f0c3e1480599da 0x22604487c29013 0x1f0a353c6a70f85 0x3aec3e141e583ca) (w 0x186e0e3861a9117 0x16822eac5d50f85 0x1b643e145a1838e 0x107620e87c28db3))) (q (q (w 0x1f0a011c1c70045 0x23ec3e1415982b2 0x105620a87c2911f 0x1f0a103c2070f85) (w 0x236c3e148959222 0x137e26f87c2915f 0x1f0a013c0270f85 0x71c19e4485890a)) (q (w 0x22de0e38b4c867b 0x1f0a461caf70f85 0x339c3e141a18342 0xbe01787c29197) (w 0x1f0a18ac3150f85 0x17f43e1412f825e 0x10e60e384388bfb 0xf72098c1c70261))))) (q (q (q (q (w 0x9943e143dd838e 0x15602a87c284cb 0x1f0a135c26b0f85 0xa0c3e1407180e2) (w 0x14de29b87c28507 0x1f0a106c20d0f85 0x14d43e146b38d66 0x1f0e59887c28a6b)) (q (w 0x75a0e3c1c70735 0x333204cc09d0132 0x2522010c0a90042 0xd44ee830b0c4e) (w 0xac55983c50af2 0x17f402a811b0052 0x27601a89e909f2 0x394c05c86b501fd))) (q (q (w 0x186c0418c0104e2 0x1b6c3e3814108f2 0x9c207fc09d0d5a 0x21c1734197832e) (w 0x3fe07f87d085cf 0xe6e23c81410841 0x1b6c0a081970c35 0x2b7204ec09d0d5a)) (q (w 0x23c460082710056 0x12c41e388bb011e 0x21dc42c8879157a 0x1c6c07f809d10ca) (w 0x1ab440087890d36 0x23e04182e70ed2 0x46c06687051489 0x30f463b88df00ca)))) (q (q (q (w 0x1f2c2ee870b0fa2 0x26c3e5409d811e 0x193c23c88070e0a 0x1ab43cd86db0e7a) (w 0x27404785650282 0x2e8c251408f8fa2 0x1bc39c409b822e 0x1b4c7638b4101a2)) (q (w 0x504403879b0e7a 0xe6c04ec6ad0db6 0x1e6c4de86ad0db6 0xd4313821881ff) (w 0x2643d14197811e 0x5043828ce109fe 0x1b243b487251722 0x23c04180710d5a))) (q (q (w 0x1f443e7803f032e 0x45c03c897480e3 0xe6e65382198236 0xa441cd80cd11f9) (w 0x3c4a210c221061e 0x1f2c2ee870b013a 0x209c04e884889f3 0x2b8c0a0842109f2)) (q (w 0x23c2b280350c4e 0x1cf40e3442180e2 0x10840388c3d0f36 0x215404c8abc838f) (w 0x26642987af108e 0x50404c80ff1e25 0x177438586ad0d92 0x209c07f88488133))))))) (q (q (q (q (q (q (w 0x10840e38ae30132 0x65c0478565007e 0x1152038c7d100e2 0x30f461f80db076a) (w 0x1ab436d88011802 0x23e03880831da2 0x26609787c31cd9 0x45c27b80cd0749)) (q (w 0x106c1b08469091e 0x26422a850b0872 0x28d4400871b011e 0xd417380831da2) (w 0x208a047c071007e 0x11e4285882d18be 0x1ab436d8ed10a42 0x31340a085dd0e16))) (q (q (w 0x212423c837e8133 0x1b6c0a08099104e 0x1f44038808f0d5a 0x48204ccca7187a) (w 0x1f2c46f806513e6 0x313463b87cf0fa2 0x1ab436d86c2832f 0x2640cb41c78fa2)) (q (w 0xfc04785dd0e16 0x5f4768409980e2 0x16920bec035115e 0x2dfc0384197806a) (w 0xdfc0e38ed086ff 0x3134047809902fa 0x1c04523408f80e2 0x23c0978ae3146a)))) (q (q (q (w 0x2743e5409980e2 0x1ab436d87c708f2 0x1f4404185650282 0x37c0bc409d8132) (w 0x4fc28b88790e6a 0x1f1c23c8f050282 0x1e6c22a86db137a 0x27404785650d5a)) (q (w 0x1c60388ed10132 0x23e13589f704c9 0x30f46a385b90241 0xd401f808f0f9e) (w 0x2f1c174409980e2 0x1f3c6178c3d18ee 0x2b8c04c8035011e 0x2cb403d409d80e2))) (q (q (w 0x3bd4032811b019a 0x3b443e5864507aa 0x1c2c3e78ae3013a 0xd404780990bba) (w 0xf8442e409d80e2 0x149c63b8abd10b2 0x1f3c3e98c2f187a 0x2b8c01a808f0132)) (q (w 0x26601f8071013a 0x26204eca6b0fa9 0x19543e84099893a 0x1f1c03880990fa6) (w 0x266075811080e3 0x26a051c0a31bd9 0x13fc0758e010956 0x2b8c63b87050242))))) (q (q (q (q (w 0x9543e5409b88fe 0x26c0bec7050223 0xc543b487250146 0x1b6c23c813708fe) (w 0x30f43e38ded0d5a 0x18743e7803f00e2 0x3ac405409b80e2 0x9946a38121038f)) (q (w 0x95661e82831bda 0x2b843ea83c71321 0x1d41328ae30fb6 0x26c3e980a30ed2) (w 0x31a135c071007e 0xc340d5890d09be 0x30f40908c3d0996 0x1c401f809b0f9e))) (q (q (w 0x3b0c1eb809c818f 0xc1c31187db03d6 0x31c35386cf1a06 0x1d7c3e980a304d6) (w 0x1ab434d87690f12 0x1f1c12a88010e36 0x1c404d87cf187a 0x22ca04dc49d007e)) (q (w 0xc3204ec1050206 0x380404c8093013e 0x33410c409993e6 0x3dc18582911bce) (w 0x37b435686db0f8e 0x1f3c04c812100e2 0x37b407b80830136 0x45a04cc03f00e2)))) (q (q (q (w 0x289204fc0eb08ba 0x378428985e508b2 0x379c3cd89bd061a 0x1f0404e830b0522) (w 0x27635686db0476 0xe6c11080cd08f9 0x1ab436d809d0242 0x1f3c1ee8083013e)) (q (w 0x1c46f6809b0f8e 0x2b7201fc099007e 0x89408d811700f2 0x379c0ba80cd032e) (w 0xb841858291061a 0x26c55882110f8e 0x1c46f686ad0db6 0x9d42484099807e))) (q (q (w 0x20942fa896f186a 0x24f473188311066 0x3784186409d8f36 0x1a3406d8c2c813f) (w 0x28e06680cf022e 0x4fc28b8735165a 0x26404e84790b26 0x1ab43cd86db137a)) (q (w 0xfc2b2809b0a4a 0x1c430e80711bda 0x1c46f6809b0b7a 0x45c3d08118807f) (w 0x2663828a2480e3 0xfe01a803f0f89 0x25ba04dc5550fa5 0x20944188c3504ee)))))) (q (q (q (q (q (w 0x2762ee87171066 0x28c346841f08cd 0x164c0c385170e6a 0x75c0ea813f013a) (w 0x11b40f58a7b00ca 0x24047308ae30a1e 0x9946e0857e813b 0x40e30d80c793d2)) (q (w 0x302c620828901b9 0x1b7c04f40dd807e 0x14d41ee80dd043a 0xe9a04fc03f0106) (w 0x37401f809f0456 0x14c1f9809c813f 0x1b242ee87170aca 0x3743cd89bd0d5a))) (q (q (w 0x27c6f685250106 0x14e04f861d007e 0x37b2041c3970fa5 0x302c06381cf0136) (w 0x14c35686db06d2 0x2fc095409b807e 0x99204ec03f0776 0x1b6c4fb8ded0106)) (q (w 0x14c04d809d0d5a 0x14c66187c70206 0xd6c5c0409f807e 0x1874029803f013e) (w 0x14e029809b013a 0xfa04dc251007d 0x4bc2d6409d8802 0x14c3e5803f152a)))) (q (q (q (w 0x1f4204fc79b0e7a 0x1f1c3e5809f01fe 0x26c2b28053013a 0x26c08581ae8137) (w 0x39ec3ec409b807e 0x4fc09c81b10146 0x11e454382bb165a 0x8c3e380db0476)) (q (w 0x14942b2805315c6 0x26f435686db151a 0xfc6f682890f36 0x3b0c22f409b8136) (w 0x8ac26183a6813b 0x26e04d861d007e 0x26c0f182bd1875 0x27e04d82f3007e))) (q (q (w 0xfc04d82f30255 0x1ac304409f813e 0xd3428840a387b2 0x6fc29d833b155e) (w 0x4dc04188c309be 0x1ab436d852308f2 0x26c04f80530806 0x27a029c7c7007e)) (q (w 0x272029c0531bda 0x100c23c8397026e 0x37b43e986ad0db6 0x1f1c04f809b00a6) (w 0xfc30e84c280a7 0x187405f408380a6 0x20e029803f0106 0xfc041861d0455))))) (q (q (q (q (w 0x1f2401fcda700a6 0x20e137862680a7 0x32bc03e81371151 0x14a04dc6ad0db6) (w 0xb2c21d409d9776 0xdd43bf81ff03f6 0x27e14c8769168e 0x14c02e809d0f9d)) (q (w 0x22dc04089d8813b 0xa641378e1b0ff6 0x181421b832e817f 0x23bc35787770dfa) (w 0x152c2c782cd0596 0x31e23a827d0a92 0x157a04ec09d0fb1 0x1ff40e040dd807e))) (q (q (w 0x3fc1f78d5681ff 0x3a02081c09d0b2e 0x2ad41e383d7143a 0x208441c883508ea) (w 0x2634310410b807e 0x1bac48387cf08ea 0x42c14c812b8cce 0x157c04e85970206)) (q (w 0x5fc48c4103807e 0xf1c36e88d71216 0x83407f88610fe6 0xfc421883106f6) (w 0xe3c1d7410b90da 0x1ef41eb8ab50d32 0xc9c24388990426 0x28b2097c5dd0e16)))) (q (q (q (w 0x2c8400f83c71812 0x1e6c39e812f0a8a 0x214c19385970aca 0x21b443b805d0216) (w 0xfc08188311086 0x7e04e81710106 0x40e04e88ed00a5 0x14f447983ef1af1)) (q (w 0x21dc3cd873d0a5a 0x214c6ef879a8217 0x40c43b8dfb0216 0x7c0d2851304de) (w 0xf1c174401f813a 0x14f451688f30956 0x11d43cc89d30be6 0x14c02e801e8207))) (q (q (w 0x42e1688374803f 0x1202097c0d10d19 0x201c13941758bfe 0x27a40758bf6832f) (w 0x6fe00f87da835f 0x11d45c689090f99 0x1f1c76a86eb120e 0x73e0298299037e)) (q (w 0x2aec2a38e6313a5 0x208c3b487250df2 0x78e14c88291066 0x78c14c810b037d) (w 0x1f3c00f8053039e 0x45403282f0803f 0x7a085c0db0566 0x42c15b401f81ba))))))))) (q (q (q (q (q (q (q (q (w 0x9fc06680d1022b 0x1ab436d814111ca 0x6fe14c820903de 0x33406881ef0229) (w 0x1b6c13f820904f6 0x7c3ec41158d5a 0x73e38a87aa803f 0x20b4505820108da)) (q (w 0x1da45a386e70cce 0x3fa0f1c03f1042 0x2c0c0f140ff87e6 0x7c137803f1052) (w 0x1b4426c867883c7 0x1c545aa899a83ff 0x7fc3f782010f4a 0xa645a383750f0e))) (q (q (w 0x78c00f803f0f92 0x1b420f1c7690dce 0x2a3c590420d96b6 0x20d404189430d8e) (w 0x199c41d831901fe 0x1b9c39e81e30b2e 0x7c01f87690f36 0x2a942bb841281ff)) (q (w 0x46c49b802b12b2 0x1544f486d11a7e 0x20fc1fe8a0a83c7 0xa640ff42119076) (w 0x1b4423682110427 0x386c473421184de 0xfc10887c90532 0x5043508bee8423)))) (q (q (q (w 0x144c290883b0d8e 0x8442cb81a50cce 0x1da43cd86e70e7a 0x3fe07f801f007e) (w 0x1d0c108c5ef1241 0x26a10cc7ab0c02 0x36fc3df809f00fe 0x8040a8821912f2)) (q (w 0xa645a3837503d6 0x9bc01f861900a6 0x8763b486e701fe 0x44a0c7c1b3031d) (w 0x243c4d5809500be 0x256245821900bf 0x21e40dc805f0405 0x122c04a89790596))) (q (q (w 0xdd40f58151036a 0x166c0298299168e 0xfc457821d0b5e 0x1b9c07f801f04de) (w 0x386c3e4405f8ed2 0x3a1204ac05f007e 0x6ce3d58113921e 0x6cc4bc81130f7d)) (q (w 0x2d1c1ba81eb02a2 0x1864029829901de 0x1da4373805f012a 0x3fc00f826f007e) (w 0x256660850e80bf 0x139207fc3f313d2 0x143c5958b1f180a 0x274a089c3f31202))))) (q (q (q (q (w 0x14340dcc46d17a2 0x78c3594219898e 0x1a5476287ae83c7 0xf1c2e081fb0402) (w 0x14fc23687150a22 0x1da43af82991416 0x78c3ea85dd0e16 0xa6413785650432)) (q (w 0x7c31380530fa2 0x15845f741e384de 0x165c2ae8bcf0d8e 0x7c137862703c6) (w 0x8660dc892683c7 0x193c00c81b90e29 0x1e6c39e826f0432 0x15940a0827b0212))) (q (q (w 0x14c14c86ad0db6 0x663e8801f03c6 0x148449586c71779 0x642cb81a5179e) (w 0x24e200cc01f03c6 0x5d2084c1af0cde 0x11c43ed82d11796 0xa645e88a0b112e)) (q (w 0x1e243bf875f0dce 0x1f440bac7d50ed2 0x4243e587d507a2 0x6402f801f0f8e) (w 0x36fc2e0410980a6 0x1b9c3af87d50df6 0x1f1c3b483c703d6 0x15408d89f50bde)))) (q (q (q (w 0xa6400c826f13d2 0xf440ba41b980a6 0x17c3e387cb0faa 0x5d60dc80530032) (w 0x4b425a84b70ded 0x11dc1e881fb131e 0x212c1688bbf0df6 0x20a4439887910b2)) (q (w 0x1b9c3bf878902ea 0x17c08481b90ed2 0x42602982990032 0x101446f80970f45) (w 0x1bec0f58e5d078e 0x1c2c3e387cb0fb6 0x3fc3b485dd0dce 0x42402987d10532))) (q (q (w 0x6600f805f0032 0x42c56182b1037d 0x9ec13f80cd0f8e 0x17c0a086ad0db6) (w 0x6602982990032 0x7cc72e84050f69 0x643e8401f83d6 0x136c1fd87bc8033)) (q (w 0x1f43f982011a7e 0x17e3b486e70f0e 0x2200cc0190fb1 0x18043a180b90bde) (w 0x25e0f582010f7a 0x397205cc9ff0df5 0x26cc17581eb080a 0x3441d2410985a2)))))) (q (q (q (q (q (w 0x1f344c083b501be 0xb340d78691025a 0x1fdc44f83db0f82 0x1f1c04d829302d2) (w 0x1da43738801060a 0x3b4402986ad0d36 0x1f544f485650032 0x122431c41758f9e)) (q (w 0xc9c449836b139e 0x1f2c1ea84eb081a 0x1da439285650fa2 0x1f3c3ea85dd0e16) (w 0x26c20bac0dd02ea 0x504140880701a2 0x98406886068373 0x201c070848f087e))) (q (q (w 0x106c654827b0502 0x20dc11d8141076a 0x192401f88211076 0x1c8435686db1002) (w 0x3863cd89bd0bba 0x2294467803d05c5 0x6e473c41e39052 0x9740f1823b059a)) (q (w 0x7d471d83050c8e 0x1b6c36487690dce 0x6e63cd89bd0d5a 0x142c1b080e10faa) (w 0x159429086f505ce 0x3b4400c86490c52 0xa02070c01902ea 0x504275840d139e)))) (q (q (q (w 0x20fc41a8c150476 0xfc410883b1072 0x1ab436d87690e4a 0x6e210cc5dd0e16) (w 0x86432481b98c52 0x87606886808433 0x8643ea4221900e 0x5d42b280e11da2)) (q (w 0x1b040c840e18032 0x9fc01e800d0362 0x22944678caf04f6 0x4e473c403d8282) (w 0x8ec1668caf0596 0x7d42c7803d1052 0x38606e80e082eb 0xf60fa803d0b1d))) (q (q (w 0x2a2c4278197195d 0x80403f87a28323 0x18a04dc07d0136 0xb3c3e086d109b2) (w 0x159404d8169113e 0x1f1c3ea86ad0d36 0x18e070801900a6 0x16742e18a79039d)) (q (w 0xebc1b0857b0b0a 0x20844168823064e 0xf1c605803f1052 0xbec153409b9886) (w 0x45c06d8a870576 0xf1c2908de7019a 0x63c2df41978db6 0xa4c0b481e9056a))))) (q (q (q (q (w 0x15940cb82f9052e 0x1f5411d869b078e 0x1c2c04d87c9031f 0x1da435685dd0ebe) (w 0xfc29080631886 0x6476880e10032 0xc1414981e280c7 0x20b42a781f51c76)) (q (w 0x1da4373803f1042 0x1f520cbc6ad0d92 0x159401f87c90372 0x6e600c80630c92) (w 0x1da43af809b01c1 0x148400c85dd0e16 0xa0400686808137 0x1a240a088a5100e))) (q (q (w 0x7a415a81811cf2 0x5d417c82970526 0x644006c23b03ea 0x6e404d8c0b0f92) (w 0x18a42b2826f007e 0x1da437380e10c92 0x1ab434d86db0d92 0x64031879b137a)) (q (w 0x1f6a031c0191da2 0x1594029809b93ce 0x1f22070c7c700c6 0x3c643ea41758136) (w 0x65c031803f0f92 0x127a0c8c0e10aca 0x36c20a41978822 0x6420dcc9e900ea)))) (q (q (q (w 0x3444341cf81ba 0x1b6c36487690dce 0x1e6c4de86ad0d36 0x63e0c784d683c7) (w 0x2a1c06d87431271 0x63c10cc03f02a2 0x1f1c3b486ad0ebe 0x18c00c805301c2)) (q (w 0x314c3f140e1839e 0x63e42288370efa 0x201c06881e90d01 0x63a112c5b10502) (w 0x1aa20c7c03f0dea 0x99c06881290d0a 0x20d440382810da6 0x20ec41f818f0282))) (q (q (w 0x1b6c2798521007e 0x1f1c11d86ad0d36 0x18c0e780e10322 0x2a9c14041298032) (w 0xb4454380db1412 0x1f1c11d812903c6 0x38435686db0322 0x18c00c86290aca)) (q (w 0x7ac0168ebc80c7 0x544079889f0012 0x6bc3e48bf71432 0x386457803f13d2) (w 0x211460a8a29106d 0x63e76880188253 0x2b9c5b1406380c6 0x33455641918756))))))) (q (q (q (q (q (q (w 0x2442eb831f06c2 0x12c41e380db0382 0x38441286770a6e 0x64441985dd0e42) (w 0x11bc1b840e18a42 0x1cc41a3841b149a 0x1bd441286770962 0x9bc413883301c2)) (q (w 0x14840c883ab0aca 0x872070c01900c6 0x7243448281015e 0x7bc1498a8703d2) (w 0x25e41688bf903da 0x8ec04d87db1366 0x1484029819101c2 0x1da437380630aca))) (q (q (w 0x64356869b0db6 0x1bc42e740e1831e 0x63e2cc83e906ee 0x38601f855f01c1) (w 0x641f9818f1ce5 0x8120c7c06301c2 0x17743c4869b0e42 0x1f1c3ed87690d5a)) (q (w 0x14840c886f518a6 0x6403180e1031e 0x359a070c0191da2 0x2f7c79a89d70c26) (w 0x2e9c2cb8a2316fa 0x14842b28175031f 0x18c00c803f0f8e 0x646268882482eb)))) (q (q (q (w 0x14840ba8545104e 0x46a0d7c0e100c6 0x1d0c5ce807f0422 0x176c57887e30f5a) (w 0x20e441b88450962 0x1ab434d87690f12 0x6bc04d85dd0e42 0x159401f81750a8a)) (q (w 0x374031852101c2 0xa020bac0191da2 0x1e3a0d7c5b10442 0xf2440380d10d1e) (w 0x8ec0a086d30502 0x20ec41c8835108a 0x1da4392803f1042 0x69407086ad0db6))) (q (q (w 0x73e0ba80630a42 0x3c0403e846f097d 0xf3c2e884ed03d6 0x1bc036853d078e) (w 0x103c6d583c9075e 0x20a44118833064e 0x1c2c3b487250b5e 0x1e6c39e85dd0e2e)) (q (w 0x201c46085b080df 0x21e40a0840f195e 0x4bc14041e390aa 0x61c0e48c67100e) (w 0x25e45fc89b30526 0x1da4373823b03c6 0x78e35686db0d92 0xd840f1806f104d))))) (q (q (q (q (w 0x69407080f70a16 0x73c0ba80630a42 0xa04057812e80df 0x61c0e48a8718ce) (w 0x2fe416889b30526 0x64411d87db12f2 0x1ab436d87690dce 0x3840e7806f0f9e)) (q (w 0x5d40318521034a 0xc4c3be832280df 0x1aac2a881270622 0x34434780010e8e) (w 0x32bc140880702da 0x5043698d9b1b56 0x20e441a88450476 0x1b6c01f88211076))) (q (q (w 0x177438586ad0d36 0x69402e879b0e7a 0x16bc07081750a42 0x159400c862900c6) (w 0x600c8ed100de 0x1764148ec71045 0x1f1c04d818f0a89 0x148407080190aca)) (q (w 0x6ba037c05300c6 0x2fe44bc81e90392 0x14c3ed82d11366 0x1b6c34d87c70476) (w 0x1da435686e70d92 0x18c290806f034a 0x5e2037c0191da2 0x25540ae88370b4e)))) (q (q (q (w 0x1f1c10c809b908a 0x38429089550a8a 0x64031800100de 0x64000815d007e) (w 0x504140406f80c6 0x1ab436d82ef1412 0x57454380db0476 0x1f1c04d87db05a2)) (q (w 0xfc290854500de 0x18c000895501c2 0x600c8ed10032 0x23aa00cc4750681) (w 0x1f465782cd0596 0x8ec35686db06ea 0xa4c0b484ba80c7 0x279c0318299052e))) (q (q (w 0x1e6c373869b137a 0x1f2411d88e30d5a 0x429285650f8e 0x26e06e806f807e) (w 0x33450488cb15b9 0x1a9c11d82990d3e 0x2824465892081c3 0x5c06f4127819a)) (q (w 0x49c57982810c72 0x106c78285170e6a 0x159464b80e110c2 0x26f435686db0a4a) (w 0x24e200bc23b0f36 0xa6434f80cd0c02 0x36c3a140e18476 0x5c07087d8825f)))))) (q (q (q (q (q (w 0x1bc01f80010f92 0x1d0a00bc7c70136 0x1be49c86011cb6 0xbfa04dcc190fcd) (w 0x38637686d903d6 0x20c44108e1b1059 0x1f520b4c03f002e 0x5d600b80531c36)) (q (w 0xa5c14982cd076d 0x191c6ff8e3b0f36 0x15940298175110a 0x8ec00b80010a4a) (w 0x7440b2416982d2 0x36c45982bb05f6 0x3340678caf022e 0x8ec356869f0db6))) (q (q (w 0x1a6c19286fa82cb 0x5d616886ed0db6 0x5c14c81650f8d 0x17920bcc05302d2) (w 0x4fc28b868d083e 0x4b434482810d62 0x7a406d81811412 0x1a6c4de88b3056a)) (q (w 0xbe414b82930db6 0x8ec0b286ad0f36 0x5a402981791062 0x5c00085250aca) (w 0x20c401f85b282d3 0x4292826f1262 0x18c456441798b5e 0x7b443786430856)))) (q (q (q (w 0xa645a386671daa 0x1b9c2d780170a4a 0x40bc88e30efe 0x5e602981690fb2) (w 0x20c402988ed02d1 0x7ac0d981508303 0x6045a380ef06ea 0xfc13788311606)) (q (w 0x5e40298169002e 0x199c76a87da8303 0xb3c38a82ea831f 0x4c428487f3183a) (w 0x1b9c0c78109111a 0x9bc0bc818111c6 0x5a400b803f0002 0xfdc478410980a6))) (q (q (w 0x34409f828082d3 0x14c4ff816482f3 0x5e3e38109002e 0x4262848c1d0e95) (w 0x389c0f682cb0a0d 0xa643238b4706ea 0x2b241a489d28303 0x191c0c088691c4e)) (q (w 0x37b400041818532 0x228c4274017802e 0x64607985d6831f 0x1352094c1291071) (w 0x191c71d83050526 0x6ce06d8af2835f 0x6000861d002d 0x2a1a00bc5411c9d))))) (q (q (q (q (w 0x73e06d80eb0e26 0x4dc14080cd0bae 0xfc3e489f70b2a 0x8ec00086ad0db6) (w 0xac5a141e393d2 0x2bbc15d80db0bae 0x78c0f4c80502fe 0x78e000826f13d2)) (q (w 0x8a434c84ab1455 0x1e6c4de8839182a 0x21344a38870840b 0x1c94433887b10fe) (w 0x128a108c7690ebe 0x26f42f28411039e 0x21da0e7c23b0f36 0xfac24b421d8292))) (q (q (w 0x14540e784ab099e 0x1b9c1378211043a 0x78c10286490ed2 0xfc00087c70476) (w 0x213412f88708443 0x1da4392886710f6 0x8ae24385dd0e16 0x395422c82611bcd)) (q (w 0x21441a386f70ef2 0x10dc25586990d16 0x1b6c2f285e1039e 0x8ec4008a4f0d5a) (w 0x18a4324879b137a 0xa4c634425192da 0x133c58b835f122a 0x94443489a3039e)))) (q (q (q (w 0x81411086290456 0x8ec3b486e7007e 0x1924000879b137a 0x277a0e7c7c703c6) (w 0x51405981fb0596 0x32bc6f3807d06ea 0x1b9c18286ad0db6 0x12e461740b38ed2)) (q (w 0x229c0c28922828b 0x89c4278c110bf2 0xfac5d48145110a 0x293c39e87690e4a) (w 0x17842f284371002 0x26f4137821d0a2a 0x2ca0a2c23b0f36 0x2534434884903ce))) (q (q (w 0x87428a85e5028a 0x1e6c4de826f0422 0x51611d8801149e 0x8163cd89bd1651) (w 0xa4c72a8473183d 0x10340f38ba90166 0x178421b820506ae 0x1da439285150bca)) (q (w 0x26f411d8801149e 0x10ba059c6290f36 0x303c57c8755095a 0x216414983d5081a) (w 0x18c3b9884b0cd2 0x18a43b487250166 0x1e0443940b38fa6 0x26f44008a4f0e7a)))))))) (q (q (q (q (q (q (w 0x2cc3e742058f36 0x51431487d3040a 0x19240f181cf0f92 0x2ce3e38001007e) (w 0xfc06d80eb1705 0x16540668b64828b 0x44f489f70bae 0xd8425584a6839f)) (q (w 0x2b4c20681e38bca 0x20fc41a883d0452 0x1da43928839108a 0x2004527879b137a) (w 0x874294818c840b 0xfc56a86ef0fb6 0x1b6c3b4877f04de 0x43cd89bd0d5a))) (q (q (w 0xea420642118476 0x179420887690e4a 0x8ec3cd89bd0a2a 0x16dc2fd8016843b) (w 0x87442a847b0b0e 0x293c3af85150bc2 0x1e6c4de823b1002 0x5e3b486e7060a)) (q (w 0xa4c5bc81fb0695 0x1dcc42588790cd2 0x1da43af801700c6 0x1a200bc62915ca) (w 0x80c3408b71068e 0x1a4421b80b71246 0x2a1c14982970d12 0xf242f285e103ce)))) (q (q (q (w 0x14541688979030a 0x21cc4438227109e 0x1c943738211002e 0x293c2ee870b0ed2) (w 0x2b943cd89bd1002 0x1ab436d81cf040a 0x2cc01f823b028a 0x19ca00bc7c70002)) (q (w 0x21bc4d18c9b03c6 0x73c102801709c2 0x1ab436d803f028a 0x2004527879b137a) (w 0x2cc3e3823b0002 0x9bc4f481e8802f 0x1a600b87c70002 0x16dc774812f150d))) (q (q (w 0x1d7c3ed886b05a2 0x1a40948ae50ed2 0x4059803f002e 0x5c13786450f8e) (w 0x4a45728c070002 0x1f1c059801700d2 0x44008a4f007e 0x46406681b2802f)) (q (w 0x157c00b40698236 0x1b2c5154017807e 0x43cd89bd098e 0x2ce3e3823b002e) (w 0x4be43c8a850f69 0x1f243ed8f271365 0x2cc01f81450e86 0x1f4a059c7d50f8e))))) (q (q (q (q (w 0x9a43ec41858002 0x1f320d9c7690dce 0x8ec3cd89bd08a2 0x2cc3e381850fa2) (w 0x208411d88408167 0x1f1a0e7c001007e 0x26f422481cf0372 0x9e45a441b98f36)) (q (w 0x1ec411832708a2 0x4414882b104a 0x39441ec8e7480f7 0x1a4032807f1dea) (w 0x1ec11d81e39652 0x112432281cf0372 0x26f42ee870b04de 0x2cc00b80010f36))) (q (q (w 0x4137808e802f 0x379c0a28a0880f7 0x1b6c13786ef03cf 0x5c3e387c90d5a) (w 0x1eda0f4c03f0002 0x7ee42688710542 0x21e442a82a10f7d 0xbf414981fb0bb2)) (q (w 0x19406687d51bce 0x5140348743022e 0x1ab436d81e90c52 0x5c3e3807b0f92) (w 0x5e01f80010166 0x1f2400b81e30c89 0x2cc3e3823b00f6 0x1774385826f007e)))) (q (q (q (w 0x5e000879b137a 0x2784477823d18e5 0x74c0d880110167 0x150c67a82931582) (w 0x20b42a781410a7e 0x2794635882b1042 0x1b9c137803f1052 0x1cf435686c90ed2)) (q (w 0x5c000879b137a 0x34c42da8d70828b 0x20fc41e822918da 0x32ba0f1c26f1076) (w 0x28040a08d3105ee 0x3c0c4e841e98476 0x4b409f858501be 0x191c18281d318aa))) (q (q (w 0x21cc0a4899b03ea 0x280416582cd03d2 0x78c0c2818918fe 0x9bc01f81450476) (w 0x1b243b4875f0dce 0x1e6c39e86ad0db6 0x5c0008801149e 0x78c41041458c92)) (q (w 0x1cf435686c9007e 0x44008a4f0f36 0x96c48d4149802e 0x74c23089e10bca) (w 0x28442a180d1019e 0x20ac41682d30282 0x9bc41489e518d6 0x26f439e86ad0d92)))))) (w 0x52400b80010f36 0x3c7 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15772106807),(6,152225242857700545257931879526049548336988993870468548825360752673),(8,517972787932028935),(10,1035928528602734689),(11,8855473085557179342894),(12,36574249253899980145016864),(13,871575679870109442291643645984),(15,72846267147421309783646255),(16,70428415431684191532753038),(17,927847636446347311),(19,74961924054142260064706606),(23,1058469619772219438),(25,1053970420540760265),(26,1581239),(27,1134942844185083936),(30,435612943369210359391100203294945976967215),(31,1581242),(32,58830448975883),(33,623989487689375270816709279792),(35,9150512881256066572303),(36,1139532214645448737),(37,14161666199),(39,8633913992795328143406),(41,1523776),(42,8671005656369452859438),(44,792727003308638254),(45,9335133493865563267217),(46,886434588963856399784307253295),(47,42041865961388959754224191081290334240),(49,284757039042380109021027090464),(52,5239393266628748042273),(55,65893320177533608425537569),(56,12215074962),(58,13892796462),(59,4612167953620597448730),(61,1035941726231388206),(62,35737886392352),(63,9731956782),(65,136354877825079),(66,9597706286),(68,8486434621845811585070),(69,9597673518),(71,8634112168222302584878),(72,114363102478382),(73,7600707155339020124207),(74,123709018464398),(75,74958492657965434721935406),(76,9150666047629634052188),(77,8043483056850111832097),(78,1117024664017125431),(79,2515318406800869486183673919627296),(81,100949475383917387656323089),(83,113809789468811),(89,33798608172834084827045338062267115496124772057094),(92,96723215717216585423183920),(95,594280739729107390937610706976),(96,70730462468694406227099762),(97,120410080764051),(98,38091735721478972322813673483535752210114934816774),(99,255944014118747961064262384491534845675422114801713199),(100,139104060088434),(101,16980123835),(105,9262120979),(110,15033909281),(111,1824007880823758854),(112,1072090833036800216650649886766),(114,8265073695707928616993),(115,1135012669616644157),(118,5132046386646613168019437572563091),(119,292764765259038737),(123,129207314243699),(125,8634062628076712550547),(126,986391132329042035),(127,132506252337198),(129,9335137998007966638136),(131,4612122903327518466074),(132,139104396075233),(133,45338518530570396226674715),(134,990911229328597146),(135,8117522270465593417882),(136,9298140911124588724257),(137,623996742093036881457364721820),(138,255035295351232106366486568998),(144,85771571437601),(147,10536468503),(148,623994323614131779302869958688),(149,42041724011791175732443235100003852320),(150,222104838832168),(151,623991298347630755792403521568),(152,5132063720829809807808133382168623),(157,31131758528153741401669642),(158,6125881981042496839604277747245084),(161,1139534413333717165),(162,76473413563710852479508512),(163,487333201014085295931335471298826444587048),(164,8855473085557179416631),(165,411099983824577139094696388581190034382892),(166,100616656707630),(167,1085460428459401262),(168,1135012671697158205),(171,100616522227758),(172,824250549150687278),(173,12765709912188456771610),(174,136905372737693),(175,1035941725024346262),(176,747786514375157185341655736334),(177,492749472769627473792103545255422111186976),(178,34759015656393339046322209),(179,614088989394430290376474165304),(180,132505044304017),(183,1058448728111824942),(184,139104395567159),(186,1072093857196046178592678666287),(187,62871669594184056575180936),(188,1396146124410445831),(189,1117019163707097185),(190,76171477229708375067729953),(192,41210936202270979830242029348153843744),(194,12483117111),(198,623996741834561727563032961079),(199,623994322949418411176998854688),(200,986402127915147310),(201,102815948431406),(202,132502762119214),(203,120960977551443),(206,102815813951534),(207,309521281802300121991927521312),(208,1062978719373680686),(209,9335137998015013806219),(210,9335137998015013797935),(211,8634112168222302503083),(212,1053936882281431087),(215,276896101591522423837835427811600580613174695381295136),(217,1116928445742768160),(219,14020660469653528346684),(220,5132019150151659035287271304970273),(222,5132046387855539010158663564656784),(223,36573806365388681790283823),(224,114363102445614),(225,7464521003396424265348751385165871),(227,70730241049187936204046451),(230,3288653839),(231,111834124798514086120259639),(233,11142342363015744405542),(234,1360113478899417102),(235,1360113478899384334),(236,1360112928808026126),(237,4612203994514123972650),(238,97318255845422),(239,139101174456366),(240,139104597409885),(241,8855473085557179367479),(242,76170997641370311213563950),(243,767598994764083129116816506935),(244,6288294727676311582168549293482031),(251,106394770212927811797917728),(254,7464233779847732975262144062267449),(255,9335065897532974964792),(259,8892366574258851520558),(260,35738154893360),(261,97318121644078),(262,9335169526511544574109),(263,106114751537198),(265,9335065897532974964791),(266,139104932864145),(267,139104932995297),(268,5111627780967185117170875872165921),(273,7084346956007787855919),(274,427446166562984026244049363681247544860710),(276,8634112159971199967296),(281,8633941019883402027051),(282,4612203991212367454255),(283,4036922185888840249218562394648995687376961574),(287,2332732137901609417499431710023690),(288,1558330689328922698),(289,34456525915544702910005266),(290,72844680538322124657705006),(292,102816485367922),(294,986391135013396614),(295,102816350888050),(297,819754100241612915),(300,614090803521155609590000640032),(306,1053956124741550126),(308,11806461178467179749408),(310,139104395993307),(312,13892763793),(317,1396146674501828646),(319,1396146674501730326),(320,1396146124410372118),(322,12282183818),(325,74962256262181963698995232),(336,508963388043436046),(337,827018908129880225243970019375),(338,824256598410469415),(340,6368825186185023938097789209231366),(341,9335137998014477090930),(342,7261870236191087621675607182925846),(346,1414163272303001642),(348,1414163272302936090),(349,517946396431958042),(351,114363102224523),(356,842273747042099354),(363,911181902666588675438723858479),(364,63228496027733),(367,1067416340786896938),(370,37478951172067865624117276),(371,129208052998283),(374,100615649910926),(375,8486484144393913065499),(376,463901001343385614),(378,1035941176878358592),(383,1441187618913452080),(384,1441187618913452064),(385,1441187618913386528),(386,11806425149669825126432),(388,675603169984045098),(396,76473708761182573487202523),(404,74054824005140013426073642),(405,34759015656392788417978390),(408,102815948234798),(409,479158783581195780647959141068336834289696),(410,8560329705973458714759),(412,307043890308155370335036063782),(414,72544182757539843632652302),(417,113652235457531251960594505),(423,12618253053189897805903),(424,1558308699163549722),(425,8486322022506594091054),(426,9150593929005385768992),(427,12987016787981637378080),(428,128657693171867),(431,792349332072929274772731658272),(433,240187873967636276871535149062),(439,221207),(441,13893034119),(442,35738154893344),(446,7140002459412134470337658932871200),(448,69520835506151994505420842),(449,65894057930196371574030368),(453,1139532211491332129),(454,8633913987296629211182),(458,7464521014880481663909830957965369),(460,33853944816850376856010792),(463,139102986543307),(464,123155772473377),(466,63228026224662),(470,29319808788878137319702543),(472,1504246261309063182),(473,100948663623589305692340238),(477,1085496168493621455),(478,61479127544630898358373785825699840010),(480,2821381867769849424746181357427188456946933792),(484,12987070831176561827872),(485,343045836792533026644470498924601765388321),(493,15200626076826045120544),(495,871585959134137421902708686880),(499,139104396075184),(501,1080977166776893472),(502,12618090917005437296662),(506,9298172442926432616593),(508,1540350377290588182),(509,123709286916241),(510,136352328237113),(516,8855450586256848289936),(517,109412029908202684592807978),(518,12987016787981905813536),(523,842273747646120104),(524,4612231017210392829981),(526,84672462856238),(529,103371644061222677013790742),(530,129205166882862),(531,7342858740377850935391221648416815),(532,100065894088838),(534,116562393710707),(536,106394770294026694112182304),(542,911161652310523858267926855728),(545,69520835506133846121111594),(547,1085495068377948360),(548,139103322202227),(549,240186966941230172021448769553),(551,9150666050926625734753),(552,13651108587333000847410),(553,15772434571),(557,11142315338119445266446),(559,96768433111086),(561,188022394601542),(562,9298276025716184080472),(565,188021991850006),(573,13356005718149585920045),(575,129203757473838),(578,71032730817071915744944174),(581,132506252320925),(583,1558296054712647754),(585,1558296054712582170),(586,57495885442121480643095486070796730374),(588,70730204155719028157448218),(590,16711688238),(596,986399379404505203),(599,940939013525975979599879626811),(604,4464621025926280831008),(606,517249969361719402666559716810647616716840),(610,7464483870335431241828544866476079),(614,139104395944141),(617,1058448728715903022),(619,136904298856605),(622,6125901788082387373775800200724527),(623,127005002620974),(625,4612122917624323768337),(627,8486430074260350001227),(628,9298086840444423774240),(629,508960090113040416),(631,299616249703458678612812840966),(632,4243233078743476396079),(637,139102248304749),(638,936862531476611143),(640,1585320401323098144),(641,986372987299758112),(642,7140032177227444083076548151484448),(645,8670987639222432776239),(653,8634058125027579084846),(654,113809789468807),(656,15436898419),(657,15705333875),(659,623994323835492708184163844203),(668,986369139009060896),(674,9335137998015014060238),(681,9150512907648506642489),(683,4126125166683064173642484422395012804478689324),(684,292766414526455825),(685,1121528812326428718),(686,76473708761182573151199346),(687,15033958433),(689,2810220604971200145270761616913607527751876640),(694,4103663819507123572266530584216859950417682489),(697,9335169526511208603694),(698,1085491219147604110),(705,9335156013512968044752),(708,111234531356220838533414989),(709,492749472769627473792103522737424108576808),(710,9799065646),(711,11806425149670160793647),(712,33853944816841031007174696),(720,594280740356679559739465269295),(721,1139543211641471157),(723,8043645193032022056987),(724,72544293987523164351414387),(725,623996742093032377857737351310),(733,7464233779847732975262144062152736),(736,1657386792259289136),(737,13577312604387052888081),(738,36574175444396339576037408),(741,4888575735319791783350985038454816),(742,71032730812578761746235438),(745,2398324453952643661847),(746,9335065914029139451950),(747,113809789468718),(748,2535598340221989594370845293576240),(749,940939013525403965817992208413),(750,428),(753,7464540824947335871627681333772336),(755,9150666053128802877545),(756,8338874180054748971122),(757,4169446102449443692561),(758,134705409581170),(759,96767157788718),(760,1099002567986659442),(768,10067517486),(769,2535598340524442603861469882122289),(773,481941791085027342),(774,139104664068210),(775,134704470073458),(776,9150566931048664883227),(778,886437612163876186140134916160),(779,747788327911460538984306098190),(784,1585333595798110240),(787,136354878374003),(790,4464621008333423509521),(793,70730646931628240596418606),(794,1693419988130136120),(795,281388759007465396295782325568666292122639438541324320),(796,5503500310),(798,108203325485551235583762511),(800,83016886444082),(801,1135043460572610649),(803,508942495779250208),(805,72844274430684240670031904),(808,1711436585663037500),(809,1711436585662906428),(811,8080516174183534911534),(817,4103681522166545174682752388237963685982961692),(818,1540357530223050834),(819,792358098593123057195991621664),(821,424),(822,8855364976076176875535),(824,1053945129088679983),(826,842271545871089778),(829,1117027412326383731),(830,96718677764131256539545629),(831,1139543210298941554),(832,213856219643910),(833,1035941727305842822),(835,164380478373928),(836,213308745809960),(837,53332488683552),(840,224853617901608),(841,9150639008432972570679),(843,3481969),(844,53332488618016),(845,3547451),(846,53175488961148411874944578649900449818),(847,30790016974870),(849,76473708761179823164465352),(850,3186971),(851,10537230382),(854,432),(856,3187043),(859,134697892593714),(860,3186983),(861,76469022639588679740751904),(862,84672462856327),(863,8855085709465080946720),(866,7707870304558286183982522149068859),(868,3547439),(870,139103322153074),(871,10335903790),(872,139103322177693),(874,932338592495231022),(875,3449143),(877,3547447),(880,14020088512500852293692),(881,1085468126920122414),(882,130307833077937),(884,106394622720056504598609952),(886,3547457),(887,41875712499088503712552542970529128503),(889,626472622171607639805521715247),(890,8670987648569691291695),(891,222656742391880),(893,11806479192865622130736),(895,8634112168221362970671),(897,1139540462795317403),(898,16644833369),(899,486447589735653418),(900,3481935),(901,3514703),(902,1058442679187234862),(903,91282533105685083189534734),(904,9335043393282626437235),(906,139103322177681),(907,3514711),(908,9150666048179390709904),(909,3416411),(910,7600923335263932358715),(911,76472860102853946772422715),(912,3514715),(913,102814404665390),(915,8670951612624504545326),(916,8080651302515938771098),(917,623996741465770981068261556284),(918,842265499630714926),(919,8633913992795328397358),(920,563003285842886688),(921,7084346955458032042031),(925,12282183827),(926,3449191),(927,3481959),(928,1058448727910498350),(929,10335952942),(930,8633913996085943459883),(932,102814673166478),(934,12987070831177367224352),(935,37480722140570882396266543),(936,1085494517749325969),(937,132503232192558),(939,9150593986733705986141),(940,986391135013363758),(941,7464521016395549661690789070610489),(942,74961665939322517894856736),(944,103371422700243763445039126),(945,11806461178465904492561),(946,1139540460647653546),(947,72543592885088743304986653),(948,413),(949,14698340499),(950,58830449360938),(951,481918149437284378),(952,614090802119094909275252056096),(954,623996742093032377856596467912),(961,8486430115490425069607),(962,37783396497502685851615297),(963,11806208973589243494429),(965,563016481593065532),(966,1058459724167700526),(968,4612208499212188868637),(969,11585037196439035723821),(970,1080969473349263407),(971,1823996883291488266),(972,66528238829624),(973,420),(974,36573880323514957748928556),(975,517970588104065103),(979,9335169517713907490961),(988,792726452881645614),(989,34456525915544702910005271),(1003,8855301948774091194429),(1006,96768432914478),(1016,96722736381093845670412320),(1018,103371644061172647422713878),(1019,436884901942657053),(1020,842273747041992855),(1021,8855085709464812511264),(1022,76473708761182573487063239),(1023,1139547611030438069),(1024,416),(1025,5132063720829809704225341080231983),(1026,70730646931628243549503534),(1027,1396148323769171987),(1028,1085458779393343534),(1029,70730241049186286936604787),(1037,2434168957718266375670546225823776),(1047,13577857549290095378480),(1071,8634112174264918368306),(1082,129205167022126),(1086,37782879758955350617096239),(1089,481935743771099215),(1092,842273747176341672),(1093,932341891030114350),(1095,842267148361449518),(1096,11142315338119512449038),(1097,12322934004627232383050),(1098,842257801707143214),(1100,1139540462795399282),(1101,2941249),(1102,9150621011627119288416),(1103,35738154827808),(1104,1058459725644046478),(1106,463901001410535438),(1107,12987052816778052313120),(1109,139103322202320),(1110,1532058),(1111,1058472368484212782),(1112,856722215075089790353680367642),(1114,70730278001253119375802483),(1115,72544035498868365467181078),(1116,53332220182560),(1118,517972787932479526),(1119,911198831170347113478928072752),(1120,1751943688910684175),(1122,9335137995815923720368),(1123,508963937799495697),(1124,116562259992721),(1125,10067435566),(1126,436899197003243549),(1127,11142297321521979711530),(1128,11806425149669892284448),(1129,8855419025868775497821),(1134,33853797224871843798065196),(1136,138542827675707),(1137,3383355),(1138,11437526296992653131814),(1139,72542633564357355064721440),(1140,856725237611053849034976133146),(1144,114363102445713),(1146,7490080713748104462364),(1148,1139543212648317130),(1151,1139534414810308722),(1154,9003029042994028437618),(1155,3514721),(1159,1085491220086915229),(1161,11806618804454070616096),(1162,292766414593589277),(1163,856725237389638863760793190426),(1165,63779392733266),(1167,15053047625036465766440),(1168,10537361542),(1170,70730646945145091490701512),(1172,1794235),(1174,1135039063399211201),(1177,3481903),(1178,827016490425814930981164548110),(1180,85771571175457),(1181,14698111110),(1183,8486511180284925698087),(1190,9150593972441799458873),(1191,11142189240628413808657),(1192,13893066891),(1194,136905372737755),(1195,11806479223652350337056),(1196,8486322022507198136366),(1197,562985690770702365),(1198,12550627462),(1199,93696215650149293718151206),(1201,864771402401169472),(1203,132504104665134),(1204,12953174150),(1207,563016481593032760),(1208,842273747645841542),(1209,1058448726903808046),(1211,1008908579233275962),(1212,11806479192865622130720),(1213,508960090381549647),(1215,9297807598024261525520),(1216,224306882355276),(1217,481941791085035599),(1220,132504104632488),(1221,188031051546646),(1226,1499200),(1228,747805852612901954708832616486),(1229,8486340029205837258813),(1230,12618117938603604172822),(1231,9298212941231439749181),(1232,13208413754460270542886),(1233,8634112177563386011744),(1234,100065894056075),(1236,9150670557827942449320),(1238,1135030266030686301),(1241,562985691509030944),(1242,1040445877024571527),(1244,487304290122605574295806762269036482232358),(1245,842273197957398643),(1246,3449203),(1248,8634058125027579117706),(1249,9298244509318241452204),(1252,623996742093032377854448730280),(1253,623996742093032377855052742828),(1254,517972787932512298),(1255,826973266125254940452681342999),(1256,8486484158686758821927),(1257,66527433523256),(1260,1163287),(1261,105556874756128),(1264,32340684347767820887670790),(1265,8043645193034236928064),(1266,8634112156672665083962),(1268,13892706350),(1270,26391433527334),(1272,12282159242),(1273,14698127502),(1274,114363102060679),(1275,14698537099),(1276,13651153631026661179442),(1278,1630433364417462346),(1279,136343804387383),(1280,481918149437308975),(1281,120960977617083),(1282,132505379938511),(1283,911194596387658596399815712833),(1284,1261591),(1286,13355827335),(1287,13893189767),(1288,13208332681418425950255),(1289,13892763783),(1290,129207784136843),(1293,72846488503903778604712080),(1295,792356587177400500631468638240),(1296,12765845015779298992207),(1297,1139543212648317098),(1299,292766414593564689),(1303,544997684231667760),(1306,2040035),(1307,1859767),(1310,1085484072321990798),(1312,3481963),(1313,11807033199941621514272),(1317,50583642456090),(1318,63228093358106),(1319,3416427),(1320,279803768576604373966018437152),(1321,139102919499930),(1322,1103481976277581939),(1323,32989308600346),(1324,117277610963797497126060049),(1325,8080367511959618453526),(1326,12987435648586110173216),(1327,9298276019114752237646),(1329,1085491220020134095),(1332,8634112174262502154254),(1334,508942496047562769),(1335,136354543042760),(1337,104576326629737570018746397),(1338,9150670557827942711496),(1339,12766061198457352970266),(1340,136904298930380),(1342,11437445227251558113302),(1346,4612194960923368357905),(1347,517946946456313882),(1348,17833685210871661313736710),(1351,132506252378321),(1352,824251650273296430),(1353,15101264077),(1354,16644841677),(1357,1204366),(1358,136904298438801),(1360,842273747041992818),(1361,15101296841),(1363,126447528566823),(1369,93469629595694),(1371,139104597319899),(1375,23878683248332630254567439),(1378,8634067138824709456076),(1379,106394770266998495117058080),(1380,66526963695648),(1381,7505387856700126030729720984199195),(1382,132503030833198),(1383,8670992152169519997106),(1388,886420685468344603951462367311),(1389,9298244509318241820880),(1393,16174817326),(1394,5111746610819134821233990375424032),(1396,136902151184556),(1397,1116992767508480032),(1401,34759015656392787813941270),(1405,114363102478471),(1406,827020116169976890161529176111),(1407,9298212941231439978587),(1410,76170812597398444479758378),(1411,111225344855148633803726895),(1412,123708950847630),(1413,13208413754460270772294),(1416,4612167939325604257818),(1421,129205166882955),(1425,1585333595798208544),(1427,12987642854850899345440),(1428,916146359718113031114648567858),(1429,15101239504),(1431,12550815901),(1434,98416425255046),(1435,1558357079218675738),(1438,1842040971433844776),(1442,13651153631026661310514),(1443,544971292731113504),(1445,981886983818403975),(1451,8486322025807008301102),(1452,13892796551),(1453,1139547061341741273),(1454,11585118260682304167978),(1455,9298240006267967471818),(1456,1396198901371297830),(1459,481917599077490714),(1460,69521499588894111385903146),(1463,12282110087),(1465,70730425426523139070091278),(1467,8486511185785705512993),(1469,1139543212648259784),(1471,16711688337),(1474,8707800057076181770287),(1475,132502560841774),(1477,623996740285035259456425492538),(1478,106394143082204136831983648),(1479,114852565094406983399596124),(1482,132506990485703),(1484,12550750355),(1486,132503030603822),(1487,130305953980587),(1488,102816485294194),(1491,1085496717980950733),(1492,1630361895557636173),(1493,198465338834984),(1494,67705158993093764248363040),(1496,132506990739537),(1498,3579069212451420864552),(1499,111225640025575109828288529),(1500,106394622747098993755029536),(1501,8854982144266173079584),(1502,132506252443860),(1506,747788326361744865268194467854),(1508,9150449851747642261526),(1510,9298244509318174744777),(1513,13577312604387119996975),(1514,123708951314577),(1516,1139544862318362829),(1517,1396207697464320022),(1518,1558308699096301594),(1521,11806479192865622065184),(1522,8634112154473641828406),(1523,139104932823221),(1525,539785382701146987553343807567),(1528,55500299455883892590552314440579817561),(1529,225330477507074489898825342982),(1531,1058466322848104590),(1532,562985691509047338),(1533,309519770608100567270501572640),(1534,7343088965789655503642497999257626),(1536,13892796561),(1541,139104932864207),(1542,9335106467319728660618),(1545,119304729878550),(1546,8855365002463449587776),(1547,1116998272918454304),(1553,123158188392481),(1555,139104395952333),(1557,28724166703),(1563,86321730314382),(1564,1540294300586934342),(1565,16644579508),(1568,139104395993295),(1570,1117015867520663641),(1572,11142887295272188502030),(1575,9298239982621621100591),(1576,8265006121920630620221),(1577,136904298848413),(1578,7464223873909382567510261274902572),(1579,9335137992516986142927),(1580,108203325485551235583762470),(1582,1139544862251368625),(1585,1747432393037717551),(1587,1819489987075645487),(1595,1080987069696835665),(1598,74962403881183749829214386),(1599,4243233054552609906714),(1600,136355885293768),(1601,8670987648019868237962),(1602,12953428113),(1604,109413622153383),(1606,109413622014098),(1607,1049465169229701254),(1611,15101288605),(1616,67707557569739948162424879),(1623,11437499272096421175334),(1624,5756032738067560767504),(1625,96718677547955175890878481),(1627,139102919409821),(1633,15101190289),(1636,9298086840439994327101),(1639,126458401448070),(1640,70730204160208885702017159),(1643,13577312602188029632529),(1645,1139539362612576433),(1646,12550643862),(1652,126457729998987),(1665,96767426256942),(1666,1135026963334570077),(1667,1008891537675518010),(1669,12550594707),(1671,139104395952301),(1672,8486322008206566809616),(1674,8855473062466562695215),(1676,1053944578930204827),(1681,9150512881256066981969),(1682,5111736710019457214804648511569964),(1688,91277847448039477437923375),(1689,53199082445646305766228104),(1690,1139547611097399374),(1691,1139544862251368620),(1693,1139531116342124698),(1694,100615717052444),(1695,139103322112157),(1699,128657558978707),(1700,1135030815786868892),(1705,74961887183172657987985472),(1707,139104060317896),(1708,13577348635934797389872),(1709,111225640025577860217970735),(1711,139104396075228),(1712,123709018407069),(1713,139104932954293),(1717,12765628834750780792858),(1718,11585037196439035723823),(1719,114363102052491),(1720,13355929156955920621615),(1722,104581417940117910008225818),(1723,15053101674829869383732),(1724,9335169526511544615112),(1731,8634058125027780444298),(1732,9298280541963685331113),(1737,10134642742),(1740,1080994218401956011),(1745,9298086833846011830353),(1748,100616522383502),(1749,13208337187767436369967),(1750,981899631557959818),(1753,12282208403),(1754,579425459663898580501503492230),(1757,277330306866150151540777033775),(1762,132505044328583),(1765,12282085511),(1766,100615112999050),(1768,9298276025714439290973),(1779,11437499272096421175318),(1782,1892466),(1784,136905372475561),(1787,1630433370859986986),(1789,9150620988537844391975),(1790,1085495067438088337),(1791,4612194960923368480800),(1792,14698127495),(1795,1819518574713471015),(1796,100953940049925979601756174),(1798,792357796103220073476047437872),(1803,93469830922286),(1805,4464621008333423632416),(1808,113809051148334),(1811,1117024664016519257),(1813,1532061),(1821,508942496047685664),(1823,8892389113150192607367),(1827,9150670557827942711495),(1836,136905372737756),(1838,132506252345520),(1839,136189122091238943172161781766),(1840,132506252337328),(1841,1117015865373171770),(1845,16711688373),(1854,7464521003396424265348751452274735),(1855,113811735658631),(1857,626465670110194018049816928398),(1858,132506252443793),(1859,195612359892300956744911486991),(1863,309514329703889416103032922159),(1864,129206173704365),(1869,79169199677487),(1870,1085497268072161425),(1872,1085494517279621265),(1875,1228815),(1876,15975555966604409176111),(1877,8264789916149141086255),(1878,299616854461565931802300153900),(1879,7261399777570449922909246547361830),(1884,1139531664017686696),(1886,96768164479022),(1887,9150666030035837517881),(1888,15435685959),(1893,9298194926832661831741),(1894,8486150848334338334799),(1896,2039922),(1897,6369300608055669179713394143805487),(1907,7600923328665922953231),(1909,9298239962829606625341),(1911,109411734719758510718410799),(1913,1540350927046230038),(1914,100953940049995798590119950),(1917,13872496536165609381943),(1919,8855491110951476633678),(1920,1540287703315791951),(1922,13651108582384392953911),(1925,37783396483980339681173563),(1928,108203104088588605979025455),(1930,9150639005135377129515),(1933,8855491099955487432747),(1936,8633940996796946661425),(1946,132503030800430),(1949,995415378242396298),(1951,100615649837190),(1959,1499250),(1964,12282208401),(1965,120408805351558),(1966,14698340497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c400682990079 0x1b243b486e710f6 0x26f4356869b0db6 0x52400b80010f36) (w 0x360a281e30c92 0xf663f836f0655 0x78c00681fb8312 0x360a48017028a)) (q (w 0x8ec0c481e91609 0xb440a08224828b 0x514440887102ea 0x52400681e30476) (w 0x1b2436d869b002e 0x18a006c0010d5a 0x1e8a00bc52513fe 0x187400b414999ae))) (q (q (w 0x5d6029800d0f8e 0xef20f1c07f1845 0x2f7402280cf0ad2 0x177439082bb15e6) (w 0x1163cd89bd1e0a 0x11406d8a091791 0x11611d826f0f9a 0x1a40f184490c3a)) (q (w 0x34292803f0f8e 0x1f22101c17500a6 0xfc3e381e300d2 0x1bbc0f38044840b) (w 0x34292826f007e 0x5d402986ad0db6 0x187410187c70002 0xca455b4175801a)))) (q (q (q (w 0x7d450f41e7898e 0x7d4521420390f6 0x9bc108c7690dce 0x8740c08884843b) (w 0x6bc43d41818a4a 0x26f411d87690dce 0x1adc32d41af8f36 0xec2c28681016e)) (q (w 0x22443448c55027e 0x7d418288d103a6 0x1b243b4875f0dce 0xb2c63f81890d5a) (w 0x2de11d8a01059a 0x1f5210ec42d1a75 0x60431481af016e 0x2da0c0c6490a4a))) (q (q (w 0x1e545a340b79c36 0x2dc3f7888500b6 0x9bc3b88203059e 0x24d2101c7690dce) (w 0x16c42e83c70cda 0x1fbc0f38d3f18a6 0x62450080b7059e 0x6041018629035e)) (q (w 0x149401f864900a6 0x5d42ee870b001a 0x363e3823b0002 0x20fc3d683e51cf9) (w 0xd5c0f88bb4816f 0x300441a85630792 0x1d7c3928839016e 0xb5406d82350ed2))))) (q (q (q (q (w 0x34422823b1402 0xfc41e8c7f107e 0x2de0ba80010f8e 0x123420884a1106d) (w 0x36c5c789f90956 0x70c41a418186c2 0x6044218c53153a 0x31fc2c3856f016e)) (q (w 0x20f44228ed30312 0x1e243af803f107e 0x26f4356869b0ed2 0x5d44008a4f0f36) (w 0x343e3823b0002 0x21ec5fd8880816f 0x2fe462780368303 0x60401f823b0312))) (q (q (w 0x43e3800d016e 0x33c72f400d82ea 0xcac0e982cb059a 0x62463f8a010076) (w 0x5e436487d31892 0x435686db0476 0x3c6c01e403783ea 0x14c3e3803710f6)) (q (w 0x36006800102ea 0x2f6c1c640379da2 0xec201ec0cd0077 0x170c03583d90ace) (w 0x14fc04f40b7929e 0x179c04f887e82eb 0x12e444e809e82f3 0xd840cb8638813f)))) (q (q (q (w 0xc9c44984ab139e 0x214c5f883eb07aa 0x27c43b886d0516 0x19243e3805300f6) (w 0x42ee870b001a 0x3bec756879880f7 0xb2c7138b230c42 0x3afc5a38269036a)) (q (w 0x21cc41f8869110a 0x1b9c3e3826f00f6 0xfc3b4877f0e4a 0x5e40fa84dc80f7) (w 0x1f1c00687c91c36 0x435686c90c92 0x96204fc03f00f6 0x27c41f8885017e))) (q (q (w 0x1ee01f826f00f6 0x46c41a80cd1339 0x20e442181e3011e 0xfc000826f1076) (w 0x1b6c14c803a813f 0x177438b809f0d5a 0x46408d80cd0002 0x1ec3ec803f03c6)) (q (w 0x25ec2c281e08077 0x1e642f980c7160e 0x137477d84750532 0x9bc3e481f516d2) (w 0x1d7c3738649001a 0x1ab436487690efe 0x62401f85dd0e2e 0x43e987c70076)))))) (q (q (q (q (q (w 0x6fc17d8d30813f 0x27c439883f110a 0x1b2403d87d30076 0x401f87c70d5a) (w 0x230201dc00d1bda 0xc84231407b819e 0x8bc0b388dd0822 0xbec0f68d6d045a)) (q (w 0x27e356869b13a6 0x2a24344807b0d3d 0xee01b803a80f7 0x78c08d803d0231) (w 0x1f6a05fc001007e 0x67c3e9403b8076 0x400687d50c52 0x14c3e3803b013a))) (q (q (w 0x27643e87d28077 0xea063c13f04fd 0x17c442403b81ba 0x239c0ba899a80bf) (w 0xff41ba805f03fe 0x14c3e3803f1bda 0xec137800d0c92 0x23841ba405f806e)) (q (w 0x17c01f826f0dde 0x33e00087c700a6 0x1f520b3c6a704c9 0x18a43ed87d3033e) (w 0x1f1c029805f019e 0x1ba02fc001001a 0x33e3d383fb1156 0x5d63db811f0fd9)))) (q (q (q (w 0x5e63da89830f5d 0x47c3f289830fd5 0x1364551417982f2 0x33c0c0c9390e32) (w 0x23c01b80530d9a 0x4006803b1bda 0xf2047c26f00be 0x1b6c300874300fe)) (q (w 0x3c2a01ec0010d5a 0x1c64204833f0956 0x24e40b387db152a 0x9bc377803b007a) (w 0x14c0c687c7007e 0x1f54000808f00be 0x1f4c2ec87da819f 0x18a401e82fd0526))) (q (q (w 0x1f1c0008053019e 0x383201ec08f00be 0x8bc30141679e42 0x59c37d869f0b0e) (w 0x20ba0b3c7690dce 0x135c1e3816705fa 0xf449c87db024e 0x18a401d87c7007e)) (q (w 0x1d7c029800d019e 0x4047805f0ed2 0x3174054403d8faa 0x22443cc80650be6) (w 0x1f643e9846d06ba 0xfec38a83fd0906 0x7d435686c904de 0xe8c32f408f8d9a))))) (q (q (q (q (w 0x2a626c8d3f0812 0x2a43d280b70e39 0x11c14c858f059e 0x24e2054c1f51122) (w 0x1f4c05488ff1a7e 0x1c2c00687c7011e 0x1d7c373803f1856 0xec35686c90ed2)) (q (w 0xf4029800100be 0x31a006c7d5006e 0x2743ed403781a2 0x400687c703ea) (w 0x363ea8053007a 0x37f41fb802111e1 0x4dc0f5872e8043 0x44728b470077))) (q (q (w 0x14542ab8162807b 0xb3401e887f10ee 0x5c432485af0366 0x1cf435686db00a6) (w 0x1e6c4de8801149e 0x3400087c70476 0x17e0f18068807b 0x17c00bc0170079)) (q (w 0xf63e38053007e 0x5e3e3801700a5 0x38240ba83c71a7d 0x11429285151652) (w 0x19403f87cd1e0a 0x1e6c034870b137a 0x9b407f823b0bba 0xfc3e3803d002e)))) (q (q (q (w 0x5e00680530002 0x70451e86e51131 0x385c55988051912 0x9bc4f481a70fba) (w 0x346f681710002 0xf1c31087ce807b 0x1cbc0278c8f0ba2 0x1da45a3872503d6)) (q (w 0x5c6f681710002 0x1f64029826f001a 0x46468c8958808b 0x1146f681e30236) (w 0xfc0b8800104de 0x244a022c017001a 0x1b9c029829903fe 0x13e3e380450ed2))) (q (q (w 0x17e36881271315 0x1a63f989ff0f0d 0x21dc429832700be 0x1b9c38b87c7009e) (w 0x37b401e87690bba 0x13e022801700a6 0x1cbc09b812704fd 0x1e642f986590b8e)) (q (w 0x136469f86d108da 0x435686db02e2 0x9bc037408f801a 0x23a037c00d04da) (w 0x114027806f0532 0xc9c02f408f80a6 0x1bc047887710a6 0x37b401e85dd0e2e))))))) (q (q (q (q (q (q (w 0x14c00b8045009e 0xb940a0895e802f 0x724184403d9052 0xf46f38caf019a) (w 0x1b6c14c83750c92 0x2d1c0f781ed0d5a 0xf60808053002e 0x1164138e630c95)) (q (w 0x18dc0768a530439 0x13e29285af04de 0x18dc2668387196d 0x37c3408039009e) (w 0x4b415d80db015e 0x32bc09f81c918c6 0x149402282cb1bce 0x30ac48385af007a))) (q (q (w 0x1b6c3b4877f007e 0x7bc0f681eb0d5a 0x341ba8017168e 0x429180530532) (w 0xd7c23a864a8073 0x1b9c01f82990072 0x2d1c0f5800d0ed2 0x398c35d403980a6)) (q (w 0x11d435d403d904e 0x14c027c299008b 0x86040802080bf 0xa64077805f0f66) (w 0x2d1c0f5800d002e 0x201c460405f80a6 0x24fc4248c6308b6 0x9bc02f804510ce)))) (q (q (q (w 0x1b6c3648b470002 0x5c01e82cb0d5a 0x37b4029829906ea 0x19fa01cc7d90072) (w 0x1f43de81eb1d42 0xc7c0b4403d81de 0x494508805d0f56 0x594413882913ca)) (q (w 0x27b202ec001001a 0x34412189e103da 0x239413f825b0162 0x3bec0a087990a8e) (w 0xa6441388291cc6 0x1ab436d87690efe 0x840df8b7680bf 0x23e14c820903d6))) (q (q (w 0x23c17d8d310fa1 0x17c35686c9007e 0xa643cd873d00ba 0xe43e98053001a) (w 0x212a047c0170002 0xa6410481bf013e 0x11d40df8864813b 0x1ea04ec7d3013a)) (q (w 0x212c007806d0272 0xb2c698889113da 0xa6404e82fb059a 0x1f4c0c486ad0d92) (w 0xbec698899a801f 0x17c047800e80db 0x1e6c38b873d00ba 0x342d7803f1856))))) (q (q (q (q (w 0x5c00080390fa6 0x37b2007c0530532 0x3c3e3805d82ca 0x5c01c80530532) (w 0x3a1c3e5400f8fb2 0x50401082f111ca 0x1fb44cd87a50312 0x3bc3e3878703fe)) (q (w 0x1da4373829906ea 0x7b40f586ad0db6 0x40078b4703de 0xe60298017001a) (w 0x1eac02fc8c51d09 0x7fc02f87a480f7 0x7ac01c807b0f0e 0x1da45a380ef0dce))) (q (q (w 0xa64006800f002e 0x3a0c38a403980a6 0x1ef40328e85080a 0x37ec0f581f308b6) (w 0x1b24418805309ba 0x3c00b887f0d5a 0x17e006826f0002 0x1364368810d1779)) (q (w 0x31fc16780db0fe6 0x3400780530366 0x401c887f1062 0x27fc01e407b802e) (w 0x1b9c02f807b00d2 0x14c01c88310ed2 0x42a01cc00d002e 0x1dbc177814116c2)))) (q (q (q (w 0x84c3e9806d1402 0xe413680170f8e 0x1b6c36480530532 0x34000800f0d5a) (w 0xe43e3801700ba 0x3e3ec80530532 0x233a00bcbab0aa1 0x155a01cc18303da)) (q (w 0xec03e403d8f26 0x1b6c0b88001195e 0xf201dc00d0d5a 0x1ab434d85150b16) (w 0x8ec4008a4f0e7a 0xf614b879b137a 0x18a432485af0fa2 0x61401d800d001e))) (q (q (w 0x3c76887c700a6 0x8da01dc00f0c3a 0x20ec11481890282 0x2004527873d107a) (w 0x7a43e9405d8f36 0x17e35686db0d92 0x401f805d0fa2 0x3b4401d87c70c92)) (q (w 0xee007861d001e 0xea02ec61d001d 0x136432e406981ba 0x217c2f9816500de) (w 0x26f40e787c70476 0x34034826d0f36 0x3bd2036c0010076 0x2ca40328d3f078e)))))) (q (q (q (q (q (w 0x40dc8ab300de 0x4dc0bf85dd0e16 0x1a6c15a8a090502 0x1b417c8a8701b6) (w 0x26f40e787c70476 0x34034826d0f36 0x1be01d86ad0db6 0xa0403781d102c1)) (q (w 0x2a1c15a80db1412 0x8ec03682fd05f2 0x1a6c4de81cf0f8e 0x1ab43cd86c90db6) (w 0x1a4136800104de 0x3c768803b001a 0x111c5ec400f80ba 0x23840d9403b862e))) (q (q (w 0x3c01f87c70f92 0x1a60a287c880bb 0x2d5a01ec03d10f1 0x2fe40f5817f1b12) (w 0x18a01ec03d1366 0x1da4373897902c6 0x2b9401e8801149e 0x9bc3e3823b00a6)) (q (w 0x4007800d0b5e 0x26e201ec05d0c52 0x1b9c180807d05b6 0x18e3cd873d0ed2) (w 0x18c14982971d5d 0x20a441981410072 0xfc415882113ca 0x1ab4364800d0b5e)))) (q (q (q (w 0x4007879b0e7a 0x51402f88708073 0xf401c805f8f92 0x1b2436d805d0c52) (w 0x4007803f0d5a 0x1b6c3e38069040a 0x3c01f86ad0d92 0x86201cc0010fa6)) (q (w 0x14c01c800d02ba 0x20c3e3800f007a 0xfc02f87c68073 0x3c35686db0d92) (w 0x1eea01cc0390002 0x9ec13f82db03de 0x1da4373830100fa 0x1f6a01ec6ad0db6))) (q (q (w 0x3b4402e405f801e 0x169c3b740638072 0x50408a406982a2 0xae40bf835280db) (w 0xbe406d838d0052 0x78c05f81190236 0x1a6c36d826f007e 0x14c03180010d5a)) (q (w 0xbf408a406f8f8e 0x34c40a082fb00f7 0x139c071408390f2 0x48c01080410eda) (w 0x1a9443287b50a32 0x8e4631806d0d62 0x1dbc0f582fd03e6 0xb4443e8bf916ba))))) (q (q (q (q (w 0x1f1c03781890106 0xe400687d300a6 0x3c356869b0d92 0x3972010c0630002) (w 0x31f2037c405173a 0x1a7c6408441045a 0x9bc48781270a1a 0x23e72e8a8f07fe)) (q (w 0x23a04ec1790135 0x2a3c060809d07fa 0x9bc72e83c707fe 0x23e03787d301fe) (w 0x1b9c04781eb0171 0xe401f87c70ed2 0x8402987db0002 0x3b44006800f00c6))) (q (q (w 0xb440df40398072 0x1ea047c88110fe 0x23c0418d3105a2 0x7c43e407b8282) (w 0x1b2403d887110f2 0x3402987c70d5a 0x840318001001e 0x2554034401f8072)) (q (w 0xfc410883d02ba 0x1a6000800f001a 0x21f417782fd00d9 0x1f1c3e980830ede) (w 0xfc0ae895502a2 0x3c35686c9001a 0xe400f80690002 0x37b200fc0630042)))) (q (q (q (w 0x1f6c168829901c2 0x3c35680530f8e 0x27b2010c7d9003e 0xa6c09c89d302d6) (w 0x18e59e891e8073 0x9bc4bb8b8b1bd9 0x1a6007803f003e 0x36ec34883131aed)) (q (w 0x2804104822f03da 0x1534189860480db 0xb2c34887470ef6 0x18d401c806d059a) (w 0x1dfc43786431df6 0xe60c482990ed2 0x146402080370551 0x1dbc3488737006f))) (q (q (w 0xb445ae81ed03de 0x6240b2803910fa 0x14942d7829900d2 0x1ab434d86db003e) (w 0x14c010800f001a 0xe602e80010fa6 0x7bc3b786b1006d 0x7ec63182fd03da)) (q (w 0x3c5443e82d116ba 0x1f4c01c8831111a 0x1a6c36d801f0a4a 0x174000800f0d5a) (w 0xeca01bc0530042 0x1ec45ae80b5157e 0x3040c4876f1402 0x2a3c3e987af0866)))))))) (q (q (q (q (q (q (q (w 0x397473083c7080a 0xb4437d81eb03e6 0xa643e3816500be 0x1ab434d87690dce) (w 0x8402e85dd0e16 0x7c01b8bcd00a6 0xe60068001001e 0x7cc72e84050f79)) (q (w 0x223443f887d03d6 0x14c01b80391062 0x34000800f0042 0x46a000c01f0c3a) (w 0x1f12006c9e90f1a 0x113c3e7400f8002 0x86312800e803f 0x2f7201bc61f001d))) (q (q (w 0x26f42ee87211596 0x106c4008a4f0f36 0x220479089b28073 0x27c40c880088083) (w 0x33a4367405d93ee 0x2f743e6405f84ca 0x36d44e0406986c2 0x15ac2c28e4680db)) (q (w 0xfcc2ba83c306c2 0x20e1f9809480f7 0x43e2800d00bd 0x3600087c50c4a) (w 0xbb202fcdff0b75 0x106c00483610482 0x1bd441b82e70d06 0x23e01f800d0a42)))) (q (q (q (w 0xb9c00480d50235 0x2560078dcb001e 0x16143ea8d5b0fa1 0x7540bf85210afa) (w 0x2b409d409d8d92 0x21dc0048187013f 0x9740d8809d1062 0x1fec35f81d703aa)) (q (w 0x23404080870f2a 0x1b24029809500ca 0xfc3b486ad0ebe 0x24ec5fb4095801a) (w 0x3c04a8f4e813b 0x26c59b850a812b 0x36c00485211b66 0x27c41388a13022e))) (q (q (w 0x1c8429080530dea 0xb9c007800d0bba 0x2560078f4f012a 0x6244e683c709f9) (w 0x219c0fa8a2f1616 0x21a443688651346 0x25401f8839104e 0x26e006879b0e7a)) (q (w 0x2f541df83c705ad 0x273430a8361063e 0x20ec42182290312 0xfc410883f107a) (w 0x1cf43b4875f012a 0x21c2054c00d0f36 0x1d7c415887b00be 0x198c3ed405f8ed2))))) (q (q (q (q (w 0x245416582cd053e 0x7d471d86471bfe 0x1f1c3ea87690ebe 0x113c04d80a9012a) (w 0x462057c00d001e 0x7d448a87f31242 0x2a40578831110a 0x3c227800d0136)) (q (w 0x2a601f82328137 0x62c414809f0011 0x17c12e81b11122 0x3c5405487fb0d7e) (w 0x21c30b879503aa 0xfc04d80650102 0x3435686c9012a 0x191c15281d280bf))) (q (q (w 0x17c1b9800e8137 0x1940408bc480bf 0x3c02f8f4e813f 0x2be6d9800880bf) (w 0x1f1c3b782cf1a79 0x1f4c08d811901b6 0x254007800d00a6 0x47c6d987e08163)) (q (w 0x21c04f87ab0012 0x1b243e980b10102 0x254007805f0d5a 0xdcc029803f001a) (w 0x37dc53a405f801e 0x36cc3f1409595f6 0x211437a88370bb6 0x23c620852112c6)))) (q (q (q (w 0x17c41083ab1e9e 0x17743908d531072 0x1ab434d87690f12 0x23e007803f001a) (w 0x293c03d82291e9d 0x3d3a04fc83d1002 0x2044488b8505be 0x20f4054809f00ca)) (q (w 0x1ab41f986c9011e 0x208441d8d531072 0x3c02f800d007e 0xa7c0f68398811f) (w 0x2f8c4ab86c50f16 0x1bcc43782d112f2 0x15942d7803f0a42 0x215c7a7809f90da))) (q (q (w 0x1da43c486e7001a 0x1f1c02f809d02f6 0x17c041800f011e 0x2760bd800e8107) (w 0x32cc4378a370349 0x2bc25740a98f66 0x1a6c3c485dd0e42 0x3d3c29086f51882)) (q (w 0x204043809d0152 0x1da437387c70106 0x3c02f808f0d5a 0x27947a74083801a) (w 0x17c415800f00f6 0xd844e68f4e80f7 0x219c43281890d06 0x3bcc0668d6e813b)))))) (q (q (q (q (q (w 0x333c5318c57181a 0x15d41e18f4f063e 0x17c04e83f30b56 0x1f1c0bd85dd0e2e) (w 0x276006800f0106 0x752054ceab16e5 0x2be78a87bd03e6 0x27403280810e1d)) (q (w 0x23c35686c90f8e 0xf7a041c00d0106 0x1ba45c684ab1abe 0x241c418805f104e) (w 0x38fc5a5408f8bba 0x2766e283f31ac2 0x2c61e38ac90fb1 0x1ff401688e10d39))) (q (q (w 0x265406d808d0786 0x35c28e809d011e 0x1da4373805f0106 0x2d600786ad0d36) (w 0x32844d98d7910dd 0x371400680b50162 0x147404e808f132a 0x17c041800f01ae)) (q (w 0xccc4f289fc811f 0x20ac2ee89071e9e 0x2b241e38afb06c2 0x23403d88271062) (w 0x23c0078801149e 0x23d203dc05f0106 0x3d3c24380eb084e 0x293c6e283ab0782)))) (q (q (q (w 0x1a741678afb1002 0x36c356869b005a 0x118c3b486e70a3a 0x2c41e1831f08ea) (w 0x17c06b899500f6 0x177438b8083011a 0x1dd4006808f001e 0x23c0588afb1b8a)) (q (w 0x21fa04ec08300be 0x2c404e8f15012a 0x293c041805f1b8a 0x276006808f1002) (w 0xa74166823f13d9 0x227c0c48b6700ce 0x219c3d980a9175a 0xfcc1fb8ca11772))) (q (q (w 0x35c28e80db078e 0x241c041805f132a 0x34047800f0bba 0x160a033c09d00f6) (w 0x19742d187e90cf6 0xb4075869d059e 0xf0c53a83590712 0x3d3c351806715f6)) (q (w 0x35c28e80db1b8a 0xc02f808d132a 0x1a6c3b486e70106 0x1ec007808f0d5a) (w 0x2c44433402d813a 0x252033c5ab10de 0x3c5443f886d07e6 0x1ec04e8067005a))))) (q (q (q (q (w 0x36c6e28801149e 0x3404780d70a3a 0x3c02f808d132a 0x3104089400d8106) (w 0x392016c0091b66 0x19e1b9800901aa 0xfc1738373005a 0x400687c500be)) (q (w 0x21c6748118805b 0x1ec1dd806680f7 0x17c00687c5005a 0xdc0108001007e) (w 0xb64f18a4c801b 0xd5402fc00d0f95 0x1f3c007861f0faa 0x7d42e2881a80cf))) (q (q (w 0x29443e5407b87aa 0x227c0fe807c8107 0x734297408f9366 0xa843af873f0b82) (w 0x238c335853f07b2 0x20ec42187ad05ea 0x3401f8821106a 0x27629f8148812b)) (q (w 0x1ef4054ca270fe5 0x2743e54097812e 0x3dc64b80970fa2 0x1f1c471875f00ce) (w 0x1e1204bc00d012a 0x18f452f88551dfe 0x276335873f0a7e 0x2743de8a851119)))) (q (q (q (w 0x25c224812f0082 0x19c01f80950f8e 0x35c49d4041801a 0x3c02086010e86) (w 0x20dc1a786008083 0xfc41a883b012a 0x2562ee8717001a 0x208c4148bb70f55)) (q (w 0x23a04bc00d1062 0x34a047c66b0d2e 0x4c09b849508fe 0xc9c1f6879f1342) (w 0x23c10087af0f62 0x1c5c3848565005e 0x19ac39f85dd0e42 0xdb419680c48027))) (q (q (w 0x2c2c2c481bb07c6 0x356444f85c10072 0x8043b1851518b2 0x43d7884d108e) (w 0x290434b8801001a 0x1cfc29f86ad0dda 0x18f4503402f8cd6 0x3429f8013005e)) (q (w 0x4e335873f0d2e 0x214c3de8ea70541 0x1f44300800d0026 0x19ac34b8601012e) (w 0xbe76087ca8027 0x23e06680399de6 0x177438b80950026 0x3c00680670082))))))) (q (q (q (q (q (q (w 0x2152009c0370faa 0x1ebc10089b30892 0xc6c0874041801a 0x3ac2048aa30a1e) (w 0x1c7453640958992 0x276006803f0f5e 0x4e00780131e9d 0x1a9c058c58d1b99)) (q (w 0x231c3d640b59b66 0x20ec421853f1eba 0x3401f883f106a 0x2e67ae800e816f) (w 0x1063e3804100cd 0x1fcc05fc63d0ad9 0x306006803f012a 0x30443b875b0295))) (q (q (w 0x26cc03380010082 0x1cfc49988e30ebe 0xb3c166825d0cd6 0x4c3ca807d0d7e) (w 0x1f5a020c7c7007e 0x2e435f8041012a 0x3c05b800d007e 0x3c7a780670026)) (q (w 0x16a020c00f0c3e 0x63c38e8dff0eb6 0x1a5c01f882310a6 0x38ec323800d0cd6) (w 0x16e033801300a6 0x3d643f980bf1335 0x16c3e38dff059e 0x14c01f8e3b0c8e)))) (q (q (q (w 0x1cfc34b8013001e 0x3c7a787d50cd6 0x4bc29381fc80b7 0x52a04ac66b0d2e) (w 0x34fc3ad8409098a 0x974000809509b2 0xfc3ca86970c8e 0x37fc006866b1266)) (q (w 0x19c0098e3b059a 0x27405187e680cf 0x19c3d2899b0ada 0x25c6ff82cf0546) (w 0x38ec32386970e12 0x4c006803f0cd6 0x159434b839480cf 0x26cc335807d0d7e))) (q (q (w 0x20b4442866d067a 0x14c02d879500ce 0x104009800d007e 0x4e0078625006e) (w 0x308a020cb6f003d 0x1f140208013007e 0xa3423f40418002 0x108a02dc60113e2)) (q (w 0x19e38a844908da 0x1f1a04ac28d0719 0x16c04a4097895e 0x1f14300874300fe) (w 0x1dac1c2405b8002 0x2a54229850b0012 0x148400087c5001a 0x10400087c516de))))) (q (q (q (q (w 0x43e28f4f00b6 0x22fc75487c6812b 0x19c28780cd078e 0x1a5c356803f0092) (w 0x342ee87170cd6 0x39c00440498026 0x19408c80db0ede 0x1f4c754889101aa)) (q (w 0x1ab449980490796 0x2dbc006803f0cd6 0x7d400080130f8a 0x25402d804100a6) (w 0x10600087c51e9e 0x1f1405a893900a5 0x4e02080130002 0x1e8c3e5853f118d))) (q (q (w 0x19ac38482a30fa2 0x18940098041001a 0xdc3ea80010f8a 0x10649c87c88027) (w 0x255c1688e8f0dc1 0x29343e640499366 0x54452b87c680b7 0x47406d80f30a8a)) (q (w 0x1c344f88009186e 0x5fc290800d007e 0x3af40078157170e 0x19e0098b9d00fe) (w 0x15cc0d58d031b51 0x1d0a04ac0131d7a 0x6544e4409d9242 0x2a4449d841d13e2)))) (q (q (q (w 0x2e7404a8ebd02ae 0x28e0098b8700fe 0x544051817b0e55 0x55c0338095013a) (w 0x1fc5ce8ebd001e 0x19e009803f170e 0x7744f887030239 0x23e451181a1037a)) (q (w 0x4c00685970a8a 0x13a40758502812b 0x27600687050f9e 0x28e00687250861) (w 0x148404a809d0ed2 0x2b2204ac067001e 0x21fc42687b707ae 0x2de1168ad8813b))) (q (q (w 0x55c04581ab1565 0x5ec3e740b98006 0x3c00985730172 0x172c69140b9812a) (w 0x22e43e483c71b46 0x4c01f87050f8e 0x1e7429540bf801a 0x1b8423d8ba905b2)) (q (w 0x219c1688957064e 0x21b4432886f1346 0x2fc41388391092 0x1da43c486e7007e) (w 0x343358a410e7e 0x19e03380950172 0x1fdc04ac29d0e9d 0x204c65b87df0f0e)))))) (q (q (q (q (q (w 0x15c4205839106c2 0x2f9440c87451ae2 0x229c024881f0de6 0x1b9c39287891482) (w 0x205c40e88e30cd6 0x203c40688151022 0x14840098001007e 0x2dbc00a4049801a)) (q (w 0x7b425e40b98fb2 0xb442fa895703de 0x20e4436886f1366 0x4c2d7803f104e) (w 0x2fe3b487890dce 0xa3c148870512dd 0x35c116811d004a 0x1ef2012c01513f2))) (q (q (w 0x2bf401288431966 0x129425183610822 0x7dc52e80eb0956 0x26f405f80b90f8e) (w 0x1e6c38589070dce 0x15940d28c2b0ed2 0x342908013007e 0x2452012c0670092)) (q (w 0x32dc3f4835f012a 0xfc41c88270c92 0x319c21a86f6812b 0xb4432985df0686) (w 0x21bc11a85f51366 0x15c41b08365012a 0x268c4338d710312 0x20e4424886d10ca)))) (q (q (q (w 0x1dfc373803f104e 0x290439f87690f12 0x343cd89bd0cd6 0x1edc2ac87ec812b) (w 0x1ebc2ac87e4817f 0xad414880b68183 0x1e9428a82cf0f0e 0x624060894f0f6a)) (q (w 0x1b243b486e7017e 0x19ac39f86ad0d36 0x11c05740b7801a 0x11e006803f1086) (w 0x14c3e381c7016d 0x54001800501ae 0x1b2404a80b9008e 0x12400680250d5a))) (q (q (w 0x2e4024401580ce 0x268c7778866804b 0x20e44248857013e 0x1b9c009803f104e) (w 0x19ac52087690f12 0x6940514049801a 0x943b485210026 0x2fac76640958092)) (q (w 0x11c23a8ac90f96 0x1b240248025012a 0x3403380150d5a 0x106c44140158042) (w 0x3a1425581090fa6 0x1b8441940218026 0x208c412802102a2 0x3a14255800d007e))))) (q (q (q (q (w 0x3438f40218026 0x8420285110b5e 0x8600987690f12 0xfc0108151036d) (w 0x1da47ac87890956 0x4c3e28e851eba 0xd42010c0150002 0x8441888610c22)) (q (w 0x12ac2ee87211eb2 0x3a1400087c51eba 0x1ca2010c0150026 0x1434700800900a2) (w 0x36cc4f9850f177a 0x1334562402581d6 0x126009800d0632 0x3c043c3862f0a55))) (q (q (w 0x1f443e083270a2a 0x1f4c20887cb0f8e 0x131c31283190092 0x3c05a8053001a) (w 0x1da437380150026 0x177438b866b0e7e 0x13040a3859080a3 0x17d420c86b90ca2)) (q (w 0x1e8c3ed8a5903f2 0x1f1c3e087d10f96 0x227c312829d053e 0x1cfc028815106ea) (w 0x1da433586e70f12 0x16bc0068001007e 0x3c05a80530042 0x132401240518026)))) (q (q (q (w 0x111455b40258026 0x189418c8049116a 0x4c00784cd098e 0x227a024c00d002a) (w 0xfc02481511d36 0x14401280530042 0x1263ec8015001e 0x1a6c0068545012d)) (q (w 0x1c8405a85210d5a 0x3c3b487890bba 0x1f32028c0130092 0x1f4c3e387c114e6) (w 0x1774390805f00a2 0x1894024800f016a 0x32cc3d14051801e 0x17e3b486e70fb6))) (q (q (w 0x29a43fa806513b1 0x34fc36883c708da 0x1f2c3e3805f041a 0x84009800d00a6) (w 0x14400a85dd0e2e 0x1e443df405f8092 0x1eac3d8897f0f4a 0xfc0a8889f03e6)) (q (w 0x20ac035860a80cf 0x208c3d588251052 0x253c3d14095801a 0x25406080bf0312) (w 0x17c0298067034a 0x84009800d0a42 0x12435686c900a2 0x11a024c00f0c4a))))))))) (q (q (q (q (q (q (q (q (w 0x26cc364888d041a 0x20c400a80130d5a 0x210c01087bd03e6 0x2a4028803f0092) (w 0x20c442187bd03e6 0x8401f80510092 0x405a87c4802b 0x37403789388043)) (q (w 0x54009802100a6 0x11e06e80148043 0x1f4c44882fb0edd 0x36c1c2850b0f8e) (w 0x46c08b8065009a 0x1c5c3648039019a 0xfc2908c2b0d5a 0x4c2458053001a))) (q (q (w 0x543e28047004a 0x1f1431280210002 0x3d6c6a4400d8002 0x3a14202838b14de) (w 0x10400980010f8a 0x11c0068015007e 0xfc5b780408027 0x3400980010f8a)) (q (w 0x108a000c037002a 0x102006c5dd0e2e 0x1c5c047401380de 0x3c0008f4e802b) (w 0x3343828a5a8003 0x861578000801f 0x2012ca551a6d 0x91c0004037858a)))) (q (q (q (w 0x11e1248000807f 0x2024c19b0001 0x19d4000404d90ea 0x14e07c800080a3) (w 0x202fc0f50001 0x3c4000406781d2 0x256160800080df 0x204bc2c70001)) (q (w 0x64c000409f8586 0x2a60ce80008147 0x2057c24f0001 0x66400040b58496) (w 0x2e64ae8000816f 0x205fcacf0001 0x2e6400040c1965e 0x31e4568000818b))) (q (q (w 0x2067c0211a0d 0x1d0400040d38b9a 0x37620b800081ab 0x2662061c0c30001) (w 0xcc400040df8042 0x38e32b800081c3 0x2072c0fd0001 0x38ac00040e78e46)) (q (w 0x3ae396800081d3 0x2076c7270001 0x26ec00040f19542 0x3d6269800081e7) (w 0x207cca030001 0x1fe400040fb81f6 0x3fe494800081fb 0x2080c7650001))))) (q (q (q (q (w 0x5bc000410b8ce2 0x43e6858000821b 0x208ac7f10001 0x2c6c000411f8592) (w 0x4962d480008247 0x2093c7590001 0x1d24000412d848a 0x4e62f48000825f)) (q (w 0x209dc1430001 0x224000413f9742 0x50e0f280008113 0x20a2c9730001) (w 0x175400040cb8196 0x5261268000828f 0x20a5c88f0001 0x22540004151840e))) (q (q (w 0x9e013800082c3 0x20b1c9510001 0x77c000416599ba 0x5a6242800082cf) (w 0x20b7c9710001 0x68c0004175884a 0x6444800082f3 0x1fba010c0210079)) (q (w 0x20fc4348887020e 0x61610587b8807b 0x207c40781070fbd 0x626628886e830f) (w 0x3c4096852102d1 0x2078c04d01ea 0x1b8c07880e3159a 0x30c40540e3809a)))) (q (q (q (w 0x30e26680a9070e 0x38c061811f08bd 0x272c0a6828e8187 0x202c05a80fb1392) (w 0x187c07180a30152 0x2d1443740a98186 0x117c0ac822d1346 0x30c05487d9012e)) (q (w 0x38c30f879b137a 0x3cd406e809e8153 0x2a67a780a9159a 0x2d67108cd11115) (w 0x2042061caeb0f91 0x37640b88130816 0x252069ca1501a5 0x1f92012c0c5004a))) (q (q (w 0x452062c76709d6 0x38e35682990dda 0x3c640f888d108a 0x38e43080e3106d) (w 0x13e430804f106d 0x5ea07acae912cd 0x38409a40fb86e6 0x4562598a4c81c3)) (q (w 0x22428d8a0d00d9 0x154c022411f93d2 0x112096c853106a 0x53643f883d0d26) (w 0x1d408c8d470b19 0x5a6029815982ea 0x51470b815f0da9 0x57e4f4804d06a6)))))) (q (q (q (q (q (w 0x167c7488f3b0cc1 0x25402385ed026a 0x1cfc2988876831b 0x292c335847508ae) (w 0x38e07180f10e62 0x38c41c894d00f9 0x4dc0c689ad0286 0x2404580d5021a)) (q (w 0x7ac0af80d30a26 0x36c033806f00b2 0x1f1402688af02ea 0xe22026c1690c4e) (w 0x361c0488925073e 0x2d46c38cdb13d2 0x24202cc9e900da 0x1c84622864314ee))) (q (q (w 0x1d742ee868b078e 0x16403380db135a 0x27a4036802b0bae 0x5a402680890a36) (w 0x8b404f402b8f9e 0x4741fe864100db 0x22631381610116 0x1c1a048c7c502ce)) (q (w 0x534027812d1aea 0x36c2ee872102fe 0x278c5c38bba809f 0x1c9423a8b230706) (w 0x12cc6b540d38ed2 0x21fc42987f301ab 0x19c02780d310c2 0x1c843e2809101b6)))) (q (q (q (w 0x13401581690bba 0x222026c7cf02ce 0x1da4392850515c6 0xae0b4802b009a) (w 0x26b4027c7050d15 0x1343e2802b00ce 0x157a015c7cf02d2 0x304090404d82ce)) (q (w 0x464367808b00a2 0x14601586270e86 0x15608f814500a9 0x2e401488090131) (w 0x1fc08d8067135a 0x48403f811b00aa 0x1340b4805100ce 0x15408d40298056))) (q (q (w 0xa43e7402b93d2 0x174054801e8053 0x7e014812700a6 0x175c06687050749) (w 0x3d3c07d8857019e 0x22c08e404d86e6 0x1560bd805181ae 0x17642381150fc9)) (q (w 0x15402f806f0161 0x14ac315891a80ab 0x145439f841b0f3e 0x215c433866b1e9e) (w 0x3b4044c865064e 0x13402a886d1092 0x18e200fc029003e 0x2f9c0794029805e))))) (q (q (q (q (w 0xbe63b86990956 0x16a026c08f1195 0x23c08b4055935a 0x24601585dd0e2e) (w 0x1c5c048804d0171 0x5a4768802b0bba 0x7e00f861f003e 0x216443181db10b5)) (q (w 0x27240b98ebc809b 0x13442e40919386 0x7ac52187c8809b 0x2a606e88188133) (w 0x4d2058cc130f99 0x306051814b030a 0x29e431f863b0075 0x24940198ada8077))) (q (q (w 0xda019c3f31cb2 0x18b43d140cf82fe 0x1f143ea87c90fb2 0x5a401540d38e86) (w 0x22c0a2811a81bb 0x5d403780e38012 0x352438c40ed915e 0x34c3a1816701d2)) (q (w 0x34e06e8169003e 0x584075808b029d 0x25a2069c62701a6 0x32141078d33003a) (w 0x352438c807f0c02 0x2642f7407f82ce 0x2435686ed1196 0x3740b4801f00fe)))) (q (q (q (w 0x34c037805f00ce 0x1834482865c8133 0x1f2403e81eb0122 0x22c0a78135008e) (w 0x1bc02f851f0012 0x26457183fd02a2 0x24631380ed01a6 0x8244cf89831d95)) (q (w 0x5dc0f580c9078e 0x2a542f780c11b32 0x1f243e6893912b2 0x7c03f87cb07fa) (w 0xe400e808b00ce 0x1c5c00488cb019a 0x17c03780e30bba 0x31c02980910056))) (q (q (w 0xac57180128057 0x2440638067003e 0x1fe047811c8057 0x1c5c01b814b0116) (w 0x24603a81590bba 0x1fe2ee871700fd 0x1f4a00ac0150bb9 0x1f543e887a30bd6)) (q (w 0x1d40ac87cd0f96 0x27a04cc0ed0e86 0xf1c2ad80e1007e 0x7c01d8d351dea) (w 0x3b401585dd0e16 0x4d43a98d888077 0x19401d809f007e 0x56403a809100fe))))))) (q (q (q (q (q (q (w 0x2640a880ed1da2 0x1274015403b8056 0x174c45e87d0807f 0x293431c8aff0f92) (w 0x164019804d0836 0xc7c05a817f03d6 0x18cc4028ed10f8a 0x19c06d801f0a36)) (q (w 0xac076805300be 0x246a019c03b007e 0x211c42685150836 0x2ff43e9404d9096) (w 0x17cc42f804d0f9a 0x19ac520817f1a6e 0x14c06d85dd0e42 0x51c01d80ed0066))) (q (q (w 0x3b40a38025003e 0xd9c57f4025803e 0x1f2c3e68a4d17ba 0x1662ee804d8e42) (w 0x7c02c82170049 0x14c019806701b6 0x9601580ed0076 0x20dc3f180771089)) (q (w 0x3b42019c83d106a 0x1432012c02b004a 0x180425580cd07f2 0x12643e68939149a) (w 0xfc768806701b6 0x1c5c012801f0132 0x37401581690bba 0x3d4009403b81da)))) (q (q (q (w 0x9401d815102ba 0x22009c01f0056 0x12ac1a8401f82ae 0x52a012c5dd0e42) (w 0xae00980510e76 0xa1c559403b812e 0xec0b780e7010a 0xae00980510056)) (q (w 0x1bc4f888cb0295 0xee009802b00be 0xec05c808b1565 0xac02f806f003e) (w 0x311402140138026 0x21140ad8836803f 0x165c08081348057 0x7c4d683508077))) (q (q (w 0x9e0138dec803f 0x1caa01fc0130146 0xda021c86f18a2 0x137c004403f807e) (w 0x1bc02f80130146 0x1874009803f004e 0x4e00986250026 0x9e1788d1503a9)) (q (w 0x37a01fcaa704f5 0x9ea028c1b10d0e 0x22f203ac2310526 0x60c00b40778672) (w 0x5e45282f102d6 0x234414b805103a5 0x27b2028c1f51c76 0x24cc0ea407f8282))))) (q (q (q (q (w 0xab423540858cd6 0x24603280848117 0xc745028b950786 0xe7479d844d03d6) (w 0x197c32d83e70936 0x165c0bc88f902fe 0x25e29080131446 0x2d1c03e816d0165)) (q (w 0x3c444de80110396 0x1dc0c1879b0e7a 0x1ab436d814100ea 0x9fc11e87968023) (w 0x319c00b829911ca 0x1d400881d703ea 0x62c35686db0d92 0x1cf4788834500ee))) (q (q (w 0x460a088bd0f36 0x3cfa00bc96f0fb1 0x16ec436407593ee 0x1da43af886510d2) (w 0x24087809a80ef 0x5bc009809502fe 0x21843a6888c812b 0x278c206409990da)) (q (w 0x27a04dc8351072 0x2ce00280a384a6 0x24039c0731349 0x2140bf80f2816b) (w 0x474032809b03ea 0x1f546a3809f166a 0x241c00980b5000e 0x2ce05980e90bba)))) (q (q (q (w 0x1f4c3e080d50f9d 0x36c02987cd0f96 0x177439080e90166 0x24c59a811c8167) (w 0x43c08b40938026 0x28a060c1230012 0xdc2548b9f1ac6 0x1af2051c0c1000a)) (q (w 0x177438b8009011e 0x4bc0bf80908193 0x26c048c1f5006e 0x177448380c90faa) (w 0x187400981230146 0x1ffc059409b81d2 0x27441d687c08147 0x74c042893f0f06))) (q (q (w 0x2ce0fa86ad0d92 0x1f24059817f1905 0x36c02f80530faa 0x4c07480a30136) (w 0x110a04dc61d0a42 0x2ce01b80a382fe 0x1684221817f005d 0x1874009809b0f2a)) (q (w 0x4cc0d4402f8c3e 0x26e04f803704a6 0x1f22049c093013d 0x462048c7d50122) (w 0x24400480c980f2 0x2d2069c0130246 0x5205ac0130122 0xc00286bd1016)))))) (q (q (q (q (q (w 0x5630e80d3016a 0x543ca861d0165 0x10340c440158026 0xf44838e3b1992) (w 0xf64d681290bba 0x5406d805300ce 0x5630f802f0026 0xdc09180b70dfd)) (q (w 0x187400a80130012 0x545ac80130122 0x20e40168836805f 0xfc427d8bd2805b) (w 0x2bea048c013078e 0x1c843ea809100d2 0xb43b4875f0bba 0xf9446687ea80d3))) (q (q (w 0x24fc68889d10282 0x1ab436486ed00a2 0xf6c4c0801a80a3 0x42c0d687cf0d22) (w 0x1442b287ff04a6 0x1ab43768769060a 0x18743fd86bf04ba 0x6e2ee890706fa)) (q (w 0x21a44698a4d10b9 0x54034801a80a3 0x1440fa80b900de 0x36c0298067005a) (w 0x1f9a00ac013005e 0x26b452688630cfa 0x1bb40168051002a 0x36c02980670d5a)))) (q (q (q (w 0x157c30f8013005e 0x1f2410887d4802b 0xbe00a801b8026 0x52404a4051932a) (w 0xbc02886ad0d92 0x6442340698faa 0x113c292807b10a6 0xbc00a80130f9e)) (q (w 0x663ea806900a2 0x22e41e382bf006d 0x29c06687050ec2 0x542ee87171e7e) (w 0x66017801900ea 0x1e5403280cf0109 0x6406b811d0d7a 0x1a6200cc02f0026))) (q (q (w 0x14641c8c1513c6 0x1da034c7050189 0x192431280691162 0x4c2ee803d0e42) (w 0x19c028802f01b6 0xf600a801900a6 0x221442e88d309dd 0x36c01e884f10d2)) (q (w 0x24005806700a6 0x5400c805f00de 0x17c037800906e6 0x562af802f0032) (w 0xdc00480570951 0x1ed427887b68033 0x2a422181f30f5e 0x1cc30e87c9019e))))) (q (q (q (q (w 0x200452780090246 0x364a00cc0130032 0x115c3e587d10116 0x1c5c066802914b6) (w 0x1cf435686db0bba 0x187408b87cf0f36 0x123a017c0130032 0x1e7c20d84b106c6)) (q (w 0x1f343ed80d1079e 0x2c9c3e287cb0fa2 0x241c39087170072 0x28d42a287cf0bba) (w 0x13c43e940398c3a 0x2ca401ec7c50fa2 0x1874036879b137a 0x64056802f0072))) (q (q (w 0x1f4200cc0150026 0x1c1429c402f94fa 0x1d5a01cc4290032 0x119434581030262) (w 0x5438283fd0072 0x3ae201cc0130032 0xf1c2558d0f0ea2 0x1a2c232809f0126)) (q (w 0x1c01c8d471172 0x10a400c80150e0a 0x199420880f8800f 0x1c31340398956) (w 0x1f12003c7cf0032 0xa43e587d1055a 0x1e6c39e86ad0db6 0x1af41c08a1a8033)))) (q (q (q (w 0x5fc0098019019a 0x15dc51a8ba70c3a 0x1401b80150952 0x138c6884019800e) (w 0x1f6c0ec89d10f06 0x23c08e86bd00ca 0x177435687170d92 0x187451a80190a8a)) (q (w 0xdc0bf80150026 0xbc441d4019800e 0x14674e8b7a8053 0x172420381550669) (w 0x189c02888030446 0x12400a801307ce 0x12a42bb857906f2 0x1af201bc005006e))) (q (q (w 0x368c225400f801e 0x12632188550f7e 0x1241fe8705002d 0x142548361001e) (w 0x640038013006e 0x14cc5d8875c801f 0x4c2a285970262 0x1c142324017802a)) (q (w 0x151400b8520806f 0x5400c800f006e 0x1400180130136 0xa12003c7cf000e) (w 0x5ea007c00701ee 0x66003861f0c4a 0x2b1c01bca370a89 0x35c35e85dd120e)))))))) (q (q (q (q (q (w 0x1c00a800f0032 0x296c3e7400f8f9e 0x474066861f0e0a 0x1c6a3880b01ca) (w 0x2244364019801e 0x187c0bd88490093 0x11443d840518c4a 0x2ca404e83d70f6a)) (q (w 0x187c024879b137a 0x1c2c4de8b291dea 0x8b403285dd0f36 0x35c35e809f023a) (w 0x3c00c862500a2 0x2d640604007800e 0x2ec04f400f800e 0x26a00cc11701b2))) (q (q (w 0x3c00c8003000a 0x15c07e40038026 0x27c404386250d06 0x3cfa002c003000e) (w 0x1c0018005014e 0xe00380031cfe 0x5c40a866710d9 0x1bb403380db005a)) (q (w 0x187400180530d5a 0x7b431b4005802a 0x10c0c3801f149a 0x149430e8005135a) (w 0xb400a85af0026 0x241c390806701b6 0x14c3b4877f0bba 0x41c3f340058006)))) (q (q (q (w 0x26b4526885710c6 0xb40028097000f 0x14c03380db002a 0x1143ec40058006) (w 0x16424c83fd0f9e 0x14c03380db0c3a 0x42007c0050006 0x463e987d10a2a)) (q (w 0x1c84474803d00b9 0x4c002800f0bba 0xc029806701b6 0x26b40278042800b) (w 0x19c00a80370c3e 0x3e002800300a6 0x1e4018821f0149 0x1d741e384f50706))) (q (q (w 0x6a40008c2700c2 0x23a46828d0f0c3e 0x1c8405c805b0956 0x4c002800f0bba) (w 0x19c02f80db002a 0x26d2002c00300a6 0x371404b85971aae 0xe241e2400f811a)) (q (w 0x5e4da833707d2 0x3c00b80110f89 0x14c02f80130c92 0xb405c8007011a) (w 0x14c03380db002a 0x2e2003c0050006 0xc002800706e6 0x32c02a40038abe))))) (q (q (q (w 0x31c06d805300ce 0x32c43df40038006 0x256a002c0ef06ea 0x1e3ed87c11d36) (w 0xa2007ce9b0885 0x3e007880f1dce 0x31a00ac3b30f95 0x36b45af40178172)) (q (w 0x11b42888a93080a 0x1e408d80cd001a 0x187410a8521002e 0xc063805300be) (w 0x14c0588714801b 0x1e408d80cd018e 0x3bac3b840198006 0x2a5459584e4803f))) (q (w 0x7c014ce85080a 0xff400c87c90c8e 0x19c009801716de 0x3400180c700a6) (w 0x3f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,100616858058920),(1,1835123),(2,76168082668426719614328864),(3,9297861653860683472928),(6,1121525513657131123),(7,69520835551190739558195242),(8,579425456195496289805271425056),(9,46),(10,100952906406253655371169806),(11,134),(12,139097952804979),(13,1117024661869608992),(15,8670897561729575575584),(16,2535583470432526721493883951562784),(17,927847636446347311),(18,121503753134106),(19,747788327763697386282012721166),(20,76171477306273417829515409),(21,856730677555764042360233893914),(23,11438017184404234166294),(25,623992510003987377580067520538),(26,1581239),(27,9335137998014477090999),(28,12618608894741976948824),(29,9335137998011389788328),(31,11438017184404234190895),(32,105563586428961),(34,9334597490182621429792),(35,12148170866),(37,14161666199),(38,1062228724667550121976459583514),(41,1794203),(44,76170960693846113010999322),(47,1269899),(49,309518863618569940569451634728),(51,1286299),(55,1269907),(56,12215074962),(62,35737886392352),(63,463901001410535466),(65,510065451919045489337372631072),(76,871585959134137421898279747616),(81,69520835506148695970545711),(87,12013690994),(92,1269894),(95,1058470721700380850),(97,1116998272918356000),(99,154),(100,10335953031),(101,2072769),(116,157),(119,292764765259038737),(127,219),(132,139104396075233),(133,128654807236655),(136,9298140911124588724257),(137,623996742093036881457364721820),(144,85771571437601),(146,8855504637148823732339),(149,42041724011791175732443235100003852320),(156,1017928976453288050),(157,139103321907373),(158,6125881981042496839604277747245084),(159,12148097138),(173,12765709912188456771610),(177,1695883),(178,1286294),(184,139104395567159),(190,76171477229708375067729953),(192,626472622134669104663893647393),(212,1053936882281431087),(235,1360113478899384334),(266,139104932864145),(312,13892763793),(317,1396146674501828646),(319,1396146674501730326),(337,827018908129880225243970019375),(341,9335137998014477090930),(383,1441187618913452080),(385,1441187618913386528),(441,13893034119),(442,35738154893344),(458,7464521014880481663909830957965369),(464,123155772473377),(466,63228026224662),(506,9298172442926432616593),(509,123709286916241),(510,136352328237113),(532,100065894088838),(542,911161652310523858267926855728),(585,1558296054712582170),(640,1585320401323098144),(641,986372987299758112),(656,15436898419),(686,76473708761182573151199346),(687,15033958433),(711,11806425149670160793647),(750,428),(753,7464540824947335871627681333772336),(760,1099002567986659442),(775,134704470073458),(803,508942495779250208),(821,424),(837,53332488683552),(854,432),(863,8855085709465080946720),(868,3547439),(870,139103322153074),(875,3449143),(877,3547447),(886,3547457),(891,222656742391880),(898,16644833369),(900,3481935),(901,3514703),(904,9335043393282626437235),(906,139103322177681),(907,3514711),(908,9150666048179390709904),(909,3416411),(912,3514715),(921,7084346955458032042031),(948,413),(970,1080969473349263407),(972,66528238829624),(973,420),(1021,8855085709464812511264),(1024,416),(1071,8634112174264918368306),(1101,2941249),(1104,1058459725644046478),(1107,12987052816778052313120),(1115,72544035498868365467181078),(1124,116562259992721),(1128,11806425149669892284448),(1163,856725237389638863760793190426),(1174,1135039063399211201),(1177,3481903),(1180,85771571175457),(1183,8486511180284925698087),(1191,11142189240628413808657),(1220,132504104632488),(1231,9298212941231439749181),(1236,9150670557827942449320),(1238,1135030266030686301),(1246,3449203),(1257,66527433523256),(1261,105556874756128),(1274,114363102060679),(1287,13893189767),(1296,12765845015779298992207),(1318,63228093358106),(1335,136354543042760),(1354,16644841677),(1357,1204366),(1380,66526963695648),(1412,123708950847630),(1425,1585333595798208544),(1428,916146359718113031114648567858),(1453,1139547061341741273),(1463,12282110087),(1471,16711688337),(1518,1558308699096301594),(1529,225330477507074489898825342982),(1536,13892796561),(1541,139104932864207),(1547,1116998272918454304),(1557,28724166703),(1564,1540294300586934342),(1565,16644579508),(1568,139104395993295),(1582,1139544862251368625),(1601,8670987648019868237962),(1602,12953428113),(1606,109413622014098),(1633,15101190289),(1636,9298086840439994327101),(1682,5111736710019457214804648511569964),(1689,53199082445646305766228104),(1691,1139544862251368620),(1699,128657558978707),(1700,1135030815786868892),(1717,12765628834750780792858),(1749,13208337187767436369967),(1768,9298276025714439290973),(1782,1892466),(1784,136905372475561),(1795,1819518574713471015),(1845,16711688373),(1858,132506252443793),(1896,2039922),(1914,100953940049995798590119950),(1959,1499250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x7d4376810505fd 0x1f543e086ad149a 0xff43e487cd0052 0x7c05c8b6f0032) (w 0x36c0018013001a 0x36063805300ce 0x1484641817f001d 0x17c009861f0c3a)) (q (w 0x3e00680c700a6 0x42400cc79513b5 0x19c02080030026 0x3c1fe800d018e) (w 0x19c0208018803f 0xa8c442401987fa 0x178c35f87fb072a 0x30ac3b4870b0ebe))) (q (q (w 0x7c31280370f2a 0x159402980130c92 0x3406380670082 0xac3f1400f801e) (w 0x3c6158721000e 0x36c009800d0082 0x36063805300ce 0x19c02980db00b1)) (q (w 0x340638003042a 0x18740088916801f 0x19c00780410c92 0x3461587210f92) (w 0x4c06380db00a6 0x3402980db00b2 0x3e30f80c700ce 0x12ac74281250cbd)))) (q (q (q (w 0x4654a87cd149a 0x36c0088b6f0171 0x3c00680c700a6 0x13461540118006) (w 0x44029806701b6 0x4600680c70026 0x5c408584ab0e21 0x1ebc3d887a91ad6)) (q (w 0x643e480ef0f6e 0x36c1fe8c2b0e42 0x4c006805300de 0x19c0088041001e) (w 0x17dc4304019818e 0xf4c1e680250dee 0x3bd40d8865d1c0e 0x1ac4a785f303ae))) (q (q (w 0xa3c1168b2910be 0x7cc07783030522 0x1b244de87c90f46 0x1ab43cd870b0dda) (w 0x40a986251856 0x4ec0d4801701ae 0x17c06d80030032 0x3c009800d00a6)) (q (w 0x31c03380110082 0x10400380328003 0x406d805300ce 0x31c009800d0022) (w 0x1f6a003c0cb0003 0x4f4006c7cd02b6 0x177439080350f8a 0x2622007c6ad0d92))))) (q (q (q (q (w 0x187400740119be2 0x2dfc03380db0026 0x40638053000e 0x3e0008e6b0022) (w 0xe9461c8bf30f95 0x12ac286846d0f8a 0x1c843e68bdd149a 0x10cc01a85dd0e2e)) (q (w 0x352406d8a95063a 0x2c00780670006 0x14c00380010172 0x302c0014001818e) (w 0xdcc06140078002 0x23458480410f2a 0x4c0038c410172 0x400180c700ce))) (q (q (w 0x191c3ea40018196 0x1774390800c8007 0x19c06d80010f82 0x3b44000c0c700a6) (w 0x2e0008f4e800f 0x1f52006c0011bd9 0x1c143e7855f0106 0x4c3e4800707fa)) (q (w 0xb740a08020801f 0xdd43ed80118fa2 0x6600082aa802f 0x1f3c2af80390a01) (w 0x1c5c3b487250e0a 0x7e003800d0bba 0x10fc32682631a49 0x274c59181ed0726)))) (q (q (q (w 0x1f43e78ac90f32 0x1da4392809906ea 0x642af80218026 0x3438283fd0f92) (w 0x6600f800f000e 0x9ec3ec8045127d 0x1ab436d810b045a 0x4c0008ded02e2)) (q (w 0x1f6c4538062804b 0x2644e987cf0f96 0x8439281ef0a4a 0x943b4837500fa) (w 0x7c3e280130b5e 0xff438280190abe 0x3e3e4800f000e 0x36aa00cc0c90851))) (q (q (w 0x1f4429f88d11136 0x4c3e587d90faa 0x26a438a8732803f 0x15745ad81710076) (w 0x8600080130b2e 0x843ed8011182d 0x40098ded003e 0x1c1fe800f0f92)) (q (w 0x24e403c80b88023 0x3340b281170236 0x1ab40a086db04fe 0x4c0088ded0fa2) (w 0x1c1fe87c90002 0x351c03840118f8a 0x31a00fc0530022 0x96664899f1442)))))) (q (q (q (q (q (w 0x2aa00dc0070035 0x34dc32d8c5d038a 0x11b41ae87990be6 0xfec38a87d9063a) (w 0x43668181152a 0xff4008800f0f92 0x92015c0070036 0x3a43e687c1020a)) (q (w 0x1b9c39087d50b1e 0x6c01587690bba 0x7c00980110f92 0xfa015c00707fa) (w 0x4c0b8810b045a 0x1f14016c6ad0db6 0x46f683fd0022 0x92018c0070056))) (q (q (w 0x1f340028e850956 0x17741ba872101d2 0x4c00887c90062 0x3c01583fd003e) (w 0xa449c4005800e 0xac002803101d2 0x1f24007801f000e 0x3d3c00d40058016)) (q (w 0x4ac3ec400b8002 0x1c1fe80210b2e 0x1f240008f4f001a 0x1c1fe80130006) (w 0x1f143e480011e9e 0x2a001c0011e9e 0x3d3c00383fd005a 0x1f1400680030002)))) (q (q (q (w 0x4a001c0011e9e 0x3400383fd002e 0xc3e480011e9e 0xe0008f4f0f8a) (w 0x1f240748cc31271 0xe00280030abe 0x1a2a002c0530a05 0x1c143e78005135a)) (q (w 0xc07480070196 0x4d410d8d32800b 0x52005c13f003a 0x1f340328019015a) (w 0xf1c01a81190046 0x21dc21e8878801f 0x5fc148807f116e 0x4d412b813f0616))) (q (q (w 0x7469981eb0436 0x321403c811b019a 0x32c00080e90e32 0x10cc53783c7006a) (w 0x1d7c0018a95063a 0x1c00680130ed2 0x4fc0f580a28023 0x40098c3b061a)) (q (w 0xba00ac003006a 0x5e3cd86d7019a 0x2400884050029 0x1c24007805f00de) (w 0x29bc00680130cd6 0x3fc6a4831d0866 0x1c54a80cb01d2 0x5fc01340098006))))) (q (q (q (q (w 0x4c03283b90b02 0x1f6c21e87d4801f 0xc3c0f58dd1052a 0xd8400b84930522) (w 0x323406d87cd078a 0x3c54d81190236 0x19ac3af871b1266 0xfd449687691002)) (q (w 0xf1c21980090226 0x3fc6a48a6f063a 0xd406580e90026 0x1c0068003152a) (w 0x3e50780b8801b 0x17c02983890012 0x1c54a800d018e 0xc01a87c5000a))) (q (q (w 0x2f405f8138800b 0x14c0388117015e 0x183c2bc85f08023 0x86c09a8047027e) (w 0x741e288c90142 0x2e464689f500c2 0x300402588a100de 0x5f40b182710102)) (q (w 0x32c3e78121190a 0xd4002801101d2 0x3400380010006 0x3600180350f8a) (w 0x30040d4800b0171 0x4c0b182710102 0x407483a1001a 0x1f3c08880050006)))) (q (q (w 0x32c6428b7f0e0a 0xc07483a101fe 0xe240074001800a 0x240638a9502c6) (w 0x3407f8001000e 0x180350f8a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h55 h59 h61 h76 h79 h80 h94 h95 h107 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u43 := (R (R (R Z3929 u12 12) u76 76) u107 107)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4025,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1202,Z2055,Z2981⟩,⟨⟨(R u79 Z335 79),Z4161,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1367 u59 59),(R (R Z2272 u76 76) u107 107),Z3317⟩,⟨Z671,Z1629,Z2458,Z3670⟩,⟨Z1025,Z1898,(R (R Z2750 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4050,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1228,Z2083,(R u127 (R u123 Z3055 123) 127)⟩,⟨(R Z400 u80 80),Z1421,(R Z2324 u111 111),Z3385⟩,⟨Z792,(R u43 Z1751 43),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3739⟩,⟨Z1065,(R u98 Z1942 98),Z2789,Z3886⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4076,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1256 u17 17),(R u98 Z2145 98),(R u123 Z3107 123)⟩,⟨(R u65 Z450 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2349,Z3524⟩,⟨Z935,(R u34 Z1800 34),Z2653,Z3794⟩,⟨(R u82 Z1114 82),(R (R Z2008 u111 111) u119 119),(R Z2884 u55 55),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4131,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1303 18),(R u43 Z2185 43),(R (R Z3228 u94 94) u125 125)⟩,⟨Z638,Z1519,Z2378,Z3596⟩,⟨(R Z967 u81 81),Z1852,(R Z2697 u114 114),Z3828⟩,⟨Z1167,Z2028,(R (R Z2934 u59 59) u61 61),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4031,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1213,Z2060,Z2992⟩,⟨⟨Z342,Z4165,Z342,Z342⟩,(R u123 Z1382 123),Z2281,Z3323⟩,⟨Z695,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2472,Z3684⟩,⟨Z1038,(R Z1903 u97 97),Z2756,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1233,Z2109,Z3071⟩,⟨(R Z404 u80 80),Z1438,(R (R Z2328 u111 111) u125 125),Z3470⟩,⟨(R (R Z802 u12 12) u15 15),(R u43 Z1764 43),Z2598,Z3760⟩,⟨(R Z1072 u81 81),(R u98 Z1949 98),(R Z2802 u114 114),Z3901⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4105,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1268,(R u98 Z2157 98),Z3177⟩,⟨(R (R Z506 u66 66) u76 76),(R (R Z1499 u95 95) u125 125),Z2359,Z3543⟩,⟨(R Z940 u17 17),(R u34 Z1811 34),Z2664,Z3801⟩,⟨Z1130,Z2013,Z2904,(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨Z307,Z4137,Z307,Z307⟩,(R u82 Z1323 82),(R (R u43 Z2195 43) u59 59),(R u63 Z3246 63)⟩,⟨(R u79 Z647 79),(R u63 Z1560 63),(R u63 (R u43 Z2388 43) 63),Z3616⟩,⟨(R u18 Z981 18),Z1867,Z2719,Z3832⟩,⟨(R (R Z1181 u95 95) u119 119),Z2040,(R u123 Z2942 123),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4038,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1217,Z2064,Z3003⟩,⟨(R u79 Z346 79),Z1394,(R Z2299 u61 61),Z3328⟩,⟨(R Z722 u94 94),(R u34 Z1719 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3718⟩,⟨(R Z1048 u17 17),(R u34 Z1911 34),(R Z2776 u50 50),Z3877⟩⟩,⟨⟨⟨Z173,Z4063,Z173,Z173⟩,Z1239,(R (R Z2116 u97 97) u107 107),(R Z3092 u59 59)⟩,⟨(R u1 Z420 1),Z1452,Z2332,Z3491⟩,⟨(R u82 Z907 82),Z1778,(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R u18 Z1081 18),(R Z1982 u55 55),Z2870,Z3908⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4111,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1282 u81 81),(R u98 Z2163 98),(R Z3199 u61 61)⟩,⟨(R u43 Z532 43),Z1504,Z2367,Z3564⟩,⟨Z950,(R u98 Z1828 98),(R Z2673 u50 50),Z3808⟩,⟨Z1141,Z2017,(R (R Z2910 u119 119) u128 128),(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4153,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1342,(R u43 Z2226 43),(R u63 Z3267 63)⟩,⟨(R u79 Z656 79),(R u63 Z1571 63),(R u63 (R u43 Z2399 43) 63),Z3632⟩,⟨(R u82 Z998 82),(R Z1875 u33 33),(R (R Z2726 u55 55) u61 61),Z3839⟩,⟨Z1189,Z2044,(R Z2963 u125 125),Z3958⟩⟩⟩,⟨⟨⟨⟨Z113,Z4045,Z113,Z113⟩,Z1224,Z2074,(R Z3015 u114 114)⟩,⟨Z362,Z1401,Z2309,Z3337⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1736 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3733⟩,⟨Z1057,(R u34 Z1922 34),Z2782,Z3882⟩⟩,⟨⟨⟨Z194,Z4070,Z194,Z194⟩,Z1247,(R u34 Z2128 34),(R u123 Z3099 123)⟩,⟨(R u65 Z443 65),(R Z1471 u61 61),Z2339,Z3498⟩,⟨Z922,(R (R Z1793 u97 97) u107 107),(R u123 Z2640 123),Z3784⟩,⟨(R u18 Z1089 18),Z1988,Z2878,Z3914⟩⟩,⟨⟨⟨Z244,Z4127,Z244,Z244⟩,(R u18 Z1293 18),(R u43 Z2174 43),(R (R Z3224 u125 125) u128 128)⟩,⟨(R (R Z562 u76 76) u107 107),Z1512,Z2371,Z3577⟩,⟨Z961,(R u98 Z1838 98),Z2690,Z3816⟩,⟨(R Z1155 u55 55),Z2021,Z2921,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4157,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1355,Z2235,(R u63 Z3271 63)⟩,⟨(R u79 Z660 79),Z1618,Z2450,Z3641⟩,⟨(R u82 Z1009 82),Z1886,Z2745,Z3848⟩,⟨Z1196,Z2051,Z2969,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1205,Z2056,(R Z2989 u50 50)⟩,⟨⟨Z336,Z4162,Z336,Z336⟩,Z1370,(R (R Z2273 u76 76) u107 107),Z3318⟩,⟨Z675,Z1630,Z2459,Z3680⟩,⟨Z1027,(R Z1899 u97 97),(R (R Z2752 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4053,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1229,(R Z2089 u33 33),(R u127 (R u123 Z3057 123) 127)⟩,⟨(R Z401 u80 80),Z1425,(R (R Z2325 u111 111) u125 125),Z3422⟩,⟨Z793,Z1752,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3756⟩,⟨Z1069,(R u98 Z1943 98),Z2793,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4077,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1260 u17 17),(R u98 Z2148 98),Z3111⟩,⟨(R u65 Z452 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2356,Z3538⟩,⟨Z936,(R u34 Z1801 34),Z2654,Z3797⟩,⟨(R u82 Z1115 82),(R (R Z2009 u111 111) u119 119),Z2897,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4132,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1306 18),(R (R u43 Z2191 43) u59 59),(R (R Z3229 u94 94) u128 128)⟩,⟨(R Z640 u15 15),Z1520,Z2379,Z3602⟩,⟨(R u18 Z971 18),Z1854,(R Z2699 u114 114),Z3829⟩,⟨(R (R Z1177 u95 95) u119 119),Z2030,(R (R Z2935 u59 59) u61 61),Z3946⟩⟩⟩,⟨⟨⟨⟨Z88,Z4032,Z88,Z88⟩,Z1214,Z2061,Z2997⟩,⟨⟨(R u79 Z343 79),Z4166,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u123 Z1383 123),Z2283,Z3324⟩,⟨(R (R Z718 u80 80) u94 94),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R Z2482 u111 111) u128 128),Z3686⟩,⟨Z1039,Z1905,Z2762,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1234,(R (R Z2112 u97 97) u107 107),Z3085⟩,⟨(R Z405 u80 80),(R Z1443 u76 76),Z2329,Z3472⟩,⟨(R u18 Z894 18),Z1765,(R (R Z2615 u55 55) u59 59),Z3761⟩,⟨(R Z1074 u81 81),Z1958,(R Z2804 u114 114),Z3902⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4108,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1273,(R u98 Z2158 98),Z3194⟩,⟨(R (R Z509 u66 66) u76 76),Z1501,Z2361,Z3546⟩,⟨(R Z941 u17 17),(R u34 Z1813 34),Z2665,Z3803⟩,⟨Z1132,Z2014,(R (R Z2906 u119 119) u128 128),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨Z310,Z4138,Z310,Z310⟩,(R u82 Z1328 82),(R (R u43 Z2196 43) u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u79 Z648 79),(R u63 Z1562 63),(R u63 Z2390 63),Z3618⟩,⟨(R u18 Z983 18),Z1868,(R (R Z2721 u55 55) u61 61),Z3833⟩,⟨Z1182,Z2041,Z2946,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4040,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1218,(R u43 Z2065 43),Z3004⟩,⟨Z349,Z1395,(R Z2300 u61 61),Z3331⟩,⟨(R (R Z723 u80 80) u94 94),(R u34 Z1720 34),Z2488,Z3719⟩,⟨Z1051,(R u34 Z1916 34),(R Z2778 u50 50),Z3879⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4064,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1241,Z2117,(R Z3093 u59 59)⟩,⟨(R u1 Z421 1),Z1464,Z2333,Z3493⟩,⟨(R u82 Z910 82),Z1779,(R u123 Z2622 123),Z3771⟩,⟨(R u18 Z1083 18),(R Z1983 u55 55),Z2871,Z3909⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4112,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1285 u81 81),Z2166,(R Z3200 u61 61)⟩,⟨(R (R Z533 u12 12) u15 15),Z1507,Z2368,Z3572⟩,⟨Z951,(R u98 Z1829 98),Z2678,Z3809⟩,⟨(R Z1151 u55 55),Z2018,(R Z2911 u128 128),(R (R Z3935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4154,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1343,(R u43 Z2228 43),(R u63 Z3268 63)⟩,⟨(R u79 Z657 79),Z1606,Z2435,Z3633⟩,⟨(R u82 Z1000 82),(R Z1877 u33 33),Z2732,Z3840⟩,⟨Z1190,Z2045,Z2965,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4046,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1225,(R u43 Z2076 43),(R u127 (R u123 Z3045 123) 127)⟩,⟨Z372,Z1403,Z2311,Z3339⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1739 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3735⟩,⟨Z1058,(R u98 Z1932 98),Z2783,Z3883⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4073,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1248,(R u34 Z2131 34),(R u123 Z3100 123)⟩,⟨(R u65 Z446 65),(R Z1473 u61 61),Z2341,Z3500⟩,⟨Z924,(R (R Z1794 u97 97) u107 107),(R Z2643 u119 119),Z3786⟩,⟨(R u18 Z1094 18),Z1997,(R Z2880 u55 55),Z3915⟩⟩,⟨⟨⟨Z287,Z4128,Z287,Z287⟩,(R u18 Z1297 18),(R u43 Z2177 43),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z618,Z1513,Z2374,Z3579⟩,⟨Z962,(R u98 Z1839 98),Z2691,Z3817⟩,⟨Z1156,Z2025,Z2922,(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨⟨Z332,Z4158,Z332,Z332⟩,(R Z1363 u59 59),Z2240,(R u63 Z3272 63)⟩,⟨Z663,Z1620,Z2452,Z3642⟩,⟨(R u82 Z1010 82),Z1892,(R (R Z2747 u119 119) u125 125),Z3849⟩,⟨Z1197,Z2052,Z2972,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1210,Z2057,(R Z2990 u50 50)⟩,⟨⟨(R u79 Z340 79),Z4163,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u123 Z1371 123),(R (R Z2274 u76 76) u107 107),Z3319⟩,⟨Z687,Z1631,Z2460,Z3682⟩,⟨Z1032,(R Z1900 u97 97),Z2753,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1231,Z2096,(R u127 (R u123 Z3062 123) 127)⟩,⟨Z402,Z1427,(R (R Z2326 u111 111) u125 125),Z3441⟩,⟨Z797,(R u43 Z1754 43),Z2594,Z3758⟩,⟨(R Z1070 u81 81),(R u98 Z1944 98),Z2794,Z3896⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4078,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1262,(R u98 Z2151 98),Z3112⟩,⟨Z469,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2357,Z3540⟩,⟨Z937,(R u34 Z1802 34),Z2655,Z3799⟩,⟨(R u82 Z1121 82),(R (R Z2010 u111 111) u119 119),Z2898,(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨Z300,Z4135,Z300,Z300⟩,Z1311,(R u43 Z2192 43),(R u63 Z3235 63)⟩,⟨(R u79 Z645 79),Z1525,Z2380,Z3613⟩,⟨(R u18 Z972 18),Z1855,Z2700,Z3830⟩,⟨(R (R Z1179 u95 95) u119 119),Z2031,(R (R Z2938 u59 59) u61 61),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1215,Z2062,Z2998⟩,⟨⟨(R u79 Z344 79),Z4167,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u123 Z1387 123),Z2285,Z3325⟩,⟨(R (R Z720 u80 80) u94 94),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3697⟩,⟨Z1043,(R u34 Z1906 34),Z2767,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4061,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,(R (R Z2114 u97 97) u107 107),Z3086⟩,⟨Z406,(R Z1444 u76 76),Z2330,Z3488⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u43 Z1766 43),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨Z1076,Z1962,(R Z2805 u114 114),Z3903⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4109,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1274,(R u98 Z2160 98),Z3196⟩,⟨Z512,Z1502,Z2363,Z3553⟩,⟨Z948,(R u98 Z1826 98),(R Z2670 u50 50),Z3805⟩,⟨Z1135,Z2015,(R (R Z2907 u119 119) u128 128),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨Z316,Z4139,Z316,Z316⟩,(R u82 Z1329 82),Z2223,(R u63 Z3265 63)⟩,⟨Z651,(R u63 Z1566 63),(R u63 (R u43 Z2394 43) 63),Z3619⟩,⟨(R u18 Z985 18),Z1872,(R (R Z2722 u55 55) u61 61),Z3835⟩,⟨Z1184,Z2042,Z2947,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4041,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1222,(R u43 Z2067 43),Z3010⟩,⟨Z353,Z1398,(R Z2302 u61 61),Z3333⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2499,Z3721⟩,⟨Z1052,(R u34 Z1917 34),(R Z2779 u50 50),Z3880⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4067,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1242,(R u34 Z2122 34),(R Z3094 u59 59)⟩,⟨(R u1 Z423 1),(R Z1469 u61 61),Z2335,Z3495⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1782,(R u123 Z2629 123),Z3773⟩,⟨(R u18 Z1087 18),(R Z1984 u55 55),Z2872,Z3912⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4113,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1286 u81 81),(R u43 Z2171 43),(R Z3201 u61 61)⟩,⟨(R u79 Z550 79),Z1509,Z2369,Z3574⟩,⟨Z953,(R u98 Z1836 98),Z2679,Z3810⟩,⟨(R Z1153 u55 55),Z2019,Z2912,(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨⟨Z329,Z4155,Z329,Z329⟩,Z1344,(R u43 Z2229 43),(R u63 Z3269 63)⟩,⟨(R u79 Z658 79),Z1607,Z2446,Z3635⟩,⟨(R u82 Z1007 82),Z1880,Z2733,Z3843⟩,⟨Z1191,Z2046,Z2966,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1226,(R u43 Z2077 43),(R u127 (R u123 Z3049 123) 127)⟩,⟨Z373,Z1407,Z2320,Z3341⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2525,Z3737⟩,⟨Z1063,(R u98 Z1936 98),Z2787,Z3884⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4074,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1251,(R u34 Z2132 34),(R u123 Z3101 123)⟩,⟨(R u65 Z447 65),Z1490,Z2343,Z3517⟩,⟨Z926,(R (R Z1796 u97 97) u107 107),Z2647,Z3787⟩,⟨(R u82 Z1103 82),(R (R Z2005 u111 111) u119 119),(R Z2881 u55 55),Z3916⟩⟩,⟨⟨⟨Z288,Z4129,Z288,Z288⟩,(R u18 Z1299 18),(R u43 Z2179 43),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z628,Z1515,Z2375,Z3589⟩,⟨(R Z964 u81 81),(R u98 Z1840 98),Z2692,Z3823⟩,⟨Z1158,Z2026,Z2932,Z3943⟩⟩,⟨⟨⟨Z333,Z4159,Z333,Z333⟩,(R Z1364 u59 59),Z2261,(R u63 Z3273 63)⟩,⟨Z664,Z1623,Z2453,Z3644⟩,⟨(R u82 Z1011 82),Z1893,(R (R Z2748 u119 119) u125 125),Z3854⟩,⟨Z1199,Z2053,Z2977,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4030,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1212,Z2059,(R Z2991 u50 50)⟩,⟨⟨(R u79 Z341 79),Z4164,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1381,Z2276,Z3321⟩,⟨Z694,(R (R (R Z1653 u80 80) u94 94) u95 95),Z2461,Z3683⟩,⟨Z1037,(R Z1901 u97 97),Z2755,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1232,Z2097,(R u123 (R Z3068 u107 107) 123)⟩,⟨(R Z403 u80 80),Z1433,(R Z2327 u125 125),Z3456⟩,⟨(R (R Z798 u12 12) u15 15),(R u43 Z1763 43),Z2597,Z3759⟩,⟨(R Z1071 u81 81),(R u98 Z1948 98),Z2795,Z3900⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4104,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1267,(R u98 Z2154 98),(R Z3123 u128 128)⟩,⟨Z491,(R (R Z1498 u94 94) u125 125),Z2358,Z3542⟩,⟨(R Z938 u17 17),(R u34 Z1810 34),Z2656,Z3800⟩,⟨Z1129,Z2011,Z2901,(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨Z303,Z4136,Z303,Z303⟩,(R u82 Z1316 82),(R (R u43 Z2193 43) u59 59),(R u63 Z3236 63)⟩,⟨(R u79 Z646 79),(R u63 Z1557 63),(R u63 Z2385 63),Z3614⟩,⟨(R u18 Z974 18),Z1866,Z2710,Z3831⟩,⟨(R (R Z1180 u95 95) u119 119),Z2039,(R u123 Z2940 123),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4035,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1216,Z2063,Z3001⟩,⟨Z345,(R Z1388 u95 95),(R Z2297 u61 61),Z3327⟩,⟨(R (R Z721 u80 80) u94 94),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3716⟩,⟨(R Z1046 u17 17),(R u34 Z1910 34),Z2768,Z3876⟩⟩,⟨⟨⟨Z139,Z4062,Z139,Z139⟩,Z1236,(R Z2115 u97 97),Z3091⟩,⟨(R u1 Z417 1),Z1447,Z2331,Z3489⟩,⟨(R u82 Z906 82),(R Z1769 u33 33),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨(R u18 Z1077 18),(R Z1979 u55 55),Z2859,Z3906⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4110,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1280,(R u98 Z2161 98),(R Z3198 u61 61)⟩,⟨(R u43 Z528 43),Z1503,Z2365,Z3559⟩,⟨Z949,(R u98 Z1827 98),(R Z2671 u50 50),Z3806⟩,⟨Z1140,Z2016,(R (R Z2909 u119 119) u128 128),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨Z319,Z4140,Z319,Z319⟩,Z1341,(R u43 Z2224 43),(R u63 Z3266 63)⟩,⟨Z652,(R u63 Z1568 63),(R u63 Z2396 63),Z3620⟩,⟨(R u82 Z997 82),(R Z1874 u33 33),(R (R Z2724 u55 55) u61 61),Z3837⟩,⟨Z1187,Z2043,(R u123 Z2953 123),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1223,Z2070,(R Z3013 u114 114)⟩,⟨Z361,Z1399,Z2307,Z3335⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1735 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3722⟩,⟨Z1053,(R u34 Z1918 34),Z2781,Z3881⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4069,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1245,(R u34 Z2125 34),(R Z3096 u59 59)⟩,⟨(R u1 Z424 1),(R Z1470 u61 61),Z2337,Z3496⟩,⟨Z917,Z1791,(R u123 Z2635 123),Z3774⟩,⟨(R u18 Z1088 18),Z1985,Z2875,Z3913⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4124,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1288,(R u43 Z2172 43),Z3220⟩,⟨(R u79 Z555 79),Z1510,Z2370,Z3575⟩,⟨Z960,(R u98 Z1837 98),Z2680,Z3813⟩,⟨(R Z1154 u55 55),Z2020,Z2920,(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨Z330,Z4156,Z330,Z330⟩,Z1349,(R u43 Z2231 43),(R u63 Z3270 63)⟩,⟨(R u79 Z659 79),Z1617,Z2448,Z3639⟩,⟨(R u82 Z1008 82),Z1881,Z2736,Z3847⟩,⟨Z1192,Z2047,Z2968,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,(R u43 Z2080 43),(R u127 (R u123 Z3051 123) 127)⟩,⟨Z382,Z1412,(R (R Z2323 u111 111) u125 125),Z3349⟩,⟨Z791,Z1746,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3738⟩,⟨Z1064,(R u98 Z1937 98),Z2788,Z3885⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4075,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1254,(R u34 Z2134 34),(R u123 Z3105 123)⟩,⟨(R u65 Z449 65),(R (R Z1494 u94 94) u95 95),Z2345,Z3521⟩,⟨Z934,Z1799,Z2652,Z3789⟩,⟨(R u82 Z1109 82),(R Z2006 u111 111),(R Z2883 u55 55),Z3917⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4130,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1302 18),(R u43 Z2183 43),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z637,Z1516,Z2377,Z3591⟩,⟨(R Z966 u81 81),Z1850,(R Z2695 u114 114),Z3826⟩,⟨Z1161,Z2027,(R (R Z2933 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4160,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1366 u59 59),Z2266,(R u63 Z3274 63)⟩,⟨Z669,Z1628,Z2456,Z3661⟩,⟨Z1023,Z1894,(R Z2749 u119 119),Z3858⟩,⟨Z1200,Z2054,Z2978,Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
