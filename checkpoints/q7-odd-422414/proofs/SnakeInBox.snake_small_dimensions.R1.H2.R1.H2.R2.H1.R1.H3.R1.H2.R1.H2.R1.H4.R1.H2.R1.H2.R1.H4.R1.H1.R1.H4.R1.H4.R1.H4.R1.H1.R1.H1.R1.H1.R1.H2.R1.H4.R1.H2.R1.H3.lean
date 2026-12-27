import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2400370 : Store4 := (node (node (node (node (node (lf 90119) (lf 1360113478899384334) (lf 66526963769369) (lf 3211625)) (node (lf 3154239495) (lf 1499191) (lf 136904835670185) (lf 105563585773596)) (node (lf 32437673631771) (lf 1728707) (lf 1892535) (lf 123157516910646)) (node (lf 1417379) (lf 7584096337) (lf 3506479) (lf 16242221170))) (node (node (lf 4764803079) (lf 35737416622097) (lf 9150562459341049888920) (lf 3424633)) (node (lf 1812111379) (lf 66524816023577) (lf 132507057873101) (lf 117658348077086)) (node (lf 10537361557) (lf 5839052807) (lf 207815348928570) (lf 16241279034)) (node (lf 88859811084653856798556166) (lf 1080987069898653840) (lf 3408193) (lf 88859811084653856798556166))) (node (node (lf 92919001325703) (lf 132503030833297) (lf 106994141370980030466244642) (lf 9664151568)) (node (lf 29139004497941) (lf 3959840795) (lf 132506990543024) (lf 1597603)) (node (lf 10671595673) (lf 14564335817) (lf 3547567) (lf 15033983072)) (node (lf 11342766217) (lf 6241820755) (lf 3342667) (lf 11342766217))) (node (node (lf 24740957921293) (lf 1089970077883973778) (lf 1612345848116068390) (lf 100065759117336)) (node (lf 84023517438318590189256710) (lf 35738222010417) (lf 13724904574675183108148) (lf 105564793733166)) (node (lf 12953264273) (lf 6241787981) (lf 3440927) (lf 128657222615126)) (node (lf 3288703019) (lf 1540279456911376406) (lf 3318163) (lf 3288703019)))) (node (node (node (lf 1138823) (lf 96768768688294) (lf 123709622509769) (lf 3285391)) (node (lf 96217938927759) (lf 1396146674501828630) (lf 1925227) (lf 128653330300956)) (node (lf 10671595675) (lf 1646787) (lf 1693419988130267224) (lf 133053121708086)) (node (lf 1876137) (lf 53331750363153) (lf 3309875) (lf 131956831289446))) (node (node (lf 4764917767) (lf 35737416572945) (lf 1654938) (lf 3539321)) (node (lf 5570224147) (lf 106115288703129) (lf 16175177933) (lf 128653464518686)) (node (lf 1302559) (lf 1035937878814244998) (lf 1999036) (lf 117660629778496)) (node (lf 100617059360903) (lf 63227757748243) (lf 3522881) (lf 100617059360903))) (node (node (lf 1812062219) (lf 7084346957107568115856) (lf 827491) (lf 117657408552976)) (node (lf 1237015) (lf 35738222026805) (lf 7852679219) (lf 15435874339)) (node (lf 10671562897) (lf 14564270217) (lf 3457297) (lf 15704342595)) (node (lf 15637881001) (lf 7852499029) (lf 3490127) (lf 15637881001))) (node (node (lf 1171471) (lf 7852171315) (lf 128108608643239) (lf 13087473688)) (node (lf 100615985488019) (lf 175926222979120) (lf 16712114389) (lf 123156980039726)) (node (lf 1008893188419813520) (lf 15906480331) (lf 3178789) (lf 15033213024)) (node (lf 7315365933) (lf 14430134423) (lf 3490145) (lf 7315365933)))) (node (node (node (lf 1335435) (lf 96218677297294) (lf 136904298930389) (lf 3482023)) (node (lf 10035389090457605750796) (lf 1515577) (lf 130307900137643) (lf 10603487262)) (node (lf 10671579275) (lf 1745097) (lf 16712114409) (lf 1597498)) (node (lf 1026919682631073954) (lf 132505178579089) (lf 3424567) (lf 133056611369066))) (node (node (lf 11208351879) (lf 132503030849709) (lf 1567303803253391388) (lf 3416479)) (node (lf 82814444134824463330082835) (lf 136901614182553) (lf 1657386792527921232) (lf 11677319203)) (node (lf 157232243359766) (lf 4899528713) (lf 3187075) (lf 126456722931776)) (node (lf 1384489) (lf 16309199059) (lf 3227973) (lf 1384489))) (node (node (lf 80396297311661228071944203) (lf 1466419) (lf 1876195) (lf 128652524994576)) (node (lf 47830433718279) (lf 35738221912093) (lf 16443662563) (lf 16107044899)) (node (lf 15100797073) (lf 5167996939) (lf 3293463) (lf 16241279043)) (node (lf 58827831894059) (lf 16443416787) (lf 3293523) (lf 58827831894059))) (node (node (lf 25840603766799) (lf 7852171285) (lf 66527500754985) (lf 126454038577176)) (node (lf 1253401) (lf 12953526449) (lf 2040051) (lf 131953073193006)) (node (lf 417827) (lf 183623811121166) (lf 3326245) (lf 131956428636256)) (node (lf 12685025453) (lf 66526426882133) (lf 3260771) (lf 12685025453)))) (node (node (node (lf 873787397950750854) (lf 62125695688749) (lf 123709622395033) (lf 3309941)) (node (lf 14026940559) (lf 66524816023607) (lf 129207784521898) (lf 10603675678)) (node (lf 33537051025421) (lf 1630279) (lf 1121530463204868280) (lf 1876026)) (node (lf 30239724199943) (lf 132506252353681) (lf 3391803) (lf 136355683172466))) (node (node (lf 22541666230281) (lf 106114751783057) (lf 193520556802128) (lf 86871082516496)) (node (lf 14161207443) (lf 4094124083) (lf 132507057856721) (lf 475171)) (node (lf 10671579287) (lf 7047028745) (lf 3350935) (lf 136352327729216)) (node (lf 7046832169) (lf 16309182611) (lf 3162439) (lf 7046832169))) (node (node (lf 11476885643) (lf 63225610002451) (lf 1892455) (lf 85772107743256)) (node (lf 47832446984211) (lf 12685058205) (lf 16309313747) (lf 16643981347)) (node (lf 15100780697) (lf 15772246155) (lf 3244315) (lf 123159664394326)) (node (lf 129204361715851) (lf 1098997070630109332) (lf 3473751) (lf 129204361715851))) (node (node (lf 2080497675) (lf 16443187381) (lf 136904835915977) (lf 136349643374616)) (node (lf 7969822186296669536392) (lf 680003) (lf 1990887) (lf 105565330604086)) (node (lf 1466531) (lf 7583965261) (lf 3359023) (lf 15704342629)) (node (lf 1433647) (lf 66526426882121) (lf 3424615) (lf 1433647))))) (node (node (node (node (lf 155655) (lf 1360112928808026126) (lf 123709622509781) (lf 3309929)) (node (lf 3154370575) (lf 31339772796967) (lf 9150666052579048063144) (lf 117658213859356)) (node (lf 32437673615379) (lf 1859779) (lf 1761463) (lf 126456051843126)) (node (lf 1482915) (lf 6510223377) (lf 3522863) (lf 16643981413))) (node (node (lf 1543626759) (lf 62126769446959) (lf 14161633435) (lf 3449251)) (node (lf 3422724115) (lf 106115288719541) (lf 132507057873069) (lf 123155906297886)) (node (lf 12684861595) (lf 6912794631) (lf 16443613373) (lf 16643981370)) (node (lf 100617059377319) (lf 1080987069898621072) (lf 3440961) (lf 100617059377319))) (node (node (lf 110511187370119) (lf 132504104607913) (lf 133606435250403) (lf 105562780467216)) (node (lf 46731190542357) (lf 3959775259) (lf 132506722107568) (lf 14362001443)) (node (lf 10671595665) (lf 15638077641) (lf 3383707) (lf 1876163)) (node (lf 15637749927) (lf 7852433491) (lf 3359055) (lf 15637749927))) (node (node (lf 918820095555379338) (lf 1482805) (lf 1612345298024710182) (lf 10201022488)) (node (lf 87421443301511) (lf 1441187618913452080) (lf 16712114419) (lf 11677491246)) (node (lf 15100747921) (lf 7315529805) (lf 3473695) (lf 131955757547606)) (node (lf 4094009387) (lf 1540278906820018198) (lf 3375457) (lf 4094009387)))) (node (node (node (lf 1204359) (lf 792729753094504590) (lf 136904298930391) (lf 3375473)) (node (lf 96217938911371) (lf 1396146674501730326) (lf 7315742795) (lf 131951865233436)) (node (lf 10537361555) (lf 1679555) (lf 1693419988130267192) (lf 136351656640566)) (node (lf 1482925) (lf 62128917192721) (lf 3326259) (lf 133056342933606))) (node (node (lf 9597689991) (lf 62126769446953) (lf 14094516378) (lf 3187075)) (node (lf 3422773267) (lf 136902151184565) (lf 16175177901) (lf 131951999451166)) (node (lf 17044242358287) (lf 1646665) (lf 1933500) (lf 123158187999296)) (node (lf 127005875364007) (lf 12470512451469814947906) (lf 3547567) (lf 127005875364007))) (node (node (lf 5033287691) (lf 8855301943827497320592) (lf 860261) (lf 123154966773776)) (node (lf 17044108140563) (lf 35738222026797) (lf 64329148424243) (lf 15436374118)) (node (lf 12953313433) (lf 15638012041) (lf 3522833) (lf 15705071722)) (node (lf 1400875) (lf 6241820693) (lf 3539279) (lf 1400875))) (node (node (lf 17043571204107) (lf 4094107701) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 100615985488007) (lf 106115557171377) (lf 16712114357) (lf 15369355310)) (node (lf 1008911880251736208) (lf 15906513101) (lf 3195173) (lf 15369764960)) (node (lf 11879686315) (lf 972895731106496662) (lf 3514795) (lf 11879686315)))) (node (node (node (lf 1597579) (lf 1450033) (lf 123709622493337) (lf 3506545)) (node (lf 10035389090457605750792) (lf 66524279136309) (lf 129758144512202) (lf 10940039198)) (node (lf 711654513434574986) (lf 1745101) (lf 16712114361) (lf 14362001466)) (node (lf 1368103) (lf 132506252353737) (lf 3473719) (lf 136355146301546))) (node (node (lf 13355835527) (lf 106114751783081) (lf 1843297) (lf 3383707)) (node (lf 10403094675) (lf 9150449853405433594024) (lf 1657386792527921200) (lf 11678277678)) (node (lf 157232243359758) (lf 7047094345) (lf 3227907) (lf 128655746220096)) (node (lf 3288670247) (lf 14295916691) (lf 3260741) (lf 3288670247))) (node (node (lf 10403045515) (lf 32439284441139) (lf 1908965) (lf 131951059927056)) (node (lf 47832447000599) (lf 12953559221) (lf 16443662547) (lf 16107462768)) (node (lf 15101075615) (lf 12175328511995280900106) (lf 3424537) (lf 16241942642)) (node (lf 90068884532266470469812234) (lf 14295916693) (lf 3342675) (lf 90068884532266470469812234))) (node (node (lf 2080514063) (lf 12685058227) (lf 108807456308923179341512744) (lf 128653061865496)) (node (lf 48929945329673) (lf 106115490054320) (lf 2040039) (lf 133052584837166)) (node (lf 811043) (lf 183623408467982) (lf 3309863) (lf 133055940280416)) (node (lf 15906250925) (lf 53332287348809) (lf 3309923) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 35737416622121) (lf 136904298930329) (lf 3342709)) (node (lf 11879456905) (lf 66524279136297) (lf 1941613) (lf 105563719991326)) (node (lf 51131384569883) (lf 5839069255) (lf 942187) (lf 15435874362)) (node (lf 56628540203047) (lf 1080987069898653896) (lf 3522875) (lf 56628540203047))) (node (node (lf 40133852274697) (lf 132504104607919) (lf 193520556769360) (lf 10939924496)) (node (lf 12013756563) (lf 4094124075) (lf 132506789224625) (lf 1335354)) (node (lf 10671579279) (lf 14027399367) (lf 3449251) (lf 14362001475)) (node (lf 7046897705) (lf 8929188018558074372242) (lf 3162443) (lf 7046897705))) (node (node (lf 13624369291) (lf 92487031301390908245950482) (lf 57731273252903) (lf 86871619387416)) (node (lf 30238650327047) (lf 12684992669) (lf 1099011914909499570) (lf 16644333688)) (node (lf 12953297041) (lf 1053954476615417994) (lf 3391773) (lf 14362124374)) (node (lf 783720904639398026) (lf 1761367) (lf 3490135) (lf 783720904639398026))) (node (node (lf 3154239499) (lf 12685058197) (lf 136905372803273) (lf 86871887822876)) (node (lf 1269787) (lf 811075) (lf 1990871) (lf 12214362166)) (node (lf 1859747) (lf 5436448785) (lf 3408175) (lf 15705350250)) (node (lf 26941189349415) (lf 66526426882073) (lf 3457383) (lf 26941189349415))))) (node (node (node (node (lf 155659) (lf 97318524510351) (lf 136903762043093) (lf 3342697)) (node (lf 96216999387275) (lf 31339772796951) (lf 8855486620552901755048) (lf 123155772080156)) (node (lf 32437673615371) (lf 696397) (lf 1117025763931635894) (lf 128655075131446)) (node (lf 1417385) (lf 7583965201) (lf 3162419) (lf 16644874360))) (node (node (lf 4764852231) (lf 62125695688721) (lf 1720522) (lf 3473785)) (node (lf 5570207763) (lf 106115288719529) (lf 15906726093) (lf 15369224222)) (node (lf 12684861589) (lf 98531217821732469624815622) (lf 1999084) (lf 12885450816)) (node (lf 96218610196615) (lf 1728595) (lf 3473729) (lf 96218610196615))) (node (node (lf 110512261243017) (lf 132503030800529) (lf 8634112179769926238370) (lf 9664225296)) (node (lf 954862087250813074) (lf 11584825526706189451290) (lf 1990771) (lf 14362632278)) (node (lf 12953313437) (lf 14027399305) (lf 3326217) (lf 15435874371)) (node (lf 12416589993) (lf 5704933397) (lf 3440975) (lf 12416589993))) (node (node (lf 918828891648401546) (lf 3825639475) (lf 15638257891) (lf 105563317338136)) (node (lf 100615582834823) (lf 175926223011896) (lf 16443662549) (lf 13087653934)) (node (lf 15101075609) (lf 7315628109) (lf 3490079) (lf 133055269191766)) (node (lf 4094042157) (lf 14564384979) (lf 3440993) (lf 4094042157)))) (node (node (node (lf 1335431) (lf 96768768688270) (lf 136903762043081) (lf 3441009)) (node (lf 96217938911367) (lf 1396146124410372118) (lf 7181262891) (lf 133051376877596)) (node (lf 10537361547) (lf 1745091) (lf 1693419988130136120) (lf 12885426234)) (node (lf 1876141) (lf 132506252353741) (lf 3359031) (lf 136354877866086))) (node (node (lf 11208302727) (lf 62126769446929) (lf 53332555767837) (lf 3219847)) (node (lf 5570256915) (lf 106115288604825) (lf 15906480301) (lf 133051511095326)) (node (lf 1288046537603203086) (lf 5436416071) (lf 16376496316) (lf 12885729344)) (node (lf 127005338427527) (lf 12470512450370236071954) (lf 3178821) (lf 127005338427527))) (node (node (lf 2885902347) (lf 8855301943827497287824) (lf 893029) (lf 15369109520)) (node (lf 30238650343447) (lf 35738222026781) (lf 7718330451) (lf 15704342563)) (node (lf 15100797081) (lf 8560262142083443769480) (lf 3391763) (lf 16107044931)) (node (lf 32438747504683) (lf 7852433429) (lf 3162451) (lf 32438747504683))) (node (node (lf 25839664226315) (lf 4094074901) (lf 1908841) (lf 123155503644696)) (node (lf 118208171532423) (lf 12953559225) (lf 16443416757) (lf 126455514972206)) (node (lf 319523) (lf 183623811153990) (lf 3260709) (lf 126458870415456)) (node (lf 12684992683) (lf 1777753) (lf 3539297) (lf 12684992683)))) (node (node (node (lf 1335443) (lf 35737416622125) (lf 136903762026649) (lf 3539313)) (node (lf 10035389090457605734408) (lf 35737953558569) (lf 129758144512170) (lf 95668115193886)) (node (lf 1286173) (lf 1876173) (lf 16712016057) (lf 15033172026)) (node (lf 30239724216359) (lf 123709085524113) (lf 3506487) (lf 133057014022256))) (node (node (lf 13356032135) (lf 97318524493969) (lf 1585320401323098192) (lf 83572547584016)) (node (lf 14161191059) (lf 9150418326558640242840) (lf 1657386792527724592) (lf 12214255651)) (node (lf 157232243326990) (lf 7047159881) (lf 3293443) (lf 131954281152576)) (node (lf 3825541159) (lf 16309215443) (lf 3293509) (lf 3825541159))) (node (node (lf 11476787339) (lf 32439284424723) (lf 1941733) (lf 133050571571216)) (node (lf 30238650327059) (lf 12953559213) (lf 134706483716307) (lf 16241279011)) (node (lf 10537345169) (lf 15772262603) (lf 3490073) (lf 16643981379)) (node (lf 96218878664843) (lf 16443449557) (lf 3359063) (lf 96218878664843))) (node (node (lf 3154255887) (lf 16443154611) (lf 108807751488355205353373736) (lf 131951596797976)) (node (lf 10330573028832560988180) (lf 581699) (lf 2040023) (lf 136351119769646)) (node (lf 1368227) (lf 1712209) (lf 3326247) (lf 136354475212896)) (node (lf 15906349229) (lf 66526963769431) (lf 3342691) (lf 15906349229)))) (node (node (node (lf 1006706695) (lf 26941189333009) (lf 136903761928345) (lf 3252619)) (node (lf 7674638247921714299016) (lf 66524279136281) (lf 13429720636300764741676) (lf 10603749406)) (node (lf 51131384569877) (lf 6912811079) (lf 942139) (lf 15704342586)) (node (lf 56628540137479) (lf 1008921229187940496) (lf 3350935) (lf 56628540137479))) (node (node (lf 9740205152083657170950) (lf 132503030849681) (lf 15101264080) (lf 95667175669776)) (node (lf 14161240211) (lf 4094124059) (lf 132506990739664) (lf 12885426211)) (node (lf 10671546511) (lf 14564270279) (lf 3482023) (lf 14362894422)) (node (lf 11879653543) (lf 1744981) (lf 3244363) (lf 11879653543))) (node (node (lf 13624500363) (lf 92487031319405306755432466) (lf 1612345848116297798) (lf 10939990040)) (node (lf 47832447049751) (lf 864795044384964764) (lf 2007157) (lf 100067235512366)) (node (lf 15100780689) (lf 6241755211) (lf 3359007) (lf 15369683030)) (node (lf 1053936882281627786) (lf 1540279456911474758) (lf 3539287) (lf 1053936882281627786))) (node (node (lf 25840603750407) (lf 16443220149) (lf 136905372803241) (lf 100066027552796)) (node (lf 17044376608787) (lf 1630403) (lf 1990839) (lf 13087719478)) (node (lf 10773348927599370633250) (lf 6510223433) (lf 3440943) (lf 16108003440)) (node (lf 1360113478899417126) (lf 66526963769429) (lf 3506535) (lf 1360113478899417126))))) (node (node (node (node (lf 9518817198302440800262) (lf 792729753094504590) (lf 119311441764505) (lf 3244397)) (node (lf 96216999387271) (lf 1396146674501828646) (lf 9150634525732254580904) (lf 126454307012636)) (node (lf 10404224881745549475850) (lf 11953940565911115726914) (lf 2039929) (lf 131953610063926)) (node (lf 1482921) (lf 53331750395921) (lf 3277107) (lf 128658296356966))) (node (node (lf 2617434119) (lf 62126769446957) (lf 1720474) (lf 3506553)) (node (lf 1812127763) (lf 106115288719513) (lf 15906726061) (lf 126454441230366)) (node (lf 846763051944411276) (lf 118210990497927) (lf 16376496316) (lf 13087801408)) (node (lf 127005338443943) (lf 47834460741651) (lf 3506497) (lf 127005338443943))) (node (node (lf 1138699) (lf 132504104607889) (lf 8929260084949279064226) (lf 13087408144)) (node (lf 954862087519248530) (lf 1548349) (lf 7852679251) (lf 15033720928)) (node (lf 15100797085) (lf 15638143177) (lf 3391755) (lf 15436636262)) (node (lf 15637815465) (lf 6241853525) (lf 3457359) (lf 15637815465))) (node (node (lf 918828892453707914) (lf 4094074931) (lf 128108608643271) (lf 10201096216)) (node (lf 118207768879239) (lf 175926223011888) (lf 16443662517) (lf 117659421818926)) (node (lf 15101075601) (lf 14027432139) (lf 3522847) (lf 136353804124246)) (node (lf 7315267629) (lf 14430134471) (lf 3473761) (lf 7315267629)))) (node (node (node (lf 1597575) (lf 96768768655502) (lf 119311441666201) (lf 3457393)) (node (lf 711647915559436422) (lf 828762948696850582) (lf 130307900334283) (lf 136349911810076)) (node (lf 10671579283) (lf 1679561) (lf 1693419987324829752) (lf 548922)) (node (lf 1876149) (lf 123709085556881) (lf 3408183) (lf 131957099724906))) (node (node (lf 10134610055) (lf 106114751783085) (lf 53332555702301) (lf 3342715)) (node (lf 5570453523) (lf 136902151184553) (lf 1974385) (lf 136350046027806)) (node (lf 1288046537603203086) (lf 7047028807) (lf 3162371) (lf 15369502784)) (node (lf 8486322021408760414342) (lf 14430150867) (lf 3195205) (lf 8486322021408760414342))) (node (node (lf 5033517067) (lf 8855301943827363070096) (lf 958565) (lf 126453501706256)) (node (lf 47830836387863) (lf 35738221977629) (lf 7718199347) (lf 15704809578)) (node (lf 12953313425) (lf 1663051) (lf 3162391) (lf 16107724912)) (node (lf 32438747488267) (lf 14564368595) (lf 3277139) (lf 32438747488267))) (node (node (lf 17043571204103) (lf 7852236853) (lf 66528037642343) (lf 15369175064)) (node (lf 118209782145159) (lf 12953559217) (lf 9150688575524852891828) (lf 128654538260526)) (node (lf 352291) (lf 183623811153934) (lf 3309861) (lf 128657893703776)) (node (lf 15906218155) (lf 53332287348821) (lf 3162467) (lf 15906218155)))) (node (node (node (lf 1597587) (lf 26941189365777) (lf 136904298930377) (lf 3277173)) (node (lf 11879456911) (lf 35737953558553) (lf 129758144315562) (lf 100066161770526)) (node (lf 33537051025429) (lf 1026937276964864194) (lf 136905641238745) (lf 827450)) (node (lf 56628540153895) (lf 132505178546321) (lf 3522871) (lf 136355548954736))) (node (node (lf 7305658333200028598407) (lf 132503030849705) (lf 193520556802136) (lf 85771570872336)) (node (lf 10403111059) (lf 33539064487963) (lf 1657386792259289136) (lf 12215148598)) (node (lf 1288046537603203086) (lf 5973286921) (lf 3326211) (lf 133053792796736)) (node (lf 2751782921) (lf 14430134419) (lf 3342661) (lf 2751782921))) (node (node (lf 13624270987) (lf 63225878470707) (lf 2007269) (lf 136349106503696)) (node (lf 47830836371475) (lf 12953559197) (lf 134706483585203) (lf 16241680498)) (node (lf 12953297049) (lf 13758980235) (lf 3522841) (lf 16644595832)) (node (lf 129204361732267) (lf 16443416725) (lf 3424599) (lf 129204361732267))) (node (node (lf 25840603750411) (lf 12685090997) (lf 132506789404841) (lf 133051108442136)) (node (lf 10330573028832560988168) (lf 614467) (lf 2039991) (lf 12214288438)) (node (lf 1400995) (lf 6510223437) (lf 3162411) (lf 15436914790)) (node (lf 8707709976289488486540) (lf 53332287348761) (lf 3359079) (lf 8707709976289488486540)))) (node (node (node (lf 2617319431) (lf 62125695688745) (lf 9150593986187843240136) (lf 3375481)) (node (lf 1204243) (lf 66524816023605) (lf 16175177963) (lf 13087522846)) (node (lf 10478020865789331144716) (lf 6912925767) (lf 876603) (lf 16107044922)) (node (lf 88858040197222780681601030) (lf 1080978823225868432) (lf 3375425) (lf 88858040197222780681601030))) (node (node (lf 84122371432583) (lf 132504104607917) (lf 1859683) (lf 100065222246416)) (node (lf 14161436819) (lf 3959840811) (lf 132506990739632) (lf 12886237248)) (node (lf 87421510402190) (lf 13490512009) (lf 3514795) (lf 15033172035)) (node (lf 12416524455) (lf 5973385299) (lf 3293515) (lf 12416524455))) (node (node (lf 15944059559947) (lf 819754100241744018) (lf 1612345848116297766) (lf 95667712540696)) (node (lf 47832446984199) (lf 1581121) (lf 66528306159701) (lf 11677417518)) (node (lf 15101075613) (lf 7315497035) (lf 3408159) (lf 126458199326806)) (node (lf 1053937981793255562) (lf 1540279456911474710) (lf 3244381) (lf 1053937981793255562))) (node (node (lf 2080497671) (lf 16443154581) (lf 132506789159081) (lf 10469457948)) (node (lf 17044376608779) (lf 1663171) (lf 1892567) (lf 117659958689846)) (node (lf 1384611) (lf 5436416017) (lf 3457327) (lf 16241279077)) (node (lf 1360113478899417102) (lf 66526963769417) (lf 3539303) (lf 1360113478899417102))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6e112822d0dc1 0x1e6c31e82230c85 0x1e761c0836c8f37 0x12da3cfc341062d) (w 0x1c40ff47a18f36 0x1e9631985f68f47 0x167c2aec6330ab9 0x15f23d4c1310f4f)) (q (w 0x11bc3ba47ab8c46 0x18cc2cf47ad8eda 0x1dc420086748f5f 0x15042d447b18f2e) (w 0x169a3d9c2e90b53 0x1ed62b282e90a7e 0x168c3dbc6230c41 0x18323ddc50b0f73))) (q (q (w 0x18a23dec6210c46 0x1efe2b3850d0a82 0x15e2207c40f062d 0x188c2f247c18c66) (w 0x1f1621d87c38c42 0x11bc28447c78a1a 0x1f2e2ae85e28f93 0x18cc30f47cd826a)) (q (w 0x14ec310850c8f9f 0x1f4e31985e28fa3 0x18e23eac7a50c3d 0x17ea3ebc6ab0716) (w 0x1ebc2bc45fb8a7a 0x1e7e1b3879e8af3 0x159a3d7c6330c15 0x187430345678a82)))) (q (q (q (w 0x1276183849d0b62 0x124a303c19b03f9 0x1f0430547d989aa 0x1f7611182e88fb7) (w 0x1f7e2bf86110ac5 0x1e823f0c38b0875 0x18ac2c247a188de 0x5f412d85690b0b)) (q (w 0x1f8e14c828684b7 0x125a2fbc7af0bed 0x4ca02bc20d00ae 0x33409a47e58fbe) (w 0x7b40f785268fcf 0x1fae24f84bc8fd3 0x4d23f6c49f0925 0x1c323f7c2e70f4e))) (q (q (w 0x1b1400c47f185ae 0x17ac2f447f38e7a 0x171a3fbc5a70feb 0x17ac2e447f98c22) (w 0x14ee29d85908b93 0x623fdc7cb0871 0x16623fec10b021a 0x1aec3fe45998c62)) (q (w 0x1afc00c47fd8e22 0x1d0400c46bf8e4e 0x1aec00c46c78d8e 0x14e42db46bb8e22) (w 0x103a3a0c571060e 0x14f42bf4407880e 0xbfc1808424881f 0x1ffe319858c8aff))))) (q (q (q (q (w 0x167a400c7b90a19 0x201614588038ffe 0xa2c403c53f0b29 0x115c29248098aca) (w 0x188c2eb480b88aa 0xf84406c5610baf 0x175631985d4901f 0x14ec2b048118c3e)) (q (w 0x12dc2a086149027 0x1bf435b8018902b 0x205e2a085828d6f 0x1ca437f82990ecd) (w 0x1bfc1fa870a9033 0x17542f1481b8e02 0x14fe29f8564903b 0x1c0439582990ee9))) (q (q (w 0x4be407812e8acb 0x1b163ae86c50321 0x15c240fc5ad060d 0x109a29cc17d0a72) (w 0x110c24a45718172 0x208608780188887 0x178c319c6330b85 0x4b2412c3711047)) (q (w 0x1fe42b1412d9026 0x1762414c371104f 0x1eac2c8482b8bf6 0x1a5441481348b23) (w 0x20a640781348f57 0x1a1a416c6950dce 0x1c82417c71b059a 0x1182418c68d059a)))) (q (q (q (w 0x1ed409a483388de 0x1acc37280188f6b 0x8043ef8134906b 0x12fc1a18486906f) (w 0x8cc10748398982 0x404343483b8346 0x183a41ec71b0d4e 0xfd437a483f8a7a)) (q (w 0x7d424b48418dce 0x62c15a484383da 0x884174418b830a 0xd3c1d2842a908b) (w 0x21263ed84b2908f 0x1e2a425c3af062d 0x1d92426c4ff09f6 0x2136426875f09f2))) (q (q (w 0x15a4427c62b0a5d 0x142a428c17d000e 0x137c286485388da 0x2156200850c89bf) (w 0x215e27884f50ec9 0x215c3cc84fb0ecd 0x1bfc27e876490b3 0x140c27d870890b7)) (q (w 0x15e4173485b90b6 0x14bc003485d83fe 0x1634144452f8a62 0x15c409f45318a86) (w 0x19e22b8c10f0a87 0x1b8242fc2970532 0x166a430c6dd0532 0xa7428645418a82)))))) (q (q (q (q (q (w 0x215614e88548b37 0x111a431c19b08c5 0x1262432c17b08a2 0x19b202cc05900b6) (w 0xa042b2829d0296 0xd0c1ce48678eea 0xba2434c4bf0982 0x11bc287486b8532)) (q (w 0x21be24f849490db 0x16923d7c7af0b85 0x1374292453d8a7a 0x14f629e860e90e3) (w 0x21ce26e82c70a51 0x1a6a43ac49f0a49 0x13c422348778532 0x1404223487989e6))) (q (q (w 0x21240ff487b89fa 0x21f61ea84ee9093 0xb94401c8030511 0x334096828890ff) (w 0x126c438412d853a 0x220e26e85289103 0x2216295827d0a49 0x221e0f781f30419)) (q (w 0x22260f681f10419 0x832443c8870a56 0x52c335488b837a 0x22361408819053a) (w 0x1492447c3b10849 0xc5c1b5842509a6 0x9cc12f436b911e 0x224627e852909b6)))) (q (q (q (w 0xbca449c3d10775 0x69c2354895854a 0x11ae24d852a834f 0x1f6c0ff4897858e) (w 0xbfc180842a8fb7 0x173631585cc9133 0x18ac2dd489b8b5a 0x20863ab88208b77)) (q (w 0x12d244ec4e90a51 0x884329489f8426 0x7e411188a18de2 0x22863cd88a09147) (w 0x1ce2452c5d50c15 0x188c2fc48a7853a 0x170e3e785c28bf3 0x43c09f47cf8a1a))) (q (q (w 0x13040e384869153 0x102418b4487897a 0x7c416e48ab8806 0x16462c881fc915b) (w 0x143220bc417062d 0x61412548af87f6 0x1ffc305424b849a 0x22c60ec8210849b)) (q (w 0x160a3edc7db0969 0x197400c4583902a 0x14ec144465d8cd2 0x1c42785ac8cd3) (w 0x95442845ad860e 0x5fc00c481584a6 0x213e1c9831682ff 0x14923a0c74102f9))))) (q (q (q (q (w 0x114422248b387aa 0x22d62f58612888b 0xf7a45bc3550851 0x4c245cc131101a) (w 0x13fc22348bb819e 0x16c1ad444789f6 0x4d202dc427084a 0xb921adc2891026)) (q (w 0x5741cf48019002 0x22f61898311087a 0x10ea45fc243097d 0x23061f0881d903a) (w 0x230e20c8413062d 0x143c109846d0985 0x105a462c2a105d2 0xe3442744178822))) (q (q (w 0x1f2e3e5843a909f 0x1cc1c188c78266 0x232e08081309193 0x11bc20087c50a1d) (w 0x212e17f884a8f8b 0x124a445c88b0421 0x22d42f448cd894a 0x22d61c084b48bd3)) (q (w 0x1262467c3810871 0x208c1b648d186b2 0x201c2ed48d38876 0x23564138134900f) (w 0x4c4409c8130511 0x23663e5813091af 0x4c246dc3810961 0x237606e880f901e)))) (q (q (q (w 0xc1a46fc37d0875 0xa8437045b78b6e 0x11743ea850e91c3 0x238e37686f108de) (w 0x23022c6c7d30b19 0x17dc22e47d381a6 0x17ac2ed45f78962 0x1cc06e87aa8bb7)) (q (w 0x5341ba863d0d2a 0x165a472c43d02c6 0x239432f45978b56 0x109c05d84da91cb) (w 0x123c1ac801909ca 0x239e37286b3084a 0x23961f683fb11c9 0xbca359c6b31121))) (q (q (w 0x123c35948918486 0x239c00584e5111e 0xc5c1b484248d67 0x1ace37586e50d66) (w 0xc7c25888a507b9 0xf72447c8410702 0x37409848a5863e 0x23a61d8831691cf)) (q (w 0x13842da85e10c31 0x11bc22e48eb860e 0x23be25088e891db 0x223a2d8c5b1060d) (w 0x1bc423786e70936 0x197a447c6ed0dea 0x1b74430829d02ca 0xba40b1879a90c3))))))) (q (q (q (q (q (q (w 0xfec32f81650dc2 0x169431288610a1e 0xdd4258860f0c22 0xf3c44786e9087a) (w 0x1bc423784a5062e 0xe9424d86e50dd6 0x13f427c86ed0d66 0x13c437a84fb0dce)) (q (w 0x1b9437586b311de 0x1ace27185248c1f 0x197a447c3550849 0xc1a477c3e1019e) (w 0x79c24e45b58b6a 0x12763e1850883cf 0x1cc1b788230871 0x158c09948f18706))) (q (q (w 0xdc42e3c5c70c22 0x226c18348f380e6 0x209421d489b875a 0x23d606788c0904b) (w 0x1f2247bc0dd0511 0x1bc22e1c79d0b86 0xb9247cc6ed11da 0x149247dc50f0f72)) (q (w 0x183c29248fd89ca 0x2406447831691ff 0x188c2e2831f06d9 0xdd4430850b0c42) (w 0x11bc26e83d5087a 0x1bac48086ed0de2 0x1bd437384fd0dca 0x1344249834f09e2)))) (q (q (q (w 0x240630784fb11fe 0x218447287cf06d9 0x24042438375063e 0x13f436e86ed0dd6) (w 0x137427886f50dce 0x23fc2688493069e 0x1e723e7c60f09f6 0x188c2e28861863e)) (q (w 0xd3c26e87c90c42 0xd9c27283168c43 0x210431086f1090e 0x134424987cf0dd2) (w 0x183c37286eb11fe 0x13c437a86e70dda 0x117a310c4f909f6 0x5943d047cf8326))) (q (q (w 0x239603981328f43 0x219247fc29705d1 0x5ec22248658606 0x9860bc8260888b) (w 0x76a277c45709dd 0x5dc0ee41db82ee 0xeee18083ba83bb 0xca20d7c175035d)) (q (w 0x5e412f42fd85fa 0x77e0bb81de82f3 0x120a12fc2ff0f3d 0x114c242432988a6) (w 0x121616f88a08907 0x21f23cfc3011125 0x5ec43c487d88ae 0x21ee0bd887a90f3))))) (q (q (q (q (w 0x11ca223c17b088d 0x113c27044738896 0xc9617a832489c3 0x74a1a9c2f706a5) (w 0x112c23a416f82de 0x9760b8825c83a7 0xeb20cfc16d033d 0xbe41d543ad85f2)) (q (w 0x6860b681a08757 0x22c2220c1730881 0x22343b344758116 0x208636d8820911b) (w 0x1f4a12dc17104b5 0x14d4003489387ee 0x14de29b80068a6b 0x142003c533000d))) (q (q (w 0x153405840518a8e 0x14ce2b4817c8163 0x5f22a3c56b02f9 0x15bc0be454d8ada) (w 0x15a62d7830682fb 0x1482183c5b3060d 0x18c42ad45218c5e 0x14631880508ab7)) (q (w 0x154a058c6310161 0x18442a445538c46 0x15562f585548a93 0x155a2a5c5ab0a95) (w 0x18ac2f745578b56 0x15b631585b88ad7 0x15da2a7c62b0a9d 0x18b42a3456f8c56)))) (q (q (q (w 0x15a631685688a8f 0x16c2003c61d000d 0x18242f845778c3a 0x1536304854c8b57) (w 0x1542183c609060d 0x17842df45518bc2 0x16c62f085d08b5f 0x16d229ac5e10a69)) (q (w 0x16742a245b38bc2 0x15d62ce85748a8b 0x14da2c5c59d0b15 0x5d400c45378b3a) (w 0x60e0c1801882eb 0x620bdc17b0031 0x60400c417782ee 0x167634980188303))) (q (q (w 0x622dac6cb0031 0x1b4c00c45b98dae 0x174636d80188b7f 0x622f0c6cf0031) (w 0x340c840198c76 0x460088190801b 0x64200ac0150321 0xbec22041918d82)) (q (w 0xc0c43c44418892 0x17be181887a8bd7 0x5ea223c303088d 0x1d0c0c8417b8606) (w 0x167634f859c8323 0x16e22dac7470b69 0x1d3c2df45b98ea6 0x17463ab85d08b7f)))))) (q (q (q (q (q (w 0x622f0c74b0bc1 0x23a431040198c8e 0x16ca2f8c6eb0dca 0x124a1f8c3f907e2) (w 0x17c426c83f986aa 0x142a304c6210c1e 0xec402d42e185c2 0x182437286eb062e)) (q (w 0x183e16682e48c13 0x1846173853d0969 0x162230ec0731059 0x20441ef45898a6a) (w 0x12a424346218a1a 0x1b941b3836a8c47 0x37430e436b8dd6 0x5340b186950c7a))) (q (q (w 0x10f41f68421063e 0x1b9c304831306d6 0x13f427d84f10dba 0x171c1b9436b8dda) (w 0x187615088fa8c13 0xe14315c83f0969 0x18be29b85f48c5b 0x18c617487b90a1d)) (q (w 0x130425e821308da 0x5400688348c77 0x159c09a46478022 0x171e2e3836e8d27) (w 0xdaa360c073070a 0xb1c400436b89f2 0x109a365c52b09ba 0x1b4e07d86cf874a)))) (q (q (q (w 0x22e236bc8bb07be 0x34c31046db819e 0x1b963d382e48c43 0x1d0e25887af06d9) (w 0x124a3a3c49b113d 0xf44294474b8936 0x1d5e12b88d68e9f 0x12c23dcc0d307bd)) (q (w 0x21e629288358936 0x188243dc03102e9 0x21cc2864621853a 0x228630f889f85ca) (w 0x22c62ee85d50b52 0x151c300c60108e5 0x1f461fd87d08a8f 0x4be18f8073025d))) (q (q (w 0x1edc14484c90a15 0x22c41ef48d78a76 0xa24265850c91d3 0x1bcc28e86de8997) (w 0x109a481c36b1203 0x3ec214490581f6 0x24262748524920f 0x242e1d2834f0849)) (q (w 0x2436174853d096d 0x13ba487c27d0a55 0x2446292852b04fa 0x191e0f886eb0c8d) (w 0x14aa375c0250649 0x22cc488491383e2 0x15a62b48600922b 0x18062608343097d))))) (q (q (q (q (w 0x1bae1b786eb06d9 0x245e1b0835d06d9 0xdb402580230a6d 0x2a41d6491986e2) (w 0x174a48dc3dd07c2 0xf8405483ad1232 0x177c21840a987ba 0x12841fc44318aee)) (q (w 0xdb4025835287f3 0xd940f345df86e2 0x79e23784b1096e 0x247617287f7086d) (w 0x247e29581ed03b5 0x10a2023c0470a5d 0x131c3e4492186b2 0x177c48c85c09247))) (q (q (w 0x249e2b38130924b 0x1252494c4f91201 0x127c43a891f09a2 0x1d0a48fc42506b2) (w 0xe0423785c31102 0x10941a7891f0de2 0x11fc32345c38dda 0x1fac295860109ce)) (q (w 0xe04378849f10ea 0x170c377464786ea 0x1bb418f86df0a3e 0x1b9c42089011252) (w 0xf0c3e445c38dea 0x17543db80a907ba 0x10d42f185e50c66 0xdb221ac31f0702)))) (q (q (q (w 0x22dc1a785f10c8e 0x21d22f8c31f0852 0x177a323c49f0fb2 0x110448b85f30b5e) (w 0x1bc447c8381086a 0x1bbc2f884230c8e 0x1fe426286b10dc6 0xe941ee85d90bf6)) (q (w 0x1b7a21ac6ed063e 0x10d621a85f18a3e 0x1bd2323c74b0961 0x21042e18901086a) (w 0x10ea21ac6e71252 0x170e25886130fea 0x10d621a84fb1201 0x1faa358c7fb0261))) (q (q (w 0x1f121a0c341068e 0x1eec1724347853a 0x10a405e83ba8dbf 0xc4c1aa888f0fb3) (w 0xfb420c88ee8ff7 0x23be27c86ec9083 0x23e621e83931205 0x8ac06980d1033d)) (q (w 0xba41f084610aea 0x16a42ea87a50bea 0x238c314861f0882 0x1bb423782a10a1e) (w 0xb92068c3fb0de2 0x17c4377419f90e6 0xdac47c83410be3 0x1bbe21a86e91202)))))))) (q (q (q (q (q (q (q (w 0x54c32f80d10dc1 0x182c3d040d1829a 0xdc406786330cbe 0x34434a80730f56) (w 0x122427c86ed063e 0x1bbc37884c50dea 0xdac1ca863d06ea 0x17c421a86e91202)) (q (w 0x34621a86e9087a 0x240406884fb0dcd 0x143444084b481a3 0x168c2d287b7107e) (w 0x1e6c1c282a105d2 0x5440a9863d0dc2 0x143c0b388e08be3 0x1754039861f0c7a))) (q (q (w 0x11bc18f8841105a 0xfb42f88695019e 0x1b9c37a86ef0de2 0x34420c865f0812) (w 0x10d4374890106d6 0x207a068c90111de 0x1faa1b5c5df0b76 0x91c260443588f6)) (q (w 0xea406b83e28be3 0x103420283168753 0x107420a8316880b 0xe9448288e6881b) (w 0x107625084bc882b 0x109a250c7d90849 0xd54466463d8216 0x1fc29b85c08cbf)))) (q (q (q (w 0xea41b885df00f2 0x1cc3da43a9863e 0x1ba61a7874a8d2b 0x1bb625382db0a55) (w 0x1072377c84f0fd5 0xdd4260441d909e 0x1bd606681308de3 0x24023a5c4ab0a4d)) (q (w 0xdaa068c0d109e2 0x7bc0ed47a18c66 0x1ee61fb87b88f57 0x12d23ecc909062d) (w 0x1294488482d8bd2 0x17541ee44a5862e 0x1f0e3e184369083 0x21ce113822b0a71))) (q (q (w 0x11c6238819708bd 0x109a470c0dd0269 0x22cc18b48e38176 0x17b2477c49f0682) (w 0xc4c20f48f98f66 0x11dc45f4901861e 0x24161fa843a9207 0x18f2484c3b3084d)) (q (w 0x127421d463d8772 0xc4c2548910893b 0x1ae035852e923f 0x12da137c26f0a15) (w 0x24a61c587e10bd2 0x14a243cc4dd10f1 0x139c293492b89ce 0x149428b84bc925b))))) (q (q (q (q (w 0x20b43f044a98952 0x20fc45a45178716 0x22d6220845c905b 0x2472497c2a10e15) (w 0x14da48ec4010542 0x14ca498c103020a 0x18fa10dc2150436 0x21c10749338706)) (q (w 0x24de11e820c926b 0x14a249cc2310419 0x2f4212493b84e6 0x33c414493d8852) (w 0x24fe11e820e9053 0x14124a0c3cf084d 0xdba222c44509b6 0x11bc31849439046))) (q (q (w 0x1f5423046318446 0x251623787d58a1e 0x251e0f881f30a55 0x24ce36e80891265) (w 0x252626983d109dd 0x1866134861909c1 0xde41b6835f0961 0x1e9430585fd0b92)) (q (w 0x614118883886f3 0x160e2c182009297 0xba24a6c3670739 0x1edc2854805900a) (w 0x78c428494f8c1a 0x5dc0ba821083c7 0x201614b880492a3 0x124a4a9c2cd05cd)))) (q (q (q (w 0x19023d5c4990f56 0x95c1434955844a 0x23fe11188fe92af 0xa1a2bcc57903f9) (w 0x4fa4acc59f0ffe 0x10a24adc10f0172 0xdd425a495d8212 0xc5c1d8842692bf)) (q (w 0x1d3e3a7842692c3 0x9824b1c069027d 0x184428496584e6 0xe14479405f80be) (w 0x23ce320869900c3 0x18e2424c2231091 0xdc24b3c0750106 0xe1425b4969863e))) (q (q (w 0x170e1c085c292d7 0x10ea4b6c3850c95 0x25be1c089439286 0xf7a4b8c31f1051) (w 0x404345497381ba 0xd6a4bac71f0d56 0xe041b7497781ba 0x11724bdc5cb12f3)) (q (w 0x8e439b44cd899a 0x342dc497d8caa 0x1aea4bfc7810022 0x260638c8011001a) (w 0x340bb81750411 0x21ea4c1c1910022 0x14e106820900a6 0x260a43dc0151301)))))) (q (q (q (q (q (w 0xc7c3534981802a 0x34008859c9307 0x167635280150d4a 0x1afa352c3850c71) (w 0x1cbc0068011002a 0x75404681768d7f 0x7561188209041e 0x1ca2397c7c30a19)) (q (w 0x8223e1c731063e 0x10ea4c2c1c5037e 0xc7c42048239046 0x2626255894a930f) (w 0x262e0eb84a70929 0xe724c6c3810875 0xe143e2498f8626 0x264e24f84be9323))) (q (q (w 0x234044808b0031 0x265e1db8426932b 0x14a24ccc31f1181 0x13e4222499b84f2) (w 0x26762008516888b 0x81a4cfc1a51269 0x8d44d0c1a5010e 0x26964ac82e29347)) (q (w 0xe3e1c78395062d 0x269e11b82310b39 0x4361ac810d0851 0x7e19b801f0079) (w 0xe8a01ec311131d 0x77219bc3a1061e 0x26141d0c20f00aa 0x6fe0e281bf030a)))) (q (q (q (w 0x88c1d1c46f0965 0x127c4878874931f 0x26a628e86ac921f 0x149a4d5c84f0879) (w 0x12e429249ad893e 0xe5e1cb83168973 0x18824d7c2d90a51 0xe43a0462187f6)) (q (w 0xfec33140398076 0xfec330403b8e46 0xfec33647418e16 0xfdc3ba49b187ea) (w 0x19aa4d9c9b10cf2 0xe7a4dac7590802 0x10f44dbc3110626 0x43c08881749373))) (q (q (w 0x26cc4da876682eb 0x19dc1fb87729367 0x8bc16a82f29377 0x15602a8208937b) (w 0x15a4dfc3750879 0x154107405783b2 0x270627c86ac80ab 0x70e0e381c3041d)) (q (w 0x125a4e1c3810e0d 0x20c09a49c58396 0x272616e852a938f 0x17ba2f5c4510bd5) (w 0x114422345ef88a2 0x26c64d889b4888f 0x186200fc1b7003d 0x6344c441b78992))))) (q (q (q (q (w 0x24e60eb89388c33 0x23d202dc57f00b5 0x6344a548f587ee 0x21ee38c887a9297) (w 0x2626004800b0225 0x26d615182d305e5 0x1740f7c1ef03b9 0x1e9423049cb8922)) (q (w 0x82402a81ee939b 0x260415182f283df 0x27460c9820e939f 0x27324e9c5f50881) (w 0x115425f49cd88da 0x26404749d588a6 0x154047820e93af 0xa3c27e896493b3))) (q (q (w 0x2764017c00b005e 0xc7c1c0837092cb 0x124c02e81da93b3 0xbac293405d892a) (w 0x1e2c237879885d7 0x276e00a89508a4f 0x3400880150ba1 0x90c44a47858f0a)) (q (w 0x2776255852a912b 0x5ea031c06303ed 0x11440068011002a 0x7de1c2865482f7) (w 0x146421e83430905 0x1d063a086fe88a3 0x14da4efc46f0a15 0x8424f0c0ff01fa)))) (q (q (q (w 0xe2c3e349e3810e 0x279e3fa898c93cb 0x118a352c6a5096d 0xc7c05449e9863e) (w 0x4400a865c8153 0x1976337800d0cde 0x54008800d0bc1 0x340bb466f8ef6)) (q (w 0x694104477b802a 0x21ec28f866e93d7 0x21bc28d866e93db 0x44006897f02ee) (w 0x13ac0bd8191002a 0x2244294845709c6 0x21ea22bc2f3047e 0x13c44bf866f8a3a))) (q (q (w 0x224622b82d505a6 0xb54448880b0029 0x1c8222bc45705a6 0x1bda448c51f0a36) (w 0x147438e49ef8a3e 0x264c448c8910f22 0x115c23e84f10486 0x11f61c8831688af)) (q (w 0xaac24f84ab13d9 0x12fa155c457055e 0x145428982ab05d6 0x77c03142ab88ae) (w 0x147428d871c80c7 0x1c6c28e878a83bf 0x115e28e870885d7 0x33433545158dee))))))) (q (q (q (q (q (q (w 0x3436349f181ba 0x832363c011002a 0x27ce004803103ba 0x198c34c80cf0e25) (w 0x198406786fe93eb 0x4400c49f793e2 0x1b1e3b586c68033 0x4400a800d0b69)) (q (w 0x544bf45b58eee 0x1c4c06e86f68ed7 0x1f323bbc4fb09fa 0x1bd24bfc8cf0106) (w 0x40437a47bf8f7e 0x15e62bc82e293f3 0xb924fdc22305cd 0x95414649fd852e))) (q (q (w 0x20da500c0a713ff 0x162c30d48378106 0x228c3cd87348b17 0x1e6e04489368c37) (w 0x1d5a2f8c49f0be1 0x83a3abc6ff13ee 0xe043b148a3834a 0x280e15082e4926f)) (q (w 0x237a502c1e70871 0xa4c29c48df87fe 0x20b42d24a078536 0x28260ec820c905b) (w 0x25aa3f9c08d0fe5 0x57c3414a0b845a 0x64c1034a0d8202 0x1d644d989e4840f)))) (q (q (q (w 0x28462788818941f 0x27dc14b880313f9 0x14ba401c6ff0cd6 0xb6c3624a1381b6) (w 0x28441724a1585b2 0x11dc4c94a178e52 0xffc1b284309433 0x10e43f084b5078e)) (q (w 0x20fc3fa838b0ece 0x16942d3876309e2 0xb1c50a82e7046e 0x84c08a875b0e76) (w 0x8dc49586c49437 0x11ac25a4a1d8462 0xba2235c5a5107e 0x28461c5846b1422))) (q (q (w 0x84c50d8a1d0ec6 0x13744294a1f8e52 0x12fc3b3881910a7 0x1d82510c6b30a4a) (w 0x289624f8a238a3e 0x10c2513c7131442 0x10e41b28335078e 0xe2c3f084b5096e)) (q (w 0x1fd45138763045a 0x16942d387b7107e 0x1cec1638a170b46 0xcd639481150eb6) (w 0x1c4c1b2ca250a55 0x5543248a1f066a 0x2842512c1590eb2 0xcd45128763045a))))) (q (q (q (q (w 0x5543ac8649143e 0x213219ac72902b2 0x18b43244a1188de 0x1b1417482350b4a) (w 0x139c24d81f31032 0x84c294852b09c6 0x18b650e87630e52 0x20fc1c08a110961)) (q (w 0x1d9c40c82e50b4a 0x288a508c729098a 0x13144264a1d894e 0x189441f88da943f) (w 0x126c50f846f0a16 0x243c51146258eb2 0x3e41f6898c943f 0x15743fa88cb0192))) (q (q (w 0xb9c3ac859f0b4e 0x1d8c12781630136 0x61c13b827b143e 0x1ca416681f105ba) (w 0x84c38986a10d06 0x8d447286488137 0x14ac27381f30d8a 0x167c2ae86a10a52)) (q (w 0x1ca4166809b05ce 0x1a8419a86830202 0x288a04dc2130e26 0x289638981f390ea) (w 0xb7426080991111 0x5ac51284e70a46 0x148c42784c082d7 0x1cf45128a2789ca)))) (q (q (q (w 0x28420b5c16b0eba 0xb34292849b09e2 0x1d8c39487130d06 0xe04502875e9423) (w 0x1d8441f87f50886 0xffc1fe85a50b4e 0x200417281ed0a3e 0x148c3b3881905ba)) (q (w 0x1cec26e84e309ce 0x1c4c34182cd0eb6 0x1d6450887590e52 0xcd404d816b0ec6) (w 0x167c2ae88e48887 0x192411682e7140b 0x5ac3b1844302c6 0x1a0c16681010136))) (q (q (w 0x1c4c3508729066a 0x1d9c40c86248137 0x14a429584dd09c6 0x285a0b5c3650ec6) (w 0x1924472855d0b3e 0xb3404d816b02c6 0xcd434181010e52 0xb7204dc7130d42)) (q (w 0x1574099416b921e 0x8d450d8648866b 0x1d9a221c759142a 0x14a426e84e310aa) (w 0x220425944438886 0x4c2312c46f0a16 0x200c508c55d0582 0x1a844fb82e50b3e)))))) (q (q (q (q (q (w 0x200e37f866b052e 0x4c42b082b90cd1 0xa5c40182bd0cd3 0x19ac35089f70dfe) (w 0x26e38987290136 0x1d92401c3650ec5 0x285e3898a158a3a 0x26e389809b1429)) (q (w 0x26a50dc4f11429 0x110c3ac4a298282 0xb942d187b7028e 0x1d8a221c66b052e) (w 0x134c287887508de 0x109c42688591366 0x147c3b0810909e2 0x168c3db81470eca))) (q (q (w 0x28a4335829705ca 0x1ca437f871304ae 0x110c04d42578136 0x285439486ff1452) (w 0x1fcc10744438e26 0x147c3b084750c7a 0x1bfc38982870326 0x167c3ff8443142a)) (q (w 0x28a4335829705ca 0x1ca437f871304ae 0x127c49b42578136 0x26cc3e3851f0ec2) (w 0x138c3b381470eb2 0x1c4c294852b09ba 0x11d626e88748887 0x19ac14b84431429)))) (q (q (q (w 0xb1c04d86ff1452 0x95e389872904ae 0x61c13e81f3049d 0x1c4c12b81f105ba) (w 0x1d9c1d18763047a 0x1494278875f0936 0xb9c2d2883f09f2 0x1ca43898683059a)) (q (w 0x95c16e827d0426 0x1c4c28e876503e2 0x1c4c28e87650c5a 0x12dc237885883e7) (w 0x8b417385a5107e 0xb72221c2cd0716 0x1d8c2788619143e 0x131427c875f0886))) (q (q (w 0x1ca438982570d06 0x524324814d0eb2 0x110e3898a150136 0x27cc16e8187035d) (w 0x288424f81f503de 0x21620f7c1f304ae 0x13143ac83810f8a 0x18b6278876683e7)) (q (w 0x544324822d0c4a 0x1d7c0f7876303e6 0x168c3db809b09f2 0xa5c17285a5107e) (w 0xb3437f84430cd6 0x1ca438982570d06 0x200a04dc713142a 0x168c3db850b08de))))) (q (q (q (q (w 0x138c3b3881905ca 0x13e4294875f09ba 0x1c4c12b8683059a 0x1c4c50a809b0e52) (w 0x7be27185288137 0x28520f9c51d10ad 0x1b14169852909ce 0x19aa12bc22f0466)) (q (w 0x1c4a221c29d02ca 0x6fa12bc09b04ae 0x283a0dfc1c91326 0x7260df87631106) (w 0x62c324899b0d8a 0x55c179815b0522 0x62e04d876705ae 0x1896169899b05e5))) (q (q (w 0x70c1b3809910d1 0x252445f84c1084a 0xb543628a250a46 0x207c03586488fe7) (w 0x10bc21683ff02c2 0x10ec06a89f701b6 0x1fd409881330872 0x1cec30a86130ace)) (q (w 0x1d6437f86c30eb6 0x584360864880d7 0x127421289b3069e 0x126c29284dd1292) (w 0xe04237806b0962 0x404312851d109a 0x1fcc3b187670eb2 0x95c0c586830c4a)))) (q (q (q (w 0x1b12035c7130136 0x26cc3df40db943a 0x137406d82ad0cd6 0x1d9c37f85290a56) (w 0x62c34181010c4a 0x26c17982910e26 0x1f1a035c25700d6 0x289426e85230de2)) (q (w 0x1d640a5888d1366 0x36e37f809b0ece 0x26440c5c51d1099 0x52c44686490cd6) (w 0x1bfc3ac8767029e 0xe043e246138ec6 0x1c4c06d86128de3 0x26c12b806b0d42))) (q (q (w 0x19240e482b481b7 0xbcc0a7814b111a 0x1ac350862501b6 0x95c3b3809b0dfe) (w 0x289c43a81dc80d7 0x20d206dc20900aa 0x137421e852506ea 0x143c28581c987da)) (q (w 0x64c06d876308de 0x14ec41f875f0516 0x15842b184f90f6e 0x1d743ab86f50eca) (w 0x27dc38981010e7a 0x19ac14e82d70d06 0x1ac12b82d502ca 0x1a8437f87670136))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c26e89de81b7 0x6fc3db85290ebe 0x1d9415a856109f2 0xbcc3ab86250dea) (w 0x19ac37f87670886 0x57c341810102ca 0x1ac04d825701b6 0x1ac0a987130d42)) (q (w 0x1ae38981f30136 0x110204dc2d50d89 0xa4101846303a2 0x15ac2a780e10046) (w 0x255c12982550436 0x36e0cd82870516 0x117c231832f03a5 0x11040dc845e837f))) (q (q (w 0x14dc29785f50a66 0x7f4101807700fa 0x35450941d18336 0x7ce220845e83a7) (w 0x73c0cc81951029 0x274c238421b839a 0x95e12a88150a6e 0xafc0e8821503f9)) (q (w 0x1e943f1825304aa 0x14742cf87c10ffe 0x7460cd82e50a3e 0x36c3b1847510a9) (w 0x1e943db81fd0446 0x167c2d187c10ffe 0x74428f87610336 0x1d6c36187590e76)))) (q (q (q (w 0x1ffc15f87e281b7 0x2064172859f01b6 0x1bfc0cd87290ece 0x7464c9876281b7) (w 0x1ac3738a1b01b5 0x62c38940db8e26 0x9343f140db81b6 0x1f8a0c5c19b131e)) (q (w 0x62c426424d8b22 0x14ac24d849f0ec6 0x147c28e82b90ec2 0x1ac37386ff0ece) (w 0x1ca438980db058e 0x14a427187648317 0x36c163818b0a3a 0x52c35040db8e26))) (q (q (w 0x11b423781d08317 0xa410084610426 0x4fc35041d18046 0x1a407d80c90256) (w 0x26e169809a856b 0x11f2221c4b30ec5 0x127c260860111fa 0x86410b87630c92)) (q (w 0x866109873d0eba 0x11c6350814f0c91 0x20e2036c07700da 0x6c410f8763093e) (w 0x84c10c806d102a 0x1cec10181fd0046 0x1164361875d0eb6 0x90c4c940778336))))) (q (q (q (q (w 0x6c6236846f0ec6 0x118422080290c5d 0x127c496421f88be 0x6c43b1809b0d8a) (w 0x185c27041b188de 0x11041fe85ab08fb 0x12ce22f850b0a1e 0x6c43b1823f1325)) (q (w 0x12ca0d8c46d08de 0xa2a271c7b70bf2 0x12ca03bc19b00ee 0x164c3ff85fb0c3e) (w 0x1d9c271857d00ee 0x94c0cd87650ec2 0x138e44686a080ef 0x1b410c881500fa))) (q (q (w 0x1d6c39d820303fa 0x153e3b3829b0d86 0x14d4036813709c5 0x118422085f30646) (w 0x16042fc853f08be 0x1b0c39d854f0afa 0xa1416082550336 0x1d940d882bf00ee)) (q (w 0x36c28f851d0ec2 0x1c4c03586e70eb2 0x11c203bc6ff0ece 0x80c012893100ea) (w 0x11c6361873b058a 0x87c06ac0d50315 0x1bfc0cd86c30e76 0x14d20c5c06b0dce)))) (q (q (q (w 0xb0c0c583230162 0x16c41d58471039e 0xff413885f30bea 0x143c25984411366) (w 0x187c22f84610a16 0x1ffc20785fb0b32 0x1cec14385930b1e 0x1bfc0cd87590d86)) (q (w 0x1d940d8806b0dce 0x1c4c28f87610a3a 0x2c603b80db0ece 0x150414682b50589) (w 0x110422f85ff0b2e 0x7f410c8a070bea 0x1d84361875b0406 0x3820c5c19b0eca))) (q (q (w 0x87c2f981050aa2 0x118450080290882 0x17e4162828d08be 0x15ec2be85990a76) (w 0x66c361873b0316 0x74c2714029853a 0x117c2ff8597051a 0x281c29985f50882)) (q (w 0xa6c01481cf039a 0x6c403b80b10526 0x1b0c3ad873b0336 0x36c03586e70dfe) (w 0x1d9428f87610ece 0x147442687130a3a 0xa63898a1b0e26 0x1de0f281cd03f9)))))) (q (q (q (q (q (w 0x131424481b103e5 0x182c1b284428163 0x7940f480770f82 0x9bc2594077858e) (w 0x164c3ff85fb0c3e 0x8c29a40e1850e 0x80c146806d01aa 0x2c42ff88170b2e)) (q (w 0x281c335817d0bea 0x38414e82930536 0x1cec0cd81b100ee 0x1d8437f86c30eb6) (w 0x1ac373884d0eca 0xaec15c80db0eb2 0x1c4c28e851f0052 0x1c4c28e87650c5a))) (q (q (w 0xa624f84c08047 0x8843b186490732 0xa2a036c2130446 0x1ffc3d2825703a2) (w 0x167c0e781cd0f82 0x1d8403682e30af2 0x66c361875b0e76 0x2c64fb86a080ef)) (q (w 0x127c01488fd109d 0x26c49686c481ab 0x127c06a823f0486 0x14ca04dc73d0eba) (w 0x13e43af40d583a6 0x14743b2807701b7 0x66c06d40778a3e 0x1d9403586e70dfe)))) (q (q (q (w 0x269206dc7130a3a 0x147c3b0806d00ee 0xae415d824c80ef 0x1d9c40c80db00ee) (w 0x1d84394806d0dfe 0x1b9c01187130a3e 0x1c4c28e885700d6 0x27e43ef81fe80db)) (q (w 0x19ac3418071044a 0x59c0b2815f0c92 0x1ac37386ff057e 0x14743b2809b0ec6) (w 0x8c036851f0ec2 0x1c409640778e26 0x59c0b286490cd6 0x1ac37386ff00ee))) (q (q (w 0x8c0368a0d0ece 0x54c350406b8e26 0x13c4011806d00d6 0x8e389851d0eca) (w 0x216a035c391072d 0xa04389806d8a3a 0xfe43ec40778046 0x36e51187128137)) (q (w 0xe8a070c47f062d 0xb92096c46f05c2 0xa6433e418b8532 0x7362c4825c8363) (w 0x21aa0e7c07311c1 0x1f3421d41d18442 0x7ce467879683d3 0x1e0038559020d))))) (q (q (q (q (w 0x41e09a87df0405 0xf8a101c7a70265 0x34210cc2f505f2 0x2ac0e6421f841e) (w 0x8a417440ab82e2 0x204c47341cd852a 0xc7c431424d81ba 0x9be11a88a284af)) (q (w 0x9c603c807f000d 0xc6c1f9837d1181 0xb861fa8436856b 0xc6e1c183810ca5) (w 0x21fa1b2c58d0511 0x19821c8c29701a6 0x19921cbc85f125e 0x196a1d5c85f114e))) (q (q (w 0x110e1ed89f701a6 0x83a238c0cf138d 0x1dea23fc2350346 0x3e2259c1910022) (w 0x20b417344e38562 0x1e043b5454f8446 0x156603a86548aa3 0x15ae32b82990c7d)) (q (w 0x125a2bcc62b0ac5 0xe0439a457b86b2 0x160603a86428afb 0x162646785e911b5) (w 0xf5e05983d7018d 0x1636217842d0b6d 0x7fa2c7c51b0ec1 0x127c3ca45918576)))) (q (q (q (w 0x166616d89dc8b27 0x21742cf82c30669 0x103c2c8433585ce 0xaf409945918ac6) (w 0xcd22c8c0830b22 0x142219ac5910106 0x62227c44f0896 0x2a200cc00d002a)) (q (w 0x143a054c6330baa 0x1a3a2c8c29907ea 0xb6443d41b18362 0x542df45ab85b6) (w 0x1eaa00ac011001a 0x17a6181801305fe 0x12ca309c51d0e19 0x25a435344b383d6))) (q (q (w 0x163e2c787648c2f 0x4ca312c2d513b9 0x277c391462b8202 0x5ea316c71b0e3e) (w 0x1e4a317c2d505a6 0x1a62324c7230a3e 0x1a82329c6a90a3e 0x159c31981330c2e)) (q (w 0x194230bc5ed0bc6 0x1c12328c6410a3e 0x1c52335c6f70a3e 0x1a62341c76f0a3e) (w 0x255438f46c38106 0x1b9e112896a8d8b 0x1bfe0e5849b0fb5 0x40410087df026d))))))) (q (q (q (q (q (q (w 0xd640bf41378106 0x127c481473d85fe 0x563be80148eaf 0x1d6e23883810f95) (w 0x1c7a3aec51f0cc5 0x404463476b8a3e 0x19d433180830702 0x14743ca477b8cb2)) (q (w 0x1dec3ad877d8e3e 0x1dee18f87888eb7 0x20c1c086170875 0x1e9e4d486988c2f) (w 0x24a23d5c4010e45 0x147c39947bf88de 0x193400c47338e1a 0x1eae3d586628033))) (q (q (w 0x19da001c0030759 0x1f6e33187cd8a3a 0x1f7e4b3831b03d1 0x1b5a3b5c76b0f1d) (w 0x18a430f85670baa 0x33c29484dd115e 0x1e3e24f805c8daf 0x1fce280862510ca)) (q (w 0x1fcc3ef815b0eb5 0xfdc07881f91122 0x1e1a3adc4fd019e 0x1e523efc71b0a3e) (w 0xe0c32a48038702 0x20b6041896e9033 0x1d9e28184f70ecd 0x7a6041838103d1)))) (q (q (q (w 0x1d9a41ac3d1084d 0x13743a548578802 0x18943c788908e97 0x218e0fc84fd0bde) (w 0xb5616a84a70a55 0x1e62337c66f0aa1 0x1ba42e1486b8a3a 0x1d8c2c7846f105a)) (q (w 0x219428187670ebe 0x218c3ad88570a02 0xe04355458f89fa 0x1a6427e89a88eb7) (w 0x12da2c7c58f0ecf 0x215e237838b044a 0x55c33184fd0f99 0x147c344458f8b1e))) (q (q (w 0x1e2c04189d88f9b 0x1b0c4ec48638f2a 0x218c28e871f0e36 0x21ae435872290c7) (w 0x185a446c4fd09ee 0x1a343b2810107ea 0x218a30bc51d0f2a 0x1c4c1c083f51046)) (q (w 0x1fcc28186170e3e 0x1404446858f03f2 0x1d9c27e889109fa 0x185e3f281fe8b1f) (w 0x1d9e33183f70e25 0x186a1ebc27f07ad 0xa04221461b83f2 0x107618a841c8887))))) (q (q (q (q (w 0x20e2017c031005d 0xf3c4dc47e593aa 0x86e0b8821a9073 0x10720b8c1711029) (w 0xe0c1b7441d8616 0x3ac0748176902b 0x190411287be81d3 0x3ae38f871b0e46)) (q (w 0x1e543cc88570f15 0x179c28e883f0caa 0x1404075831b0876 0x53c44881f90fe6) (w 0x10cc2c7814b1366 0xa94151866e81d7 0x13f427b80ea8b1f 0x147438a40eb8a06))) (q (q (w 0x54c42bc7730bcf 0x223624f852a90c7 0x1dba431c0eb10c5 0x13f4431476f8a3e) (w 0x18d61fd863490c7 0x1e9a453c51d0d31 0x215a431c4fd10c6 0x26e427740eb81d6)) (q (w 0x190243ec52910fa 0x24be32a88bf8a3a 0x1c7c38d892307bd 0x248e28e803b0e46) (w 0x248c3ca85270dcd 0x158c3db85d7107e 0x1b9e06781350ac2 0x1b9a491c51d0cc5)))) (q (q (q (w 0x285c49787db00e2 0x59c0b287f30a02 0x218c0fc889101d6 0x1b9e3ae867281d7) (w 0x3ae27b84fd01d5 0x1c4a3aec7f912d1 0xe144b447f38076 0x86610c873a90c7)) (q (w 0x24c63b083fb0ce5 0x1f22097c101025d 0xa3a3dec3a30f7a 0xfd438a40e581ca) (w 0xfec33847138e26 0x4f414749378ebe 0x259441d413d841e 0x255e4c089558346))) (q (q (w 0x342414c0731051 0x1c430b40eb81d6 0x263e080806092cb 0x273a075c50301d5) (w 0x225644a823b0c32 0x1c8c38f87bf0e35 0x1e5429389288f7f 0x20523dfc7bf0a3a)) (q (w 0x98405f842b069e 0x20ec09e80690276 0xbcc169866f0346 0x178c31987bf0426) (w 0x26f418d843b125e 0x54c0a7814b1366 0x13f40a9885701d6 0x1b1c4c8864c827b)))))) (q (q (q (q (q (w 0x543c289810b6a 0x3ac44882d50cba 0xa9415382a30522 0x4f4178814f02a6) (w 0xe84104401589fa 0x25c209ec2330346 0x9863ed883b00d2 0xbaa151c51d0e35)) (q (w 0x1e9c3378a1704c2 0x8e417982d31366 0x5444882d502d2 0x1efc42b416981d6) (w 0xb5c1798213125e 0x163c4d9816902b6 0x19ba0b4c89105aa 0x84c17982d312aa))) (q (q (w 0x98649782d50f7e 0x215a1d0c51d0e3d 0xa9c00a80eb04c2 0x5a6448816902c2) (w 0x1c4a130c51d0e45 0x215c43583f5142a 0x1ef20b4c169054f 0x14a426e852b0936)) (q (w 0x255a215c21305de 0x163e38c82f305a6 0x16d614882ed0dad 0x147438d842b0b1d) (w 0x4bc346442b82ce 0x16d4215878b0e42 0x5943ed815f019e 0x1df43d38167125e)))) (q (q (q (w 0x54075886b142e 0x560b4889105aa 0x1f6c43583fb142d 0x560b48165002a) (w 0x52097c7130e45 0x147c498401589fa 0x520b4c7f30c92 0x54c04740158a06)) (q (w 0x180404c8367073a 0xbc24f80290926 0x68c41d813d00aa 0x260444a8865054a) (w 0x18644ea89b509fa 0x140400a80eb0476 0xbe0428a08802b 0x1cda02ac9e70b4d))) (q (q (w 0x261c2f140858a3a 0x147427e879481d7 0x21cc2c6413d8e3e 0x13f43c541a3919e) (w 0x2342152c71b0a3a 0x13f4448439d83b2 0x170c37488d28857 0x13f44328381063e)) (q (w 0x11bc03b83f50856 0xa9609e8503054a 0xa9615284fd10d5 0x27722c7c623062d) (w 0x16d63c7886f03da 0x1e3a251c4a31295 0x3e2311c86f03da 0x9d449d464d880e))))) (q (q (q (q (w 0x21d4487894884eb 0xcf419f80f88cbb 0x224432e8426867b 0x5fc4f6433f854a) (w 0x13f419f41818302 0x197613b82dc867f 0x243c295810b05b9 0x124c4a582ff02ee)) (q (w 0x127c43785b500b2 0xa9400a88651122 0x1c3219fc4fd067e 0xd5c2124085810a) (w 0x1b1e087890886af 0x114e22984550979 0x10921abc35700b5 0x184222ac05b06b2))) (q (q (w 0xf9444744bd8936 0x8b448646d79156 0x2c622180b08e27 0x223a221c3290699) (w 0x202c25288ab076a 0x16a430747858806 0x20ee08889208f7f 0x3d407b80c10071)) (q (w 0xb8e29e82e28073 0x1be2062c0b50189 0xa5c34a453d8756 0x198c320822d019a) (w 0x57c0ac815d0e1a 0x223e11e86428d2b 0x22564fe80cd0f51 0xb92468c49f0c01)))) (q (q (q (w 0xe144864909872e 0x248630a896a921b 0x21ea494c1ad1269 0x228a498c241048a) (w 0x3344e348a3846e 0x1e240cd8706926b 0x202640489c69277 0x1ed24a4c22d1219)) (q (w 0x20223dac073045a 0x1b924a5c0cd053a 0x1a410346e58542 0xba409a828b0426) (w 0x81e2d485670b2e 0x1a5a254c4a9082d 0xf8a058c9f70162 0xac1a6480d901a))) (q (q (w 0xc40d7402b8066 0x1cc46a89688063 0x1d943ca878b03ee 0x4d21a6c6ad0caa) (w 0x8b43f748d580e6 0x80c4a9495580e6 0x209c4bc42038202 0x25a640c843a92af)) (q (w 0xf2e1e580a10b59 0x13401381b503c5 0x4cc10081ff014e 0x9ac2b38817026a) (w 0x9c026853683c7 0x4cc10081ff014e 0x20c2ae87c1138e 0xba40f182e6804f)))))))) (q (q (q (q (q (q (q (w 0x284098404d8b52 0x2572050c0cb01ea 0x1e2a053c89106b2 0xaa42a840cb89e6) (w 0x86c10041e3855a 0x22ec372873684d7 0x1e643b282c705ae 0x104420185290cee)) (q (w 0x216a201c3d50826 0x16b645d8411819a 0xdc43081ad0f15 0x19dc203803f0eca) (w 0xc642b386330b5a 0x234c2f685e30192 0x1a4068843b11b2 0x1dcc4b7882d0702))) (q (q (w 0x1e5436086550806 0x22442dc86ad10ea 0x42c1a780fb0212 0x1d4c3c08425084e) (w 0xf3c1ea831307da 0x49c0a18064879f 0x2d41f283ba8807 0x280a2d6c6ed0806)) (q (w 0x19dc3b9879900aa 0x1e0420388ab080a 0x25ba372c3ed0ea6 0x2e40a3877312c6) (w 0xb5c39b86e50776 0x23bc3ca85ad058e 0x4241a78355084e 0x1d4c3c0889112ba)))) (q (q (q (w 0x25ca2d6c3cf07da 0x1e2c2808709082a 0x178c18f85670baa 0xe0421d88d30bda) (w 0x22441aa88ef0f2a 0xd3c1f687530f02 0x1dcc3b285ad0d5a 0x23142548798882b)) (q (w 0x167c1b781f70f2a 0x158c2ae87b70ff2 0x1e0403988d50ac2 0x33c32a83ed0ea6) (w 0x167c0cf88ae8953 0xa842b0855d0f6e 0x1cdc2548676833f 0x10540ae815f02b2))) (q (q (w 0xd3c2d686ad0eca 0x97e1e7878104be 0x22ac20583691229 0x109a20ac7530f02) (w 0x12a609880fb07ca 0x15743db859f113d 0x167c450482d8ac2 0x20b420884a8913f)) (q (w 0x16b435683ed0542 0x101c33b879907b6 0x1d4c3c0891506d2 0x1241e544a984be) (w 0x4c407a80f7003a 0xd842b385570fce 0x14343e3872f0c52 0x1c2426e829d019a))))) (q (q (q (q (w 0x1cdc16b80150a52 0x101c19586770952 0x1e6448a8369062e 0x1d443bf87530f02) (w 0x1ab41e783ed0daa 0x97c20a87730b5a 0x10141aa889086d3 0x97c3a9878106d2)) (q (w 0xda602a87dc84bf 0x97c21283e50941 0x434448425f879e 0x1404384425f84be) (w 0xdb437484b48797 0x167c2d28633107e 0x19540fb822d12a6 0xebc4668316879f))) (q (q (w 0x10163c08753084a 0x1b94203c43d0ee5 0x13a424344158f3a 0x10543ca8875093e) (w 0xc5c1a7836d06ea 0x2244432840506aa 0x1f9220ac7530f02 0x7c424a84bf08ce)) (q (w 0x14ac16e81ed030a 0x21d424f890f09d2 0x16a40a4890888cf 0x26242e5850309ea) (w 0x219417e8415079e 0x20c4233879509fe 0x109c39083190d1a 0x1e0418b83af1122)))) (q (q (q (w 0x14921e7c2df0ea6 0x8d4248855109da 0x1954379820f0422 0xcc01a80730106) (w 0x42c35685b90c12 0x109418c86ed0212 0x224422a842701f6 0x1d4c3c08317075e)) (q (w 0x206420088d28067 0x52c3b98677029e 0xd3c019898902a6 0xf6c42c8319084a) (w 0xcc1e7403585fa 0xd439b8425069e 0xdd41c084068067 0x72c4838616806b))) (q (q (w 0xd3c2458791092e 0xb0c29043cf8936 0x9c0ff8133091a 0x185430588170ace) (w 0x1b543a883cf096a 0xe04412402786de 0x13842c5825c8587 0x101e0a886ac879f)) (q (w 0xdba20ac2250f45 0x1f3c14744558f5e 0x107423b858e88cf 0xe361878313071a) (w 0x1b82070c0e10ddd 0x9dc294441d911e 0x12364ad83ba8917 0x3ec1b6882711cd)))))) (q (q (q (q (q (w 0x12a62128427069e 0x46008800d13b5 0x84406844e19272 0x136c2f784448b17) (w 0xe5e1cb853c888b 0x2392245c4eb0915 0x171a29ec36f104e 0x1094213834f01f6)) (q (w 0xf8c48583728b1f 0x15842b185d70ff2 0x26a2d6c8e101ba 0xd3c1b9409b893e) (w 0x10f41ba836e8c13 0x12e428c46178ff2 0x13ac21e852904ee 0x1b1e36383168973))) (q (q (w 0x9ec0c183b307b1 0xf6643c850a8307 0xf7a194c1c70651 0x822370c3fb019e) (w 0x52234c4bb08d2 0xc410444bb89ee 0xe2c21c4031841a 0x1ba62f584948dcb)) (q (w 0x4b626e849b0259 0x16320dcc1b90a8d 0x1cc29e45458a8a 0x1c2c43687028a7b) (w 0x167c30f88c48a8f 0xf0c263891a8ddf 0x115a3c8c5d307ba 0xe5c307445789f2)))) (q (q (q (w 0x222c0d747a3829a 0x13e438147cf8422 0x151a412c709063e 0x13e42788741072e) (w 0x14743db870909f6 0x1bdc11689530b46 0x243c4e445478df2 0x151c383849f104f)) (q (w 0x534335867d110e 0x151e0a981510c7e 0x234045810f0d6d 0x147437b46b78a8e) (w 0xdcc42383dc905b 0x1d042cf86330baa 0x147438484f10f46 0x1be40a68703063e))) (q (q (w 0x1a422b802302a6 0x115c1ed806c88af 0x19f42a386b70dee 0x127c488406d828e) (w 0x206c460870088af 0xc7c03684fb09e2 0x216c38484f90e06 0x8f40144547905a)) (q (w 0xe0c1c0863f0e0e 0x1c04335854706ea 0x64c4e6454780da 0x1be410784c30dde) (w 0x5240a7823d0cc2 0xe0c1c0863f0e0e 0x1c040fc83751266 0x13ec278881b0e16))))) (q (q (q (q (w 0x13e4381831f00da 0x1ade416885b0e12 0xf7418283a71249 0x147c31985d50152) (w 0xe9e18f843b0bc6 0x206c37b85470d6e 0x13ec27c84f10e06 0x1c04416870910b6)) (q (w 0x1b635a86fb00da 0xe1e1c38389103d 0x1e121c4c5f31169 0x1ea417245478812) (w 0x1c8c14c870c8d6f 0x1c2447086ac8ddf 0x61425587e48e83 0xf8c1df83ac8f0b))) (q (q (w 0xaec30347a387c2 0x1ea62d4881705ce 0x4c2423c9030c5d 0xb2414a807901aa) (w 0xba41b782bd0596 0x16a42b3863305ce 0x35625a86150c16 0x195214ac2230669)) (q (w 0x12d2164c07302b6 0xf6c20842cb88aa 0xc5c45b88908823 0xf7a22ac7810ea6) (w 0x26ec067881d903a 0x185c2b1486d8cee 0x56433b80cf11aa 0x185e12f865500e6)))) (q (q (q (w 0xf4444888751179 0x8b403982ca90f3 0xa5437989a30caa 0xb6439087370cde) (w 0x1bb424d849105ae 0x1e541a785250a52 0x1e541c0829590ea 0x16e444883d110ea)) (q (w 0x21e43b984290766 0xd64448488784be 0x221e22a8429110e 0x14b629684a70805) (w 0x1bcc04681a50421 0x149424d84910a9e 0xb6416d87370cde 0x1e5429682c705ae))) (q (q (w 0xf4c2dc889110ea 0x1b1c12f88790ee6 0x221c356895d0626 0x1e04213845507a2) (w 0x221c35680a70ea6 0x48c29440a7884e 0x10a449e84250f3e 0x115602180f887a7)) (q (w 0x19dc30a80cd124d 0x9e401a84550962 0x216c29484ef0a4e 0x48c09083e909ea) (w 0x124c24d849f0f2a 0x1ab412f8865080a 0x16e421480fb12ba 0xf4c1d783db127a))))))) (q (q (q (q (q (q (w 0xf4c27f8891084a 0x1dcc40a86548243 0x1cdc0af82c902b6 0x1fe414482b9112a) (w 0x4c42b085630a76 0xca164c0cd053a 0x19dc07383eb064e 0x13fc42c885b0592)) (q (w 0x3ec08484230d5a 0xce1ed834f04be 0x83410980d512f9 0x1ab403980830de6) (w 0x18cc1b78069027e 0xd429384b10c16 0x115c24d84910f2a 0xfa427a885b1222))) (q (q (w 0x1dfc3a886d509fe 0x22441a7825f0e42 0xcc21383af07b6 0x224409083550e42) (w 0x16e408589968067 0x208c40a40338066 0x50432a88191376 0x51c03487730286)) (q (w 0x29c1888765091a 0x13dc15340d5884e 0x159c2f187410876 0x1d941b785cb0c66) (w 0x554436413f8ee6 0x4fa164c15d0ee6 0xb2432a861700e6 0x1ab421383a50eca)))) (q (q (q (w 0x4841a7803301aa 0x1e5421a845681ab 0x35409fc375006a 0x224412f80a70622) (w 0x356188813e814f 0x1c2409fc31f0951 0xb2627984f70f16 0x8443c581ab0e11)) (q (w 0x2364248831f01ba 0xb24153891111a6 0x1954379815d0ee6 0x171c29e80690106) (w 0x22441a7825f01aa 0x19ba06ac3110eca 0x13b432a86f304de 0xa5429e80690106))) (q (q (w 0xc5c376834f0b1e 0x22441aa857f0f02 0x2064122866e84df 0x1e543b9890f0052) (w 0x9bc1ba8035087a 0x1ab42dc80d50dda 0x3ec084810b0846 0x97c0908033014e)) (q (w 0x24c401440339122 0x215c1c0871f121e 0x29e1ba889102ba 0x215c38f88ef0879) (w 0x29c4978383070a 0xdd438c857f1122 0x197c22384a0814f 0x29c06ac31306aa))))) (q (q (q (q (w 0x67c45d40a79122 0xe6c0ae89b68243 0x1c6406a831710ea 0x109a122c8910afe) (w 0x91412fc3d10246 0x1c6444880d5062e 0x22f41cd426f8afe 0xa54137888c852b)) (q (w 0x35418b824507aa 0x916448857f0e32 0x71e01481c70fd5 0x1f6c3d582a10f8d) (w 0xa5625e852484df 0x1c7c3f882c704be 0x16ac1098891038e 0xc5c091894084bf))) (q (q (w 0x15fc38c889101aa 0x153c4f580d08593 0x149435d849b0922 0x109c21483d10766) (w 0xb2421e88570246 0x16ac0e3871f04be 0x35418b82c70fe2 0x2244053857f0e32)) (q (w 0x916019851d048a 0x14c06886c30b1d 0x20c2c5425f8afe 0x84c0de82cb00d2) (w 0x1e9c1a7849104be 0x42c212866f0e3e 0x13b424d849f0212 0x14a4295874f07a2)))) (q (q (q (w 0x35418b80a7048a 0x1c642bf88910dda 0x82a053c0330a3a 0x225437b410b834a) (w 0x82e27a83ba837b 0x6f2122c3110016 0x13dc37b41bd88fe 0x138a164c89504bf)) (q (w 0xb243ed8045081a 0x2444122817f0172 0xc3c38c857f024a 0x1fc416380a70622) (w 0x147409184270b56 0x2d407c41258066 0xac427a83bb0172 0xc441878045081a))) (q (q (w 0x9641388134816b 0xa5c2cf887f0aba 0x91628e89fd019a 0x244405a87db04be) (w 0x147435c870f0e32 0x1fdc21d42b18622 0x21ac3ed87ab1406 0x45415881248593)) (q (w 0x1fc416380a70afe 0x147409184270b56 0x2d448841258066 0x82a158c3110e32) (w 0xc6c449420b8622 0x50c42b831f11a2 0x1bdc02e8495040a 0x17ac2b881470e36)))))) (q (q (q (q (q (w 0xedc50b84f309ee 0xc4437689110416 0x1e9c15887db1122 0x16ac0918427024a) (w 0x15fc019851d014e 0x496084840280bb 0x1940aa838104dd 0x21aa105c86b024e)) (q (w 0x174295426f84de 0x23240aa892e80bb 0xa9c07380f882ab 0x1ff4021815507da) (w 0x1e9c219820b01f6 0x1c320aac30f024a 0x56442b815502ae 0x224424f871f0dda))) (q (q (w 0x148c26e80330a3a 0x13bc13f827900ba 0x9ba0aac0a70622 0xa744f2420b8702) (w 0x540ad86f7125e 0x1c7c3d5820b0e1a 0x1374019851d093e 0x1f6c448805d10d6)) (q (w 0x3ec502401582aa 0x8b409382a105d2 0x57c49780650e1a 0x1f6c00a885702ba) (w 0x9fc09287a702aa 0x1bb4187886b09de 0x127c38f80a70622 0x148c019851d1122)))) (q (q (q (w 0x1a5437b401580ba 0x1960a384f70f4e 0x23d418f84f30e35 0xe043ed84f5142e) (w 0x1c7c00a806510ae 0x1474448805d093e 0x31421341278066 0x49c3d38109024a)) (q (w 0x29c18886ed061e 0x13ac02e85231122 0x4fc3d340c5802a 0x42438d86f7142e) (w 0x109c27984f709ea 0x215c1c080c5016a 0x54275866f00ca 0x29c37687190afe))) (q (q (w 0x224402e849f0e3e 0x14a400ac0330a3a 0xc640d3871a80cb 0x170c469846d08de) (w 0xcdc01540c58702 0x82401b89a30652 0x694073832709fe 0xfb415383b70d76)) (q (w 0x21ac2a780d1018a 0x2d41a78491091e 0x215c09184270852 0x1fc42d5804502b2) (w 0x1c642bf8065058e 0x127c38f849b014e 0xcc28e889100ba 0x137c1b084308057))))) (q (q (w 0x1c5c3d5891d0592 0x168c3db851d0e1e 0x1f6c43582a105ca 0x10f4116895e818b) (w 0x215c0ae8409125e 0xb942d2883f018a 0x45427a886b0542 0x1bda062c7db0656)) (w 0x157423f88bb048a 0x1a4361859f01a2 0x1ae438787ef05ce 0x92c51d0252)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1522279351851835399),(3,163425615864559321056148537350),(6,1026919682631073927),(8,68915929865478614002499726),(10,134706416033930),(12,810742502202146832),(15,1188999232510689289),(17,14362787926),(19,6774924005057227229143384566521870),(20,132506923434160),(21,133051444306058),(23,1058442681200550027),(24,8486322025807343861928),(25,133051444183154),(26,1089989864730796113),(28,25577393810344079191474197003519500690074068238353),(29,1116976276444995642),(30,123159598211216),(35,14352192925980401221638),(38,8782530966338704686193726175043598),(40,126033247002113479417102347),(41,7158129430352400441490),(42,176479200354392),(43,1062978716488294539),(44,129207784136843),(45,15705194700),(46,133056745939082),(47,16616688715103144019930474951534026758),(48,508945242880426001),(49,39216972464638634777536187064275566730),(50,133053524713610),(53,8892357580805304238225),(54,100067303481398),(59,1753174),(66,16241918016),(77,75264524660125466055213250),(80,86448526675474818955157523),(83,133054330019978),(84,8376917447770183825685918350065698),(85,282270278373146871828672757766),(88,963870386419859479),(90,616567287988871729611703394457),(98,40213508088257842003952231431568629820),(101,136905438937190),(104,1425454),(106,16242270413),(109,15705227350),(112,596758131740184376055030104233),(114,6789226075724599992455),(116,7158160953350030549130),(117,1589827299216908370),(131,1734183115005848895502),(133,6494042137350382928007),(134,15771869323),(144,4464503914741501214745),(146,230054974628670528535473765265004896133142),(150,7627097208897392872371151748735037),(151,1117015867252219962),(155,17833426938436931731824662),(158,16107626608),(180,1117021364810874969),(181,8892389095006237196444),(183,10994736881380184383498),(184,2028404386284037923462673126735878),(186,873790147602374790),(187,873792345753075846),(188,100067639189650),(189,124806650757288),(190,14905419600110310195234),(191,873791246241448070),(192,8633950023789625557126),(193,604180029024711541770182279302),(197,1441218405574606903),(200,107214464712872),(207,1292599619347816473),(208,10847144907794660253702),(209,479136349998602960989024635750332835840029),(215,1035927981128999046),(216,9150404801458388541468),(219,222109201236019),(220,2271889873848535090615370587144226),(222,29080290494063582509776003033349701657),(223,891425031574052344718489354278),(225,128104850071694),(227,132506923434153),(228,13577817012495402729561),(230,1441187618577784849),(231,1288077325875011601),(232,11806461178466844139537),(233,117570471175457090184601610),(234,72844938756707060769087634),(237,95669055742090),(238,128654404575370),(239,1917043),(241,8929093428119875035250),(243,500915750973232424705161973518060919259202),(244,4169401058203879596054),(247,16712097980),(249,12987624852548561412188),(251,1089950282312196177),(257,2398342468350616248334),(259,1072108970797933207916078424086),(268,188030850195478),(269,247607957310063223079140941863),(271,96768164479022),(293,1080969475564880016),(294,3209985700644520189978),(299,13208332681419566800943),(301,282280554095039643588122443794),(302,11289920815357093109778),(303,16710582326),(304,16643981427),(309,50180385245266858240042181398203031566),(312,163425615864572832405390508047),(314,1482931),(330,9002520058712981733424),(337,15435980902),(338,1117024664419754081),(339,1117025763528982617),(341,16712081601),(346,53332153016342),(353,508960090112966670),(357,4169450593403546238990),(362,15772164269),(368,1585333595798208599),(369,1661864000654606384),(373,16242229350),(382,126457260597382),(387,14794739153262386675778),(397,131951059804241),(402,12027736550504451858438),(410,292766414593712159),(411,131956429430928),(414,7416487435122425118868),(415,1117019163707097185),(416,132506923507913),(419,36574175471427284195794969),(422,599235523049767061899392729110),(425,1486246156249423882),(427,15705194635),(429,2066283061724846407694),(434,1589801458478759958),(436,4169401058205087760431),(437,6774587281134231325916529580097602),(444,1616854395612930118),(451,117269494288329120636485649),(452,122114716163302961300955206),(454,614091105937177056825088426153),(455,8412728724089973784721),(456,3210026235790281293849),(459,1116998272919207993),(462,129207784300683),(464,16107069552),(465,13577348635934797389872),(467,18943588268311194510422005431646044183),(468,465561775549407417096910745158920901509151),(469,1116998270905163831),(470,1522279351851835410),(477,1089988771796639890),(485,133056410042422),(487,35365286459710967164330002),(491,134700644655253),(492,113652604392411076951146552),(504,122408203798455938494070850),(508,132506923581645),(515,1089994814613504030),(518,9187505488733100589209),(519,3481903),(520,968336594128019479),(522,11142342353119804121105),(523,9187505493132019597506),(526,8892195431967533416464),(533,1917111),(544,194621209395299),(545,5030631862445675805811126671048840),(546,614092012926716688527108096178),(547,1859799),(551,206716307021912),(552,616567892894588976283856076968),(553,16175112400),(554,65289410679054060817121415),(555,1117025764670005460),(563,886420685468344603951529517154),(564,72846377854976078946623658),(565,1445758842062897200),(568,1288077325338140697),(569,13282160193960348811304),(570,16175161461),(574,1801504180029521972),(577,1080992019110232232),(578,1080959577744744497),(579,74962293209726508034818248),(581,16711622837),(590,4464634540575601393744),(592,133055269994698),(593,9150670557278186627245),(594,74962330098709955241115842),(601,1026919682966642856),(604,1121528813467664565),(605,1581239),(606,8744265641681048010800),(613,7626953570371634206016490371997718),(614,13208386727914704101446),(624,596758131740044746872449204366),(650,16241836086),(651,4169450602750334599185),(656,224308023345210),(659,9150675058121249792105),(663,14351864145614343323654),(664,1860017436120989718),(665,14315123789751604543522),(666,14942159955973048975366),(667,15089733908562725388294),(668,15089887040847405711394),(669,3449143),(671,3514655),(672,3547451),(673,87421510377614),(674,80095025335184220712615965),(675,9150643530181992177858),(676,3481873),(677,3547409),(678,14794739135668052885538),(679,4169450602748791193647),(680,1089970077414260850),(681,3449113),(682,3514649),(683,3547417),(684,1089950282311655439),(685,3416349),(686,3383583),(690,9150593972441799458873),(691,3547423),(692,2271889873848535144671761798807592),(693,9150404794861318774800),(694,3187015),(695,3186987),(698,3350823),(699,14647165200672710262850),(700,1292595222710714416),(701,129758144053387),(702,1080969470195408960),(703,195),(704,864770297587687439),(705,34155991687194967395319822),(706,3186995),(708,508966138500882524),(710,123314123386407213708361757),(711,115454089879566),(712,113643491624268673533354039),(713,1090001417723068528),(715,3547447),(716,16174653597),(717,13872496542762075086873),(718,810742502202261534),(724,3547457),(725,103915124400186),(726,391851654179446798),(727,3318091),(728,3318099),(729,14942313105852063088706),(730,132506923581614),(731,15052993570294320398402),(732,1089951383434608754),(733,3187019),(735,1080944184179867760),(737,508966138500882520),(739,360328654200455182),(740,3514703),(742,3187027),(744,1116972981198831736),(746,3383639),(747,3449175),(749,3514711),(751,12323911287394498347078),(752,1053922586415644778),(755,15033327712),(756,15772180654),(757,2040035),(759,1859767),(760,1085496716772778129),(763,34156139369264188121284678),(764,3449191),(765,3481959),(768,132506990485680),(771,11142297321521979711530),(772,183632065511438),(775,1441187618846343197),(776,4169450593402942357552),(777,12885844032),(780,1117025214175502509),(781,1080969473349263407),(782,4464580488581832212505),(784,4464634531228745654297),(785,1085496717980704942),(786,16174817453),(789,1288061931101593614),(790,113648177709826064551198776),(791,124807523311784),(792,36574175471422335386845231),(793,3383631),(794,5608458783280471924752),(797,72846488431799447537066040),(798,16308740243),(803,111229846392185101606518864),(804,16644915320),(806,4624921765511848535971321275908232),(808,15704653840),(809,15704768542),(814,864795044720509084),(815,15772434637),(820,18438295717155610424459286),(821,15704965174),(823,133052987965608),(833,15705309280),(841,238046347968526),(850,111227005224253652019314718),(856,3579082725447916797974),(857,16712098028),(859,2398346976348290105366),(861,80273610948666),(863,864790096045736000),(864,508947441903681553),(865,86865311293455),(866,1080943079298834479),(869,9039967512156099321912),(871,1261651),(873,679963),(875,8670996659068152242370),(877,3247018815222519644185),(879,4464634540573453680696),(880,12618117929806504124441),(882,1585329197751697425),(883,15704719384),(884,136905037275306),(885,100957333674372041076719688),(887,1116998264596930615),(888,4464621029226963206169),(890,1288059732078313497),(895,71635164107590728847581198),(905,4169432579004432842769),(919,4464634536726975152184),(921,15705047104),(926,1058457524204880006),(928,86447125146319662665621518),(929,4169450606598088638534),(931,1657454966879428688),(933,132503769030773),(939,1085496718316282025),(941,1080950778497736734),(942,1914086472320417806),(947,963853889651286074),(949,16108044400),(951,128657893621819),(955,133594555342871),(957,1080990361923018823),(958,16242311280),(962,1117025214175510701),(967,1085496717980582060),(968,15054083459546891345990),(973,1085463728873529489),(974,1504264404458881094),(975,1103514963975757970),(976,8376897639822713289408362431692866),(977,103375628089502813068115986),(978,3383655),(979,16241639454),(980,130870020295329207393058863),(981,1116976276981882938),(982,9150621011627119288416),(983,3023183),(984,9150666047626010296409),(985,238048629948464),(986,4169256925422543880209),(987,3449209),(988,12618009843415447429145),(989,1445722008624889912),(990,36574286196933771584536624),(991,1950094376739209245),(992,3383599),(993,1035945574924869696),(994,36574175471427284195803161),(995,4464634536726706651192),(996,13872496542763753201752),(997,157786428866640),(998,128653329915932),(999,8486322025257252274310),(1000,15532703509395867631641),(1001,29319698144468883112124441),(1002,36573843430029008950460454),(1003,8855148803293056737310),(1004,9187541523577433555138),(1005,16241590296),(1006,1441214007528063023),(1007,15705358438),(1008,1585329197751664657),(1009,11437526296992653131814),(1010,9150670557827942449320),(1011,1288059732078305294),(1012,16375980203),(1013,132506923630800),(1014,132506923581642),(1015,2398346971950243561486),(1016,103914385440826),(1017,1117010365533331514),(1018,3514721),(1020,3481935),(1021,133056679297229),(1023,3383607),(1024,4464634531777360658488),(1025,1090003058870198353),(1026,2398324453952576495638),(1027,2810167),(1028,2066283060076048801814),(1029,229),(1030,1292580927314640918),(1031,3247018808625449877526),(1032,3088727),(1033,1292563883072307222),(1034,1504255606821888014),(1035,3547439),(1036,1089950282312065105),(1037,9150593984536427307062),(1038,3579064714901121007638),(1039,14315123807345938333762),(1040,9150301218122102784120),(1042,819717810183266358),(1043,8892393622245565890716),(1044,3247018808625449869329),(1045,2941271),(1046,12214755382),(1047,1035913683047817277),(1048,1089956879381569597),(1049,13208413754460270542886),(1050,16443416730),(1051,216198623187427350),(1052,1080987619922960528),(1053,15771885707),(1054,1035914786183626779),(1055,3481969),(1056,1860035030454779974),(1057,129206173802669),(1058,1441187618644942865),(1059,8892393620048891617469),(1060,34156139369243293977493518),(1061,8412683687543608795336),(1062,7651246166),(1063,8892357587952331268290),(1064,2028404384168011861222355525255174),(1065,1693488165703065656),(1066,13872496542762679066649),(1067,16242180192),(1068,8053997654),(1069,7651115062),(1070,2398346971951317467150),(1071,1116976274834137143),(1072,12322934004627232448586),(1073,12322934004626560786446),(1074,16242229475),(1075,9150593954294085918775),(1076,8892393616199057277072),(1077,16644980856),(1079,132506923581610),(1080,1933429),(1081,123616834470152191827386402),(1082,16376537323),(1083,7084261359569871495198),(1085,98967590600762),(1086,74962330121226302499750032),(1087,2398346976349900914710),(1088,958573),(1089,1540213),(1090,1933493),(1092,103915594293390),(1093,96218677321870),(1094,16175161532),(1096,1982698),(1097,3579060207452397428761),(1098,2398346975798534291481),(1099,892989),(1100,1597594),(1101,282280555201983913344918634514),(1102,16711852220),(1103,1855549572836237368),(1105,1085463728806281351),(1106,1540287703315832914),(1107,10604142622),(1108,87421241942158),(1109,8412728726839155589314),(1110,864795044385005724),(1111,13872496542762007986201),(1112,1544801198547673144),(1113,15839469781),(1115,15772262554),(1116,3247018815222519644182),(1117,1288077324264357913),(1119,9664618512),(1120,3579064714900986707990),(1121,8412728726838417309849),(1123,3579064711049407315982),(1125,1288061931101593622),(1127,193521630584924),(1128,132506923376816),(1130,157232243326993),(1131,127243907144476693860114454),(1132,3579064711049407315990),(1133,1657386792527921249),(1134,3247018808627060531226),(1135,193522167455817),(1136,1288077325875011598),(1137,14094327955),(1138,157232243359761),(1139,1288077325875011610),(1140,36573253062157757336453142),(1141,289712427268365160154757873716),(1142,13208413754460270772294),(1143,8892389114799325806786),(1144,436899746356125713),(1145,5829819707765664727066),(1147,11437373169657520209951),(1148,194068164837424),(1149,4464580488581832212536),(1150,16309387477),(1151,11806425149669825175577),(1152,1117015867454570701),(1154,1585333595798167632),(1155,1654811),(1157,680011),(1158,4169432570757491589137),(1159,16175161525),(1160,136355684122836),(1161,15839142061),(1162,136355684122841),(1163,183624683593798),(1164,1012735900393173226457181380626),(1167,136355684163789),(1168,1945617168410738705),(1169,10201489432),(1172,1040428282691068039),(1173,16308994229),(1174,133606502006965),(1175,16241524752),(1176,1085466478122246202),(1178,1288059733152096281),(1179,8486466127797655748697),(1181,8855473083357954695207),(1182,1654931),(1183,1085463728604979342),(1185,436897547735875598),(1186,36574175471422335722389542),(1187,1450157),(1188,508963936860045329),(1189,4464359789658290511897),(1190,1008921229120831632),(1191,1661894790738673720),(1192,7158124910807975280774),(1193,1441187618846277661),(1194,4169256927621567135761),(1195,1292595221972467726),(1196,1445686270402904102),(1198,13557293213),(1200,8966144552701491953818),(1201,87421510402063),(1202,1771099123350428139537),(1203,86871082655759),(1204,12987597778173836402776),(1205,1657386792259026961),(1206,1008885488952279121),(1207,508960090112999438),(1209,12617969311018801094687),(1210,1080950782457413659),(1211,3209985700644520189966),(1212,1504264404458881038),(1213,1945617167941189646),(1214,8929021365024385925136),(1215,4169401060402902851606),(1217,1035914781552861214),(1218,101716571013289),(1220,86871888846983),(1221,129207784300717),(1222,193521630584920),(1223,4169279445069948231697),(1224,36574175471427282584936465),(1225,132506923630768),(1226,788217355763310608),(1228,3800466176732373319702),(1230,36574175493945280184918033),(1231,792729753027223687),(1232,6494042137350382952583),(1235,8892141388779454971934),(1237,8892357587952599728322),(1238,134156593750204),(1239,16376045725),(1240,1008923974476701785),(1241,1117015867252736089),(1247,15101263953),(1248,127004197142558),(1249,1080963972637270070),(1250,129758144315435),(1251,157233317142550),(1253,15906463915),(1256,96768768458791),(1259,941339193136726150),(1262,16174776493),(1263,13872496542763753201720),(1264,123615100178952994481725446),(1265,788223404419457159),(1267,235852828254296),(1268,1612345298024849446),(1270,128654941454504),(1271,12214689846),(1272,963853886832238615),(1274,963857191876902935),(1276,10551803352778528759833),(1277,1441214007528095791),(1278,1441187618913443865),(1279,11437247068317056942099),(1281,1441218405574606873),(1285,1657386792259166225),(1288,1860019085119840278),(1291,16242098262),(1292,1085496718316142761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400370,get4 s2400370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c03482710379 0x27f412f41278d72 0x15740cf859f10d6 0x5fc04f8127026a) (w 0x84c11180d11342 0x12444aa892f024a 0x31450b84a113ea 0x45416387f10b56)) (q (w 0x126c05383110afe 0x224402e849f0e3e 0x1f6c09480330a3a 0x5600a85290056) (w 0x1a4497822d0595 0x342015c88b0112 0x215c1c0802b0a9e 0xb1c3f885ab028e))) (q (q (w 0x25741a7849100ca 0x127c38f80150f4e 0xcc28e805d0936 0x172c01340159122) (w 0x1d4436a8083009a 0x149c25b40278efe 0xcc42a2801e8057 0xdc404984390876)) (q (w 0x18cc2a487f50402 0x167c2d285a70f82 0x1064252401f8706 0x133c31040338826) (w 0x2034470405d8992 0x1a94355406581ba 0xc6c4b687708127 0x1c4428e8752814f)))) (q (q (q (w 0x4561c28370818b 0xf82092c0730c7d 0x4fe1fb812781a6 0x1f720aac10112c9) (w 0x22ac4d5415b8f76 0x69e1fa87c882ff 0x130a0dec9590fb9 0xebc213420b847a)) (q (w 0x97e18f85ac848b 0xb92137c7d10ac1 0x34208ec0f5023a 0x220c28642718352) (w 0x1ef213fc7b704f3 0x15e447242b1845a 0x1cc32b42c9845a 0xfd43b7812e8597))) (q (q (w 0x1a187c50700ee 0x7408b86b90e1e 0x3dc07a82bd0092 0x155c17281350142) (w 0xf7c2ee85a90ace 0x24aa08bc0cf1172 0x12ac3b5431385a6 0x1a0c187881c864f)) (q (w 0x13c444840db81b6 0xec427d84448653 0x19fa1aac89109ca 0x114c243439b8f9a) (w 0x3860c480e087a7 0x4218ac3150719 0x112c0dc40118322 0x2d60c480b48323))))) (q (q (q (q (w 0x60a019c41b0065 0xe14164418384fa 0x7e03a801e8373 0xc52164c507067d) (w 0xc2405a430b8616 0xc262058546816b 0x8a0c1c30d0305 0x7a4239430d89f6)) (q (w 0x2bc146845b0342 0x15d430185cf075a 0xf042c685b3060e 0xc561978437085e) (w 0x3615682a90019 0x1e003804911c1 0x19618f807300c9 0x9a41e680a3079d))) (q (q (w 0xa742cd80f50512 0x165c2ab83fb01a6 0xaa62ea861f0bba 0x31c07c83ed04f1) (w 0x9e60a080e30016 0x9e4156c14105b9 0x71417485a30f6e 0x61432482df0426)) (q (w 0x61416f82ac838b 0x42e046810a84f3 0x3440e8827f0b45 0x52418786510216) (w 0x7740e28279029a 0x3c1aa8009030a 0x10ac33586490532 0x18c3f083268217)))) (q (q (q (w 0x3e42d389010fea 0xc3c32880c703a2 0x5340a481410d06 0x1924071800b0012) (w 0x21c4286406383f2 0x3e43db83ed038b 0x7d417280c70b46 0x1daa0eec2c705b6)) (q (w 0x1f7c30c831f128a 0xcf401b8193035a 0x31c18780f9083e 0xf6c0468141029a) (w 0x7d632480e30016 0xfb4125874b0a19 0x31a125c0f90292 0x168c3db824b0282))) (q (q (w 0x344031821305d2 0xacc4f681dd03ea 0x2c16f83db0216 0xa64007835501c6) (w 0x18e215866b0c92 0x38e2d187b70389 0x1daa085c14d061d 0xba4068822d03aa)) (q (w 0xc5c25680e303a2 0x10432889ed031a 0x18c0168043007e 0xa6400783550016) (w 0x1924085842b0cd6 0x13e43ef402d87b6 0x22c41ee831f007f 0x10644883db0216)))))) (q (q (q (q (q (w 0x102031c5b3036d 0xb42738445074a 0xf6c44886490532 0x13c4007842b0cd6) (w 0x7342a6402d9122 0x1c5c12e85a90b0e 0xb3c16882cd0c52 0x13741cd88af1002)) (q (w 0x11140b680af0212 0xe941458289084e 0x5441ef87ff0ca2 0x224426288b1113e) (w 0x19ac373829701a6 0x5a400786490856 0x1061ed802d0652 0x109c08e81090735))) (q (q (w 0x18a41d285a90aae 0x34c45786210e5e 0xae414440e3852e 0xaa42d4859705ca) (w 0x11141d283df0bba 0x10434180e309ba 0xa5c194864902d2 0x3c01686e701a6)) (q (w 0x19ac1ed8891098a 0x1c3c2d9402d8856 0xd841e4833302fa 0x5b40d982b904ce) (w 0x10dc227850d0a1e 0x178c30f828b0512 0xf7c2ee85d50b2e 0xfd421983db01b6)))) (q (q (q (w 0x11c299404183ca 0x36e35c86bb008f 0x147c36680470bc1 0x524328404781b6) (w 0x5041cd40db8452 0x147c38b40e3859e 0x104174410b8ef2 0xf7c2ee85a905ca)) (q (w 0x1c3a020c3f50532 0x23aa08ec7490a3e 0x10ec19683610792 0x1fd41ee850d086e) (w 0x168c2d385d50f6e 0x11a0bec3f50b3e 0xb9417481e501b6 0x42c44884c502fa))) (q (q (w 0x116c01f4047823a 0x1edc14383dd0a1e 0x168c13487ff0baa 0x38c17288010b3e) (w 0x36406f86e7008e 0xe941dc804101a6 0xfe1fa82991122 0x11e222830309b5)) (q (w 0x43c1cd82cd0d75 0x20041ab84270212 0xfd401f804709ba 0xa6401683db1122) (w 0xfe215866b0c92 0xd5c273810f0301 0x15fc4488047084e 0x5a406988e881b7))))) (q (q (q (q (w 0x36c1d2814d0dce 0x192414c803f0d06 0xb4215866b07b6 0x18a016c89109e2) (w 0x143c14483c90666 0xca4324829d0c42 0x187c21b843b06c2 0x17742ea85970bc6)) (q (w 0x34c08e810b0f72 0xfe1fb842b0cd6 0x4fc19880a31135 0x175407b80f50512) (w 0x18a430f85570b2e 0x1cbc28683610782 0x11c14e84dd0f8e 0xf6c44884c50c92))) (q (q (w 0x19ac069811d0216 0x13c41d283f70856 0x1b9a01fc891007e 0xb4399803f0296) (w 0x18c0a9868280c7 0xc52016c02d0e66 0x173428681bb0006 0x10dc21d842d070e)) (q (w 0x178c284897307c2 0x15743db853b0bae 0x19441cd81cf0ac2 0x2244262816102ae) (w 0xfd406e811d0216 0x10b429783868007 0x238421b843b00de 0x175435c85670bc6)))) (q (q (q (w 0x40407f80fd0bba 0x18e06e88b907be 0xe9402384dd0005 0x55c328839b00c6) (w 0xfd401f86e702c2 0x10ac33583db1122 0xb4329811d0216 0x9ba001c3290c92)) (q (w 0x224402381cf09ba 0x1944016865307b6 0x594373829d02ce 0xca432480030d06) (w 0xaa201fc42b0cd6 0xe9445c83df0202 0x1b9c0b4839b007e 0xc341816502be))) (q (q (w 0x194c06e83290c92 0x2244262842b0cd6 0x45a001c02d07b6 0x1ed43b5403f87f6) (w 0x194447483ed1356 0x202c01f86e702c6 0xe941d880410d06 0x194c06e88910602)) (q (w 0x10ac3358299005a 0x16a020c0030e66 0xc3c212843d06ce 0x16e1ed804107da) (w 0x940b6826710a1 0x7940d980ad0092 0xa2c144897307c2 0x175417488e711c2))))))) (q (q (q (q (q (q (w 0x187c2d485670b2e 0x16c400850d0c52 0xa64020804709ba 0x42c1ed88910a0e) (w 0x3740018733023a 0x10ac335802d0ca6 0xc27886488007 0x255c09a40039122)) (q (w 0xb643b8696804b 0x224421580030619 0x1061d7817e8007 0x6600c80730b39) (w 0x11e33182a10e45 0x1aba018c1d70061 0x1bbc37b402d805a 0x14ac3a382f280b7))) (q (q (w 0x1be15087c480c7 0x18e2051c29d1321 0x1bc2056c6ab045a 0x139c4d740db853a) (w 0x38e14c887e81bf 0x42638180dd0d4d 0x1f6a08bc2ed0cb9 0xfb420683e101a6)) (q (w 0x19bc15782dc82d3 0x1e743be417f84ee 0x105c2ec88570ff2 0x17ac32f816911de) (w 0xc7c17f834f0a2a 0x13dc27a80231122 0x19ba0b4c4f305d6 0x6060c78189031a)))) (q (q (q (w 0x215c3ed83810fa5 0x1c7c0c4c417081a 0x145432f83ed0e22 0x6040b48493093e) (w 0x8c18f88910bd6 0x13cc17584f709ea 0x1d4c0c48794831b 0xfb418f818d0a3a)) (q (w 0x145427982eb0cbe 0x127c27b84f50046 0x17ac0c081690926 0x43400a41699122) (w 0x35444840159122 0x15cc0da81a081ab 0x165c29a88f7051a 0xb04081831f0642))) (q (q (w 0x236446085ed020a 0x1b543a880dd0876 0x13ac29441038a3a 0x26e23d809a820b) (w 0x21cc2ef835f0c21 0x17cc2fa85af10c2 0x18cc3d2845d0882 0xb9a086c381063e)) (q (w 0x6262cf85e30346 0x1dfc39b868d021a 0x224424487510daa 0x1e9426683e2821b) (w 0x3e406481890baa 0x19fc38688930fb6 0x147435c870f0e2e 0xe04195834b021a))))) (q (q (q (q (w 0xc7c04d877d0906 0x9ec13b851908da 0x224408282c705a6 0x61c00a80c50302) (w 0x13dc28a84eb04c6 0x13cc17585eb02d2 0x114204dc4f5142e 0x26c42b848b0972)) (q (w 0x5a40c384eb09e6 0xb740b3839e8137 0xc5c3ec889d094e 0x604448843d0686) (w 0x5406280d502d2 0x11243d041058136 0xfcc305835d05ee 0x236c2c487430bee))) (q (q (w 0x285c18f83810b86 0x126c27984f505d6 0x122418b87d9077a 0x31406a81811122) (w 0x41442b846d0efa 0x14443f48494820b 0x1204432866f094e 0x26c448810508f2)) (q (w 0x129c0f6852a820b 0x436448809b0cde 0x21841b689bf10ad 0x1ba20c4c31f069e) (w 0x224433784a7021a 0x144c294410d8136 0x43400a818502fe 0x3e409c87a682ff)))) (q (q (q (w 0x109c07d83d711ce 0x159c00a80b5008a 0xc5c25081890b96 0x14540c080c501aa) (w 0x1464274810d09ee 0x13d450b84f305d6 0x5a43be810502fe 0x23fc0d280d0808b)) (q (w 0x54c39e8085006e 0x1e9c08781390276 0xd1419d892f11aa 0xe9421e8395084e) (w 0x34c09f83e310ae 0x159c2eb80450fb6 0x172c2e2831f0b52 0x285c18b84a10312))) (q (q (w 0x13cc27a84e905d6 0x13dc28a817f0a32 0x22443be8105021a 0x31406a81690302) (w 0x7ac11b878e806f 0x18042f586e90966 0x26c01b849f0fb2 0x22440c080d5018a)) (q (w 0x1c0c0698670806f 0x1c7a022c8a507be 0xbdc1b5409b8702 0xda05ac36d06ba) (w 0x5f4172403789e2 0x4162d489fa81f3 0xf7c1ee831f0211 0x3ae075898c8213)))))) (q (q (q (q (q (w 0x43632d82a10d5d 0x4e61fa84fb00ed 0x38624f88fd01c1 0x12d209fc2371431) (w 0x88c25a416985c6 0xc0c17f849882fb 0x36606c89fe82ff 0x277a0c0c6d70879)) (q (w 0x1d742b141899106 0x63646a838300e6 0x12620c7c91f11dd 0x71c12441a1888e) (w 0x13ec04241a38052 0x6ce0fc85b4810b 0x6d624986ff0931 0x6ee11080710099))) (q (q (w 0x1ab43b288bb0ced 0x1e34482876c838b 0x23643b941cd8ebe 0x11bc38941cf8d5a) (w 0x7563d7896a83a3 0xeb20ebc7b900ed 0x2bc0dbc1b70b62 0x165c06987b90512)) (q (w 0x2be2f185d50bda 0x264c3f280990385 0x76c11d88690052 0x127c437849306b2) (w 0xfe427f84f505aa 0x163a0edc891088e 0x1040c0837500e6 0x54c0b386ad0caa)))) (q (q (q (w 0x1e0422383f903b6 0xf62020c8910ea6 0x15842b187b7107e 0xdd414e80cd026a) (w 0x1e040b281810cee 0x216425d87090ea6 0x1e5427a852707b6 0x76e44884ff0082)) (q (w 0x18542b389070265 0xe2c249849b0962 0xff430581e68267 0x25bc478863307fe) (w 0xe2c099834f12f2 0x2244244877f0ea2 0x5841a386768267 0x149c09986550702))) (q (q (w 0x216c27a80410f2a 0xf6c42c84ff109a 0xdc3cc41dd888e 0xe41e280f483cb) (w 0x7ae05f88e28073 0xa740cd80cb0f31 0x158429d8289051a 0x12ec38480cd0dea)) (q (w 0x1bd414e881283eb 0x52c3564229819a 0x89406681368493 0x59c0a986550d5a) (w 0x271209bc4bb0e12 0x2674125c1ff0936 0x1412134c799044a 0x127c2da89ad108e))))) (q (q (q (q (w 0xd3c13487950082 0x137440b8633102a 0x10ec3e385ed0bc6 0x156433b8401053a) (w 0x53c0a586551032 0x224437984bb0e12 0x2ba134c0370f32 0x17543b287b90786)) (q (w 0x1f1c3c585e309fe 0x10041c080db131a 0x17c440c40af853a 0x7a421d879506ea) (w 0xdc2f187990802 0x3343f3855d1122 0x9be04184bb0e12 0x1040b082a712d1))) (q (q (w 0x1e2a13cc0370866 0xa9c1fe81e709fe 0x1e541c0898d119e 0x20fc2f188df04f2) (w 0x1a3431585630aba 0xdc28f80150f32 0x10cc390877f0ea2 0x1ab4041826f0cee)) (q (w 0x7d2134c6f304d2 0x1d4409b84150436 0x195425d87090efe 0x18ac2b1840f0202) (w 0x57c34681530d5a 0x55209bc1670ab2 0x18ac2b1840f04d6 0xfec01c86e082ab)))) (q (q (q (w 0x13cc028879906a2 0x1e2c426817100be 0x66c0cc81fb0506 0x157c06681010daa) (w 0x18ac2b085d70aa6 0x85c10e825304aa 0xe63a8877f02aa 0x252c3cc81bf0195)) (q (w 0x17d430284410072 0x55410e82170a72 0x1b5424481f504a6 0x12ec384877f0ea2) (w 0x18ac2b085f90202 0x1ab434681371122 0x54c0af86550ab2 0x1dcc0b2867702ce))) (q (q (w 0xe639086f304d2 0x1cdc15083690de5 0x21d2028c4010072 0x1e54448849f0d96) (w 0x19dc150840100a2 0x26b2028c0390e6e 0x32e163889109ba 0x164a028c05103c9)) (q (w 0xd3c24b849b02fa 0x20fc0ff836f0396 0x167c2d287c10c66 0xe439b8221108a) (w 0x13dc3cc41378de6 0x55614b82a10e12 0x19543798559026e 0x4de01c87370cee)))))))) (q (q (q (q (q (q (q (w 0xe439b81550ced 0x143c1e1856882e3 0xfec2cd80d307be 0x13cc27f87990eca) (w 0x1d440ca819b0f16 0x1edc2cf85d50efe 0xe439b88450b46 0x12620bec6550de6)) (q (w 0x17bc3c5831f0c12 0x5f4384850110b6 0xdfc0ff82010396 0x18cc0fb855906f6) (w 0x5c4422859f0f82 0x1bcc32a8221026e 0x4de33b80390e6e 0x216c1fd849f0c75))) (q (q (w 0x1cdc14084f70f32 0x4dc1cc86770072 0x101a0b8c0510ee6 0x15740b88709126a) (w 0xe439b82e90b3e 0x4dc02887730cee 0x84c01441718de6 0x1443b9839902e2)) (q (w 0x10443b24171826e 0x167c2ae8471138e 0x1bcc0b887950fba 0x101c01c87370cee) (w 0x5540288773026e 0x224401c87370cee 0xce019889080a3 0x10941d7879f10e9)))) (q (q (q (w 0xdd41b7834f127a 0xcc448843d1356 0x1ab40dd85cb00e2 0x1b543a8877f029a) (w 0x58c32a80390e6e 0x1bcc02887810ea6 0x1ab41ba802680e3 0x1e54111814d087a)) (q (w 0xe439b86f300e2 0x1e043a980510066 0x1dcc1c080268067 0xe439b82230066) (w 0x21942da40278de6 0x1c601387951122 0x4de18f83f507c1 0x99c10a81910a15))) (q (q (w 0xd6c17282e90196 0x9c3ca86d50532 0x1edc03884590106 0x178c46f859f0ac2) (w 0x1dcc37989c70aba 0xf2c01c87370066 0x374426402780e2 0x116401385010e12)) (q (w 0x68a013c1e500e2 0x1c624f80291226 0x9c356814900a1 0x88400f89528197) (w 0x3c43bf87510e42 0x32c32a80330ee6 0x1a3437980390e6e 0x14401386ad0282))))) (q (q (q (q (w 0x9e00a8830803f 0xe60a580338e6e 0x14601b80af0f31 0x12ec38480390cee) (w 0x1cdc0a987730f2a 0xd3c4b74039804e 0x7415b80aa815f 0x3dc144804904da)) (q (w 0x165c3a088e701ea 0x3743a885670aae 0x1c8200ec6ad0e12 0xe0446c80cb857a) (w 0xa643da40f187ea 0x58c32a81650e6e 0x1e6406e80f10ee6 0x1ab43ca83cb09e6))) (q (q (w 0x13fc3b240f18072 0x22ba078c0f102ab 0xfec00e86291106 0x12ec384884d053a) (w 0x3c433b8033058e 0xe422c84f30f32 0x774039897c803b 0x78c3b982f30067)) (q (w 0x1414114867702ca 0xdc15e82b90f32 0x1cdc25d87090e42 0xe435682c7004e) (w 0x7c00e88651316 0x3c617387368073 0x109a0b8c29d0515 0x8ec078417d816e)))) (q (q (q (w 0xfec09340f18426 0xe8c24d8884824f 0x1e64109878b0f2a 0x169441f8875006e) (w 0x22b439b827d05ce 0x48c163821305de 0x110423387088323 0x1e6429385f50532)) (q (w 0xb94173803710e6 0x15842ae85f90b3e 0x1ab4089862b016e 0x1dfc36a80690276) (w 0x1c84091868d058e 0x27c2dc41958f16 0xa64384825b0352 0x16a42a082e5058a))) (q (q (w 0x17d4220845f0bfe 0x1b5443982270456 0x6660c9801f0efe 0xef401a83490949) (w 0x17cc0fb85b3013a 0xcb4220837506c6 0x20cc22f83a3096e 0x167c2d287a5107e)) (q (w 0x1e64293819905ce 0x83c0e58193006e 0x21d43ca8195041a 0xb4c13e82730e6e) (w 0x1e043bf875104c6 0xb1c07d84890ea6 0x19c08b878b0e42 0x21944c580590cbe)))))) (q (q (q (q (q (w 0xd60c88123003e 0x1e436b81dd0ee5 0xc8c3b2853507d6 0xc6422085f3063e) (w 0x1d4436a883308be 0x1e2c24487530f02 0x19dc326876480cf 0x17fc2b389f911ce)) (q (w 0x2cc32f86ad00ce 0x27c08780b7017a 0x64c0d281c10b72 0x1c2410787990a4e) (w 0xb7425d82ef006e 0x3ec3a987810aa2 0x45c02c87210d1a 0x48c00f88651316))) (q (q (w 0xbbc4c940678f2a 0x154416e80670386 0x7c432898b006a 0x275c01440358246) (w 0x21bc09d82051312 0xd4295405980b2 0x219400f849f00b2 0x164091852a80b3)) (q (w 0x3c400f4059893e 0x16602c842680cf 0x264c312855108ee 0xc5c43a83d1121e) (w 0x2763a9878111a2 0x2ce0c2801505b9 0x15444c581ed08d1 0x243c04e80b30fca)))) (q (q (q (w 0x7c4c98029111a 0xdc48f8891093e 0x8dc48785508167 0x224405980b78462) (w 0x12f444240bd803e 0x1cdc05e87950072 0x1d940cf81c481e3 0x354455867702a2)) (q (w 0xe043b9843d02c6 0x1e543a9878101e2 0xdc3cc8737017a 0x45c1ba80f0822f) (w 0x2f412785511122 0xb9a078c9470426 0x1e541c5846b0072 0x48e00a88ac822f))) (q (q (w 0x1cdc1098773022e 0x7c11a8655030e 0x45c091887c822f 0x8d40c380bd006e) (w 0x3c6448801f01e2 0x4c416282850311 0x13fc35680390f16 0x159c2a087b70296)) (q (w 0x185430686770eca 0x145c25a899d07ea 0xe2c25d87090426 0xb7c4be80bd0f2a) (w 0x13ac3cc88850936 0x154444882d30a52 0x7c0788233045e 0x284411441178ee6))))) (q (q (q (q (w 0x54c03186ad0c16 0x1e6406981f705e2 0x1e5422c84f3109a 0x12ec3848239017a) (w 0x15440b2867705a6 0x45c00f8233045e 0xa744a7406381e2 0x1e64015852709ba)) (q (w 0x7dc3ca80370a52 0x8e410980bd0f2a 0x19dc16984bb0e12 0x8cc117855102ca) (w 0x18c0788117003e 0x18e11e88028057 0x4a40e780dd0795 0x45e28082c881e3))) (q (q (w 0x48e0d481ab0591 0x14408182490ced 0xe043908037054e 0x10cc00f81f90f2a) (w 0x40e3b284bb0e12 0x27644880d50139 0x195435680730265 0x11bc33b81610296)) (q (w 0x1e644268051088e 0x1e54081803707b6 0x27625d8709013a 0xc94375800106a5) (w 0x207c1b5856d0b76 0x237c1fe842f03ce 0x20fc3fa843b0872 0x167c2d285a70c66)))) (q (q (q (w 0xa6442d40018702 0x1e6400083db0c1e 0x1c8400a80370d1a 0x2244244877f0ea2) (w 0x40e1ed809d0e6e 0x40e08180b30f29 0x22244218069015d 0x1e2a057c01f1122)) (q (w 0xa64384850101d6 0x1b3c3bf875101f2 0x48c072811681f3 0x280c14c86770e12) (w 0x154072c01f0c1e 0x2bc16e827304ee 0x1cdc01380b30f2a 0x543468721013a))) (q (q (w 0x40c01b82a70f32 0x72c02940af8866 0x39412880bb058a 0x26342f685a90a82) (w 0x1d4c07d80b30f2a 0x1a343908027003e 0x3e401b8799002a 0x14e01b8799004e)) (q (w 0xa4402ac05505c9 0x152029c02700a6 0x22343ca8053053e 0xdc3cc82a7015e) (w 0x1cdc4488433004e 0x9e0818765013a 0x14e00f80631031 0x9c00f80330e6d))))))) (q (q (q (q (q (q (w 0x3c41d3878a8067 0x1d4436a810111b2 0x5434687210866 0x1e641fa802700a6) (w 0x52c33b4055806e 0x1e5425d870900a2 0x84c17380670e6e 0x115c3ca4051804e)) (q (w 0xa9c1fa82450002 0x1442d387f50876 0x1dfc3a880fb0196 0x1a3444884890866) (w 0x14c01b8799002a 0x2dc3ca4063804e 0x1fd421d83f50002 0x7c3bf87510b4e))) (q (q (w 0x5434688910912 0x9c02980370f32 0x14415d802a803f 0x7c390802700c6) (w 0xaec173803280a3 0x40402a802b0eca 0x84c00f80510d5a 0x543468721004e)) (q (w 0x20044408168803f 0x7dc0a98737045a 0xfec14e81510caa 0x1dcc3cc814d0cee) (w 0xb041c84027803e 0x242c36d402b912a 0x1a3432a81010d82 0xac39b815f02ce)))) (q (q (q (w 0xae00f877307f6 0x59432a89550e6d 0x1dcc015867702c6 0x9c35680dd003e) (w 0x7438487990e42 0x1e540aa84f30a02 0x174c3d1401d817a 0xdc24d8910804f)) (q (w 0x1cdc01c822d0c22 0x76c1a6402b8f2a 0x1ab433b8073019a 0x1dcc015815302ca) (w 0x224432a801d003e 0x1dcc1ba8393072a 0x1412015c311003e 0x1d4c3c080370302))) (q (q (w 0x7c3b98281003a 0x26aa015c02b1122 0x19da019c3110682 0xa6414e873702ca) (w 0xe7a028c01f0ee6 0x10421e81670cbe 0x7443285050dae 0x7c3b987810ea6)) (q (w 0x137401a85288083 0x1edc1cf89df0132 0xb9412281810b46 0xe4252865f0a0a) (w 0x141c00e88650f16 0x7c3b987810ea6 0x16201ac7950e6e 0xfe418b8505075e))))) (q (q (q (q (w 0x141c0288041006a 0x7443287530f02 0x79401588910502 0xcc27b83d28057) (w 0x2a444f4033893e 0x58c33b82a107f6 0x1b5418b839f077a 0x1e2c3a987810ea2)) (q (w 0xdd425d8737003a 0x2f427b879910b6 0x224400f87730ff6 0xd601587090a06) (w 0x128424d834f0e85 0xdd401a83111222 0x1e2c42d831f0a06 0x7405e87950a4e))) (q (q (w 0xd6015870909ee 0x1e5401c846f0c39 0xcc3cc83ed0cee 0x197c27b843d1186) (w 0x1d4c3c080351122 0x21943c5801f0ee6 0x1c2425d8737003a 0x75408a401d8056)) (q (w 0x1e0038130803f 0x2242015c4fb0fb5 0x22cc210403389f6 0x7201ac49f0682) (w 0x13c400e403989f2 0x14627d801c8083 0xc13a81eb02f1 0xae066802a80a7)))) (q (q (q (w 0x27c202ac1670c6d 0x134400e402b8056 0x18e039886280b3 0x4ac4f082b50b19) (w 0x53c320406780fe 0x7204cc6c300ea 0x13f400e409d876a 0x2be273801c8153)) (q (w 0x72059c4d90039 0xec400e40b789aa 0x2f626283ba8177 0x72065c3b90039) (w 0x131428240e589ae 0x3e6269801c81e3 0x2192081c4c50f3d 0x1acc00e4115898a))) (q (q (w 0x4ce47e801c822f 0x245209dc4c51221 0x131448f4155898a 0x60631e801c82d3) (w 0x720c4c9610039 0x7bc00e41918eee 0x66626282a6832b 0x7206ac4c501a9)) (q (w 0xc4c00e40e181c2 0x37e06f801c8347 0x7200ac4c50029 0x131406241398272) (w 0x63e262818e818b 0x190a00ec92d0039 0x27421341a58ad6 0x22c0ec87ce813b)))))) (q (q (q (q (q (w 0x59401540098012 0x54c0a683968117 0x2c40cf88d48357 0x1a5c38580510046) (w 0x57431f882d028e 0x564330815f0df2 0x1e120dfc82d0082 0x12ac29581f10072)) (q (w 0x16d40ef41c18082 0x70401b81150c32 0x72e0ef81c0838b 0x12fc0e584650929) (w 0x27740f881ed038a 0xa6436f41c58956 0x19f44c7863e8397 0x206a0e7c1bf02c6))) (q (q (w 0x206c42041d5806e 0xeb446780410bc6 0x174c1a9830506ba 0xdc448c804b0b82) (w 0x8c37d86b50f3a 0xe04219848900a2 0x178c0ea898c8097 0x10cc028804b0c66)) (q (w 0x1be419a86dc8097 0x18fc1098247047a 0xe9c1ba83830052 0xe438180411036) (w 0x1ad4219804b0e0e 0x8c06b86f70df6 0x1e140b5404b80a2 0x127c29580390082)))) (q (q (q (w 0x49437c82030426 0x4a4058816302ca 0x1bdc0df867d00a2 0x35c0e7870681af) (w 0x2c437b804b0e02 0x8c41280510252 0x70c008404b80a2 0x43c08886ba8163)) (q (w 0x4461fb80ea81af 0xf7c092c8110a1d 0xc13a817882d7 0x7564058316839f) (w 0x213a0edc80b1095 0x202c47741dd9016 0x626405818883c7 0x26aa0f2c80b071d))) (q (q (w 0x202c27041e79016 0x1ae405806a83d7 0x32008c80b0021 0x202c0c7400d9016) (w 0x2c640580b0831f 0xa20b8c0d302e1 0xdd43eb890f134e 0x8620f6c3f50876)) (q (w 0x22320f7c73b01ba 0x72a0f8c18b058e 0x223423682c708ea 0xe20e5c49f097e) (w 0x53439f41f58a3a 0x7d438741f78cce 0x11b4105864483f7 0xdb422e807306ea))))) (q (q (q (q (w 0x17643fc85fb06e6 0xbdc17a80dd0432 0x7ec3a2873b05f6 0xdd423687ea83ff) (w 0x1fe42fd836d08ba 0xbd410c82038bb2 0x7ec3a282fb05ee 0xbdc17a82028417)) (q (w 0x1043aa420385f6 0xf740a6873f07ea 0x199c17a82f90406 0x7fc34e820b01a6) (w 0x1440fd87450e76 0x80e01b875483ff 0x7fe387851d03fd 0x84c25f885310e9))) (q (q (w 0xafc3aa81fd093e 0x165c143870f006e 0x17fc40b87a50c3e 0x66c17a82fb08c6) (w 0x7ec3a281ff0dc6 0x80e14c820283fb 0xdd403a85f10c89 0xbdc17a836d06e6)) (q (w 0x17f42e482030e4a 0x7fc371819b08c6 0x1d1417d82f503fa 0x14208ec11d03f6) (w 0x7dc34e41fd8a3a 0xf740f7812707ea 0x20ac39d82f905ea 0xbd401b875511da)))) (q (q (q (w 0x14408e874d05f6 0x4763a2870f0a3a 0x4720f7c51d0e1d 0x2a437d411d83f6) (w 0xd040f3411d823a 0x7bc08e41f78622 0x198c0b185e6823b 0x229c1d488bb0702)) (q (w 0x147435c80fb02ea 0x17fc2b38379018a 0x22fc2fe85db0b92 0x11843d2860b1416) (w 0x9842378193063e 0x229a0bac11d006e 0x54433183a50dc2 0x98428e8163084e))) (q (q (w 0x24643c841ef806e 0x6641c081a7026e 0x22fc0ba81ef0bce 0x176c305861f1416) (w 0x11842fe87a50b92 0x98403b846f063e 0xdc386809f0a06 0x64c0d486b90d76)) (q (w 0xe7425d851d0912 0x5d608e8459022a 0x3ae07584c70939 0x116425782a50bcd) (w 0x25c12741a7806e 0x272c1088209130a 0xecc05f828f0276 0x1aec213893d0172))))))))) (q (q (q (q (q (q (q (q (w 0xdc25d84af0a3a 0x20e44e589e2812f 0x140c08180bd0a4a 0x2e00584270852) (w 0x2e61c0846f01d5 0xdc13085e70332 0x11c4a440bd80ee 0x26240a8814d117e)) (q (w 0x12bc05e800b002a 0x147425d870d02ea 0x140c01b826108de 0x58c09086628017) (w 0x3ec08788a711e6 0x2c35d8097034e 0x262c2818077063e 0x147401b870d04c2))) (q (q (w 0x116408a839d0976 0x14dc013400b82ea 0x25e03584c0804f 0x14740ef800b0e3d) (w 0x13fc08a40bd8546 0x10dc2648364817f 0x3ae14e80cd0e5e 0x2fe0ef80bf0b69)) (q (w 0x146c2f380010fb9 0x19fc38b803704c2 0x11c08e86130a3a 0x184c320814902a2) (w 0x2fc04c83a100ea 0x5401b83db01a2 0x36c49140998a3a 0x6b40a480bf8546)))) (q (q (q (w 0x84c116820f0c82 0x20b4309805b05d2 0x5433f80010a06 0x9841ed851d0e2e) (w 0x40e08e851b006e 0x40c27f814b017d 0x140c416803704c2 0xdd40e882a2817f)) (q (w 0x10f427f88bf0c26 0xc240a881530356 0x14740ef80bf0e2a 0x140c062803704c2) (w 0x228c44281ea817f 0x26405f871f093e 0x77c062896301ae 0x1f9204cc0690a3a))) (q (q (w 0x190411e89930386 0x147424f84ff00e6 0x2fe0ef803700d2 0x55418882fd07d5) (w 0x267c35d83b70276 0x13fc01b851d046a 0x40c44280108207 0x262c03480730c82)) (q (w 0x26434c81df088e 0x262421441038a3a 0x83410789cb035e 0x1ecc30a4121802a) (w 0x8e41d1861300b6 0xdc13081210426 0x48624d82a30a3a 0x83435d89cb1279))))) (q (q (q (q (w 0x19040908235133e 0x140c27f810300e6 0x1a6405f83a100d2 0x44a05fc51d0132) (w 0x342081c429127a 0x2fc089c51d0d86 0x100407540998132 0x1aec1db817c817f)) (q (w 0x10f2075c0990a3a 0x964114412183ca 0x55608e89e10a6e 0x5d608e858d017d) (w 0x5d438a83090241 0x754320832b02aa 0x91445b807300f2 0x20b434c89230cfe))) (q (q (w 0x1ae438b80151312 0x3b4073803704c2 0x3ac007801b01de 0x6e28e81df0132) (w 0xd6408981d90341 0x77c41d81df0036 0x614018401b8036 0x26647c86e48063)) (q (w 0x474040807b0a5d 0x2061d2811080f7 0x5b40b989e90d91 0x3ae280882c81cf) (w 0x1dec03c807f004d 0x37447385610bae 0x1b4404f80510ec6 0x1c1c08786ab01f6)))) (q (q (q (w 0x9e08e83a1027a 0x9c12f80510ec5 0x1c1c3c4810f0d56 0xe8401c83a1027a) (w 0x9e1d080cb084e 0xfc204fc19b02e1 0x4742bb40ed823a 0x44608e830681df)) (q (w 0x16da089c11d103d 0x4742974121823a 0x55608e836a827b 0x74a02fc11d00bd) (w 0x4742c6416d823a 0x2ae08e80aa82e3 0xe9a026c11d0099 0x4740dd4173823a))) (q (q (w 0x608e800082eb 0x19a003c11d000d 0x15fc0fb4067823a 0x37440688e6823b) (w 0x61614c84ca82fb 0xf7a043c087127d 0x6862cf85d50d9e 0x2841f08021000d)) (q (w 0x155429f85db01ee 0x1e06688f70b2a 0x5da010c3810b1d 0xfd43e540a18afe) (w 0x19d43bd812682ef 0x6a60ec857a834f 0x3420d6c79b01a1 0x6040e741af847a)))))) (q (q (q (q (q (w 0x73a0ddc1df0976 0xf7c1d2800311c6 0x1a2446585610bae 0x1d8406e871d0376) (w 0x1aa425d87050066 0x1043c941bb8296 0xcc3b081bb07ea 0x176c09b404183be)) (q (w 0xe414487870b2a 0xa7400181df04a2 0x19cc3b080d30f26 0xcc25d87050082) (w 0x44423e40338652 0x30c060833906c2 0x10ec21b859b0a1e 0x1fd430f80f501ee))) (q (q (w 0xa242ca87ff0aaa 0xa7400181df04a2 0x19c1ad40418802 0x2fc14e80070452) (w 0x229c35c871700ba 0x1e28e85e7105a 0x2302033c3750c75 0x14c444f40bf82e6)) (q (w 0x175c0c283de8183 0xc2061c7b70a76 0x26b2018c4bb045e 0x25a057c0af05b2) (w 0x37402540f7847a 0xb9411681a48097 0x634328411185ce 0x5dc46a41858fbe)))) (q (q (q (w 0xff409041778706 0x19042ae88d48243 0x14403b418d8b3e 0x5ea0ddc0dd034b) (w 0x1afa0e1c59901be 0x20d443a41d18b32 0x5a60b488d103aa 0x127c038803d0275)) (q (w 0x1c6487887a807b 0x147401e813f038a 0x24c450c887a8277 0x4ec0e9c1c5121e) (w 0x1fd4482413b8a3a 0x61c085a70002 0x4f42f6807f0d25 0x3fc07e88cf02da))) (q (q (w 0xffc0b8407f8236 0x48207ec6b111b2 0x171c463835107fe 0x1fc07e816d00f2) (w 0xb3c11588730a66 0x1e60c582e905a2 0x16c00a867f0002 0x1c5c24485010dee)) (q (w 0x1c541c087230d72 0x1fe28e813b0e3e 0x6d4026834f12f5 0x1c5c09486c30446) (w 0xe2026c3810d72 0x1fe01c861300fe 0x3740f881d30319 0x13fc13080770dee))))) (q (q (q (q (w 0x8a207ec51d0a02 0x198c474805d0da6 0x190406e81630076 0x1bdc02d80dd0f6a) (w 0x13fc03b851d0e3e 0x1fc28080fd04c2 0xee01c86130072 0x236a03fc2e103e5)) (q (w 0x77a07ec44b089a 0x19d207fc0390076 0x344111848502c6 0x1cc1c189428237) (w 0x21c2818641025e 0x1c5437b82c90246 0x124c1a7851d0e46 0x3fc08a849f0b6a))) (q (q (w 0x60c16e408783be 0x2234434806b1312 0x63c24f802902d2 0x1cc40a41218afe) (w 0x54090823d0c82 0x1c540f8859f0c66 0x71432f81290e46 0xd3c2da81a9010e)) (q (w 0x3fc08a849f0926 0x342043c1df0a3a 0x1c7c08a80bd009a 0x1bdc02d8078809b) (w 0x5433f8001009a 0x1c5c13084890702 0x3fc043871f0d72 0x1e61168098809b)))) (q (q (q (w 0x77c2f3851d0099 0x22b43c282dc809b 0x81a043c90f111a 0x20b4081802b1396) (w 0x18a4068800b073a 0x454023862d02b6 0x4a40ef80150a3a 0x14ac15183a108de)) (q (w 0x242005c52909ba 0x1cc30a81190a96 0xe14116896b0372 0x126c00581630c82) (w 0x5433f82c70a56 0xa8c1d0846f0a3a 0x277c0e4850e8017 0x168c2d287b7107e))) (q (q (w 0x2482015c46f05ca 0x34408d864102ea 0x11c15080bd02c6 0x11bc005802b00b6) (w 0x1c5c35c80870742 0x77c28e80150546 0x2e02680ff04c2 0x184a026c2370d7d)) (q (w 0xc2c070400b8016 0x14ac09685288123 0x2c0544099858e 0xb0c09588c081c3) (w 0x109a081c3f50702 0xc163852901ca 0xfd40d081f10316 0x78c0f340e581ba))))))) (q (q (q (q (q (q (w 0x109c02980bb116e 0x1c8c44c80e50e2a 0x5aa05dc6f700ee 0x39606e83f50d9e) (w 0x198c0b180650c81 0x1c5421383a5007e 0x2ec38f846f01ca 0x1dc07086f700b6)) (q (w 0x3fc391871b00a2 0x62201fc0fb0016 0x188a032c8b711a2 0x127c43a852b016e) (w 0x1a2c18f8102816f 0x21fa05dc129107a 0x3960d8867d0376 0x8dc11e80190fdd))) (q (q (w 0x19405b804b0426 0x16640c08077039e 0x4a421380df013a 0x1fe443040199132) (w 0xf8c0b185d90eea 0x19e44aa831f0cae 0x1e5c385839101ba 0x241206fc34f0f1a)) (q (w 0x16a42f1818b1386 0xfd408485dd0baa 0x38c0df87008213 0x37c08481cf0096) (w 0x2740c083a500ee 0x39421380190852 0x40416082bd01c2 0x3fc09480fb007e)))) (q (q (q (w 0xe2c38940198016 0x27611e81ca807f 0x109206fc6690d6d 0x25c0ee894d016e) (w 0x127c09988d10052 0x14412f8076812f 0x1c2c07f878d0016 0x3dc06840e381c2)) (q (w 0x4cc07180830596 0x2c2bf8649093e 0x1c040df80868107 0x7c40258703026e) (w 0x14403b85610bae 0x3fc005855d0b3e 0x12c0d240e380a6 0x19aa084c00b01cb))) (q (q (w 0x38c09881090376 0x38400c800b0106 0xad41c080b48107 0xefc0b1877500fe) (w 0x5f446e83ab0ad6 0x1c2c18f80df00c6 0x1e0c3c687230f2e 0x1fe404180e101fe)) (q (w 0x4c42ae85e30ac6 0x26343c440e38032 0x37a084c3f5026e 0x46638a87010aca) (w 0x198404c81630221 0x21ca04cc7030e0e 0x1c5c38f852104ce 0x62c06f824d05d2))))) (q (q (q (q (w 0x4640cf80990532 0x178c07380e30212 0x175c2fc883f0b3e 0x15842b1855d0f6e) (w 0x14403b804b0262 0x2c070801901fe 0x1da041c4890106 0x1441288299049a)) (q (w 0x20c32480030cd6 0x66005801901c2 0x79a041c00b00a1 0x166402640998266) (w 0x2bc0328427016e 0x3ec08086810e4e 0x4dc0d2404d8e1a 0x39409885610bae))) (q (q (w 0x1cc439c804d01c2 0x64395800b01fe 0x1dc3e18102809b 0x5cc46c40b780a2) (w 0x20c03b40df87ea 0x1cd42be80b701be 0x1c3435e800b009a 0x1cac07f87310e72)) (q (w 0x744043404d8032 0x3fc3938091121e 0x20e026800b0032 0x199432183fb1051) (w 0x404340815902ba 0x33c1fd880e816f 0x18432181630cca 0x14403b87c3016e)))) (q (q (q (w 0x3fc39c800b0e1a 0x640418735009a 0x1aa005c0190e66 0x6624f81c70266) (w 0x16f41b8831d01dd 0x942b183530ff2 0xdc005404d826a 0x217444b884880d7)) (q (w 0x197c43440838446 0x59c32040b7893e 0xa744bb8073019f 0x1c8c0b2866300ba) (w 0x20b427f80770a3a 0x38601b80390976 0x13fc03b40e38bce 0x58445f40e581ba))) (q (q (w 0x4bc0bb80071246 0x4a425d84ff00ee 0x38c072851d0e46 0xcc341400781c2) (w 0xdc00380388067 0x1e01c84bb105a 0x38616580730c69 0x1e5a019c51f0065)) (q (w 0x55c33c40e3826e 0x20421340e58d1e 0x14a2040c78d01ca 0x39621382d701f2) (w 0xdc00380810176 0x25d2040c07701f6 0x4a4028808101ca 0x206080851d01f6)))))) (q (q (q (q (q (w 0x20407d80e50d09 0x552040c51d0202 0xad44c68917078e 0x1e0c03f8381063e) (w 0x1dc24480070f1a 0x1c03b80370212 0x1fc071878880ff 0x15742eb87f90bc6)) (q (w 0x37447385610ac6 0xdc003805100ee 0x203c0b089b080ff 0x1fe4031831f0c96) (w 0x1dc06e88e70ac6 0x1db43b8877500a2 0x18e01b800700fe 0x1c2c03b89c301bd))) (q (q (w 0x1c0c35a870100a2 0x147401b808100c6 0x18e01980070976 0x3c203fc2d71119) (w 0x12a040c4bb0556 0x12e02880770976 0x3dc0328989011d 0x4cc2bf80570162)) (q (w 0x223403f899305a6 0x128c11d8129093e 0x147402bc037000e 0x5ea032c0630066) (w 0x90c11f862f003a 0x147424f85b5012e 0x18c01980650bd2 0x21d402c80b6803b)))) (q (q (q (w 0x127c099823b01ee 0xa2c13280aa8067 0x1240cd807d051a 0x61c19b84428093) (w 0x3422a80c702c2 0xf9c0ea86bb0086 0x197c1f283b7075e 0x5400d839d0042)) (q (w 0x198c0188711022a 0xdc391871f01b6 0x32438a80070e36 0x7437b80dd00ee) (w 0x3600e81910976 0x158c1a7883f0c8d 0x3c400d8135004a 0x11bc38a84bb022a))) (q (q (w 0xdc39180070e36 0x4bc4cc4021803a 0x34010805100ee 0x1c6c38f87150136) (w 0x3600e8037000e 0x68c0bc80cb11c5 0x34010c1df0006 0x584362400d8976)) (q (w 0x1c5400d809b0b06 0xdc391871f08de 0x1c6c00680d10336 0x198c06e8077000e) (w 0x7425d86f7019a 0x4d2018c01d0322 0x159c2cb81310092 0xd74027804c8087))))) (q (q (q (q (w 0x7a40838025078e 0xc404d86c312fe 0x1c5438b81290912 0x34068819b0e3e) (w 0x7438d84bb0dee 0x3625d8021000e 0x16d411d8161016d 0x198c0c88021822a)) (q (w 0x12ec37b8007019a 0x250a012c01d001a 0x6c1a7802906ea 0x2043f687ab0476) (w 0x1c5408a80210b6a 0x3402b8021806e 0x972018c007003a 0x1614146816f000a))) (q (q (w 0x1584299853b0ade 0x41c0f082930536 0x1b0c41b8809138e 0x8401880d10336) (w 0x1ae438b8129004a 0x12ec37b80070e36 0x3400e80370e46 0x1a44e840058912)) (q (w 0x10c09a828d01a2 0x91c2ee85670b2e 0x1c5438d8185026e 0x94400680370e46) (w 0x14403b80dd0006 0x1bdc003800503be 0x22c001c4bb003a 0x33a002c4bb0dee)))) (q (q (q (w 0xa7446b856111aa 0x1bdc00181651246 0x1401b87230976 0x360b28002800b) (w 0xa7400ec125024d 0x1dc39186630fe6 0x14403b831f001a 0x12ec37b80070e36)) (q (w 0x1c8c2378005006e 0x1c38d871f006e 0xa010c1fd000b 0x1cc02a402582be) (w 0x1c080883d04be 0x9601281290006 0x193c370890b0d81 0xc63c4878d0ce2))) (q (q (w 0xc7c12f80e1101d 0x15842eb81670062 0x1dc012800d0262 0x12c01b80070042) (w 0x3600180050a3a 0xc7c03081670c7d 0x14433e80770202 0x343818707037e)) (q (w 0x147400180070976 0x6c2c74005800a 0x10f404081db06ea 0x31408e818f0fda) (w 0xc003811501aa 0x262003c037000a 0x594028849f006a 0x1c01b80050006)))))))) (q (q (q (q (q (w 0xc0c17f87ec8007 0x12ec02980050006 0x2d2002c8a70007 0xe04467831f01fa) (w 0x2fa003c3f307de 0x14403b898307ea 0x270435386990d22 0x26b2006c0030eb6)) (q (w 0x25c02c82430c5e 0x860e080330f1e 0x3d414480a5036d 0xc32940258786) (w 0xce25d806c8063 0x3c00980a102fd 0x13d43d5400f802e 0x13fc0eb40138ece))) (q (q (w 0x264428682a3098e 0x179414e85d50f6e 0x1f8401b82610bc6 0x1c7c33186410026) (w 0x140a7814b0a3a 0x28c38d40058bce 0x4e33186410e46 0x14001800d0d5d)) (q (w 0x5e18f80be801b 0xa74069802510a9 0x5c02286710f1a 0x17543d287b701ce) (w 0x178c2f285570b2e 0x1dc4d9843b0bda 0x4c01ac051004b 0x53c053814b0976)))) (q (q (q (w 0x1c7a009c005001a 0x53c0538013006a 0x1425d800d0296 0x360028039006e) (w 0x1dc4d9831f0039 0x1dd40a5866d00a2 0x1db400186a310ce 0xdc01c87710f5a)) (q (w 0x82002c005001a 0x1a6434f800d8a3a 0x2702009c0050006 0x8ec05b4021914e) (w 0x16443a40358b6a 0x14021c035022a 0x5ea022c013029e 0x7143ab8035121e))) (q (q (w 0x4c0028045029e 0x1da018c0310027 0x1b9c020805101a6 0x77c08586490736) (w 0x52c00980050556 0x10a009c031028a 0x1a0c00186a3029e 0xc40fa87148063)) (q (w 0x72002c0050026 0x14403b83fb1306 0x59432d829d114e 0x1abc35586a708de) (w 0x11bc33a40138006 0x11bc0d34031813e 0x167428e8090806b 0xc34c81c5121e))))) (q (q (q (q (w 0x234068404182a6 0x11611b80d08087 0x342024c08901a1 0x2544068404b840a) (w 0x13e30c80d0809b 0x34202ac9a701a1 0xbc0684057932a 0x16649480d0805f)) (q (w 0x342008c01101a1 0x228c068406180da 0x2600480d080c7 0x342032c1ed01a1) (w 0xcc0684069817a 0x1b609f80d08067 0xf2039c1f9012d 0x274068403d83f2))) (q (q (w 0x32c087842680fb 0x894125851680ff 0x205c03a8943069e 0xe0c200843b0bda) (w 0x1d4006870680eb 0xcc0a586610dee 0x1a5c37e814f0c7e 0x12ec00287010006)) (q (w 0x3401b870a801b 0x27bc00284bb0e0a 0x4a002c4bb000a 0xc01080050082) (w 0x15fc0028153006e 0x1a5a006c4bb00a6 0x12ec001800d02a6 0x279c3134003800a)))) (q (w 0x1a82002c46f0a1e 0x229c00283f500a2 0x1a9c35786a30d56 0xa04001800b005a) (w 0xb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,97020761645104867702480925),(1,193),(2,9150666050929377394743),(3,7464798344880947003146503763730519),(4,8671005642624014049326),(5,16644571167),(7,1925315),(8,810742502202130478),(10,1286259),(11,282281462375986494279235624994),(12,8892389096104406425714),(13,14429347855),(14,299612924825390815511258259481),(15,4169432573505733533710),(17,14362787926),(18,337598327834239416653535028874862595104823),(19,16107331696),(20,132506923434160),(21,68006541974352115892977720),(22,9150449851754554531870),(23,1058442679187234862),(24,6288141234294520544311937390272559),(26,6937178365186571250554782953955383),(27,249),(28,1892466),(29,1117021915707867167),(30,614091105937159024280542797871),(31,4169432588350281678865),(33,87420772081710),(34,132503030800430),(35,1116976274834145337),(36,87420906364974),(37,97318255845422),(38,7157994304219489812526),(39,1117025214175485998),(40,1761394),(41,1917110),(42,8892141388778313203742),(43,716152614697680912),(44,1040428280677720110),(45,1116998272918437945),(46,4464630027627306311705),(47,2028369718219765427300904573444102),(48,100066228879406),(49,1085460428459401262),(50,7139990060061735200018602857447454),(51,72846488039968137544212536),(52,1080990366687977518),(53,1572895),(54,1085496718316085294),(55,36574175471427284195876889),(56,1085496714356654138),(57,8892389096104875933743),(59,1753174),(60,4169401060404111015953),(61,1751926095852224527),(62,72846451254584522050035758),(63,10671513714),(65,4169432570756887560206),(66,14429978688),(67,9150670557278186766492),(72,74962293205220157346357362),(73,111230030553349177599197214),(77,131947905556538),(80,94018043199622),(83,131956428898385),(84,1499250),(86,8855148803290908991518),(87,1085496714960543858),(89,15235440754),(91,8892389113700283711632),(92,36574249303442874983710807),(95,2312449739784081361135498978353186),(96,36573252963064271212003350),(97,1042382087327481035551121268758),(101,14161174642),(107,87421577379898),(108,11437373171306787553299),(109,4464621029226963197977),(116,7158160953350030549130),(117,15503089718),(118,14942407690241203429452),(120,1117019165787865203),(130,1950120765420961839),(134,9150296712868308394014),(137,1747451636638908488),(138,15436898419),(139,16712040562),(146,1544801199621603384),(147,12618117929805699014681),(151,1117015867252219962),(156,66528104685657),(170,826975986466580972401920114758),(189,124806650757288),(202,16711647346),(204,1117015867252432985),(211,846823530906563873359207784503),(213,1117016414861123641),(214,1085460979356147758),(215,132503030603822),(217,132506923581487),(222,34154552733074675485499430),(223,123707273224246),(225,1085492316041617522),(226,1974445),(229,8892389086205579894839),(230,106394622747099001271402576),(233,1085496718315888698),(239,1917043),(248,11807001703885046292535),(271,96768164479022),(299,13208332681419566800943),(304,16643981427),(312,100616522227758),(330,9002520058712981733424),(344,299616552525281456820524163089),(368,1585333595798208599),(397,131951059804241),(452,122114716163302961300955206),(456,3210026235790281293849),(464,16107069552),(526,8892195431967533416464),(673,87421510377614),(676,3481873),(679,4169450602748791193647),(685,3416349),(702,1080969470195408960),(703,195),(704,864770297587687439),(712,113643491624268673533354039),(715,3547447),(724,3547457),(735,1080944184179867760),(744,1116972981198831736),(746,3383639),(749,3514711),(755,15033327712),(771,11142297321521979711530),(775,1441187618846343197),(777,12885844032),(781,1080969473349263407),(792,36574175471422335386845231),(793,3383631),(797,72846488431799447537066040),(821,15704965174),(905,4169432579004432842769),(978,3383655),(980,130870020295329207393058863),(982,9150621011627119288416),(984,9150666047626010296409),(991,1950094376739209245),(992,3383599),(993,1035945574924869696),(1002,36573843430029008950460454),(1006,1441214007528063023),(1009,11437526296992653131814),(1013,132506923630800),(1014,132506923581642),(1017,1117010365533331514),(1018,3514721),(1024,4464634531777360658488),(1026,2398324453952576495638),(1027,2810167),(1034,1504255606821888014),(1035,3547439),(1037,9150593984536427307062),(1040,9150301218122102784120),(1043,8892393622245565890716),(1046,12214755382),(1047,1035913683047817277),(1055,3481969),(1071,1116976274834137143),(1079,132506923581610),(1090,1933493),(1106,1540287703315832914),(1107,10604142622),(1108,87421241942158),(1112,1544801198547673144),(1119,9664618512),(1149,4464580488581832212536),(1154,1585333595798167632),(1158,4169432570757491589137),(1159,16175161525),(1169,10201489432),(1179,8486466127797655748697),(1181,8855473083357954695207),(1188,508963936860045329),(1193,1441187618846277661),(1203,86871082655759),(1222,193521630584920),(1241,1117015867252736089),(1249,1080963972637270070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x36001800b114d 0x4e05780550395 0x1f402880650045 0x7c42d387f50d46) (w 0x1a6c1408005001a 0x86001800b0d5e 0x14421f82570045 0x167c3d280210366)) (q (w 0x3434d828103e2 0x2c35786a7000a 0x1ec421d40058006 0x178c0a081430636) (w 0x64c109821e8043 0x10600186128067 0xfc4918149117d 0x1c6c38f846f01b6))) (q (q (w 0x147402082990e2a 0x205202ac261000a 0x167c32086330036 0x1c5439181f100fa) (w 0x6cc07887ed069e 0x1540208281022a 0x144097401b8a3a 0xa0402d870d0c62)) (q (w 0x1ca2020c7230006 0x15f409c801700a2 0x1c3435e87310e56 0x52432040558006) (w 0x11bc037803f0cc6 0xba2032c71b0136 0x16a42cb87e30066 0x164447d86290572)))) (q (q (q (w 0xa04028802307ea 0x32c21340338532 0xcc03f805680df 0xfe14c846f007e) (w 0x5042f687bf0d0d 0x6c0288025039a 0xfc1c080050502 0x6c02a829900ca)) (q (w 0x1c4c325403f800a 0x26cc00e4057814e 0x15c0a487590cda 0x1eb40288759063e) (w 0x15414c803f0eda 0x1a2a00ec0050036 0x17542d480210c1e 0x29c0a480350bba))) (q (q (w 0x4e40288023002e 0x1e242df80430066 0x1c7c3b886d1004e 0x6c02a8299003a) (w 0x7600282810012 0x86410806f0ba1 0x167c217863302a9 0x1a3c32b860f00f2)) (q (w 0xfbc1f981410292 0x8c012831f002e 0xc39c848900a2 0x1dd41c087830db2) (w 0x1400d878d0f2e 0x9600e87230502 0x1e02880070045 0x18cc41f87f50876))))) (q (q (q (q (w 0x254c2cf85a50b4e 0x50432b868f045a 0x1224012885f0292 0x1c8c00282810036) (w 0xe043c680030e72 0x7600e87970eea 0x10430382bf0379 0x167c3e082230336)) (q (w 0x1440e640258fba 0x169c3fa80250702 0x9e00e801b0fba 0x1e240188807034d) (w 0x5c3ea80a70292 0x4e40288023063e 0x1e24368871f0532 0x1401382811276))) (q (q (w 0x7400d80550532 0x1db40128770804f 0x6c02a8299004e 0x1c4c64025803a) (w 0x1ea42e585ed0c2a 0x1e3439184890502 0xc39c87970446 0x6c00e80250eea)) (q (w 0xe0c20e8028800f 0x1f0c1fa80bf06ea 0x1c3435e87310e56 0x19c482401d8006) (w 0x2cc212402587ea 0xc7c1b6834f0fda 0xe22013c0510046 0x1fac31d80ed08da)))) (q (q (q (w 0xc7c013837506f6 0x943b4876d0c96 0x169c31987a50fea 0xa640f8807d0b3e) (w 0x8c24f8489003a 0xa0400d800700a2 0x18c4878010803b 0x2400e80210086)) (q (w 0x71400d80050502 0xf040894005800e 0x36445282e100f6 0x1fd41bb837d0402) (w 0x5c40b85970bb6 0x95c1fa85ff0bfa 0x1cc10980850046 0x1cc439c872b0336))) (q (q (w 0xc38686bd0e5a 0x10fc007801b0502 0x2600380050366 0x1db200ec01b00a1) (w 0x74011802504ae 0x167c2d387a50fea 0x127c14081f10532 0x1c00281b3087e)) (q (w 0x17fc12b401d8012 0x14410980230f52 0x74391878d00e6 0x3c00d82810012) (w 0x1c00281b3087e 0x18e4056890c800b 0xac166867b02ba 0x21a003c6ab08de)))))) (q (q (q (q (q (w 0x1445380070026 0xb434d86a70d32 0x2614080030016 0x6cc04881c3010d) (w 0x1a6400288a7000e 0xa04016869b0d3e 0xc00586a70012 0x49c1fd81248013)) (q (w 0x1f0c0a681ab0cca 0x184c23780510046 0xa0400187310e6a 0x2522007c009000a) (w 0x1c6c38f864108de 0x126c1fd82b08027 0x14ac32c863709ba 0xac16382cd0a52))) (q (q (w 0x69c1fd88b08037 0x4c14c801b0cea 0x137414a401b8532 0x193c400822d070a) (w 0x6c3c4882f126e 0x4c28e80510046 0x3c14c814d02a2 0x140048281028e)) (q (w 0x6e0a38086801f 0x240028003001e 0xf8407980948013 0x17c08f831f070a) (w 0x156c2a4819d032e 0x94c16088050baa 0x167c2d085a504aa 0x183c0698391045a)))) (q (q (q (w 0x1a3c33c8657059a 0x8c0a681510356 0x1e5c1308051028e 0x1ce439180050502) (w 0x1b64001800b0d5e 0x6c004878d0f06 0x2c00280090d5e 0x150a002c0370006)) (q (w 0xbc02c804d01ae 0x84c11688bf0092 0x5433f800105d2 0x1c3402d871f0d32) (w 0x1c5c38887150e46 0x1474001803b0912 0x229a004c0050502 0x3e00280030076))) (q (q (w 0x30200dc4ff0009 0x248c3f9805d01a6 0x1c8c386805b029a 0x6c01180090006) (w 0x2628e800f0502 0x140e2806d00e1 0x1c52004c51d0012 0x1c8c38b84890002)) (q (w 0x1fcc06980c28003 0x53449184ff0046 0x542d1867f0002 0x1c3402d871f0fba) (w 0x2445382810e46 0x147400180050076 0x140e9803c8003 0x428e80090006))))) (q (q (q (q (w 0x127c0a388268013 0x1a640048001038a 0x147400180050076 0x12000c0050072) (w 0x14a000c00109e6 0x45a000c0010502 0x652002c54f0936 0x1a5a002c005058e)) (q (w 0x3e27b800980d6 0x360008003001a 0xc00580a90d2d 0xc007800d0002) (w 0xc004400d8002 0x441640098002 0x2e4280871a801f 0x1dc130851d0332))) (q (q (w 0xdc1d0800f0a06 0x403040158bce 0x2a400ec00d0037 0x540284021802a) (w 0x5c002881a8047 0x1bdc35a89c30e06 0x5400080030df2 0x1601180770042)) (q (w 0x1400bc0150151 0x1c1a002c0150072 0x160008005002e 0x400280a90e01) (w 0x1a40074005802a 0x4c0a68046802b 0x4e28e80050e46 0x5e00a80a90011)))) (q (q (q (w 0x5400b80a90035 0x1c2c0d5802a802b 0xb343818009006e 0x1be437b81bf0cfa) (w 0x1400087070006 0x185415d81048013 0x58c4b380930106 0x11bc1118007021a)) (q (w 0x1a9c34c869b0d56 0x14001800b0d5e 0x1f0a003c037002a 0x160400f851d00a2) (w 0x11bc0a8861b0c86 0x1c3439a87310e72 0x544003400b8006 0x1c0058013000a))) (q (q (w 0x240548005002a 0x20b401c4005806e 0x1428080050002 0x3a445480a0800b) (w 0x3c13881ad005e 0x6bc0068049043e 0x42003c1df000a 0x2dc0258045110a)) (q (w 0x14027849f10de 0x1e0ef8007022a 0x1c08a81b30009 0x1404007400783be) (w 0x21c0ef4007800e 0x4001814701d6 0xdc003800d000a 0x904442817a800f))))))) (q (q (w 0x1cc24f81b30032 0x2fc1c1863f0cd6 0x14403b881b063e 0x1c0400e86b5000a) (w 0x2600380010dee 0x6fc00280870cd5 0x400187030012 0x400380a88003)) (w 0x400380388003 0x57f006e 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h39 h55 h59 h61 h80 h93 h95 h109 h110 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400370 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1154 u31 31) u55 55),Z2242,Z3794⟩,⟨(R u39 Z319 39),Z1341,Z2693,Z3946⟩,⟨Z621,(R u98 (R u65 Z1694 65) 98),(R u127 (R u123 Z3062 123) 127),Z4041⟩,⟨(R u82 Z902 82),(R u39 Z2019 39),Z3542,Z4148⟩⟩,⟨⟨(R u1 Z92 1),Z1190,Z2273,Z3860⟩,⟨(R u1 Z411 1),Z1413,Z2782,Z3970⟩,⟨(R u80 Z698 80),(R u39 Z1764 39),(R (R u61 (R Z3149 u45 45) 61) u62 62),(R Z4062 u93 93)⟩,⟨Z940,(R Z2061 u103 103),Z3615,Z940⟩⟩,⟨⟨Z175,Z1224,Z2513,(R Z3902 u93 93)⟩,⟨Z471,(R u61 Z1466 61),(R (R Z2909 u119 119) u128 128),Z3992⟩,⟨(R u80 Z804 80),(R u98 Z1836 98),Z3339,Z4086⟩,⟨(R u82 Z999 82),(R u34 Z2122 34),Z3670,(R u82 Z999 82)⟩⟩,⟨⟨Z261,(R Z1286 u93 93),(R (R Z2619 u55 55) u59 59),Z3923⟩,⟨Z534,Z1617,(R Z2990 u62 62),Z4019⟩,⟨(R u80 Z820 80),(R u34 Z1916 34),Z3463,Z4119⟩,⟨(R u18 Z1077 18),(R (R Z2195 u47 47) u59 59),Z3756,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),Z2254,Z3823⟩,⟨Z334,(R (R Z1364 u31 31) u59 59),Z2700,Z3956⟩,⟨(R u109 Z648 109),(R u98 Z1730 98),(R (R Z3092 u59 59) u64 64),Z4047⟩,⟨(R u82 Z909 82),Z2029,Z3560,Z4154⟩⟩,⟨⟨(R u1 Z103 1),Z1199,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3864⟩,⟨(R u1 Z421 1),Z1432,(R u126 Z2793 126),Z3976⟩,⟨Z724,(R Z1795 u103 103),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4068⟩,⟨Z960,Z2080,Z3619,Z960⟩⟩,⟨⟨(R u1 Z205 1),Z1229,(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨Z512,Z1501,(R u61 Z2919 61),Z4005⟩,⟨(R u80 Z808 80),(R u98 Z1840 98),Z3395,Z4093⟩,⟨(R u82 Z1011 82),(R u34 Z2134 34),Z3686,(R u82 Z1011 82)⟩⟩,⟨⟨Z300,(R u18 Z1297 18),Z2624,Z3927⟩,⟨Z550,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u126 Z3003 126),Z4025⟩,⟨(R u80 Z825 80),(R u98 Z1937 98),Z3488,Z4133⟩,⟨(R u18 Z1094 18),(R u123 Z2212 123),Z3762,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1181 u95 95) u119 119),Z2261,Z3830⟩,⟨(R Z377 u16 16),Z1394,Z2736,Z3961⟩,⟨(R u109 Z659 109),(R u98 Z1736 98),(R u123 Z3099 123),(R Z4052 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2053,Z3575,Z4159⟩⟩,⟨⟨(R u65 Z126 65),Z1212,(R (R Z2354 u45 45) u62 62),Z3875⟩,⟨Z429,Z1440,(R (R Z2880 u55 55) u64 64),Z3981⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1803 34),Z3318,Z4073⟩,⟨Z970,(R u109 Z2096 109),Z3635,Z970⟩⟩,⟨⟨Z218,Z1235,(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨Z521,Z1514,(R u123 Z2940 123),Z4009⟩,⟨(R u80 Z812 80),(R u39 Z1856 39),Z3428,Z4097⟩,⟨Z1038,(R u98 Z2151 98),Z3704,Z1038⟩⟩,⟨⟨Z308,(R u18 Z1308 18),Z2656,Z3934⟩,⟨Z565,(R u80 Z1649 80),(R u127 (R u123 Z3045 123) 127),Z4030⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3496,Z4137⟩,⟨(R u82 Z1113 82),Z2226,Z3771,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1186,Z2267,Z3848⟩,⟨(R u80 Z388 80),Z1401,(R (R Z2752 u119 119) u125 125),(R Z3965 u93 93)⟩,⟨Z679,Z1746,(R Z3123 u128 128),(R Z4058 u93 93)⟩,⟨Z934,Z2057,Z3591,Z4165⟩⟩,⟨⟨Z158,Z1216,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3897⟩,⟨(R u65 Z447 65),(R u61 Z1454 61),Z2897,(R Z3985 u93 93)⟩,⟨(R u80 Z751 80),(R u34 Z1815 34),Z3328,Z4077⟩,⟨(R u18 Z983 18),(R u109 Z2109 109),Z3642,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1251,Z2594,Z3918⟩,⟨Z528,(R u126 Z1545 126),(R u123 Z2952 123),Z4013⟩,⟨(R u80 Z816 80),(R u109 Z1898 109),Z3445,Z4115⟩,⟨Z1065,(R Z2166 u110 110),Z3721,Z1065⟩⟩,⟨⟨(R u39 Z315 39),(R u82 Z1329 82),Z2681,Z3938⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3055 123) 127),Z4035⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2014 39),Z3536,Z4143⟩,⟨Z1129,Z2231,Z3787,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1155 u31 31) u55 55),Z2250,Z3799⟩,⟨(R u39 Z320 39),Z1343,Z2695,Z3950⟩,⟨Z630,(R u98 (R u65 Z1695 65) 98),(R u127 (R u123 Z3063 123) 127),Z4044⟩,⟨(R u82 Z903 82),(R u39 Z2020 39),Z3543,Z4149⟩⟩,⟨⟨(R u1 Z99 1),Z1191,(R u109 Z2320 109),Z3861⟩,⟨(R u1 Z414 1),Z1421,Z2783,Z3972⟩,⟨(R u80 Z700 80),(R u39 Z1765 39),(R u126 Z3221 126),(R Z4063 u93 93)⟩,⟨Z948,(R Z2062 u103 103),Z3616,Z948⟩⟩,⟨⟨Z176,Z1226,Z2525,Z3903⟩,⟨Z472,(R u61 Z1467 61),(R (R Z2910 u119 119) u128 128),Z3995⟩,⟨(R u80 Z805 80),(R u98 Z1837 98),Z3341,Z4090⟩,⟨(R u82 Z1000 82),(R u34 Z2125 34),Z3680,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1288,(R (R Z2620 u55 55) u59 59),(R Z3924 u93 93)⟩,⟨Z543,(R (R Z1628 u31 31) u64 64),(R u126 Z2992 126),Z4020⟩,⟨(R u80 Z821 80),(R u34 Z1917 34),Z3464,Z4120⟩,⟨(R u18 Z1081 18),(R (R Z2196 u47 47) u59 59),Z3758,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1178 u119 119),Z2255,Z3826⟩,⟨Z340,(R (R Z1366 u31 31) u59 59),(R u61 Z2708 61),Z3957⟩,⟨(R u109 Z651 109),(R u98 Z1731 98),(R (R Z3093 u59 59) u64 64),Z4048⟩,⟨(R u82 Z910 82),Z2031,Z3561,Z4155⟩⟩,⟨⟨(R u65 Z115 65),Z1200,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3866⟩,⟨(R u1 Z423 1),Z1433,(R u126 Z2794 126),Z3977⟩,⟨Z735,Z1799,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4070⟩,⟨Z961,(R Z2085 u45 45),Z3620,Z961⟩⟩,⟨⟨(R u1 Z207 1),Z1232,(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨Z513,Z1502,Z2922,Z4006⟩,⟨(R u80 Z809 80),(R u98 Z1841 98),Z3399,Z4094⟩,⟨Z1023,(R u34 Z2135 34),Z3688,Z1023⟩⟩,⟨⟨Z302,(R u18 Z1299 18),(R Z2643 u119 119),Z3929⟩,⟨Z555,Z1643,(R u126 Z3004 126),Z4027⟩,⟨(R u80 Z827 80),(R u98 Z1943 98),Z3489,Z4134⟩,⟨(R u82 Z1103 82),(R Z2218 u111 111),Z3763,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1182,Z2262,Z3831⟩,⟨(R Z378 u16 16),Z1398,(R (R Z2747 u119 119) u125 125),Z3962⟩,⟨(R Z665 u93 93),(R u98 Z1739 98),(R u123 Z3101 123),(R Z4054 u93 93)⟩,⟨Z917,Z2054,Z3577,Z4160⟩⟩,⟨⟨(R u65 Z127 65),Z1213,Z2435,Z3881⟩,⟨(R u65 Z437 65),Z1442,(R (R Z2881 u55 55) u64 64),Z3982⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1811 34),Z3321,Z4074⟩,⟨(R u18 Z971 18),(R u109 Z2097 109),Z3637,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1236,(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨Z522,(R u126 Z1539 126),(R u123 Z2941 123),Z4010⟩,⟨(R u80 Z813 80),(R Z1877 u45 45),Z3434,Z4098⟩,⟨Z1048,(R u98 Z2152 98),Z3706,Z1048⟩⟩,⟨⟨(R u39 Z309 39),(R u82 Z1319 82),Z2670,Z3935⟩,⟨Z580,(R (R Z1654 u95 95) u128 128),(R u127 (R u123 Z3049 123) 127),Z4031⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3505,Z4138⟩,⟨(R u82 Z1115 82),Z2228,Z3773,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,Z1187,Z2268,Z3849⟩,⟨(R u80 Z396 80),Z1403,Z2753,Z3966⟩,⟨Z681,(R u39 Z1751 39),(R u63 (R u61 Z3135 61) 63),(R Z4059 u93 93)⟩,⟨Z935,(R Z2058 u103 103),Z3596,Z935⟩⟩,⟨⟨Z159,Z1217,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3899⟩,⟨(R u65 Z449 65),(R u61 Z1456 61),Z2904,(R Z3986 u93 93)⟩,⟨(R u80 Z752 80),(R u98 Z1826 98),Z3333,Z4081⟩,⟨(R u18 Z985 18),Z2114,Z3661,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1259,Z2604,Z3919⟩,⟨Z529,(R u126 Z1546 126),(R Z2963 u125 125),Z4014⟩,⟨(R u80 Z817 80),(R Z1901 u103 103),Z3452,Z4116⟩,⟨(R Z1070 u93 93),Z2170,Z3722,(R Z1070 u93 93)⟩⟩,⟨⟨(R u39 Z316 39),(R u82 Z1331 82),Z2690,Z3940⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),(R u127 (R u123 Z3056 123) 127),Z4036⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2015 39),Z3538,Z4144⟩,⟨Z1130,Z2233,Z3789,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1158,Z2252,Z3800⟩,⟨Z329,Z1344,Z2696,Z3952⟩,⟨Z632,(R u34 Z1723 34),(R u123 Z3068 123),Z4045⟩,⟨(R u82 Z906 82),(R u39 Z2021 39),Z3553,Z4150⟩⟩,⟨⟨(R u1 Z101 1),Z1192,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3862⟩,⟨(R u1 Z415 1),Z1425,(R u126 Z2787 126),Z3974⟩,⟨(R u80 Z709 80),Z1770,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4065⟩,⟨Z949,Z2064,Z3617,Z949⟩⟩,⟨⟨Z187,Z1227,Z2537,Z3904⟩,⟨(R Z509 u66 66),(R Z1468 u31 31),Z2912,Z3996⟩,⟨(R u80 Z806 80),(R u98 Z1838 98),Z3359,Z4091⟩,⟨(R u82 Z1007 82),(R u34 Z2126 34),Z3683,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1290 18),(R u123 Z2622 123),Z3925⟩,⟨Z546,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u126 Z2997 126),Z4021⟩,⟨(R u80 Z822 80),(R u34 Z1922 34),Z3465,Z4121⟩,⟨(R u18 Z1087 18),(R u123 Z2199 123),Z3760,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1179 u95 95) u119 119),Z2257,Z3828⟩,⟨Z343,(R (R Z1367 u31 31) u59 59),(R u61 Z2720 61),Z3958⟩,⟨(R u109 Z653 109),(R u98 Z1732 98),(R (R Z3094 u59 59) u64 64),(R Z4050 u93 93)⟩,⟨(R u82 Z912 82),Z2051,Z3572,Z4156⟩⟩,⟨⟨(R u65 Z117 65),Z1202,Z2342,Z3868⟩,⟨(R u1 Z424 1),Z1437,(R u126 Z2799 126),Z3978⟩,⟨(R (R Z745 u16 16) u31 31),(R u34 Z1800 34),(R u126 (R (R Z3228 u110 110) u125 125) 126),Z4071⟩,⟨Z962,(R Z2089 u45 45),Z3632,Z962⟩⟩,⟨⟨(R u1 Z211 1),Z1233,(R u34 (R u18 Z2560 18) 34),Z3911⟩,⟨Z518,Z1503,(R u61 Z2929 61),Z4007⟩,⟨(R u80 Z810 80),Z1850,Z3403,Z4095⟩,⟨Z1025,(R u34 Z2137 34),Z3697,Z1025⟩⟩,⟨⟨Z303,(R u18 Z1305 18),Z2647,Z3931⟩,⟨Z556,(R u80 Z1644 80),(R u126 Z3010 126),Z4028⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3493,Z4135⟩,⟨(R u82 Z1107 82),Z2223,Z3764,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1184,Z2265,Z3832⟩,⟨(R Z379 u16 16),Z1399,(R (R Z2748 u119 119) u125 125),Z3963⟩,⟨Z671,(R u98 Z1740 98),(R u123 Z3106 123),(R Z4056 u93 93)⟩,⟨Z922,Z2055,Z3578,Z4162⟩⟩,⟨⟨(R u65 Z130 65),Z1214,(R (R Z2456 u47 47) u64 64),Z3895⟩,⟨(R u65 Z441 65),Z1444,(R (R Z2883 u55 55) u64 64),Z3983⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1813 34),Z3325,Z4075⟩,⟨(R u18 Z972 18),(R u109 Z2102 109),Z3639,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1247,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨Z524,(R u126 Z1541 126),Z2946,Z4011⟩,⟨(R u80 Z814 80),(R u109 Z1886 109),Z3437,Z4099⟩,⟨Z1052,(R u98 Z2157 98),Z3716,Z1052⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1323 82),Z2673,Z3936⟩,⟨(R Z588 u16 16),(R u34 (R u1 Z1663 1) 34),(R u127 (R u123 Z3050 123) 127),Z4032⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,Z3506,Z4139⟩,⟨(R u82 Z1120 82),Z2229,Z3774,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1188,Z2269,Z3854⟩,⟨Z402,Z1404,(R Z2778 u62 62),Z3967⟩,⟨Z690,(R u39 Z1752 39),(R u63 (R u61 Z3137 61) 63),(R Z4060 u93 93)⟩,⟨Z937,(R Z2059 u103 103),Z3613,Z937⟩⟩,⟨⟨(R Z165 u2 2),Z1218,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3900⟩,⟨(R u65 Z450 65),(R u61 Z1457 61),(R (R Z2906 u119 119) u128 128),Z3987⟩,⟨(R u80 Z755 80),(R u98 Z1827 98),Z3335,Z4082⟩,⟨(R u82 Z997 82),Z2117,Z3665,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1260,(R (R Z2615 u55 55) u59 59),Z3921⟩,⟨Z531,(R Z1547 u93 93),Z2965,Z4017⟩,⟨(R u80 Z818 80),(R u34 Z1910 34),Z3460,Z4117⟩,⟨(R Z1074 u93 93),(R (R Z2191 u47 47) u59 59),Z3724,(R Z1074 u93 93)⟩⟩,⟨⟨Z317,(R u82 Z1332 82),Z2691,Z3944⟩,⟨Z619,(R u98 (R u65 Z1689 65) 98),(R u127 (R u123 Z3057 123) 127),Z4037⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2016 39),Z3539,Z4146⟩,⟨(R (R Z1151 u31 31) u55 55),Z2235,Z3791,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1176 u95 95),Z2253,Z3813⟩,⟨Z332,(R (R Z1363 u31 31) u59 59),Z2697,Z3955⟩,⟨(R Z643 u45 45),(R u34 (R Z1729 u2 2) 34),Z3071,Z4046⟩,⟨(R u82 Z907 82),Z2026,Z3559,Z4153⟩⟩,⟨⟨(R u1 Z102 1),Z1197,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3863⟩,⟨(R u1 Z417 1),Z1426,(R u126 Z2788 126),Z3975⟩,⟨(R Z722 u110 110),Z1781,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4066⟩,⟨Z950,Z2068,Z3618,Z950⟩⟩,⟨⟨Z194,Z1228,Z2538,Z3905⟩,⟨(R Z510 u66 66),Z1500,(R u61 Z2918 61),Z4000⟩,⟨(R u80 Z807 80),(R u98 Z1839 98),Z3363,Z4092⟩,⟨(R u82 Z1009 82),(R u34 Z2128 34),Z3684,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1293 18),Z2623,Z3926⟩,⟨Z547,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u126 Z2998 126),Z4023⟩,⟨(R u80 Z823 80),(R u98 Z1932 98),Z3467,Z4122⟩,⟨(R u18 Z1089 18),(R u123 Z2210 123),Z3761,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1180 u95 95) u119 119),Z2258,Z3829⟩,⟨(R Z348 u103 103),(R Z1388 u95 95),Z2732,Z3959⟩,⟨(R u109 Z657 109),(R u98 Z1735 98),(R (R Z3096 u59 59) u64 64),(R Z4051 u93 93)⟩,⟨(R u82 Z914 82),Z2052,Z3574,Z4158⟩⟩,⟨⟨(R u65 Z125 65),Z1210,Z2344,Z3872⟩,⟨(R u1 Z426 1),Z1438,Z2859,Z3979⟩,⟨(R (R Z746 u16 16) u47 47),(R u34 Z1802 34),Z3317,Z4072⟩,⟨Z967,(R u109 Z2091 109),Z3633,Z967⟩⟩,⟨⟨(R u1 Z213 1),Z1234,(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨Z519,Z1512,(R u61 Z2931 61),Z4008⟩,⟨(R u80 Z811 80),Z1852,Z3422,Z4096⟩,⟨Z1037,(R u98 Z2145 98),Z3703,Z1037⟩⟩,⟨⟨Z305,(R u18 Z1306 18),Z2652,Z3933⟩,⟨Z558,(R u80 Z1646 80),Z3015,Z4029⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3495,Z4136⟩,⟨(R u82 Z1109 82),Z2224,Z3765,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1185,Z2266,Z3847⟩,⟨(R u80 Z387 80),Z1400,(R (R Z2750 u119 119) u125 125),Z3964⟩,⟨Z677,(R u98 (R Z1745 u66 66) 98),Z3111,(R Z4057 u93 93)⟩,⟨Z926,Z2056,Z3579,Z4163⟩⟩,⟨⟨Z139,Z1215,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3896⟩,⟨(R u65 Z443 65),Z1453,(R (R Z2884 u55 55) u64 64),Z3984⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1814 34),Z3327,Z4076⟩,⟨(R u18 Z973 18),(R u109 Z2103 109),Z3641,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1248,(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨Z525,(R u126 Z1542 126),Z2948,Z4012⟩,⟨(R u80 Z815 80),(R u109 Z1887 109),Z3439,Z4100⟩,⟨Z1053,(R u98 Z2163 98),Z3719,Z1053⟩⟩,⟨⟨Z314,(R u82 Z1325 82),Z2680,Z3937⟩,⟨(R Z590 u16 16),(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3051 123) 127),(R Z4034 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2013 39),Z3517,Z4142⟩,⟨Z1126,Z2230,Z3784,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1189,Z2270,Z3858⟩,⟨Z406,Z1407,(R u126 Z2781 126),Z3968⟩,⟨(R Z692 u16 16),(R u39 Z1763 39),(R u63 (R u61 Z3139 61) 63),(R Z4061 u93 93)⟩,⟨Z938,(R Z2060 u103 103),Z3614,Z938⟩⟩,⟨⟨Z172,Z1223,Z2488,Z3901⟩,⟨(R u65 Z452 65),(R u61 Z1465 61),(R (R Z2907 u119 119) u128 128),Z3988⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1829 98),Z3337,Z4085⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3668,(R u82 Z998 82)⟩⟩,⟨⟨Z249,(R Z1282 u93 93),(R (R Z2616 u55 55) u59 59),Z3922⟩,⟨Z532,Z1606,Z2968,(R Z4018 u93 93)⟩,⟨(R u80 Z819 80),(R u34 Z1911 34),Z3462,Z4118⟩,⟨(R Z1075 u93 93),(R (R Z2193 u47 47) u59 59),Z3745,(R Z1075 u93 93)⟩⟩,⟨⟨(R u39 Z318 39),(R u82 Z1334 82),Z2692,(R Z3945 u93 93)⟩,⟨Z620,(R u98 (R u65 Z1692 65) 98),(R u127 (R u123 Z3061 123) 127),Z4039⟩,⟨(R u82 Z901 82),(R u39 Z2018 39),Z3540,Z4147⟩,⟨(R (R Z1153 u31 31) u55 55),Z2240,Z3792,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
