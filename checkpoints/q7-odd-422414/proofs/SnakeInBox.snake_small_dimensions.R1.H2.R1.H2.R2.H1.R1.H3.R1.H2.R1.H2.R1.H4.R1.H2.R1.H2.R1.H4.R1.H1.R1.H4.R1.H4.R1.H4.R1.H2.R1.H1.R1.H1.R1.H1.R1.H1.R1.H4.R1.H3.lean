import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1697301 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416639127) (lf 1630362445917470762) (lf 1523886)) (node (lf 10403111059) (lf 1728707) (lf 1693419988130267192) (lf 1876163)) (node (lf 6509830173) (lf 6510206993) (lf 3359067) (lf 6509830173)) (node (lf 8633913990596238000266) (lf 1810525) (lf 15369109520) (lf 8633913990596238000266))) (node (node (lf 11208351879) (lf 106115288703129) (lf 139104396091597) (lf 1523894)) (node (lf 1677910023) (lf 113812943986823) (lf 139104597409980) (lf 133054732320846)) (node (lf 417827) (lf 14564368595) (lf 3424615) (lf 417827)) (node (lf 96768768655502) (lf 139103322218709) (lf 119856968712216) (lf 96768768655502))) (node (node (lf 11476787339) (lf 68723570745373) (lf 1666395090623021106) (lf 1573050)) (node (lf 6789122479188201341064) (lf 58829979623499) (lf 3522847) (lf 133055537627226)) (node (lf 1368103) (lf 14564384967) (lf 3391859) (lf 1368103)) (node (lf 106114751733905) (lf 827491) (lf 117658213859356) (lf 106114751733905))) (node (node (lf 113811198713999) (lf 9298010295745849426076) (lf 9150688575524852891828) (lf 1597632)) (node (lf 51129237069845) (lf 5167996941) (lf 3547567) (lf 128658296356966)) (node (lf 11879653513) (lf 123709622395033) (lf 3416479) (lf 11879653513)) (node (lf 1482805) (lf 1044962122311188646) (lf 1572899) (lf 1482805)))) (node (node (node (lf 1597575) (lf 12282290327) (lf 129758144512202) (lf 13825851470)) (node (lf 14161240211) (lf 1679555) (lf 1121530463204868280) (lf 16107724912)) (node (lf 18143888220177) (lf 7584096273) (lf 3490139) (lf 18143888220177)) (node (lf 12684992683) (lf 53332555816989) (lf 133050571571216) (lf 12684992683))) (node (node (lf 13356032135) (lf 9150418326558640242840) (lf 8855504637150434525356) (lf 13825917006)) (node (lf 5838659591) (lf 7047028807) (lf 3260675) (lf 15369683030)) (node (lf 1466531) (lf 14832836821) (lf 3441003) (lf 1466531)) (node (lf 62125695639569) (lf 1585320401323098144) (lf 128653061865496) (lf 62125695639569))) (node (node (lf 13624500363) (lf 106115557187741) (lf 16309182643) (lf 14362820694)) (node (lf 7969822190145161560200) (lf 99740291179273090748661770) (lf 3309861) (lf 126458870415456)) (node (lf 127005338443943) (lf 66526963769431) (lf 3309941) (lf 127005338443943)) (node (lf 8855301943827363070096) (lf 1876195) (lf 126454307012636) (lf 8855301943827363070096))) (node (node (lf 1187857) (lf 106115557105825) (lf 2040023) (lf 15033958496)) (node (lf 121506840682651) (lf 14832738445) (lf 3342661) (lf 138553901154406)) (node (lf 8560118009301034123400) (lf 51133398278219) (lf 3539325) (lf 8560118009301034123400)) (node (lf 12685058227) (lf 66528037642313) (lf 14362632278) (lf 12685058227)))) (node (node (node (lf 1597587) (lf 66524279021593) (lf 1941613) (lf 1425509)) (node (lf 15944596496403) (lf 1876173) (lf 68726792364093) (lf 16913031292)) (node (lf 106113677893777) (lf 63228026216531) (lf 3408225) (lf 106113677893777)) (node (lf 15906349229) (lf 68725718491165) (lf 10939990040) (lf 15906349229))) (node (node (lf 40133852274697) (lf 102816351084699) (lf 16175169768) (lf 1491045)) (node (lf 118209782145171) (lf 14564270279) (lf 3449251) (lf 133055269191766)) (node (lf 1417379) (lf 14832803989) (lf 3285391) (lf 1417379)) (node (lf 106114751783081) (lf 15101296800) (lf 138548666662936) (lf 106114751783081))) (node (node (lf 918828892453707914) (lf 103916399599773) (lf 66528306159701) (lf 1876154)) (node (lf 6107127819) (lf 120410416439435) (lf 3309863) (lf 136354475212896)) (node (lf 8486285992611741450374) (lf 66526963769369) (lf 3424633) (lf 8486285992611741450374)) (node (lf 100617462112403) (lf 57731273482311) (lf 136349911810076) (lf 100617462112403))) (node (node (lf 792713258540826760) (lf 106115489988768) (lf 1990839) (lf 15705047146)) (node (lf 8117414157133615939732) (lf 1504245711217672206) (lf 3440975) (lf 138554169589866)) (node (lf 129204361732267) (lf 1558295504352788506) (lf 11678122000) (lf 129204361732267)) (node (lf 16443187381) (lf 136905372803241) (lf 15704809578) (lf 16443187381)))) (node (node (node (lf 4765048839) (lf 106115288719529) (lf 68727060930605) (lf 16107552880)) (node (lf 117108257235091) (lf 56630687899719) (lf 1711436585126035516) (lf 15369617486)) (node (lf 123708011454609) (lf 8929188018558074372242) (lf 3539297) (lf 123708011454609)) (node (lf 96218744414351) (lf 123709890977949) (lf 12886147096) (lf 96218744414351))) (node (node (lf 5033271307) (lf 103366643761306) (lf 1990771) (lf 16107618416)) (node (lf 1253401) (lf 14564270217) (lf 3522841) (lf 15369715802)) (node (lf 1482925) (lf 1540279456911474710) (lf 3457393) (lf 1482925)) (node (lf 132504104607919) (lf 106993846205060452603936802) (lf 12483526684) (lf 132504104607919))) (node (node (lf 5301739535) (lf 139101174472885) (lf 112434528969722038816768052) (lf 16241868914)) (node (lf 120409073868947) (lf 8634004080183119200394) (lf 3277107) (lf 16108003440)) (node (lf 11879653543) (lf 136904298930391) (lf 3187075) (lf 11879653543)) (node (lf 133603213631667) (lf 15638257831) (lf 1490979) (lf 133603213631667))) (node (node (lf 1812127763) (lf 680003) (lf 1117025763931635894) (lf 16913006716)) (node (lf 188431) (lf 13893157006) (lf 3424599) (lf 136355683172466)) (node (lf 129205167055019) (lf 120960977617098) (lf 13087408144) (lf 129205167055019)) (node (lf 101717107957927) (lf 9150666052578913616040) (lf 16644333688) (lf 101717107957927))))) (node (node (node (node (lf 1138823) (lf 100617327796375) (lf 1630362445917274154) (lf 1573038)) (node (lf 12013723795) (lf 1859779) (lf 1693419988130136120) (lf 15436636262)) (node (lf 2214797329) (lf 7583948817) (lf 3391835) (lf 2214797329)) (node (lf 1417261) (lf 53332555817045) (lf 126453501706256) (lf 1417261))) (node (node (lf 13355835527) (lf 136902151184565) (lf 139104396091565) (lf 1573046)) (node (lf 5838675991) (lf 118211393151111) (lf 139104597278908) (lf 136353267253326)) (node (lf 811043) (lf 14832804051) (lf 3457383) (lf 811043)) (node (lf 96218677297294) (lf 123709890928797) (lf 123155503644696) (lf 96218677297294))) (node (node (lf 13624270987) (lf 1423171020843745308) (lf 16443662547) (lf 1523779)) (node (lf 7969822190145161576596) (lf 58829979639883) (lf 3178789) (lf 136354072559706)) (node (lf 1324080283297005574) (lf 14430134471) (lf 3424627) (lf 1324080283297005574)) (node (lf 132504104607913) (lf 860261) (lf 119857237147676) (lf 132504104607913))) (node (node (lf 113811198697611) (lf 9298023808193998979228) (lf 9298276040562678857908) (lf 13825998926)) (node (lf 51131384569877) (lf 14832738507) (lf 3178821) (lf 131956831289446)) (node (lf 15637815465) (lf 9150593986187843240136) (lf 3441021) (lf 15637815465)) (node (lf 7852171315) (lf 1908841) (lf 1573027) (lf 7852171315)))) (node (node (node (lf 1204363) (lf 828762948696850582) (lf 129758144512170) (lf 14362722390)) (node (lf 14161436819) (lf 1679561) (lf 2072701) (lf 16241942642)) (node (lf 53328528777241) (lf 1728595) (lf 3539291) (lf 53328528777241)) (node (lf 15906218155) (lf 68725718605853) (lf 136349106503696) (lf 15906218155))) (node (node (lf 7305658333200028598407) (lf 9150449853405299277976) (lf 9298226494919463764140) (lf 14362787926)) (node (lf 100615582834835) (lf 4899528713) (lf 3293443) (lf 126458199326806)) (node (lf 1859747) (lf 16443449557) (lf 3457387) (lf 1859747)) (node (lf 106114751783085) (lf 123709890961569) (lf 131951596797976) (lf 106114751783085))) (node (node (lf 15944059559947) (lf 139101174472891) (lf 1099011914909499570) (lf 14631256154)) (node (lf 1269787) (lf 120410416455883) (lf 3326245) (lf 128657893703776)) (node (lf 100617059360903) (lf 53332287348761) (lf 3252619) (lf 100617059360903)) (node (lf 1466419) (lf 1908965) (lf 128653330300956) (lf 1466419))) (node (node (lf 1140973581) (lf 106115288670369) (lf 2039991) (lf 1572965)) (node (lf 121508719763613) (lf 15906480269) (lf 3211591) (lf 131957099724906)) (node (lf 1400875) (lf 1558296054712647754) (lf 3383707) (lf 1400875)) (node (lf 16443154611) (lf 66528037642281) (lf 14631067738) (lf 16443154611)))) (node (node (node (lf 873787397950750854) (lf 106115288719541) (lf 68727060930667) (lf 1876142)) (node (lf 29139004497941) (lf 1876181) (lf 1711436585663037532) (lf 117661569302606)) (node (lf 123708011454621) (lf 63227757748243) (lf 3440993) (lf 123708011454621)) (node (lf 8707709976289488486540) (lf 123709890978005) (lf 11678187544) (lf 8707709976289488486540))) (node (node (lf 900812294115631238) (lf 846779546229620890) (lf 132506990739632) (lf 1876150)) (node (lf 819738705199775878) (lf 15638012103) (lf 3482023) (lf 136353804124246)) (node (lf 1417385) (lf 16443416725) (lf 3375473) (lf 1417385)) (node (lf 97318524493969) (lf 15101264032) (lf 10940022812) (lf 97318524493969))) (node (node (lf 1171471) (lf 139100906021037) (lf 66528306159669) (lf 15436562534)) (node (lf 102814874558611) (lf 129206509461643) (lf 3162411) (lf 138553498501216)) (node (lf 8486322021408760414342) (lf 66526426767385) (lf 3449251) (lf 8486322021408760414342)) (node (lf 102816485367955) (lf 1612345848116297798) (lf 138548935098396) (lf 102816485367955))) (node (node (lf 792721505079378060) (lf 106115221553312) (lf 1892567) (lf 16107700336)) (node (lf 270359) (lf 13893189830) (lf 3457359) (lf 133057014022256)) (node (lf 102815948431499) (lf 121510733439131) (lf 12214992912) (lf 102815948431499)) (node (lf 12685058197) (lf 132506789159081) (lf 16107044899) (lf 12685058197)))) (node (node (node (lf 9597689991) (lf 106115288719513) (lf 139104396091627) (lf 16241770610)) (node (lf 954848893111279762) (lf 56630687948871) (lf 139104664395965) (lf 126457662455886)) (node (lf 1008894837687255184) (lf 8929206032956583854226) (lf 3342691) (lf 1008894837687255184)) (node (lf 792729753094504590) (lf 139103053766869) (lf 13087473688) (lf 792729753094504590))) (node (node (lf 5033385995) (lf 102816283967642) (lf 1666395641519816786) (lf 16241836146)) (node (lf 84628054252200188107210772) (lf 15638012041) (lf 3522845) (lf 126458467762266)) (node (lf 1876141) (lf 1540279456911376406) (lf 3482023) (lf 1876141)) (node (lf 132503030849681) (lf 8634112179769926238370) (lf 12886179868) (lf 132503030849681))) (node (node (lf 96216999387275) (lf 106115557073053) (lf 139104664330421) (lf 16644522104)) (node (lf 120409073868939) (lf 8634058123378647646346) (lf 3309875) (lf 16242221170)) (node (lf 12416524455) (lf 136904298930389) (lf 3219847) (lf 12416524455)) (node (lf 133603213598867) (lf 128108608413863) (lf 1491107) (lf 133603213598867))) (node (node (lf 10134659219) (lf 811075) (lf 2039929) (lf 14362894422)) (node (lf 1288047087359016974) (lf 113813011087502) (lf 3473751) (lf 138554706460786)) (node (lf 129204361715851) (lf 120960977617050) (lf 113259361976336) (lf 129204361715851)) (node (lf 12416639155) (lf 1925227) (lf 16912449571) (lf 12416639155))))) (node (node (node (node (lf 1204359) (lf 12282388647) (lf 1630361895557480490) (lf 1425475)) (node (lf 14161207443) (lf 11953940565911115726914) (lf 1693419987324829752) (lf 15705071722)) (node (lf 6509830169) (lf 7583932433) (lf 3440987) (lf 6509830169)) (node (lf 3020251149) (lf 53332555817037) (lf 128652524994576) (lf 3020251149))) (node (node (lf 11208417415) (lf 106115288604825) (lf 9298240007368016167116) (lf 1491011)) (node (lf 47830433718279) (lf 127007486173319) (lf 139104060407996) (lf 138552290541646)) (node (lf 1368227) (lf 16443416787) (lf 3359083) (lf 1368227)) (node (lf 1450033) (lf 9298154428528259072156) (lf 15369175064) (lf 1450033))) (node (node (lf 11476885643) (lf 106115557187765) (lf 16443662515) (lf 1597626)) (node (lf 7969822186296669536392) (lf 58829174300683) (lf 3195173) (lf 138553095848026)) (node (lf 100617059377319) (lf 972895731106496662) (lf 3473779) (lf 100617059377319)) (node (lf 132504104607889) (lf 893029) (lf 123155772080156) (lf 132504104607889))) (node (node (lf 113811198697607) (lf 106115557171377) (lf 2040051) (lf 14362869846)) (node (lf 85837127663781805736280084) (lf 15906480331) (lf 3195205) (lf 133056342933606)) (node (lf 15637881001) (lf 9150562459341049888920) (lf 3473789) (lf 15637881001)) (node (lf 7852171285) (lf 66528037642343) (lf 1597603) (lf 7852171285)))) (node (node (node (lf 1335435) (lf 1515577) (lf 129758144315562) (lf 14631157850)) (node (lf 7748434236364146507923) (lf 1745097) (lf 68727329366077) (lf 16644595832)) (node (lf 53328528777233) (lf 63227757764691) (lf 3318163) (lf 53328528777233)) (node (lf 12685025453) (lf 68725987057693) (lf 138548129792016) (lf 12685025453))) (node (node (lf 13745036271623) (lf 103916399648939) (lf 9298240007367613317292) (lf 14631223386)) (node (lf 118207768879251) (lf 860233) (lf 3326211) (lf 128657222615126)) (node (lf 10773348927599370633250) (lf 14564368533) (lf 3506539) (lf 10773348927599370633250)) (node (lf 97318524526737) (lf 15101296856) (lf 133051108442136) (lf 97318524526737))) (node (node (lf 86321394720907) (lf 103916399665309) (lf 2007157) (lf 15033909344)) (node (lf 1946378251) (lf 129207314784459) (lf 3162407) (lf 131956428636256)) (node (lf 127005875364007) (lf 66526426882073) (lf 3375481) (lf 127005875364007)) (node (lf 1378130076700524562) (lf 1941733) (lf 131951865233436) (lf 1378130076700524562))) (node (node (lf 88520417992845) (lf 106115490054320) (lf 1990887) (lf 1876160)) (node (lf 121508719730837) (lf 1695823) (lf 3162443) (lf 133056611369066)) (node (lf 1342096881098178570) (lf 1558296054712647706) (lf 85771570872336) (lf 1342096881098178570)) (node (lf 12685090997) (lf 132506789404873) (lf 15033720928) (lf 12685090997)))) (node (node (node (lf 1105927) (lf 101717107974297) (lf 62129722712109) (lf 15436464230)) (node (lf 46731190542357) (lf 1026937276964864194) (lf 1711436585663037500) (lf 119860592590926)) (node (lf 106113677861009) (lf 120410819158163) (lf 3490145) (lf 106113677861009)) (node (lf 97318524510375) (lf 123709890977997) (lf 12215058456) (lf 97318524510375))) (node (node (lf 900812294652502150) (lf 103366643826858) (lf 16175169712) (lf 15436529766)) (node (lf 963853893275631750) (lf 13490512009) (lf 3547567) (lf 138552827412566)) (node (lf 1482921) (lf 1761367) (lf 3408241) (lf 1482921)) (node (lf 132503030849705) (lf 1859683) (lf 11678220316) (lf 132503030849705))) (node (node (lf 1140973579) (lf 139100906021021) (lf 68727597867093) (lf 15704997994)) (node (lf 102814874558603) (lf 129207314768011) (lf 3326251) (lf 15436914790)) (node (lf 1384489) (lf 123709622509781) (lf 3473785) (lf 1384489)) (node (lf 133603213615283) (lf 1612345848116297766) (lf 1425443) (lf 133603213615283))) (node (node (lf 1204243) (lf 581699) (lf 1892535) (lf 16241918066)) (node (lf 221207) (lf 113813011087502) (lf 3359063) (lf 136355548954736)) (node (lf 129205167038635) (lf 121510733373595) (lf 12483428368) (lf 129205167038635)) (node (lf 16443220149) (lf 8855486620552901755048) (lf 16107462768) (lf 16443220149)))) (node (node (node (lf 11208302727) (lf 136902151184567) (lf 132507057873069) (lf 16644423800)) (node (lf 954862087519248530) (lf 56630687883271) (lf 139104127525053) (lf 128656685744206)) (node (lf 319523) (lf 5704933397) (lf 3359079) (lf 319523)) (node (lf 96768768688294) (lf 139103053766861) (lf 113259898847256) (lf 96768768688294))) (node (node (lf 5033517067) (lf 1548349) (lf 1666395641519816754) (lf 16644489336)) (node (lf 84628054252200188107210760) (lf 1663051) (lf 3359007) (lf 128657491050586)) (node (lf 1876149) (lf 1540278906820018198) (lf 3539313) (lf 1876149)) (node (lf 106114751766673) (lf 8929260084949279064226) (lf 13087506460) (lf 106114751766673))) (node (node (lf 96216999387271) (lf 139101174472877) (lf 9298276040563618513108) (lf 16912957564)) (node (lf 981870491076804746) (lf 630859) (lf 3244349) (lf 16644874360)) (node (lf 15637749927) (lf 123709622493337) (lf 3375485) (lf 15637749927)) (node (lf 8929043885775664726162) (lf 15504007335) (lf 1523747) (lf 8929043885775664726162))) (node (node (lf 10403094675) (lf 1630403) (lf 66528306077753) (lf 14631329882)) (node (lf 1318945) (lf 5302198289) (lf 3490135) (lf 138555109113976)) (node (lf 129205167022219) (lf 120960977551514) (lf 117657408552976) (lf 129205167022219)) (node (lf 101717107859607) (lf 59930565173323) (lf 16912769148) (lf 101717107859607))))) (node (node (node (node (lf 1335431) (lf 12282388631) (lf 130307900137643) (lf 1597614)) (node (lf 12013756563) (lf 1646787) (lf 16712114393) (lf 16107044931)) (node (lf 6509830161) (lf 7583899665) (lf 3473755) (lf 6509830161)) (node (lf 11879686315) (lf 68725987057755) (lf 131951059927056) (lf 11879686315))) (node (node (lf 13355901063) (lf 136902151184553) (lf 9298240007368016167084) (lf 1597622)) (node (lf 5838659603) (lf 8486466154191170060422) (lf 3162371) (lf 123159664394326)) (node (lf 1400995) (lf 14295916693) (lf 3391851) (lf 1400995)) (node (lf 62125695672337) (lf 1843297) (lf 126454038577176) (lf 62125695672337))) (node (node (lf 13624369291) (lf 106115557187757) (lf 16309313715) (lf 13825949774)) (node (lf 7969822190145161576584) (lf 58829979607051) (lf 3227941) (lf 15369764960)) (node (lf 96218610196615) (lf 1777753) (lf 3506547) (lf 96218610196615)) (node (lf 8855234388183685070992) (lf 958565) (lf 15369207836) (lf 8855234388183685070992))) (node (node (lf 927820697673220230) (lf 106115557171361) (lf 2040039) (lf 14631305306)) (node (lf 85837127663781805736280076) (lf 15906611405) (lf 3293509) (lf 136354877866086)) (node (lf 15637749897) (lf 1794139) (lf 3506557) (lf 15637749897)) (node (lf 12416622771) (lf 62129454243913) (lf 13825064995) (lf 12416622771)))) (node (node (node (lf 1335443) (lf 66524279119897) (lf 129207784521898) (lf 15033811040)) (node (lf 1220629) (lf 1745101) (lf 68727329235005) (lf 16912449603)) (node (lf 106113677893785) (lf 63227623530515) (lf 3375457) (lf 106113677893785)) (node (lf 15906250925) (lf 68725718556701) (lf 85772107743256) (lf 15906250925))) (node (node (lf 22541666230281) (lf 103916399583387) (lf 1657386792527921200) (lf 15033876576)) (node (lf 100615582834823) (lf 7047028745) (lf 3350935) (lf 131955757547606)) (node (lf 1384611) (lf 16443482325) (lf 3539307) (lf 1384611)) (node (lf 132503030849709) (lf 123709823844512) (lf 136349643374616) (lf 132503030849709))) (node (node (lf 918828891648401546) (lf 139100906021045) (lf 68727597867123) (lf 1523813)) (node (lf 6107144219) (lf 129207314800843) (lf 3211559) (lf 133055940280416)) (node (lf 127005338427527) (lf 66526426865689) (lf 3408249) (lf 127005338427527)) (node (lf 102816619602099) (lf 2007269) (lf 133051376877596) (lf 102816619602099))) (node (node (lf 97317584773263) (lf 106115490054304) (lf 1990871) (lf 15436611686)) (node (lf 6936696433977169445004) (lf 43435743043599) (lf 3408207) (lf 136355146301546)) (node (lf 102816082665643) (lf 1558296054712582170) (lf 10939924496) (lf 102816082665643)) (node (lf 12416622741) (lf 132506789404841) (lf 15436374118) (lf 12416622741)))) (node (node (node (lf 4764803079) (lf 136901614297269) (lf 68727060930637) (lf 15704899690)) (node (lf 86321931657363) (lf 1630279) (lf 1711436585662906428) (lf 123159127523406)) (node (lf 123708011454617) (lf 133605361344659) (lf 3514795) (lf 123708011454617)) (node (lf 97318524510351) (lf 139103322218715) (lf 12483493912) (lf 97318524510351))) (node (node (lf 1138699) (lf 103366643826842) (lf 16175136944) (lf 15704965226)) (node (lf 963870386017198214) (lf 15638143177) (lf 3383707) (lf 123159932829786)) (node (lf 1876137) (lf 1540279456911474758) (lf 3441009) (lf 1876137)) (node (lf 106114751783057) (lf 63229100089443) (lf 12215091228) (lf 106114751783057))) (node (node (lf 1140973575) (lf 106115557138589) (lf 68727597867061) (lf 16107651184)) (node (lf 120409073885339) (lf 8043708269824413548682) (lf 3162419) (lf 15705350250)) (node (lf 3288670247) (lf 123709622509769) (lf 3539321) (lf 3288670247)) (node (lf 102816619585683) (lf 1612345298024710182) (lf 1425571) (lf 102816619585683))) (node (node (lf 3422724115) (lf 614467) (lf 1761463) (lf 16644571256)) (node (lf 221199) (lf 13893189774) (lf 3408215) (lf 138554572243056)) (node (lf 102816082649227) (lf 120410684874907) (lf 12886081552) (lf 102816082649227)) (node (lf 9002857885867424759956) (lf 9150634525732254580904) (lf 16241680498) (lf 9002857885867424759956)))) (node (node (node (lf 10134610055) (lf 101717107875993) (lf 139104127639725) (lf 16912859260)) (node (lf 1237015) (lf 98530627489893313900199942) (lf 139104597410012) (lf 131955220676686)) (node (lf 352291) (lf 7852433429) (lf 3408231) (lf 352291)) (node (lf 96768768688270) (lf 139103053766813) (lf 117657945423896) (lf 96768768688270))) (node (node (lf 10403045515) (lf 68723570810909) (lf 1666395641519685682) (lf 16912924796)) (node (lf 84628054252200188107194376) (lf 58829174317131) (lf 3440927) (lf 131956025983066)) (node (lf 1026919682631073954) (lf 14564384979) (lf 3359091) (lf 1026919682631073954)) (node (lf 132504104607917) (lf 8929278099347788546210) (lf 113260167282716) (lf 132504104607917))) (node (node (lf 113809185431687) (lf 139101174472861) (lf 9298276040563618513076) (lf 1572931)) (node (lf 1286173) (lf 7315497035) (lf 3350935) (lf 16913309820)) (node (lf 12416589993) (lf 136904298930377) (lf 3391869) (lf 12416589993)) (node (lf 8929061900174174208146) (lf 127008828350631) (lf 1523875) (lf 8929061900174174208146))) (node (node (lf 14161191059) (lf 1663171) (lf 1693419988130267224) (lf 15033983072)) (node (lf 2214830105) (lf 7584096335) (lf 3539287) (lf 2214830105)) (node (lf 8633859947400709554314) (lf 120410617757850) (lf 119856431841296) (lf 8633859947400709554314)) (node (lf 12416639143) (lf 1630362445917470794) (lf 1491118) (lf 12416639143))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f228ec56b0a39 0xf9436846ff8ad6 0xd442d547018d92 0xbda381c6f50d9a) (w 0x154c2a8470580c2 0x15442a985368e0f 0x1bfe37f854c8e13 0x1544385c5530a25)) (q (w 0x1c3e1f2847e8e1b 0x1c3c1e9851d0a99 0x1434264471187ca 0x1c4e142812d09ce) (w 0xde2291c4b30a45 0xa5c1794715859e 0x1c662b585328e2f 0x130238dc03f05ed))) (q (q (w 0x17c17c44b5896a 0x13060bc81a280bf 0x1bd436883090b15 0x1c7e0ec82348e3b) (w 0x14c390c29705f1 0x1c9618485768e47 0x1c9e09481db0025 0xfda26bc55909ad)) (q (w 0x10ba1edc2b307b6 0xf94394c4850e12 0x10c206472b8826 0xe5c33c472d833e) (w 0x1972397c6670cd2 0x1902398c6790492 0x1cc6398825f04aa 0x1cce2af85610a21)))) (q (q (q (w 0x19ee33d85e90025 0x145239ac4b70ab9 0x14ec27945158a2e 0x1cde0e1827289e7) (w 0x140225ec7350979 0x1cd628785018ad6 0x4a25ec4bd01f5 0x15722f5c67d0bd6)) (q (w 0x1a44009467d8a02 0x178c00946918bfa 0x19fc00945e38cc2 0x177c00945ed8bda) (w 0xa041bc45df8c8a 0x154c27c467f84fe 0xcec25fc4bf0e73 0x1cf62b584f48e77))) (q (q (w 0x1cfe241833b0a9a 0x1d0631385db0025 0x9c23a1c73909e1 0xa523a2c25d0356) (w 0xd2431e439d873a 0x157a3a3c62f0c56 0x6c409f455f8ac2 0x176c2ff8749848a)) (q (w 0x176e0c686210c66 0x1aa42f487490c15 0x4fa3a4c18d0c92 0x1b7c2fe861f0356) (w 0x1cee39d80fa8e97 0x1d2e3a581b10c3d 0x17a635485e9027d 0x1282354c4e30509))))) (q (q (q (q (w 0x4fa3a6c3cd079e 0x132a2fec6df0bfa 0x68a257c12d095e 0x21c0fc8013007e) (w 0x132e0b78239046a 0x8d227ac4f50675 0x1d3e123826d030e 0x1d4630781770bd9)) (q (w 0x10323a9c1790339 0x6e4136440d82f2 0x140e2b085028eab 0x3b404e475789ee) (w 0xa9a076c1f30662 0x1ec076433184fa 0x1d660a681a281db 0x1d6e37283110d75))) (q (q (w 0x175e2eb86070025 0x1d760318177033d 0x10da0a8c12502a1 0x6c40d0475f82ba) (w 0x8d23b1c1450ec3 0x10da3b2c245039e 0x12cc29c42b7856e 0x182c1a4861c8967)) (q (w 0x1b4c1c586b68a73 0x15ac29245c58b8a 0xbe23b4c54d0ecf 0xf8c21b476b854a) (w 0x150e2a985428edb 0x14fa38cc7190a49 0x104421a453f8ad6 0x1dc60b284368edf)))) (q (q (q (w 0x157238cc7190801 0x14fc29947738ece 0x1dde2a684848eeb 0x158a3bcc3090d5d) (w 0x12c62a884970962 0x10aa2a8c3cd0855 0x1dee1fb84350516 0x8da3bec02705f1)) (q (w 0x153a3bfc1e703da 0x156425347818abe 0x11462288482894f 0x15323c1c5610a81) (w 0x1e1e21e87858a7e 0x147a3c4c4110861 0xca2a0c5410ac2 0x11cc35940338572))) (q (q (w 0x11a435542b98dce 0x10da15cc2b908ce 0x11a4358478b87e2 0x11bc359478d88ca) (w 0x1ac23c6c78d0df2 0x18ea3c7c62b08e2 0x1e3e3c7847708de 0x12de25b85250801)) (q (w 0x10da292c55f0a69 0xa417c47918372 0x1dcc20247938346 0x1e5e22784968f2b) (w 0x1e6609583c90779 0xbea3cdc38d0925 0x10c207479d859e 0xc2434f479f8082)))))) (q (q (q (q (q (w 0x1e8e01481a08f43 0x15f23d2c41b093d 0x11d41de47798ef2 0xe6c1ce47a788e2) (w 0x1ea61958460873b 0x14aa3d5c0d906f5 0x6340cf452b8a76 0x5640cf453b8312)) (q (w 0x149e2b0852682b3 0x9b22b0c3250631 0xedc3c647ad8432 0xcbc25242b98572) (w 0x9fc140837e8f1b 0x13b62ac84ec8f5f 0x5a23d8c44f0d49 0x126215ac2b50566))) (q (q (w 0x154c29047b38826 0x154e1ca82948a43 0x15da3dac39506f1 0x1ee633987b78606) (w 0x10c421a816307ed 0xd541ab82948f77 0xd7e1af829486af 0x198a3dec1330455)) (q (w 0xd3424147bf85e6 0x1f0e17b86628f83 0x1f162b2852b0805 0x16462cd85910025) (w 0x166e13981ed04e1 0xa1400084a709c5 0x244018802d094f 0x42405d80bd012a)))) (q (q (q (w 0x126c0fa84628213 0x4be09780128937 0xa2c14783650765 0x1f1e123823889c7) (w 0xeea15ac2b5054d 0xb3c17943bb8792 0xe5c25147c98c12 0xdfc171837a8f97)) (q (w 0xbc10880bc8f9b 0x11bc23983bc8f9f 0xde402382d8877b 0xb9c21547d186f6) (w 0x1f4e188862a8857 0x9ba3eac41307fd 0xd6c1af47d7821e 0x1f66067836e86bf))) (q (q (w 0x7d411a47db8586 0x5640d147dd83d6 0x1c6e023871a82b3 0x1cd61b687350751) (w 0x183a3efc3090ae1 0xc042b847e185fe 0x13e438583a88fc7 0x1c2e1a883a889f3)) (q (w 0xa1227ac56b09e9 0x1c6c11d44e989d2 0x13f628b84fc8ad7 0xbca3f2c32b0759) (w 0xa9c3f3c2f70046 0xd641d642a785e6 0x18040ec85fe8fd3 0x1fb617383ac8fd7))))) (q (q (q (q (w 0x1fbe301824b0c01 0xce23f8c3e507a5 0x1ed23f9c5130e72 0x139c14247b5859a) (w 0x142628b850889cf 0x180a28bc0db06fd 0xd1c1d947f5822e 0xec419483b28fef)) (q (w 0x1fee12482368ff3 0x1e623fec1190c05 0x4ac1dd47998506 0x77e09481de8777) (w 0x118222ec3cf08b9 0x4ac1df4461879e 0x77609481dc877f 0x60218dc2810635))) (q (q (w 0x49c0bf4181824e 0xb5e13f82d682ff 0x54a18cc2810631 0xf2c1ed4153824a) (w 0x117e1e7845e87b7 0xb6a231c3cf08c5 0xf3421442db84fe 0xb6613f82d88853)) (q (w 0xfe21fac3cb07e9 0xf3421643f98796 0x10961e68424885b 0xfda213c3cd084d) (w 0xa042b043f78796 0x15861e787a88503 0x126a3d3c12b0f4d 0x4ac1de449b865e)))) (q (q (q (w 0xb2613b82c8877b 0x73222cc3c708b1 0x4740a141218242 0x50e08f816c823b) (w 0xee20b6c275053d 0x9f415a41238246 0xa7e09884ca839b 0x215ac4ab0001)) (q (w 0x12a400043b9895a 0x12a6261812c8003 0x4b2255c4c50259 0x132409644ad898e) (w 0xa162728284825b 0x12ea25cc4e10971 0x156426644bb89c2 0x13162ac84d28987))) (q (q (w 0xa12255c55b0955 0x152c25642858ab6 0x62988000895b 0x139a15ac50d0569) (w 0x137c26a44c78a1a 0xee626f83b88993 0x4a092c1250025 0x49c009412b8256)) (q (w 0x4a60948012824f 0x4a098c1310025 0x17dc00944cb8bde 0x134e2fa8012899b) (w 0x4a26ac5b30025 0x17c400944df8bf2 0x4e2b7801289c3 0x4fa003c007027d))))))) (q (q (q (q (q (q (w 0x3c09f400d801a 0x4fe2f2813e801f 0x48e1e0827b0245 0xefa13dc2830775) (w 0x5741ed43bf8792 0xf6e14187a68783 0xef21e7c3cf0935 0xa0c09543bd8506)) (q (w 0x4fe340813e8257 0x133224dc6830995 0x1a2426944cb8d16 0x134e2de84d4899b) (w 0x138226ac68d09bd 0x15e400944df8d0a 0x138628184ee8027 0x63c09983f7086d))) (q (q (w 0x139e3dd84e58aa2 0x143600680070251 0x5fa298c3810761 0x37411b454b808a) (w 0x136e15a84da8ab3 0xce22adc24b0f95 0x1d0c178456f8146 0x16ce23885fe8af3)) (q (w 0xbe4179804305b5 0x10dc0c785508b7b 0xaf417b44318862 0xfac1f487128bcb) (w 0x17c61c587da8bdf 0x175a292c5250929 0x17d6006800f000e 0x12922fbc3030c11)))) (q (q (q (w 0x86c2c945f98496 0x1a0e2af851e8d03 0x182c342c4770bfd 0x19f633e836c8d13) (w 0x1a2e1b687570671 0x1d0e188834d0146 0x45c2c980cf0d12 0xca41c083b30c06)) (q (w 0xe4c30683a30b6a 0x184c14a85b30c36 0x17fa1d1c61d0c0e 0x11ac2ff468988ea) (w 0x17d21d1c3a30eaf 0x1e9e3098223044e 0x124a3d4c76f0931 0x157c1b5843b07fa))) (q (q (w 0xc19882f887fb 0xeb23ffc2db0086 0x33c3a148018746 0x12fe25f80fa9007) (w 0x1c4a402c3250945 0x62c216480787d6 0x202e204840f1013 0xa52406c0210249)) (q (w 0x1fe630386130ff2 0x200a258c4b10905 0x44c2da88038716 0x203e3fa85930c06) (w 0xcdc1ff852b09f5 0xc44161829b076e 0x187c3f784a29023 0x16cc30d83a3101e))))) (q (q (q (q (w 0x20041aa860b0656 0x1fe43038613052a 0x1da43ea47ef8c3a 0x1da622783b70e1e) (w 0x185c3b484750c29 0x187430d85f70e2a 0x17fc1bc82bd0c32 0x203c2ad861e901f)) (q (w 0x1fe430087fd0ae2 0xd1c190832b0c06 0x184c14a85b31002 0x1fbc30683a30c0e) (w 0xa6c02c873a8ab7 0x3ec391833a8e77 0x14bc29484b50e72 0x185c20883b707fe))) (q (q (w 0x1cec30487150f76 0x3f43fe85710146 0x164c15e80cb0762 0xd74305837906f6) (w 0xeb41a383550642 0x156c2ff84750c2a 0xe8c3038613052a 0x1fbc30685b30c36)) (q (w 0x106420b871286ab 0x9bc0c681c686bb 0x91c13843a384e6 0xd6c4004419837e) (w 0x181c309829506aa 0x156e167880a86ab 0x1c8e067838b06d9 0x11823f7c1f50949)))) (q (q (q (w 0x150c28241f583ea 0x1fe610d87d68a0b 0x7d624f81f50949 0x17d224fc1130c05) (w 0x104c24945f58c26 0x1e261f187888ffb 0x200630a846d0c35 0x202e24b87330751)) (q (w 0x8e23fec44f0ff9 0x1fcc1d4480f8496 0x204e06a82388fe7 0x20561be80890631) (w 0xa3c1ca82cd0f6a 0x1ed614d8336859b 0x103c20481750859 0x31c07680c8902f))) (q (q (w 0x10840fa40ed84de 0x108616c837c83eb 0x1f4418c800b0112 0x32403d809c8fa3) (w 0xb9c404407b818e 0x1aa204ec409081e 0x87413640c789da 0x13b639984988193)) (q (w 0x1342354c81506f1 0x129215ac11d056a 0x1c2268c41f04a6 0x21c0ee473380a2) (w 0x50a404c2350472 0xd52262c4a9098a 0x1ed240ac28d051e 0xb941bc47b58622)))))) (q (q (q (q (q (w 0x1454296481985ce 0x207621184a09037 0x1c5a40fc24704d9 0xcdc1b58717857a) (w 0x1aa2410c73d0a02 0x2762ad809d051e 0xac617982b1054d 0x12822adc2cb0d51)) (q (w 0xb3c04e4823883e 0x1c3638683a8813b 0x8d2142c28509d5 0x1e0423f44eb8496) (w 0x20861888820904b 0x1162413c11104dd 0xbca22cc4c70a92 0x3641bf45498566))) (q (q (w 0xa3c1b14829862e 0xb9427243638516 0x76c11d44e58f76 0x20ae20d84348f77) (w 0x10c226cc4d90241 0xa5c16583d307c6 0xbea218c2f905ee 0x13f42a342a5854a)) (q (w 0x7d614781f4905b 0xbe2417c28f0851 0xc4419c42a18542 0xcde18883369063) (w 0xd7c1ac83950d51 0x1f6628487d886b3 0xc622b7c7390add 0x63c25048338116)))) (q (q (q (w 0x20de1228600906b 0x180241cc1110b69 0x13b41d4483b8492 0x9142fa44ed871a) (w 0x1fae3f5861a907b 0x20fe2fa81c10fbd 0x202a420c38d1015 0x17fa086c38d021a)) (q (w 0x6f43ef4843843a 0x211e08887de908b 0x1852424c2410e25 0x144c383870f0d12) (w 0x211c2da838d0752 0x482423c0fd089e 0x48c21d843d061e 0x12bc254851b09ae))) (q (q (w 0x20dc41f412386ba 0x17d40de8570861f 0x57c2ff82130612 0x113c25844d784e2) (w 0xf9422788008a37 0x144c38384850906 0xd7241bc3a91003 0x48a22bc45708aa)) (q (w 0x90411f83eb07d2 0x1ff4249847f0e1e 0x143c29f844f092e 0x144c38385110abe) (w 0xe3441c85708247 0x1a042ff43e98612 0xc3a41cc1050d03 0xc3e1378273031a))))) (q (q (q (q (w 0x20fe1c6883b0b69 0x186a187c30f0c31 0x11ac30e884708e2 0x183c18786190bfe) (w 0x4543ef48478c3e 0x1d5c30e83510b26 0x183c1878619108e 0x1f7e42287a6861f)) (q (w 0x1e9e30082470f4d 0x187440088390751 0x200610684d70f4e 0x1864400883f09ad) (w 0x200610d85fe89af 0x1a0630e83510d01 0x1a043d387df04e1 0x186226bc61909ae))) (q (q (w 0x3f4106861f106e 0xc3c26b88430c3a 0x18641f4861f0c1e 0x187c307830f09ae) (w 0xd44421861c87d3 0xc3c400859307d2 0xc04314430f8c1e 0x135e184857287d3)) (q (w 0x15ca340c1770471 0x1f7e31487a78606 0x18ba41bc3010c5d 0xc042b9483985fe) (w 0x210e1a8863c907f 0x1d02422c06305ed 0x211e319800f001a 0x1cd2425c44f0875)))) (q (q (q (w 0x1c423484d8712 0x213e1ec819c908f 0x214621b815d0339 0x128a429c1af033d) (w 0xca42a9485583d2 0xdf404483788653 0x20de41b85728aa7 0x215e1dd844b08f1)) (q (w 0x18fa3bbc73d0eed 0x15e43da48598946 0xe2c42c45798536 0xb9416b47b58702) (w 0xada16bc40f0816 0x18cc42342b78376 0x21660ed8236908f 0x1c3a42dc15d02a5))) (q (q (w 0x5240ce485d8e0e 0x91c122884690bf 0x8e4043823490c3 0x1e9e3d3863890c7) (w 0xdea02fc2a300bd 0x6bc21a42a3873a 0x1c3c3c2843a873b 0x6340f482628f0b)) (q (w 0x219e041812890cb 0x68a096c1a70259 0x10120d3c127024a 0xa140b648698a56) (w 0x6fc40f416d84ea 0x147e293851e850b 0x10b2293c3d7080a 0xf8c217486b8322)))))))) (q (q (q (q (q (q (q (w 0x4c18484cc90db 0xc64191837c90df 0x113438745178a2e 0x38607087b290e3) (w 0x1252439c18f0851 0x201415147818f02 0xa8e3d7828d0736 0x10021cdc76d08fd)) (q (w 0xacc1984805876e 0x21de209849490eb 0x10f20efc1e903bd 0xb942074879876e) (w 0x20dc314487b8816 0x19a4083857690fb 0x107620e840a820f 0x21ec205886b0471))) (q (q (w 0x1884235865a90d7 0x18fc23886fa90ff 0x3400384ca9103 0x6ac00348838db6) (w 0x6ac28648858362 0x6240c048878362 0x177a444c26d033a 0x222e328800d000e)) (q (w 0x223618184350c71 0x1c09381250339 0x1cd2447c13f001a 0xfc40647358692) (w 0x5bc406c19f033a 0x8e40b788630c4e 0x86c423824702de 0x188440082250442)))) (q (q (q (w 0x3c44548018436 0x86c0d588469117 0x88640082250442 0xe041c584a50c7d) (w 0x86c11085fe9003 0x2246431880c8443 0x8e2447c00f111d 0x224e0b788919122)) (q (w 0xc6e1b983230635 0xcbe250832f08c1 0x7fc0ce4373894a 0x1e1e3c38480912b) (w 0x178a44bc7810901 0x5dc0038899801e 0x198a44dc66d02de 0x6b403285770606))) (q (q (w 0x1c0068898835b 0x6bc40648998cda 0x68c0d6829e913b 0x7e444e8673101a) (w 0x226c33082350472 0x87c44c86030c82 0x6b61108623042a 0x227e0ce81f90465)) (q (w 0x190444d88630359 0x188c10a821f0c06 0xf9444b41ad8442 0x63444a48978826) (w 0x190444d8899035a 0x180c3118215043e 0x1c3424141ad8442 0x87e1a48664842b))))) (q (q (q (q (w 0x8d2110c08b06fd 0xf6c0fd840b0322 0xa6c332470d82ea 0x7b411a48a18cde) (w 0x57c0ad819c9147 0x107c19784d0914b 0x14741ea432f84a6 0x1cd6188873489a3)) (q (w 0xe723c6c78d08c1 0x14ec11c48a78846 0x1f8c30448a982de 0x79c45147e38c1e) (w 0x57c0ad819a9147 0x117e3c6845e9157 0x15b23c6c3010f41 0x174a2b6c5cd0612))) (q (q (w 0x19323d0c3870712 0x22b632b85750612 0x22be32b83090ae9 0x22c62cb810b0b71) (w 0x22ce32683890b71 0x161a096c4c70259 0x206c20244c785fe 0xdfc3e682d89037)) (q (w 0x88c11380068f9b 0x1dfc0ee8236916b 0x170c1c686c4916f 0x1ec435047a18f42) (w 0x163422785888f63 0xd4422782149173 0x13e627c88309177 0x10a245ec24504dd)))) (q (q (q (w 0x12840bc82e785ce 0x9ca45fc8a30946 0x135a2edc26f0bb6 0x6b42ed48c1836e) (w 0x13a461c6230b2a 0x13e07780f105d2 0x11e2077c17905ad 0x15ea078c3bf07c2)) (q (w 0xe9216bc78d098e 0x1712174c28b051a 0x9c431143a58f42 0xc5c391862c898f) (w 0x5e445243178616 0x112c23682730776 0x18ec2268727062e 0x14042af8797092e))) (q (q (w 0xd441d4850f0a22 0x2c00880050bfe 0x91c1228847047a 0x18fc1c688c301fe) (w 0x131c12485b70496 0x89c13943178c46 0x23419984628af7 0x11bc23680b710ae)) (q (w 0x18e205bc011000a 0x188c31a8791112e 0xcce31b863d0c7e 0xa5c051834d0e7d) (w 0xccc23983e10c56 0x2dc1df863b089e 0x18f431f80110172 0xcce19f83b2816f)))))) (q (q (q (q (q (w 0x157c07d80e10175 0x13dc31c84b50972 0x154419c843309fe 0x18ac27180a3069a) (w 0x14c05b830b0666 0x68431b822f045a 0x2e42ff8753114a 0x3fc125863f047a)) (q (w 0x83446182490b6e 0x18bc139816502b6 0x211c2bd863d062e 0x188c2638247048a) (w 0x5e423683ba816f 0x216404488630896 0x34c02740e18022 0xb9c251404f8016))) (q (q (w 0xc5e0f882e78942 0x914431826f02f2 0x1d9c40286348667 0x124c315855d08e6) (w 0x18b420988010e86 0x32c06c8637084e 0x218c11b816b02f2 0x18ec2db863f089e)) (q (w 0x7bc31e80e1009e 0x18e4461822303e2 0x211c19981d3048a 0x6dc0d581b90362) (w 0x176c2ff8623016e 0x176c311404f8c46 0xc0c3b58628816f 0x18bc3fb872b0c6a)))) (q (q (q (w 0x65c09386370612 0x13c451817902ee 0x88c31e820d0c4e 0x18e40db8573034a) (w 0xcce2ff86230372 0x6e419988bf0c7d 0x2dc0f881390bfe 0x9141388623048a)) (q (w 0x1743ef40b78c46 0x6840bb812700ca 0x18e4313804f114a 0x21840ad8165086e) (w 0x176c2ff862304e2 0x6c4423404f8c46 0x17fc05b804f0356 0x940d0404f8c46))) (q (q (w 0xd4c1ae4025803e 0x10ba05bc211041e 0x92c136433387ca 0x106c3f787a48777) (w 0x374070817e877f 0x75411a8237008a 0x79c3aa85fe82ff 0x35c1bd41e7839e)) (q (w 0xfe614583f887c3 0x8342748031017d 0x6940d4826d095e 0xbe01787128353) (w 0x183a213c1ab033d 0x6b406144a18a72 0x196c1a68596895f 0x18741a6860a898f))))) (q (q (q (q (w 0x17fc2c9846b08ee 0x18f41a6859489c7 0x15ee0c884348a73 0x168e1a4834d0b45) (w 0x168c2d7834b0da1 0x1a9c1a8859e8b47 0x6c410c82728b3f 0x168c2cf86b28b8b)) (q (w 0x176e34183d48b3f 0x1a0e0d5825d04d9 0x19da020c0410339 0x87e2358477043e) (w 0x6820bdc17b0e59 0x20b422040418082 0x682389c3111062 0xbda0b1c16302ba))) (q (q (w 0x227a396c28b05b6 0x864109888f02de 0x524447478d84da 0x219a0a4c3c904f6) (w 0x1e4611b823902ee 0x1e861c0837b0749 0xef21edc3c907b5 0x13c31043bd8792)) (q (w 0xc6e044831a8f4b 0x1432215c3cd0855 0x4ec386450d801e 0xcbe09c832e8277) (w 0xa8a1e3c3c708b1 0xf141ae42938526 0xd761e284568547 0xd621e2c67f0fa1)))) (q (q (q (w 0x4fc286435986b6 0x3860ed80e086b7 0x10a20edc1e903cd 0xec26d41e78316) (w 0x1e405281e30242 0x110421d836d06d6 0xee1db83111062 0xd6c3a081470ec1)) (q (w 0x17fc11c88a902ee 0xf3c42c40798c46 0x29623280d906f6 0x2942ff81790e59) (w 0x8d402284430e82 0x18a41508445046e 0xf742238798814b 0x11c1ba82da8243))) (q (q (w 0xf3e328888a86d7 0xbda1eec3111099 0x6e43d34429859e 0x223c2fa4445836e) (w 0x10dc21a83cb0322 0x84c12c826c888f 0x1040c5818088af 0x84c1364459833a)) (q (w 0xbca286c88f09b7 0x11d423b806710ea 0x9840f4820b003e 0x84c447470d84da) (w 0x101c38647618432 0x1c360d0819d0082 0x1cd23e8c28b0aa1 0x84c2fa47ef870e))))))) (q (q (q (q (q (q (w 0xf3421948018432 0x116421a43cb8796 0x20160c8839c8867 0x7c105847103bd) (w 0x1f441fb41df800a 0x160c181869a8fa3 0x1a8c181858a905b 0x160c18486c8909b)) (q (w 0xf943bb833a8b07 0x113c08647778536 0x10bc182812c821b 0x1534387845506ba) (w 0x472096c3e50a66 0x20041374455899e 0x1df6032877c899f 0x21d6205887b0859))) (q (q (w 0x2214006800f034d 0x69e0d581b1027e 0x2214006800f0935 0x84c43dc1b10356) (w 0x135244fc6d50cde 0x1b74003800d001e 0x6ac109821d1153 0x20c435348bf82be)) (q (w 0xdc2461c6cf0d6e 0x113c35a48c58586 0xd0417948c78d62 0x139c27287ed054e) (w 0xf2c08c8067086a 0x232600880050372 0x8e2465c3510429 0x24002816f113a)))) (q (q (q (w 0xacc1a284788013 0xc6c008829507da 0xeac1d0817f01ba 0x1dfc25187cb02ee) (w 0x59444781f11146 0x44c13381b90796 0x157439e88c282ff 0x1b12159c49909da)) (q (w 0x1ad437886a51022 0x170a18dc8810dd2 0x17042e785cb1022 0xc6c15985c90b7e) (w 0x1843e684350822 0x232408d859f0f42 0x1e2c1f783f308e2 0x21443b18179086e))) (q (q (w 0x92c1228249001e 0xf2c3c6823d048e 0xace07e800b0372 0x96c4448145079d) (w 0x10ca18dc26704ae 0x6e418d875503fa 0x5c40ce431b8016 0x6e41e5876103fa)) (q (w 0x1fcc1c38730868b 0x11c432586590622 0xf3c3b180670e2a 0x1d5412b80eb04b6) (w 0x94088831b068a 0xd2c07e800b0372 0x2c415985970c92 0x2ac04f8081010a))))) (q (q (q (q (w 0x106c276865c81d7 0x96432e431b8822 0x1d5411e844709da 0x10d4208814503fa) (w 0x8f43aa43a18372 0xe8422c83450636 0xd2c07585b9086a 0x192407e81b90c9a)) (q (w 0x21405882b30b2e 0x3ae055809f0102 0x5c41a2841b0e19 0x10d421b819d08b2) (w 0x44c08c82090372 0x2c405582b301d6 0x2c60428081013e 0x58c1f781791191))) (q (q (w 0x218442883f307e2 0x2c0dc87550776 0x5c6133823681d7 0x18840dc843701d6) (w 0xace05880830102 0x18fc1f8874709d9 0x1d541dd823d10c2 0x18bc0dc81ad015a)) (q (w 0xfc442184ec815b 0xeec11e88610c7e 0x5c41a2c1b90eaa 0x10d420880ad0b2a) (w 0x16dc159862f086e 0x3f404180810372 0x18843fd80b10c42 0x20e04180810162)))) (q (q (q (w 0x9c43d288050ec1 0x2b60dc83cb04e6 0x674020816f0bbd 0x941e5876103fa) (w 0x20143aa40b18372 0x5c605680830162 0x10201ac2bb0069 0x6e401285df0412)) (q (w 0x139a0fec0ad0106 0xfcc1f883ef0512 0x10421b8179025e 0x9144478145033a) (w 0x1d540b881fd0776 0x6e401283cb0162 0x21f2058c0ad0106 0x2cc3ae8115022e))) (q (q (w 0x20c05886210e82 0x20e05681b9004a 0x1ea2058c75d07d1 0x18fc08785b7071a) (w 0x6b43aa823d0776 0x2b431081170c5e 0x33c31640b38372 0x26407282951032)) (q (w 0xfcc062808f00fe 0xd1c21b843502ce 0x159c25d85150752 0x1d0400880b30ad2) (w 0xe3405880830796 0xeec31f810f0b6e 0x6b43aa823d10c2 0x4542b981170c5e)))))) (q (q (q (q (q (w 0x6e405680fd0c42 0x68403283e880ff 0x18bc430807f028e 0x45408b87550ae6) (w 0x188405681b9035a 0x1f6c1be862c80ff 0x1264272855d0a02 0x18fc31b84110856)) (q (w 0x26631483cb086a 0xe2c31684e506f9 0xfcc1f780990702 0x5a431f878b0b6e) (w 0x99c1258249045e 0x4cc05683cb047a 0x6e4310819d02f2 0x2c63b887548133))) (q (q (w 0x684032801b0132 0x154200dc1b9028e 0x37421a87cb0fda 0x1400183470efe) (w 0x1dea04cc22903e2 0x1f2c051862b08e6 0xb0c162862d0212 0x176431283cb057e)) (q (w 0x2232059c6370c62 0x1d9c05984030822 0x12142ab854d0972 0x18bc08985b70132) (w 0x15cc21b83e30602 0x5ac0bc805d0c6e 0x1654056819d0342 0x8a40f8863d041a)))) (q (q (q (w 0x6e41e58009116a 0x6c430875500fe 0x5fc2a840998c42 0x6e421a83f70516) (w 0x1d540dc84370167 0xfdc1458732818b 0x20fa0b3c11b086e 0x31431781670222)) (q (w 0x8400e819f02f2 0x20c0568099029e 0xf2c00488b50006 0x21843aa807f0372) (w 0xfda04cc6210036 0x6840a784370542 0x22d404c862900ca 0x6c43087550012))) (q (q (w 0x2631081b90796 0x1c200dc2eb00a1 0xf0417c405180c2 0xc2c04640718342) (w 0x3ec19c80cb0133 0x155c2a684b50e7a 0x18ac29c80a3090a 0x2cc038805308e6)) (q (w 0xd400d80510236 0x3f421b843507c6 0x1fc2ca8083015a 0x18f410681ef03b6) (w 0x6e41e5800f0446 0x5bc00481770e82 0x6e31088610eaa 0x6c01ac0d3046d))))) (q (q (q (q (w 0xf2c430800f03b6 0x5dc3a0816f0372 0x2c200dc0090c42 0x14631081b90492) (w 0x10441a280eb0c5d 0x16dc21b843502ca 0x3f40dc801b00a2 0x1d0403f8595015a)) (q (w 0x6e004862102ee 0x6840b183d902a5 0x2b40dc811900ce 0x1ed43ed40518012) (w 0x153406c85010c5a 0x18f41a884850efe 0x59400781f10446 0x1c61f1820d04ce))) (q (q (w 0x18bc038876f0689 0x3f40dc83cb00a2 0x1fc2ca8621015a 0x16dc31480090e82) (w 0x5bc31b81b9086e 0x14600d862102ee 0x1440888113106d 0x6e056801b0c52)) (q (w 0x146310803f0471 0x6e421b884f10b5 0x1443af886080e3 0x6c038819c80a3) (w 0x218200dc0090372 0x1d0421b886302ba 0x67c028819c80e3 0x188400d81790372)))) (q (q (q (w 0x6c0bc819d00e2 0x260dc86210012 0x6e0dc8245088d 0xfdc3b08287053d) (w 0xf2c00d80c90eaa 0x5340a581450372 0x6e4004819d086e 0x91c122888e8037)) (q (w 0x1c60fc823480a3 0x8b402881450415 0x6c0b787610eaa 0x2404181b90796) (w 0x196c263839a8037 0x19341a484ec80a3 0x158c3838051022e 0x19242278411092a))) (q (q (w 0x197432c865b086a 0x11c423584770b72 0x6e41e7825704b2 0x240a280ad01fa) (w 0x1d54402823d0036 0xe72028c00903fe 0xf2c03fc7610316 0x101c17940b18372)) (q (w 0x6041e781cd086a 0x82c0c4847703a2 0x177c058875508ea 0x1040d0819d00ca) (w 0xc6c21a40b18372 0x46426385b90c9a 0x19c32481150222 0x6240ef84770302))))))))) (q (q (q (q (q (q (q (q (w 0x67407e8755047a 0x2c40dc80410342 0x20c004801b00a2 0x241e5807f015a) (w 0x11ac0dc8051033a 0x6e3ab80098012 0x4e43b2854b046d 0x33c39a4051848a)) (q (w 0x2040a8820a80ff 0x1e743f14005800a 0x2bc10580210052 0x7143fa810f01ba) (w 0x175c028826f04da 0x4d41098475000a 0x76c1228237008a 0x242ff86010eca))) (q (q (w 0x106c1cb85f88053 0x11741c987e48107 0xe4c19683ac815b 0x20c05681f70136) (w 0x9bc00d80d70236 0x144238826d038a 0x11d41228237000a 0x4d4109860103b6)) (q (w 0xa601480090bfe 0x183c30587ef0c3d 0xefc30d861d0c1a 0xa406e849f01d2) (w 0x1440658045000a 0x11c423b8765046e 0x76c13780fd08ea 0x180409a82450426)))) (q (q (q (w 0xa600d80090bfe 0x1eb2041c41b0bf1 0x70c2fa40ad8386 0x2c60148009037e) (w 0x180413984191001 0x2ce05880090bfe 0x31600488010bfd 0x1282064c4770c15)) (q (w 0x10d2075c4e30fea 0x20541aa83650fda 0x3ac420860f0fea 0x113c23b843707e6) (w 0x187430f85b50c36 0xeec07e801b0bfe 0x9b441d823d0c02 0x6e00480b30162))) (q (q (w 0x6a0a8c3f3086d 0x17d400485ff08e2 0xa40048601103e 0x117c40e401b8162) (w 0x62c11a40298846 0x99c062843503f6 0x18042ff80b10036 0x852004c0b30012)) (q (w 0x8d200dc351071a 0x138c24140b183f6 0x2ce05c85630e0e 0x120c2408353100d) (w 0x10bc157802e818b 0xeb41a381a9017e 0x155c2aa84b90966 0xe4411f80e3018a))))) (q (q (q (q (w 0x124c24a8381071e 0x4ec30b84130166 0x175430f80090c32 0x91c0c186050c22) (w 0x16d430085ff1002 0xbe08c85710226 0x91c13881870161 0xbc2ff88010c02)) (q (w 0x2ce298851a805f 0x8f4238861b0fee 0x2fe30f85ff04de 0x42402a80cd01f5) (w 0xe4423b860b0146 0x18442ea823d0962 0x155c25c84b50c0a 0x38c24a41098906))) (q (q (w 0xaac04982a30926 0xce405e80bb061a 0x324071c0a30676 0x71c0aa84710c36) (w 0x175430c810904da 0x155c25c85710c0a 0x153c2af854d0e7a 0x8fc2f740c98906)) (q (w 0x1254217838f0722 0x1f3c07141098926 0x1fac342860b0146 0x1cf42af80c90e9e) (w 0x155c2a6854f0972 0x18642ff86010906 0x15c430285d50012 0x44c08c85b509c6)))) (q (q (q (w 0xbc05c861f017e 0x186c1a380b2805f 0x17d40b0847100f6 0x8f40c682450492) (w 0x6b43fa827304de 0x6f440040b3902a 0x16d4124826f04e2 0x3f408180ff0ae2)) (q (w 0x18040598593005e 0x1252017c61f0bfe 0x2ce20983b70bb6 0x18342a6838b1041) (w 0x3ac305809d0e1e 0x186c30e861908ee 0xa6c27a812c8173 0x11dc305834d0146))) (q (q (w 0x186405c860905fa 0x187430286110baa 0xd3c0b640bf82aa 0xb741818307069a) (w 0xf4c1ff870f0032 0x158c28e87670e0e 0xedc05984950aba 0xf9405f86170826)) (q (w 0x18642ff86150f32 0x8f430e86110c3e 0x83c2d984750c36 0x16d42fa85710b26) (w 0x20ec1228119022e 0x834136881f04e6 0x17fc235861d005e 0x125a00cc0090c02)))))) (q (q (q (q (q (w 0x1c3c2a7855f0a62 0x92403d8347017f 0x20543fa826f047a 0x9a43fb80be80f7) (w 0x643448615047a 0x17fc30f846b0c3a 0xa8a05fc0090c32 0x1252064c42f060e)) (q (w 0x1c3c05b83531092 0x14d429b855f0e0e 0xf941c783910192 0xd3c05b40c9841e) (w 0x157c38384930e1e 0x185a05bc5350a6e 0xc0c20986090172 0x16d406480b7085e))) (q (q (w 0x164c05f826f0226 0x4d40aa816100f6 0x69430286110baa 0x1e6430c861507ca) (w 0xbc10680190d12 0x18042ff846b0c3a 0x185a03dc61f0012 0x2dc21784130816)) (q (w 0x16d42c982110192 0x61c0c78113022e 0x1e6403d81c70746 0x69430286110baa) (w 0x64344861507ca 0x11ac30e802f041a 0x2430c85ff0c3e 0xda43fe406980d2)))) (q (q (q (w 0x20f4137407b8876 0x15c408c81c1037a 0x83400c847100d2 0x1804235861d005e) (w 0x113c30d40198bfe 0x6423584710c3a 0x1d8200cc5ff0c3e 0xbe13582671126)) (q (w 0x9c411a8197034d 0x2de1e4876080d3 0x1b7436d844f0dbd 0x1a4422788828173) (w 0x1c006800f09aa 0x1c40cd40bf8172 0x6ac0b7889480e3 0x86423880bf0193))) (q (q (w 0x38e00c8213043a 0x1d82064c0c90031 0x3fe10e86dd117e 0x14fc2af807b0fa9) (w 0x12042a6854f0ece 0x1b5436b83e5076e 0x1b6436d86df0d72 0xbc132806880f7)) (q (w 0x864109813f0ec2 0x1ec0bc840a805f 0x3fc0fd802f079a 0x324071820d0012) (w 0x1a600c84710f32 0x1c006800f0255 0xd6c017407b8792 0x84c10c80c90032))))) (q (q (q (q (w 0x10040b58234805f 0x104c44b83b7047a 0x1ddc34c809d0dae 0x17a43b3834d0146) (w 0x120423b81fb0a9a 0x83403486d507ca 0x84c10c807b01c6 0x2436c80c901fe)) (q (w 0x11c436d81ad0b4a 0x11d401786df0032 0xbe0e7835a8033 0x1bca034c1ab103d) (w 0x1b0a03dc6f7089e 0x9b2064c5d10716 0x38e1228765032a 0xf9421e8775085d))) (q (q (w 0x137412140ff876e 0x157424a8109095a 0x12cc21783eb0a7e 0x135c317412b8a8a) (w 0x4440aec113025b 0x13c12081638b6e 0x188c00486390c42 0x18840b1804e82cf)) (q (w 0x58e31180090c72 0x150c21f84490c75 0xaf418584030a52 0xdf41bd816b0396) (w 0x5a63108239046e 0x22420b6c3e30911 0xd640b641718cfe 0x4ac259863d085e)))) (q (q (q (w 0xde4185843f0a8a 0x18c42ec86250cfe 0x18d2095c63b0c66 0x18a41db80650ed6) (w 0x151429583030faa 0xb641fc80f082db 0x11cc23380650046 0xedc31a814f0346)) (q (w 0x4ac15e816d087a 0x221c0ea81eb0c76 0x5c40d2826b0362 0x19fc31b82350396) (w 0x4642b980d901b6 0xeb2011c633009e 0x4ae16580f186be 0xc0c08486290c7a))) (q (q (w 0x100c3b385330aba 0x18c42ec8625057a 0xc940fb41098c66 0x11a4354416d864e) (w 0x26c0fb844308ba 0x2214084837902da 0x37c24581a504d6 0x45c08c85730cfe)) (q (w 0xbea084c16b0c66 0x18a415e80650f46 0x15343b383030806 0x83445a863d018a) (w 0x5bc118810904da 0x1654319802302d6 0x18942ec86310ae6 0x5a406d80d90e82))))))) (q (q (q (q (q (q (w 0x8f400486390bfe 0xe441c0823f02ce 0x464248848f071e 0xe2c3168623022e) (w 0x18bc310804f0c6e 0xb32011c163071a 0x1034207842d077a 0xb3c3ef40c582f2)) (q (w 0x6c442381d5018a 0x218c11c880d0356 0x19fc0118179046a 0xe2c31781190c5a) (w 0x17fc2458381071a 0x2431c8621009e 0x8e0b1823d0c46 0x188c00487df0c71))) (q (q (w 0x18ec227863c818b 0x46416780c48213 0x59e3118621009e 0x18a2095c27f0255) (w 0x5a631185ff088a 0x4ac3b5835708f1 0xeb40b480650596 0x4f40ea88a304da)) (q (w 0x1d041ba827f0bfe 0x8d4431823901b6 0x4ae3118621047a 0x1942138159108d) (w 0x22420b6c5ff0c46 0x5b416c8291110e 0x36c3a081670256 0x188411a88630472)))) (q (q (q (w 0x9fc311823d0bfe 0xd9423781088257 0x22141368167916a 0xa2c0b7804f022e) (w 0x188c1d6828f0522 0x49c0bc82d9072a 0x9fc31085ff02ee 0x188c0b381f682db)) (q (w 0x1fa418c4167889a 0x8c40ea837b0212 0x49c04d816d02ce 0x45c0b180df047a) (w 0x1574249816f04fe 0x5ac15e84030ece 0x18e402786370826 0xa4414580230012))) (q (q (w 0xe5431183ad051e 0x4ac0bb817905b2 0x8da04dc6210bfe 0x26c06c87ab0116) (w 0x5dc11e82d9072a 0x17fc310812b02f2 0x89c0d8826c8137 0x74c084884702cf)) (q (w 0x17fc311862101c2 0x21b424440e1889a 0x4f4136835f034a 0x188408481dd116e) (w 0x113431180090c72 0x211c09b807882db 0x49c032816d03aa 0x5bc0bb823101c2))))) (q (q (q (q (w 0x18840bc86370826 0x17fc31180090c72 0x112c236827a80f3 0x211c09e80f0826f) (w 0xdd409b810902ce 0xb2c03c823706ee 0x1574249844d0136 0x104c20187670a66)) (q (w 0x5ac0bc816f0c6e 0x18e431085ff0256 0x188c011823d0012 0x37203cc27f057a) (w 0x8dc0fb817700fa 0x1f64296407d846a 0x5ac0bc86370806 0x18b415e86210bfe))) (q (q (w 0x3c602380dc8137 0x38404d812b8472 0x1884423822300fa 0x1e4011816301be) (w 0x8f40b3848d089a 0x3c203ec6230bfe 0x26e0b787c710c6 0x1e404d807d0211)) (q (w 0x17fc11e816301be 0x4aa070c6210c46 0x11bc1b240f190c6 0x1594249807d01c2) (w 0x104c20183ad0a56 0x18dc145828f05c6 0x5ac0bb817905b6 0x17fc03c809b01e2)))) (q (q (q (w 0x37c11e80090c72 0x188c08b802302c6 0x1e615e8621009e 0x1f631180090f4d) (w 0x1044209840d0c6d 0x13c08c807c8137 0x38631486230c42 0x1884423816f1011)) (q (w 0x15241fa412b8bfe 0xac413e82f2826f 0x1f740cb82f6827b 0x9b409b813d0912) (w 0x11a4233812b0446 0x17fc0b380e108ca 0x188c11e80090c42 0x20a417440e180f2))) (q (q (w 0x1202095c4790662 0x1c1c20082b907ca 0x124c2ae85630ece 0x18e419a846f0212) (w 0xeb209bc6230012 0x18d409b813d0256 0x65c31b826d041a 0x1d04431816b02f2)) (q (w 0x1f9c17b82f300c6 0x58c06f823d0916 0x18e403c809b0046 0x18842ff86230012) (w 0x1f4c31d412b81c2 0x14040b1862d0e46 0x38408484930aba 0x2431c80790136)))))) (q (q (q (q (q (w 0x8c31085ff0c46 0x36411082368137 0x42603282a481c3 0x4243a080e10135) (w 0x4ac2368473108a 0x18842ff8079047a 0x188c0278119018a 0xbfc31c40798c42)) (q (w 0x1e431786230012 0x18e403c812c8137 0x100a062c6230012 0x5ac0bc86370bca) (w 0x1d9c0628061033e 0x1e431788c10a1e 0x17fc31180090c72 0x31604d86290c42))) (q (q (w 0x17c0b3847302a5 0xd2c1a8862b0c7a 0x18408a81a10b2a 0x3141d483090ae6) (w 0x188402780fd1182 0x8f431180090c72 0x18a403c862f0046 0x3c2011c5ff0136)) (q (w 0x18dc0bc840d059e 0x18a401184110826 0x8f40b180df0136 0x2431c85ff0c42) (w 0x53c3cc40238c46 0x221c03281d50346 0x8d443188910e82 0xf242ff86230c42)))) (q (q (q (w 0xaa41f283c680bf 0x125c0f2831f04ea 0x157407283d707aa 0x141c28084bb0a46) (w 0x1eec065836f0a16 0x18d43cc87410872 0x217c0a3838b0282 0x9a442385b7033a)) (q (w 0x17c12382450492 0x3f416982cf0c5a 0xaf420b8023009e 0x102c1da840d04fe) (w 0x18dc310841102f2 0x188c00486390826 0x46441c40798bfe 0x6740bd814700ce))) (q (q (w 0x9141348847033e 0x2431c804f048e 0x17fc31081790c46 0x5a4448409b8c52) (w 0x103413f80790136 0x1044209863702f2 0x2431c86210bfe 0xa2440b40798c46)) (q (w 0x18ba04dc28304fe 0x13c17f807d0232 0x188c00486390c42 0xbd2062c62900fb) (w 0x18c3cc81a307be 0x8d402f81d505a6 0x6c41348875108e 0x17fc04d804f0356))))) (q (q (q (q (w 0x17e31086230012 0xc741e183e7018d 0xb8401c82770592 0x3941b7836d07aa) (w 0x12ec280851d01ce 0xe2c24c85690aba 0x1eec06580d90c5a 0xed442f86350f32)) (q (w 0x21d442385b70e82 0x91412480650282 0x22440cf819d048e 0x314176805f0eba) (w 0x17fc24583fb0136 0x18e4310804f01fa 0x1e401186230012 0xa3c19885bc80bf))) (q (q (w 0x112c2378463051a 0x1eec06c808908ca 0x1d04008848b0e4e 0x5243ae819f00ca) (w 0x211c42f805f033a 0x18843118247048a 0xedc31d40898bfe 0x132427440c78c6e)) (q (w 0x50c1e183e701bf 0xc74200818507aa 0xdb4170803904ee 0x1d9c07380e506de) (w 0x157425d85010a3a 0x18b41c587b30ad2 0x13c07e80cb01b2 0x188c00486390c42)))) (q (q (q (w 0x50a01cc0790046 0xdb40c2831d01be 0xf413b80e701ca 0xf0c1f382c1019e) (w 0x12ec280851d07aa 0xe2c3d985690aba 0x3f415e837f0c5a 0x2431c8621009e)) (q (w 0x18b206fc0230c46 0x18841c0838b0f56 0x100406f87d481c3 0x3843d9855d0ece) (w 0x31c01c823b0116 0x8c00486390112 0x50402f863700f2 0x67c0328741033a))) (q (q (w 0x18d412485b70eba 0x91c122884710be 0x218c2ff86210c46 0x1d740cf80650e82) (w 0x18e201cc6210bfe 0x17fc0db800902ba 0x2263118621009e 0x24404a8015094d)) (q (w 0x39c07287410096 0x218c11c80cb0e36 0x12cc21782ad060a 0x1ecc2b485650976) (w 0x69402f86370046 0x18c42ec862504d2 0x45c2ca81b70ae6 0x2242db88c10c5e)))))))) (q (q (q (q (q (q (q (w 0x2431c80790072 0x13c31185ff01fa 0x1943c9405f8c42 0x218c11c80db0e82) (w 0x9a402f838b0c5a 0x17fc3118621009e 0x31401c80890b6e 0xc2438285728073)) (q (w 0x100c17f82bd0c52 0x18e43d9855d0ece 0x1e401186230012 0xe40bc863702d6) (w 0x135a02fc5ff0c42 0x17c1c685b70222 0x188c0048639009e 0xd7c42b405f8c42))) (q (q (w 0xbe416583770682 0x1d04032876b0fce 0xeb431680d90cfe 0x5e40bb83810716) (w 0x8c408985b70c66 0x15cc18186290072 0x13c02f862f0232 0x188c00486390c42)) (q (w 0x2841dc40898bfe 0x24404a80fb09d2 0x39c072806b0096 0x1ecc2b484b50976) (w 0xd92025c305060e 0x1d042378065014a 0x121c19580d908ba 0xe2c04483ad0c5a)))) (q (q (q (w 0x32c117804b0702 0x5dc01180fd0916 0x17fc01c81790c6e 0x16dc31885d90c4a) (w 0x18a408b85950226 0x13c08c85730606 0x188c00486390c42 0x14a2035c05f0c5e)) (q (w 0xcfc201862b0ade 0xdf41bd82bd0616 0xe2c1d6862d068e 0x18dc0b580790702) (w 0x16dc2ff803902f2 0x13c08b85950226 0x17c31786230c42 0xcf4315408980d6))) (q (q (w 0xdfc14b83430616 0x18b420182bd05e6 0x33c07a873d0ece 0x2243d9804b0aba) (w 0x3f4181862900d6 0x1e401180090c72 0xe40bc863702d6 0x18c42ec86250bfe)) (q (w 0x4642b981130b6e 0x17c31781170b2a 0x8e310804f0c46 0x8ec11c8251005d) (w 0x9340e782328073 0x6f40e0802e8097 0x17e09183a8809f 0xc5a035c0810475))))) (q (q (q (q (w 0xd3441840798272 0xdcc41784608113 0xdd4078408b85ce 0x8ec01f853a812b) (w 0x2960a581a28143 0x8d2025c0d50095 0x19f43cb40a18142 0x1302062c3110716)) (q (w 0x104c07f40c78f3e 0x113c1f280b281bf 0x22c0c783728167 0x21d40c7840a81c3) (w 0x39e255845481cb 0x3c621a87d1086d 0x3b207fc73d0111 0x45c13983af02c2))) (q (q (w 0x89408b827281db 0x48e12782368213 0x1642095c7950f2d 0x1c2d2800d001e) (w 0x1c26f412d8b4a 0x4de36b800f001a 0x49a09ec16f10c5 0x1ada0a1c00f000e)) (q (w 0x223a0a4c6970586 0x1414220414f8796 0x3c00385ec82a7 0x28c324415d801a) (w 0x28c31541638b2e 0x1b1c0ae41678b2a 0x3c003849a82bb 0x9ba0b4c6d5001a)))) (q (q (q (w 0x3c441416d84b2 0x5fe09c87bc82e3 0x2820a3c1470341 0x12dc2a640a182ee) (w 0x61e1678552830b 0x63e45288a30455 0x66e20087730929 0x6a614783950ab5)) (q (w 0xca0dec49d0869 0x7cc06180c1003a 0x54414a401d83da 0x30626184a88067) (w 0x51402081810339 0x1be03784288187 0x70e3e585610759 0x7a409a801d0415))) (q (q (w 0x173c22785d2803b 0x7460bb8812838b 0x98a0e9c3090ded 0x75611b823b0312) (w 0x76e13a82790679 0x68a0eec06302b1 0x8c31f41e580ca 0x6cc0a281a08047)) (q (w 0x4fc006814283d3 0x50e268850e827f 0x1afa0b8c6db02e1 0x15fa0f7c6f7070e) (w 0x1afa0f8c58d070e 0x48a0f9c5cd019e 0xd20fbc00d005e 0x3c269403583ae)))))) (q (q (q (q (q (w 0x13320fec00d000e 0x8260068007001e 0x83e1c2838309d1 0x84637883870d79) (w 0x226210ec76d07a5 0x4042dd422184a6 0x8fe06d823a8457 0x34606882c706e1)) (q (w 0x71a120c0d50bc5 0x1662121c1350272 0x1c2f54105820a 0x822003c00f001a) (w 0xd44351400f8db2 0x82638182ff0b3a 0x13aa003c6b9000d 0x98e3a6802f027e))) (q (q (w 0x7be0f8830903dd 0x7c61d382090751 0x1a82104c2190e6d 0x1a4c2df869507ba) (w 0x1acc463849684cb 0x97c41342678d6a 0x9bc03781c684bf 0x103c09f821309b6)) (q (w 0xb3c23583db065e 0x20ca037c24b0e9a 0xe7c1f082370526 0x134039427581ae) (w 0x1460e78050809b 0xbc05f870f0da9 0x1ce0e7800f1152 0x208a13bc83505cd)))) (q (q (q (w 0x97420f845f04ba 0x9e6459864a84bb 0x1bcc375807b10f1 0x1b84227887684f7) (w 0x9f637186e90dca 0x1ff2141c1150b15 0x132c26984df071a 0x7f2143c691099a)) (q (w 0x5d407241fd8b8e 0xdd42044175903e 0x1441df80dd0836 0x8dc09f8005008a) (w 0x1d34142802f09d6 0x74c2c640458496 0xa1617c82d683a7 0x196c2dc844f0035))) (q (q (w 0x22c42cb865d0cb2 0x22a405f88ca8517 0x22ec348428d825a 0xa46265859109aa) (w 0x16742f3803b0d29 0x1d6c14d869d0d42 0x76e3f9833b03b6 0x21ea149c2e306d5)) (q (w 0x7b403c429f8daa 0x97609c825c80f3 0x3b2010c02103bd 0x4e401440ed844a) (w 0x47e08f84c48053 0x6a002c0870009 0x7b400e401b8216 0x21e12a8274803b))))) (q (q (q (q (w 0x10c204ac0950471 0x84c071410b8852 0x1354086869081c7 0x4e26584d30026) (w 0x102c11a83cd06b5 0x104c3cd410d8eca 0x3c2fe80bf03fa 0x1ec438741df826e)) (q (w 0x10820f6c69f0d36 0x1f3418c8323051e 0x62e0c5813e844b 0x15f42bf87350b15) (w 0xf742e642758b12 0xa3e37986bf0d5e 0x1cf4280853f0075 0x192c13c870b0a1e))) (q (q (w 0x19642ee865b0b2e 0x195432486430ca6 0x136a01dc3a70b3e 0x5b2121c2590486) (w 0x5242bc416d8426 0xff20a4c6970d6e 0x10ea13cc5030f06 0x1c1c19b847f07a2)) (q (w 0x15742b1873d0a7e 0xe5c0e142a18622 0x6a443985f88387 0x84c45e41a9872e) (w 0x165c07f864a8547 0x192207fc7970aba 0x12cc19942a5898e 0xaae10c83ce8553)))) (q (q (q (w 0xab612b825b1151 0xabe12382451151 0x13aa158c3290761 0x38420f818b005e) (w 0x16a2159c74d06e6 0x1c3a15cc6ad069a 0x3ac15dc3330e12 0x185c30a844f0826)) (q (w 0x1d2c30d86190c3a 0xafe09a81a50362 0x14fc2af81db04cd 0x143c288873d0a02) (w 0x52436441db83e2 0x52635386cf0d96 0x2143e687a103b6 0x46c2cf80b500c2))) (q (q (w 0x76e04f805301fa 0x19ec26a83490025 0x76c05581150bda 0x924117820b004a) (w 0x1040ce8181045a 0x4cc18781450ec6 0x11d415f826d047a 0x1e0438740138432)) (q (w 0x138c227841303b7 0x187430b861f0c2a 0x12fa0f8c61b0c32 0x1b144188267819e) (w 0x12f424c42c5889e 0x1b04209838b019e 0x7160e282c50df6 0x20c420084130d89))))))) (q (q (q (q (q (w 0x21dc37d42c5876e 0x1cf43b3855f058a 0x71423f854d0a9e 0x31435f41c587ca) (w 0x1bcc37b81f30b9a 0xb1606780c483e7 0x1ba437285c90d76 0x172c16286bc858f)) (q (w 0x1682164c6ed0de2 0x163c2d685b1058a 0xb1c16481c5069a 0xedc0cd41c583e6) (w 0x1abc35686ab0826 0x66e46386b50d62 0xf54066829d0569 0x1ce429080fb0676))) (q (q (w 0x10142978529096a 0xedc2fd868f0ba6 0x1f12066c3e50ed2 0x334374827d0826) (w 0x1bdc1db812a819b 0x1e5a066c0cd0dc6 0x1bc41f2844f104a 0x33606686e10dd6)) (q (w 0x16c41db87950f65 0xd3415c85ab0b4e 0x1eca066c19b019a 0x1bcc37684130f8a) (w 0xe0415e80cd0df6 0x66c0e287ab06fe 0xdec06440cd80ea 0x1d9c2ae87b30702)))) (q (q (q (w 0x1b9c20983b70802 0x1be437e86f50dde 0x9405a8085019a 0x8b4117820b013e) (w 0x1d8c0ce805302d6 0x44c13081f1028a 0x9b411e80130212 0x4d407e8475057e)) (q (w 0x4e10c81550266 0xc0c30682970f91 0x153439e80890676 0x18541a680a30e1e) (w 0x113c3fa84750b26 0xc3c30e860b0ae2 0x1d2c0e0861b0c32 0x32600981350362))) (q (q (w 0x58c325838701fd 0x192439886590c9a 0x19c04e865b047a 0x984010810f0222) (w 0x6840ce804102f2 0x4cc09a830f028a 0x3363cc821904da 0x187c2da82c50c19)) (q (w 0x5143a940ff8c36 0x3fc04e85f68213 0x186430e860b0ae2 0x44c08c82610212) (w 0x4cc09a8799019a 0x324136823d0026 0x1932009c4750432 0xa340ae403b8076))))) (w 0xd2415040c9841a 0x2fc0b8800703be 0x1e0d5829f0bd2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,69520023853914703256576147),(3,12656157515223911387548885909773979026409267491223653214789729),(4,1974465),(6,1026919682631073931),(7,1080962878159519856),(9,5111781311528573983167938355863713),(12,9298172429181195329719),(13,37783396497493886268317721),(14,57128497300361709953925264),(16,6973707030560253272199),(17,2064566),(18,96768768532615),(20,9335169527061702738093),(23,8412557571359201657000),(25,72846193301954303540723881),(26,846779546565058707),(28,68915671624569631903293594),(29,337600321879096816841274747573954401206304),(32,96768768655499),(34,344405802982876561690818226753136055615644),(37,6899906541816393212043),(38,6493974576207536177291),(39,68915893003520062491336849),(40,8633945524040772264110),(47,1393961290683698279873004679899624454106644509),(52,869297544769167533),(53,842270998262898835),(55,344405969339222421621281918606073579028648),(56,465521978879489530049099808910),(57,4192883143160590263317100872639711135124488280),(60,1139542662825058485),(61,9298249016208954138736),(62,1491023),(63,299616249703458678613349761053),(65,9335137998014611202235),(67,9335142492817742848157),(68,103367622207080622914215958),(69,626472622208523650349258932396),(74,8154375214670621786268),(76,6567734527056520831059),(77,1135039063264878779),(78,623994928667413969166757707983),(80,842270998598623371),(82,824254950485901447),(86,1085473625686335657),(88,846779546699489450),(89,309521584070648513799190446118),(91,68613661539609205741576364),(92,1135043461781430389),(95,76171477310752275358351477),(96,10884029392041627942946),(97,70729023460506727251017897),(98,309521584070549423609386082330),(99,8670987630975357599883),(100,343045836833073080703906475023120521199648),(104,1558304301049856011),(111,2535600817009057893946719939739696),(112,626472622208523650349258932401),(113,7121285486199667286183),(114,9298240006267967250602),(115,30225064149929771615404038),(117,1117010367010316377),(118,1013428676367556761),(119,71032730812578761746538634),(120,623996742093032377854448730280),(127,623994927855482471856783155260),(130,105563317608481),(131,123158188392481),(132,8670811988390934077609),(133,886441239347285044121161228386),(134,4766925864093507155963178103685288),(142,161630893957126),(143,3689583026114675408906),(144,15235178663),(145,1139513522210095258),(146,873790146729820294),(147,873792345753075846),(148,873796743799586950),(150,810742502202212376),(151,873791246241448070),(152,873793445264703622),(155,1053941280395296874),(157,1058448729185902765),(158,846779546028318867),(159,1026919682631098536),(161,1589827849979445286),(163,792729753027199111),(164,40213893525861085607137012631424663566),(167,8892141388229699272872),(168,132504641470633),(169,1562812299193499698),(172,96218677321870),(174,1008905284121591904),(177,117660227665943),(179,117659959230487),(180,1035926881885814886),(182,1139516820879220896),(186,623994324019996170574338916525),(189,1062978716488294539),(191,1116998273120706712),(192,1053944578930204810),(194,1697916440328028202),(195,1058466873409659027),(197,1067478468093370536),(199,74960485208106160188899480),(211,8412584591307564245134),(212,344405969339219947555034893711824534331569),(214,1515673),(222,1139543211708489904),(225,76473708765680674817933492),(230,569517102945257209550647640198),(232,846779546028187787),(233,1135039057157390433),(234,76169411027718040785748122),(237,309521584107542002496365592636),(238,932341341543014539),(239,517271073432330506543137326257404762095713),(242,932341341542989959),(243,1080994218401956011),(244,824254950418817166),(246,7626810005901695470844333410418766),(247,9298239996916614832221),(250,9335169527061703000269),(251,626466575550026989830371754123),(254,810742502202245148),(260,1085473625350676640),(263,123314123386407214983479362),(264,9298212975316300472413),(266,36574286124867380446691360),(270,13208954221050171506758),(271,105565397983321),(272,9334917296341887910056),(274,599233709255209296722970951818),(277,105563586043937),(287,986391134678106251),(288,7084391983756851953798),(289,76473413397076021429518480),(302,9335169527061300125869),(303,1139516820946133137),(305,626455997486016870419141066920),(306,40213568967687903469166543678564728858),(307,12654876279724975505422),(314,41210976752263015737134989592255217680),(315,9335151511563211866289),(316,1032479775976032704315389599826),(317,7505115548279785466268318564147250),(320,1103514963975757970),(321,9150454343808974782480),(322,1080972771884908641),(323,517271073310631095344803587554097895514209),(325,623996742129709652536212594744),(327,40214015190605121971905700918519398426),(328,343045836832894805549672941342886461898784),(329,128657693171867),(335,8486371567602402451558),(337,869297544702107808),(338,1117010367815549017),(339,8486466158039662133442),(340,15680277460337686274096),(341,7121280983699685802156),(342,9150454359203144507512),(343,9150454359204419666040),(344,68917073739274661085593760),(345,344406966300796451057163960318324695769256),(347,1085486820698218641),(348,8634040080387332194393),(349,36574286196933771584536624),(371,9335151511563211866284),(391,1135039062526664878),(408,1035945575462789254),(409,13577348635934797389872),(411,12618090910408166268998),(430,2535600817311215543840439949131810),(433,1117015867454570701),(441,9335169527061367193780),(466,1135030266030686301),(476,15089733908562725388294),(477,1139516821147680944),(482,599233709292125307270466224332),(485,16175112368),(487,102266662387880),(493,1859767),(494,284755528844466903997535723546),(496,990912328639144093),(526,1085496717980573866),(530,1135039063399416012),(552,13872496542212319518776),(555,1139516820879220912),(560,1117027414004367540),(595,2028448957264014187361744988487686),(599,972865490711134356),(602,3547423),(604,3547417),(608,1058448728514674830),(611,1116994972370542679),(615,7121289989798824870048),(620,219905815633938),(621,869298094457921712),(624,2842959),(629,1139516821147631786),(630,37782916796574629366071325),(633,3481935),(636,284755528881373903497283764246),(638,3514711),(641,3416411),(642,3039579),(644,3514715),(646,564558995521729838427049132200),(650,3514721),(651,599229175598864247485581377675),(654,3383655),(655,2974055),(656,3449191),(657,3481959),(658,1661896989761962044),(659,32342566145363964701524006),(661,3481963),(669,103915594293390),(672,3039591),(673,3449203),(684,65893393987040002136227978),(687,3416445),(693,932347939149660299),(694,1080949682140356636),(701,132503836164269),(705,1035951069262127206),(717,106115020226720),(719,1117015867252736089),(721,1117015863091470423),(738,869295345141883040),(751,102264380407942),(753,105562915291270),(756,963869287847886934),(760,12765709907790410670109),(762,98967724851368),(764,1139540462862344379),(766,1135006073687965820),(831,14765744323),(832,846779546028163211),(833,1139516820946280621),(837,27808651554922487624187926),(895,3088671),(896,9150621011627119288416),(899,3449209),(901,12987052816778924392473),(903,13872496542763753201752),(904,36574286196931022469922886),(905,34760233285634986286137366),(907,13892149319),(908,1661887643309064234),(910,1117024664016781432),(911,1094478076094898346),(912,13892698183),(914,105562780868705),(916,36574175493949131160223792),(917,309521583996834513706558095408),(918,8634058125027780444298),(919,995401079087431770),(920,12684861564),(924,3449175),(925,255042247670909129261018431505),(926,3383639),(927,36574286084332233813327894),(928,100065357152390),(929,36574249208860685067567129),(930,1139516820342284448),(932,963876435814391894),(933,1135013221050491004),(934,16980418748),(936,8264983612170240573536),(940,1040432130981970062),(944,68915892994512863035252908),(945,869295345141883022),(946,869297544702107818),(947,3383659),(948,309521584070648513799190675530),(955,299615645461891783585207615510),(956,1080981567977562198),(958,113811198763143),(959,102816753819802),(961,3416435),(962,299616552599090951114170499154),(963,36574286205938771480215602),(964,16174129257),(967,933974),(968,58639839069350577686372486),(971,14020088512500852293692),(972,16242229475),(975,129207784038539),(978,1491104),(981,990912328639144083),(983,14698438810),(985,14020088508102268911676),(987,105562780868687),(988,131954281414735),(991,111063963533390),(992,13872496542762007986201),(993,111063560470606),(997,1139544861244612796),(998,8634062630277010899082),(999,693282995252667918627511648273),(1002,13356005721448725102666),(1003,869298094524833945),(1008,123156980179023),(1016,13208413754460270772294),(1017,29319845722928921511723030),(1020,869298094457725081),(1022,114852565094406983399596124),(1023,579425459663930110101102878920),(1024,869296445190422700),(1025,37783396492986990186438681),(1029,37783211944482009621430304),(1030,7158129430352400441490),(1031,1139516821147566234),(1032,284758853980834210783664201807),(1034,15101239470),(1036,130306826453197),(1037,1589829498911146026),(1039,869297544769175725),(1045,139104396075184),(1046,1035941173657477222),(1048,12618090910408166268950),(1056,37783211944479808718897181),(1061,13651153631026661310546),(1062,1117005966950203505),(1065,1085463729074946190),(1066,1139544860908757171),(1068,1094478076094660755),(1070,15532703509397612847192),(1073,103366643761299),(1074,9298023808193931911324),(1075,873796744135131270),(1076,1914088672081821738),(1077,76171182131347188388020378),(1079,8855094760100280189025),(1080,13873054991866326212696),(1082,9298240006267967209642),(1087,1523832),(1091,564559297937638673671957897362),(1093,1026922981702860968),(1095,8412526042313250930856),(1096,7158183480145401471146),(1100,105565197271208),(1101,7084391996402578055336),(1103,8486335540454650929254),(1104,1035945574924935239),(1105,102816753819818),(1107,139104395583661),(1108,1116991675178483832),(1109,833262149740863630),(1110,131956429242512),(1111,131953878761569),(1116,9298248963432396005392),(1119,7121276479000144109688),(1122,12765628834200420999194),(1123,9298249001915302977622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1697301,get4 s1697301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1697301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x33610580ab0ab1 0xbc0e780070d8d 0x5dc06640078356 0x1e0038235032a) (w 0x192c324807f0cb1 0x1c74003864d0b72 0x3f408d81b7074a 0x7b2003c1b704d6)) (q (w 0x2d402c802705f2 0x32c040827501f6 0x65c105809f046e 0x1cc11a859f032a) (w 0x146428984b50e0e 0x1b5203fc59f0752 0x1b7c36d86d901be 0x2e60e5802f0172))) (q (q (w 0x20405a80270509 0x6540cb820b046e 0x1fc10880b9046a 0x113c15d407f834a) (w 0x1b2c36480cd8826 0x37e36986cf0d9a 0x22bc0d2859f00fe 0x1c742cf81a501be)) (q (w 0x9ac0db8007021e 0xa3a003c0fd0356 0x32c0a4826505fe 0xa2409881d70466) (w 0x16c02e8193084a 0x1c4029806100da 0x3f401d80fd02de 0xe9408d80c90b3e)))) (q (q (q (w 0x1ea036c21b01fa 0x1ee10a88b90612 0x1ea03fc309001d 0xedc3c2407b83de) (w 0x1b2435b844f0622 0x1a9c36786cd0d96 0x1fca03dc07b0da6 0x1b0c18880a3070e)) (q (w 0x1b4435986fd0b5e 0x1b4088807b0df2 0x9b4106821b0b3e 0x4c07e800709b6) (w 0x2e436b4007861e 0x35c11b806d805e 0x167c06f811b115e 0x1ee0db81ab034a))) (q (q (w 0x5dc06c80af050d 0x38c3b282370416 0x157c38381df00e6 0x9b40d585110a26) (w 0xe340e940738fae 0x22bc03983a90ada 0x1ce3eb826d036e 0x6dc03983490ef1)) (q (w 0x2bc105407384da 0x8d407180d90ea2 0x574326802f046e 0x9b40d580730d8e) (w 0x4c07e807b061e 0x1c74187826d000e 0x1ce187826d036e 0x5bc03f8581027d))))) (q (q (q (q (w 0x46c45780d70472 0x16c02e829080f7 0x3240b7813d00e2 0x1fe10d8213041a) (w 0x17f4096801b03f9 0x174098401b817e 0x5bc09e807100b6 0x1fc1c0867f0036)) (q (w 0x86c109820d0516 0x84c07e807b0222 0x8d203dc21b04d6 0x1e1c32681cb02de) (w 0x1b242278701076e 0x1b4c36786cd0d96 0x84c106807b02ba 0x4c402e811a80f7))) (q (q (w 0x1c411c80db01ae 0x22a432d816f027a 0x9ac10d807b0d1a 0x4c00380730426) (w 0x432003c475061e 0x6dc456807182f2 0x1ce3cc826d0356 0x1ee0bc809b1121)) (q (w 0x4ec326407f915e 0x4ec145409b82ba 0x26c03f81110036 0x86c1358213041a) (w 0xc3c003801300e6 0x1cc135807b0cb6 0x11d4003830f0026 0x15540d282a8800f)))) (q (q (q (w 0x104c1a6870f04da 0x18542c9844f0032 0x187430b861f0c16 0x82a039c61b0c32) (w 0x6540bb80dd0102 0x7b203fc235046e 0x3ec19d840305de 0x12d439e87670e0e)) (q (w 0xccc29e85330a6e 0x1a9439d858c8137 0x1df4416809b0826 0xedc0c2409b813e) (w 0x1ac4355870f0826 0x26e04d88c70d6a 0xc4c000c00109b1 0x3ec19c827b00aa))) (q (q (w 0x14a425a87390a86 0xbec15e84050a5e 0xedc0f0873b0d3e 0x1a1c357800f0b0e) (w 0x26c37186f30be6 0x26e0138015013e 0x1b8439d877d0d39 0x27c04d86ad0b0a)) (q (w 0x104c38c83328137 0x16b42d880b9876e 0x2e435540c98b4e 0x3241a686b50d62) (w 0x1abc1a685aa8173 0x2d404d82b90172 0x65c06580d90416 0x8d411b816b032a)))))) (q (q (q (q (q (w 0x1a40d2806d00fe 0x3f4039801904da 0x45c08c81130026 0xbe4351406d800e) (w 0x9c25a80fb00b2 0x36420080b50a5e 0x5ac0cb820b0196 0x1fc11a80e3046e)) (q (w 0x9b403488a9005e 0x16bc05184130dba 0x162c1db80190d66 0x1bf437a86ef0dce) (w 0x3f4039806d0df2 0x46408b81130026 0xd340664059800e 0x197432c86570ca6))) (q (q (w 0x1b632a85970c92 0x1da439f87170c8d 0x58c263844f0eee 0x197432c86570ca6) (w 0x9b410686550c92 0x16432d806d034a 0x71a02cc007022e 0x1a4038406d82ea)) (q (w 0x1b600c826d00da 0x1ce03881ab00f5 0x192c14d809d0c8d 0x153439e88310676) (w 0x58c1a6844f0e1e 0x197432c86570ca6 0x1e6432d85970c92 0x1e6402c806d00f7)))) (q (q (q (w 0x1c08c81170026 0x104c276400788ea 0x17f41a4884080b3 0x5740fe85e9017e) (w 0x8f41248245048e 0x16e41a4805880db 0x192432e86570c9a 0xf3a02cc0fd0caa)) (q (w 0x1b402c825704b6 0x168a02cc23d01fa 0x174427683090506 0xab437e86d101fa) (w 0x1bf437a86ef0826 0x16611e80590d66 0x16e41a4844f1081 0x192432e86590c9a))) (q (q (w 0x21d2036c23d00da 0x1b204dc24702f2 0x43c03d406d81fa 0x16404d865b00da) (w 0x4c18784750f32 0x1c3c0b44059800e 0xd3424a85630e0e 0x17f4007812d0826)) (q (w 0x91c09b85e9017e 0x76a036c23d048a 0x194c20984c7089e 0x192432e86590cae) (w 0x8f403680b98caa 0x324157865a8193 0x91c04d85f48193 0x1e64064807b048a))))) (q (q (q (q (w 0x91412385f480f7 0x11d403d40c98c02 0x4c0038059022e 0xa2c32640078012) (w 0x22fc00d815c8027 0x6c4137820d0426 0x1b415740598356 0x6c402c80cd8136)) (q (w 0x6c45440598f32 0x91c106821902ba 0x1642cd827104e6 0x158c1a4885c8037) (w 0x77c45480bf053e 0x26c3a4800f02ba 0x9bc03481b1048a 0x1e6400d821b04e6))) (q (q (w 0x1cac09b401b861e 0x167c3a58073001e 0x22fc0d281ab113e 0x1fe4106821302be) (w 0x6c124826f04e2 0xc3c00384750f32 0x6c410983ce8037 0x6dc45640598356)) (q (w 0x83410d801280d3 0xf3a009c06904e6 0x164137806984ae 0x37e0d581b10026) (w 0x9c4139825b0555 0x6c00980df0b36 0x1e5a009c007061e 0x642af826f047a)))) (q (q (q (w 0xec438783810a9e 0x18542c9844f069a 0x186430e861f0c16 0x6e00380130c36) (w 0x3c2f4834d0e55 0x227c09b874b025a 0x1cc1068213117e 0x6ac0d881a504de)) (q (w 0x1e6400d81b1019a 0x3fa00dc475000e 0x32407683610562 0x4c30386130c3a) (w 0x1c10d826f047a 0x104c292833280e7 0x1e6414f809b026e 0x6c4007823d034a))) (q (q (w 0x2fc23a818d048a 0x1d2c03981b1055e 0x9bc0c682450e92 0x3e003801b0436) (w 0x3c124801904dd 0x1b2007c013000e 0x2dc45484750136 0x91c10d82191002)) (q (w 0x3c2cd827104e6 0x6c403d400f800e 0x180423a805904de 0x129a00cc007001e) (w 0xc4c14e82990722 0xce419d8797061a 0x15342a7873d0abe 0x177c22780370e1e))))))) (q (q (q (q (q (q (w 0x193c32185dd0b72 0x192432e86590cae 0x2bc1d983470ca6 0x98400e809f0156) (w 0x9bc11e81ab036e 0x6c400980690436 0x3c30084750356 0x1c00c821b04de)) (q (w 0x2e2009c00f10fe 0x6440c487990816 0x96c32d8261047a 0x9c42cd800f0556) (w 0x1c00982730436 0x324267400f88ea 0x6e42cd814e8027 0x9c2009c2090026))) (q (q (w 0x3c00981bf0af6 0x47a003c471000e 0x160a007c157007a 0x1a009c1110226) (w 0x3c200400788ee 0x14743b383d507fe 0x121439484530a9a 0x164c0e5834d0f0e)) (q (w 0x62c106821b09d6 0x4cc0c1881f0822 0x22c1b980e1076e 0x92c3a680510c2e) (w 0x18641f2861b0c22 0x1bc304400f8c3a 0x5f400287e101ba 0x704027810d046e)))) (q (q (q (w 0x183c184857104be 0x200430c87990496 0x33c345400584ba 0x128c30683810622) (w 0x90c23080a30386 0x46440a85b50b26 0x3ac0028113022e 0x3c12e880104da)) (q (w 0x1d3430586150c36 0x1623b80070496 0xa8c13782190565 0x1c125800504e2) (w 0x3a4022400588e2 0x48c02882130106 0xa4131802f02da 0x92c056874d0f32))) (q (q (w 0x16003800508e2 0x1bac34f88110d7d 0xaec426400f8d5e 0x6400786f28033) (w 0x3c00986e2801f 0x3a425284110efa 0x2d42cf811b010e 0x9dc22681b7034a)) (q (w 0x1d42007c0810496 0x6dc00780af10de 0x82c040876502ee 0x384091826b01c6) (w 0x140d881ab005e 0x3e003824b0e9a 0xe5c1e288190949 0x3c089807f0352))))) (q (q (q (q (w 0x116c10580810502 0x9dc017812301c6 0x9ac0d581b101c2 0x1c002824b0e9a) (w 0xdcc0c580b0801f 0x3c1dd84db0432 0x3e003824b0e9a 0x97403881b10211)) (q (w 0xa8c07040138496 0x92c23b800f04e2 0x1c00287990026 0x6e4453850c801f) (w 0x11c40074013815a 0x92c3a680050026 0x3e3008005800e 0xbdc34182d10301))) (q (q (w 0xec0d0819f03fe 0x22b40db811100c2 0x195c07e82ff0c8e 0x45445640138c9a) (w 0x6c406140138026 0x2241cb864a8033 0x1534208873d094a 0xb9c226847f0576)) (q (w 0xf3c12c826d034a 0xf9432c86830032 0x5c073401b8cae 0x2f419d83d50126) (w 0x1cf428e87cf0176 0x155c2a681830972 0x84c10c84851116 0xa942ba801b041a)))) (q (q (q (w 0x4642dc859702c6 0xf940098113022e 0x17743298655076e 0x192432c86570c9e) (w 0x14003865b0ca2 0xf3a009c0fd001e 0x191c12c806103d2 0x19340db82ff04da)) (q (w 0x4c12e88ad0cae 0x5e0038005001e 0x1400b82130555 0x5e003801304ba) (w 0xe042a688710945 0x22406787430e7a 0x129420882ba8037 0x192c3e58397089a))) (q (q (w 0x165c0d282690036 0x6e08985b9022e 0x61a00ec2670111 0x4bc00e864b072e) (w 0x104029802100ce 0x96444781450ec6 0x1d84322865104da 0x165c0b185b90036)) (q (w 0x192432c86570ca6 0x97407e865b0ca2 0x1408c81170226 0x5c0038013001e) (w 0x1400b8117054a 0x141e7401388e2 0x5b400787450b8a 0x4e23b80070026)))))) (q (q (q (q (q (w 0x115c447882b0031 0x3c0dc88a70796 0x11d400380050026 0x1e1c6805e800b) (w 0x2d400880810f21 0x4fa009c025001f 0x514020401782de 0x6e00286028033)) (q (w 0x19e433a80070b75 0x197c33585e10ce6 0x861288232800f 0xaf414b82ff0f7d) (w 0x113c3b483b70e22 0xee00286408053 0x19e433a80290ce1 0x34c40640298cde))) (q (q (w 0xa40bc886b01ca 0x180c3cc8661000e 0x19c2003c0050ce6 0xf8404e83810ffa) (w 0x2284333830b0cc6 0x199419d88310672 0x11dc33a86790f32 0x15342a7873d0abe)) (q (w 0x16ec1f2844f08fe 0x3cc33786790cea 0x1433980070202 0x1e2388005043e) (w 0xd24014c4770cc9 0x140038640807b 0x10602d804c800f 0x11611c825303ed)))) (q (q (q (w 0x1c2a026c38909f1 0xdfc1c082bd1036 0xedc026866706f6 0x16ec0b581790ce2) (w 0x20404282550476 0x27c10380b5001e 0x11dc33281050b32 0xbdc0238044801f)) (q (w 0xbfc331806303ba 0x13e336804d82ee 0x15dc17f80610cc5 0x82c0af83090342) (w 0x48c44d4051828a 0xf742dd40598476 0x32c06c80d30cce 0x75c028805f80b2))) (q (q (w 0x1994007804f0bc6 0x14337810508ee 0x2ac02685e2801f 0xedc0a1404d8cda) (w 0x103c1c486710752 0x36c02385bb0cce 0x5040a2804501aa 0x1c92027c1770cda)) (q (w 0x5dc02781a300b6 0x19940a2805e809f 0x178c0eb84770416 0x6b4337804d009e) (w 0x74401a85e2809b 0x134007403584aa 0x404002866f07ca 0x19d401a85bb043e))))) (q (q (q (q (w 0x6c2388799000a 0x19cc0028641000e 0x5cc0fb4007800a 0x34c120400f808a) (w 0x49a022c1010b76 0x13611c823703ae 0x13e0bc81d70475 0x19c433388c50cc5)) (q (w 0x14003867680a3 0xd2406783dc800f 0x16e33a86650b76 0x83a02fc471000a) (w 0xcdc1d483b90532 0xd2441880a9014e 0x178433786750cca 0x145427e865f0cd6))) (q (q (w 0x19e42a3884a80cf 0xd40338311076e 0x19bc33a86650ce2 0x11c401b80050c06) (w 0x180c0da819e806f 0x107402583cd001a 0xdc0be840b0f3e 0x1e64003800500be)) (q (w 0x11dc002866708e2 0xea413c8510806f 0x19e401e8311089e 0xe1c33a86650ce2) (w 0x16a01ec0050cf2 0x6c01e8005006a 0x9fc094403588ee 0x13c0bc823b081e)))) (q (q (q (w 0x1e6400d8035007b 0x199a01ac471006e 0xd601d8035000a 0x67200cc1b50031) (w 0x145a01bc1b5028a 0x132024c0490016 0x5ac434405f8d02 0xaf421d80370a8a)) (q (w 0x9341be830b1132 0x16ec1c083e104a2 0x17c11e88411016 0x19c41db87af0c06) (w 0x1433780070cea 0xf416a851680cf 0x19c23b8603009e 0x19d42278799006a))) (q (q (w 0x1433c821f000a 0x134024823880cf 0xc5401940498f5e 0x178c0de837b03ea) (w 0x19b444c81b50032 0x229c02f824f0f5e 0x143d780670036 0x143208035000e)) (q (w 0xce0f588548033 0x6201ac8a10cc5 0x16c333401988e2 0x16e06a804d88ee) (w 0x19e06c80db0bc5 0x64002805b0bc5 0x34c002804c80b7 0x14033801900b6)))))))) (q (q (q (q (q (q (q (w 0x66238803b0032 0x6ec11580fd0081 0x1061d38005020e 0xadc1b183210529) (w 0x44257866d08ee 0x3f40eb808d0156 0x25c05583a7020e 0xec11581050bc6)) (q (w 0x1c00c801b0082 0x1143204007800a 0x1e00c8005000e 0x6840d1815f002d) (w 0x2c06d85168023 0x5e16187d48017 0x5a00cc7b90cc5 0x129a00bc5070a56))) (q (q (w 0x7c052401b8582 0xa9c17287fe8077 0x88c4474041886a 0xe043d94045844e) (w 0x14427082f0809b 0x16e17680f501f2 0x140c17880f700a1 0xcf427d84f709e6)) (q (w 0x16e16182ed00b6 0x19e1b3829b07f6 0x1e4337872b0cf1 0x19cc106867108ea) (w 0x19941a682170cee 0x6ec10b84770cee 0x19b40d08011034a 0x166430184c10c46)))) (q (q (q (w 0x6840e48641035a 0x1dc00d40698c06 0x3442288031005a 0x153405e80bb080a) (w 0x1cf425c852b0a06 0x1c4c27f84fb09ee 0x40c05183111062 0x24416f84a68037)) (q (w 0x100422880550062 0x3ec05e80bb080a 0x12d425c852b0a9a 0x40c27f84fb0e7a) (w 0xb4390833a805b 0x16ec2f18663002a 0x32c06b80d90e76 0x40c00d86670efe))) (q (q (w 0x5ac0bb81bb0aee 0xedc03481a30342 0x85c33b84710cea 0x178433581350272) (w 0x83433886230cbe 0x190430184c10cde 0x440d685990146 0x5630186410cda)) (q (w 0xd3433b82170021 0x180c320866d002a 0x460d685990c46 0x228200ac1d700d5) (w 0x6cc3dc402d88ea 0x1560d787b88063 0x5e408480370061 0x190417882c30ce2))))) (q (q (q (q (w 0x3ba018c6230c06 0x3d402883db018e 0x13c42818739067a 0xc441b3803109de) (w 0x180c0a284710cea 0xc617686410c46 0x14c260805b0ce1 0xc441b3802d0062)) (q (w 0x51423886750cca 0xb632086230c06 0x47420a81e30181 0xf5c20084410876) (w 0x13dc291852b0f06 0x1c841db833d09f6 0x11d402b86730cde 0x19c40b58577036a))) (q (q (w 0x13040ac81e90342 0x1784335805301f2 0x180c0a281550c82 0x10ea018c6750c46) (w 0x1e0c398840106ba 0x13ec27b85bb0a56 0x16640448103003a 0x11ac05580130cee)) (q (w 0x65c2f181d70416 0x5ac0bb82f900ca 0xc40aa865f0bc2 0x19d4188802d0cc6) (w 0x180c0a284710cca 0x4e33886410c46 0x178c0eb80150415 0x180c0a281e503ba)))) (q (q (q (w 0x10200ec6410c46 0x27c009867302a2 0x19bc10583b70532 0x15dc2f1847503ae) (w 0xbe40308065032e 0x11c433a86610ce2 0xd9c3328623028a 0xb4331801d02ee)) (q (w 0x4e14b86030c82 0x1e0c1e9847d0875 0x13dc1a6801b0a46 0x19dc19e859909f6) (w 0xedc235809f0156 0x11d40eb866f0416 0x18403285770bc6 0xc4432f85e10cd6))) (q (q (w 0x5ac31184710cea 0x180c0bc867102ee 0x15043f840318c82 0x11ac0e586770882) (w 0x19cc01383b70416 0x11d40da83310cde 0xc40d0872d05f2 0x5dc0bc86710026)) (q (w 0xc440168663003a 0x514238867506ce 0x199432086230c06 0x101428f87f08027) (w 0xbdc0da82bd0ce6 0x4a433b8065028e 0x82c235866f03ae 0x188c0a2866108ea)))))) (q (q (q (q (q (w 0x180c320817702d6 0x1cbc3b48672805b 0x19dc00381b5069a 0x11ac15e866f039a) (w 0x16641bf837b08ea 0x178c06c80ab010a 0x5142388675004e 0x199c33286230c06)) (q (w 0x19ba013c6410026 0x9c23a802d076e 0x188c2388675052e 0x9e301864102ee) (w 0x752016c77d0c05 0x19a41bd83970732 0x178c00380d9010a 0x5dc09a8207005a))) (q (q (w 0x11ac33b86030c82 0x58401540078c46 0x75c0948065028e 0x9c23a80070416) (w 0x19c400986670cc2 0x19040bb8623028a 0x8c411240078c06 0x6d43dc402783ae)) (q (w 0x180c00f802503d2 0x1f32012c6630c46 0x178a015c0d9010a 0x9c105802b004a) (w 0x5142388177000e 0x199c32086230c06 0x6cc3db40078026 0x743398663033a)))) (q (q (q (w 0x180c0a28007006e 0x6cc00c40078c46 0x5e40848037003a 0x188c3018641000e) (w 0x882003c62308ee 0x8444c4013849e 0x66320804b01aa 0x4e32080130469)) (q (w 0x199a00ec4750cdd 0x8f406580db018a 0x19e411a823b0cee 0x4c332846b0b76) (w 0x8632084770032 0xa200bc0170be1 0x14141b840258622 0xedc16180250882))) (q (q (w 0x11c333840f0ce2 0x1e6433780cb01b6 0x19d401081cb08ea 0x1c301864102ee) (w 0x54c2f840278c46 0x11d433783b7004a 0x11dc00540258c46 0x19ca005c6410c46)) (q (w 0xaf402187d510a6 0x19e42a2852b0016 0x6440bd8671076e 0x198402f8865005e) (w 0x5dc01c80210006 0x1904003866d001e 0x188c30184750cde 0x11ac33b400b8cea))))) (q (q (q (q (w 0x2c21e844f0053 0x19c41db80250cce 0x16ec432819102f6 0x3c01c805f0cf2) (w 0x19bc0018661004e 0x8401781cb08ea 0x188c30181770cea 0x11c432080070cda)) (q (w 0xc4403340038c46 0x3bc33286710017 0x19bc007c79908ee 0x188c3018641029a) (w 0x19d41b3800305da 0x19c4005801c804b 0x180c320801f0982 0x19c200ec6750c46))) (q (q (w 0x11d4337800b007a 0x742f1808107b6 0x19d401284770cca 0x188c301864108e2) (w 0x11c4012400b8006 0x2e00586230416 0x2c0ec800f0ce9 0x19041b384750cde)) (q (w 0xc17686230c06 0x67402e80548017 0xbc094889b0346 0x19b410581cf03ae) (w 0x190400180070cc2 0x19ca007c6230c06 0x19c433b80f10166 0x19e40b78195047a)))) (q (q (q (w 0x8ec02f804f08d6 0x178c0eb80d900b2 0x19d400781410296 0x199c00180070cc2) (w 0x11d433786410016 0x188c23886230c06 0x364027802a801f 0x10043c48672803b)) (q (w 0x148c29587f107a6 0xedc1a6833b09f6 0x19bc01a867702d6 0x19c423a846b0076) (w 0x7c05784c10b32 0x199400e85e30296 0x27c23884770cea 0xc0058667001e))) (q (q (w 0x188c301864105da 0xc3be86628007 0x1484085400b8c06 0x200c29486730cce) (w 0xd342dd84050ed2 0x19dc12683b7057a 0x11ac02f866f05ee 0x188c330819708ea)) (q (w 0x19e433280030cc6 0x1904301889b02d6 0x11ec078400f800e 0x19040b780070052) (w 0x76311860308ea 0x1243d5823d0099 0x110414e8000803f 0x199c18880d1067a))))))) (q (q (q (q (q (w 0x150c284855d003e 0x14a429687670e72 0x7433984130802 0x3c23a866f076e) (w 0x17840b5889b03c2 0x199433a86230cbe 0x19e42f180750ce2 0x180c003864100b2)) (q (w 0x2ac0428599002a 0x2c2f188670102 0x1904238809f0cc2 0x178a000c62308ee) (w 0x40bc80150076 0x631186030c82 0x198c30181770ad5 0x18c0d182030c82))) (q (q (w 0x180c320800102ee 0x600186630c46 0x11c433a82050041 0x18c0d18623000e) (w 0x180c32081770cc6 0x8140f2400b8006 0x16ea007c1d70252 0x34c11e8667018a)) (q (w 0x49433c80cb01b2 0x4c11d82350296 0x198c003800f0416 0x19dc23b86650006) (w 0x2c238867508d6 0x198432086030002 0x1c84293400b8c46 0x5040cc82f7057a)))) (q (q (q (w 0x19c401783b70416 0x2c0b5817902de 0x11d433784710cea 0x1c00186630002) (w 0x188c30186410cda 0xce404780988003 0x153425c873d0176 0x19cc1f284850aae)) (q (w 0x1dfc44c8165086e 0x6c081866701b2 0x178433580610aee 0x28c0bf820d0cbe) (w 0x16642358677069a 0x440cb816b035a 0x40ff84770cca 0x180c0bc8671076e))) (q (q (w 0x19d423a866f0c82 0x872001c62308e2 0xcec33984fb0a46 0x1e33180350eee) (w 0x65c33883b70006 0x834301864102f2 0x28c23886750cde 0x16642358677069a)) (q (w 0x11dc3328011035a 0x431181ff08ea 0x6b4311846b031e 0xe32086030002) (w 0xc2f18065000d 0x5e40cb8671076e 0x28c008834d031e 0x19bc33286770cea))))) (q (q (q (q (w 0x11dc235847103fe 0x188c301864108ea 0x40d68599041a 0xe000862303f6) (w 0x5dc01f81fb0475 0x188c00086030006 0x5c3e140078c82 0x8cc33a8047076e)) (q (w 0x214c29d86730e3e 0x642dd87590cde 0x68c0fc80130cf2 0x400388ab0c46) (w 0x180c320800302ee 0x2c451800c8017 0x1c455866d0cce 0x190400181770002))) (q (q (w 0x68c0fc823f0c06 0xc0bb80010c46 0x2e00386030c82 0x228c0fc80a11131) (w 0x22ac00586710982 0x19040018177000e 0x80400086230c06 0x2242000c6230002)) (q (w 0xe0b782470356 0x1d02002c46b0009 0x3a404a400780c6 0x92c275880f0066) (w 0x1e40ad82288017 0x5e413681ad008a 0xb9a006c24b032a 0x7ac090800b081e)))) (q (q (q (w 0x13ac4318891110e 0xc1258009001a 0x1a005c0010046 0x1e0f281a310c6) (w 0xa4c2fc82e503cd 0x69c0f5823705ee 0xc0bc82e70342 0x1bfc07d400d8496)) (q (w 0x1e3c0b380cb0f82 0x22c21c846f10b2 0x11403c85950c7a 0x1d04136820d035a) (w 0x340298065032e 0x5dc0bc82e7089a 0x18cc004800b000e 0xc3d280fd0496))) (q (w 0x18842ff80010046 0x400286290c4e 0x800500fa 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h31 h40 h55 h59 h61 h79 h95 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have good : Claims4 f s1697301 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u123 Z1377 123),(R (R Z2722 u55 55) u61 61),(R (R Z4018 u23 23) u29 29)⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1694 65) 98),(R (R Z3093 u59 59) u64 64),Z4090⟩,⟨(R u15 Z781 15),(R u40 Z2020 40),Z3733,(R u15 Z781 15)⟩,⟨Z1074,Z2329,Z3911,Z1074⟩⟩,⟨⟨(R u65 Z126 65),Z1432,Z2793,(R (R Z4034 u27 27) u29 29)⟩,⟨(R u15 Z517 15),Z1779,(R (R Z3225 u125 125) u128 128),Z4111⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2145 98),Z3787,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2367,Z3930,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1520,(R (R Z2938 u59 59) u61 61),(R (R Z4050 u29 29) u32 32)⟩,⟨Z612,Z1860,Z3467,Z4130⟩,⟨Z917,(R u123 Z2204 123),Z3835,Z917⟩,⟨Z1225,(R u34 (R u18 Z2551 18) 34),Z3950,Z1225⟩⟩,⟨⟨Z336,Z1551,Z3015,(R Z4066 u32 32)⟩,⟨Z678,(R u34 Z1912 34),Z3620,Z4153⟩,⟨(R u82 Z1008 82),Z2267,Z3875,(R u82 Z1008 82)⟩,⟨Z1288,(R Z2643 u119 119),(R Z3987 u32 32),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u123 Z1387 123),(R (R Z2747 u119 119) u125 125),(R Z4022 u23 23)⟩,⟨(R u65 Z450 65),(R u98 Z1731 98),(R Z3123 u128 128),Z4096⟩,⟨Z788,(R u40 Z2031 40),Z3739,Z788⟩,⟨(R u82 Z1107 82),Z2333,Z3915,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1444,Z2802,(R Z4038 u27 27)⟩,⟨(R u15 Z530 15),(R u34 Z1802 34),Z3323,Z4117⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2154 98),Z3805,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1201,(R (R Z2458 u47 47) u64 64),Z3935,Z1201⟩⟩,⟨⟨(R u65 Z239 65),Z1529,(R u123 Z2954 123),(R Z4054 u29 29)⟩,⟨Z617,Z1875,Z3495,Z4135⟩,⟨Z950,Z2229,Z3848,Z950⟩,⟨Z1234,(R u98 (R u82 Z2577 82) 98),Z3955,Z1234⟩⟩,⟨⟨Z353,Z1646,(R u127 (R u123 Z3050 123) 127),(R Z4070 u32 32)⟩,⟨Z701,(R u98 Z1949 98),Z3641,Z4157⟩,⟨Z1021,Z2281,Z3879,Z1021⟩,⟨(R u82 Z1319 82),Z2664,Z3996,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1414,Z2753,(R Z4026 u23 23)⟩,⟨Z460,(R u98 Z1740 98),Z3197,Z4102⟩,⟨Z817,Z2076,Z3759,Z817⟩,⟨(R u82 Z1120 82),Z2349,Z3921,(R u82 Z1120 82)⟩⟩,⟨⟨Z159,Z1490,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4042 u27 27)⟩,⟨Z554,(R u98 Z1827 98),Z3333,Z4121⟩,⟨(R u82 Z902 82),(R u98 Z2161 98),Z3823,(R u82 Z902 82)⟩,⟨Z1213,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3939,Z1213⟩⟩,⟨⟨(R Z298 u66 66),Z1534,Z2968,(R Z4058 u29 29)⟩,⟨(R u15 Z633 15),Z1893,Z3505,Z4139⟩,⟨Z966,Z2242,Z3860,Z966⟩,⟨Z1264,Z2597,Z3959,Z1264⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z1656 u95 95) u128 128),(R u127 (R u123 Z3057 123) 127),(R Z4074 u32 32)⟩,⟨Z720,(R (R Z1984 u47 47) u55 55),Z3683,Z4161⟩,⟨Z1053,(R (R Z2302 u47 47) u61 61),(R Z3900 u23 23),Z1053⟩,⟨(R u82 Z1329 82),Z2691,Z4008,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1425,Z2768,(R Z4030 u23 23)⟩,⟨Z489,Z1754,(R (R Z3201 u61 61) u64 64),Z4107⟩,⟨Z823,Z2114,Z3764,Z823⟩,⟨Z1167,Z2359,(R Z3925 u32 32),Z1167⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1497 u95 95) u125 125),Z2912,(R Z4046 u27 27)⟩,⟨Z565,(R u98 Z1840 98),Z3439,Z4126⟩,⟨(R u82 Z910 82),(R (R Z2193 u47 47) u59 59),Z3829,(R u82 Z910 82)⟩,⟨Z1217,Z2511,(R Z3945 u29 29),Z1217⟩⟩,⟨⟨(R u15 Z309 15),Z1539,Z2989,(R Z4062 u29 29)⟩,⟨Z663,Z1901,Z3559,Z4146⟩,⟨(R u82 Z997 82),Z2255,Z3866,(R u82 Z997 82)⟩,⟨Z1274,(R u123 Z2629 123),(R Z3983 u27 27),Z1274⟩⟩,⟨⟨(R u1 Z417 1),(R u34 (R u1 Z1668 1) 34),(R u123 Z3068 123),(R Z4078 u32 32)⟩,⟨(R u31 (R u15 Z741 15) 31),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3719,Z4165⟩,⟨Z1064,(R (R Z2323 u111 111) u125 125),Z3905,Z1064⟩,⟨Z1369,Z2699,Z4014,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1381,(R (R Z2724 u55 55) u61 61),(R (R Z4019 u23 23) u32 32)⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1695 65) 98),(R (R Z3094 u59 59) u64 64),Z4092⟩,⟨(R u15 Z782 15),(R u40 Z2021 40),Z3735,(R u15 Z782 15)⟩,⟨Z1076,Z2330,Z3912,Z1076⟩⟩,⟨⟨(R u65 Z127 65),Z1433,Z2794,(R (R Z4035 u27 27) u32 32)⟩,⟨(R u15 Z519 15),Z1790,(R (R Z3226 u125 125) u128 128),Z4112⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2148 98),Z3789,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2368,Z3931,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1521 u29 29) u32 32),(R u123 Z2941 123),(R Z4051 u29 29)⟩,⟨Z614,Z1866,Z3488,Z4131⟩,⟨(R (R Z938 u23 23) u27 27),(R u123 Z2210 123),Z3837,(R (R Z938 u23 23) u27 27)⟩,⟨Z1226,(R u34 (R u18 Z2557 18) 34),Z3951,Z1226⟩⟩,⟨⟨Z342,Z1552,Z3017,(R Z4067 u32 32)⟩,⟨Z690,(R u98 Z1936 98),Z3632,Z4154⟩,⟨(R u82 Z1009 82),Z2270,Z3876,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z2647,(R Z3988 u32 32),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1388 u95 95),(R (R Z2748 u119 119) u125 125),(R Z4023 u23 23)⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),Z3177,Z4098⟩,⟨Z790,Z2064,Z3741,Z790⟩,⟨(R u82 Z1109 82),Z2339,Z3916,(R u82 Z1109 82)⟩⟩,⟨⟨Z139,Z1446,Z2804,(R Z4039 u27 27)⟩,⟨Z541,(R u34 Z1803 34),Z3325,Z4118⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2157 98),Z3806,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1210,Z2474,Z3936,Z1210⟩⟩,⟨⟨Z249,Z1530,(R Z2963 u125 125),(R Z4055 u29 29)⟩,⟨Z618,Z1880,Z3496,Z4136⟩,⟨Z960,Z2230,Z3854,Z960⟩,⟨Z1235,(R u98 (R u82 Z2583 82) 98),Z3956,Z1235⟩⟩,⟨⟨(R u40 Z357 40),Z1649,(R u127 (R u123 Z3051 123) 127),(R Z4071 u32 32)⟩,⟨Z713,(R u98 Z1950 98),Z3644,Z4158⟩,⟨Z1023,(R (R Z2297 u47 47) u61 61),Z3881,Z1023⟩,⟨(R u82 Z1323 82),Z2665,Z3998,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1421,Z2755,(R Z4027 u23 23)⟩,⟨Z471,(R u98 Z1742 98),(R (R Z3198 u61 61) u64 64),Z4103⟩,⟨Z819,Z2080,Z3760,Z819⟩,⟨Z1126,Z2356,(R Z3922 u23 23),Z1126⟩⟩,⟨⟨(R Z190 u66 66),(R Z1494 u95 95),(R (R Z2907 u119 119) u128 128),(R Z4043 u27 27)⟩,⟨(R Z559 u79 79),(R u98 Z1828 98),Z3335,Z4122⟩,⟨(R u82 Z906 82),(R u98 Z2163 98),Z3826,(R u82 Z906 82)⟩,⟨Z1214,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3942,Z1214⟩⟩,⟨⟨Z300,Z1535,Z2969,(R Z4059 u29 29)⟩,⟨Z650,Z1894,Z3517,Z4140⟩,⟨Z967,Z2243,Z3861,Z967⟩,⟨Z1267,(R (R Z2615 u55 55) u59 59),Z3960,Z1267⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z1657 u95 95) u128 128),(R u127 (R u123 Z3061 123) 127),(R Z4075 u32 32)⟩,⟨(R u31 (R u15 Z730 15) 31),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3684,Z4162⟩,⟨Z1057,Z2309,(R Z3901 u27 27),Z1057⟩,⟨(R u82 Z1331 82),Z2692,Z4009,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1426,Z2781,(R Z4031 u23 23)⟩,⟨(R Z507 u66 66),Z1763,Z3222,Z4108⟩,⟨(R Z825 u79 79),Z2115,Z3774,(R Z825 u79 79)⟩,⟨(R Z1176 u95 95),Z2361,Z3927,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1499 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),(R Z4047 u27 27)⟩,⟨Z588,(R u98 Z1841 98),Z3458,Z4127⟩,⟨(R u82 Z912 82),(R (R Z2195 u47 47) u59 59),Z3830,(R u82 Z912 82)⟩,⟨Z1218,Z2537,(R Z3946 u32 32),Z1218⟩⟩,⟨⟨Z329,Z1540,Z3010,(R Z4063 u29 29)⟩,⟨Z664,Z1903,Z3560,Z4148⟩,⟨(R u82 Z998 82),Z2261,Z3868,(R u82 Z998 82)⟩,⟨Z1280,Z2630,(R Z3984 u27 27),Z1280⟩⟩,⟨⟨(R u65 Z434 65),(R u34 (R u1 Z1669 1) 34),Z3071,Z4082⟩,⟨(R (R u15 Z746 15) u47 47),(R (R Z2010 u111 111) u119 119),Z3721,Z4166⟩,⟨Z1065,(R (R Z2325 u111 111) u125 125),Z3906,Z1065⟩,⟨(R u123 Z1371 123),Z2700,Z4015,(R u123 Z1371 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 Z1382 123),(R (R Z2726 u55 55) u61 61),(R Z4020 u23 23)⟩,⟨(R u65 Z447 65),(R u34 (R Z1729 u2 2) 34),(R (R Z3096 u59 59) u64 64),Z4094⟩,⟨(R u15 Z784 15),(R u40 Z2027 40),Z3737,(R u15 Z784 15)⟩,⟨(R u18 Z1082 18),Z2331,Z3913,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1437,Z2800,(R Z4036 u27 27)⟩,⟨Z521,Z1791,(R (R Z3227 u125 125) u128 128),Z4113⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2151 98),Z3801,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2380,Z3933,Z1182⟩⟩,⟨⟨(R u65 Z237 65),Z1527,(R u123 Z2942 123),(R Z4052 u29 29)⟩,⟨Z615,Z1868,Z3489,Z4132⟩,⟨Z948,(R Z2218 u111 111),Z3839,Z948⟩,⟨Z1228,(R u34 (R u18 Z2560 18) 34),Z3952,Z1228⟩⟩,⟨⟨Z345,Z1643,(R u127 (R u123 Z3045 123) 127),(R Z4068 u32 32)⟩,⟨Z694,(R u98 Z1937 98),Z3633,Z4155⟩,⟨(R u82 Z1011 82),Z2273,Z3877,(R u82 Z1011 82)⟩,⟨(R u18 Z1308 18),Z2652,Z3992,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1394,(R (R Z2750 u119 119) u125 125),(R Z4024 u23 23)⟩,⟨Z455,(R u98 Z1736 98),Z3195,Z4100⟩,⟨Z792,Z2067,Z3756,Z792⟩,⟨(R u82 Z1113 82),Z2345,Z3917,(R u82 Z1113 82)⟩⟩,⟨⟨Z146,Z1478,Z2805,(R Z4040 u27 27)⟩,⟨Z542,(R u40 (R u34 Z1811 34) 40),Z3327,Z4119⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2158 98),Z3808,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1211,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3937,Z1211⟩⟩,⟨⟨Z275,Z1532,Z2965,(R Z4056 u29 29)⟩,⟨(R u15 Z620 15),Z1886,Z3498,Z4137⟩,⟨Z961,Z2233,Z3858,Z961⟩,⟨(R (R Z1256 u27 27) u29 29),(R u98 (R u82 Z2586 82) 98),Z3957,(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨Z381,(R (R Z1654 u95 95) u128 128),(R u127 (R u123 Z3055 123) 127),(R Z4072 u32 32)⟩,⟨Z716,Z1958,Z3661,Z4159⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z2299 u47 47) u61 61),Z3896,(R (R Z1044 u23 23) u29 29)⟩,⟨(R u82 Z1325 82),Z2679,Z4000,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨Z88,Z1423,Z2757,(R Z4028 u23 23)⟩,⟨Z472,(R u98 (R Z1745 u66 66) 98),(R (R Z3199 u61 61) u64 64),Z4104⟩,⟨Z820,Z2097,Z3762,Z820⟩,⟨Z1156,Z2357,(R Z3923 u27 27),Z1156⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1495 u95 95) u125 125),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4044 u27 27)⟩,⟨(R Z560 u79 79),(R u98 Z1829 98),Z3339,Z4123⟩,⟨(R u82 Z907 82),Z2170,Z3827,(R u82 Z907 82)⟩,⟨Z1215,Z2488,(R Z3943 u23 23),Z1215⟩⟩,⟨⟨(R u15 Z302 15),Z1536,Z2977,(R Z4060 u29 29)⟩,⟨Z652,Z1898,Z3525,Z4142⟩,⟨Z970,Z2250,Z3862,Z970⟩,⟨Z1268,(R (R Z2616 u55 55) u59 59),(R Z3981 u23 23),Z1268⟩⟩,⟨⟨Z406,(R u34 (R u1 Z1663 1) 34),(R u127 (R u123 Z3062 123) 127),(R Z4076 u32 32)⟩,⟨(R u31 (R u15 Z736 15) 31),(R (R Z2006 u104 104) u111 111),Z3716,Z4163⟩,⟨Z1058,Z2311,(R Z3902 u29 29),Z1058⟩,⟨(R u82 Z1332 82),Z2696,Z4010,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1427,Z2783,(R Z4032 u23 23)⟩,⟨(R Z510 u66 66),Z1766,Z3223,Z4109⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2126 34),Z3784,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2363,Z3928,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z213 1),Z1500,(R (R Z2934 u59 59) u61 61),(R Z4048 u27 27)⟩,⟨Z590,Z1852,Z3460,Z4128⟩,⟨(R u82 Z914 82),(R (R Z2196 u47 47) u59 59),Z3832,(R u82 Z914 82)⟩,⟨Z1222,Z2538,Z3948,Z1222⟩⟩,⟨⟨Z332,Z1541,Z3012,(R Z4064 u29 29)⟩,⟨(R Z666 u79 79),(R u40 (R u34 Z1906 34) 40),Z3601,Z4150⟩,⟨(R u82 Z1000 82),Z2262,Z3873,(R u82 Z1000 82)⟩,⟨Z1285,(R u123 Z2635 123),(R Z3985 u29 29),Z1285⟩⟩,⟨⟨(R u65 Z437 65),(R u98 (R u65 Z1689 65) 98),Z3086,Z4084⟩,⟨Z777,(R u40 Z2018 40),Z3722,Z4167⟩,⟨Z1069,(R (R Z2326 u111 111) u125 125),Z3907,Z1069⟩,⟨Z1375,Z2706,Z4016,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 Z1383 123),Z2736,(R Z4021 u23 23)⟩,⟨(R u65 Z449 65),(R u98 Z1730 98),(R u123 Z3100 123),Z4095⟩,⟨(R u15 Z786 15),(R u40 Z2030 40),Z3738,(R u15 Z786 15)⟩,⟨(R u82 Z1103 82),Z2332,Z3914,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1438,Z2801,(R Z4037 u27 27)⟩,⟨(R u15 Z525 15),Z1796,Z3317,Z4115⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2152 98),Z3803,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1198,Z2435,Z3934,Z1198⟩⟩,⟨⟨(R u65 Z238 65),Z1528,(R u123 Z2953 123),(R Z4053 u29 29)⟩,⟨Z616,Z1872,Z3491,Z4134⟩,⟨Z949,Z2223,Z3840,Z949⟩,⟨Z1231,(R u34 (R u18 Z2561 18) 34),Z3954,Z1231⟩⟩,⟨⟨(R Z348 u79 79),Z1644,(R u127 (R u123 Z3049 123) 127),(R Z4069 u32 32)⟩,⟨Z695,(R u98 Z1948 98),Z3639,Z4156⟩,⟨(R u82 Z1012 82),Z2276,Z3878,(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),Z2653,Z3993,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1410,(R (R Z2752 u119 119) u125 125),(R Z4025 u23 23)⟩,⟨Z459,(R u98 Z1739 98),Z3196,Z4101⟩,⟨Z815,Z2074,Z3758,Z815⟩,⟨(R u82 Z1115 82),Z2348,Z3918,(R u82 Z1115 82)⟩⟩,⟨⟨Z158,Z1481,(R (R Z2881 u55 55) u64 64),(R Z4041 u27 27)⟩,⟨Z546,(R u34 Z1815 34),Z3328,Z4120⟩,⟨(R u82 Z901 82),(R u98 Z2160 98),Z3809,(R u82 Z901 82)⟩,⟨Z1212,(R (R Z2484 u111 111) u128 128),Z3938,Z1212⟩⟩,⟨⟨(R Z296 u66 66),Z1533,Z2966,(R Z4057 u29 29)⟩,⟨(R u15 Z622 15),Z1892,Z3500,Z4138⟩,⟨Z962,Z2239,Z3859,Z962⟩,⟨Z1262,(R u98 (R u82 Z2587 82) 98),Z3958,Z1262⟩⟩,⟨⟨Z387,(R (R Z1655 u95 95) u128 128),(R u127 (R u123 Z3056 123) 127),(R Z4073 u32 32)⟩,⟨Z718,Z1971,Z3682,Z4160⟩,⟨Z1051,(R (R Z2300 u47 47) u61 61),Z3899,Z1051⟩,⟨(R u82 Z1328 82),Z2680,Z4006,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1424,Z2767,(R Z4029 u23 23)⟩,⟨Z486,Z1746,(R (R Z3200 u61 61) u64 64),Z4105⟩,⟨Z822,Z2109,Z3763,Z822⟩,⟨Z1158,Z2358,(R Z3924 u29 29),Z1158⟩⟩,⟨⟨Z194,(R (R Z1496 u95 95) u125 125),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4045 u27 27)⟩,⟨(R Z563 u79 79),(R u98 Z1839 98),Z3341,Z4124⟩,⟨(R u82 Z909 82),(R (R Z2191 u47 47) u59 59),Z3828,(R u82 Z909 82)⟩,⟨Z1216,Z2499,(R Z3944 u27 27),Z1216⟩⟩,⟨⟨(R u15 Z305 15),Z1538,Z2978,(R Z4061 u29 29)⟩,⟨Z654,Z1900,Z3553,Z4144⟩,⟨(R u18 Z971 18),Z2254,Z3864,(R u18 Z971 18)⟩,⟨Z1273,(R (R Z2620 u55 55) u59 59),(R Z3982 u23 23),Z1273⟩⟩,⟨⟨(R u1 Z414 1),(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3063 123) 127),(R Z4077 u32 32)⟩,⟨(R u31 (R u15 Z738 15) 31),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3718,Z4164⟩,⟨Z1063,Z2320,(R Z3903 u32 32),Z1063⟩,⟨Z1337,Z2697,Z4012,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1428,Z2788,(R Z4033 u23 23)⟩,⟨Z512,Z1768,(R (R Z3224 u125 125) u128 128),Z4110⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2137 34),Z3786,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2365,Z3929,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1519,(R (R Z2935 u59 59) u61 61),(R Z4049 u27 27)⟩,⟨Z591,Z1855,Z3463,Z4129⟩,⟨(R u82 (R Z916 u66 66) 82),(R u123 Z2199 123),Z3833,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1223,Z2539,Z3949,Z1223⟩⟩,⟨⟨Z333,Z1542,Z3013,(R Z4065 u32 32)⟩,⟨Z671,(R u34 Z1911 34),Z3613,Z4152⟩,⟨(R u82 Z1007 82),Z2266,Z3874,(R u82 Z1007 82)⟩,⟨Z1286,Z2636,(R Z3986 u29 29),Z1286⟩⟩,⟨⟨(R u65 Z441 65),(R u98 (R u65 Z1692 65) 98),(R (R Z3092 u59 59) u64 64),Z4086⟩,⟨(R u15 Z778 15),(R u40 Z2019 40),Z3724,(R u15 Z778 15)⟩,⟨Z1072,(R (R Z2328 u111 111) u125 125),Z3908,Z1072⟩,⟨(R u123 Z1376 123),(R (R Z2721 u55 55) u61 61),(R (R Z4017 u23 23) u27 27),(R u123 Z1376 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
