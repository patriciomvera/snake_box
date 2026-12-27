import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12214640694) (lf 155655) (lf 155655)) (lf 35736342749209) (lf 14564270279) (lf 16712130791)) (node (node (lf 112710479093899) (lf 128657491050586) (lf 112710479093899) (lf 112710479093899)) (lf 127005875298439) (lf 5973385237) (lf 3195173)) (node (lf 47830836371475) (lf 4094074901) (lf 122610245066907) (lf 3162467)) (node (lf 102814874558603) (lf 33539064504349) (lf 827491) (lf 10940022812))) (node (node (node (lf 1543626759) (lf 136351925076026) (lf 1543626759) (lf 1543626759)) (lf 88521357631633) (lf 981896882577490058) (lf 206716306915384)) (node (node (lf 9731956871) (lf 136354877866086) (lf 9731956871) (lf 9731956871)) (lf 11611234443) (lf 1540279456911474710) (lf 3506487)) (node (lf 118209782161559) (lf 1107986125593821334) (lf 68725987057749) (lf 3506553)) (node (lf 51129505521691) (lf 139101174472861) (lf 2040009) (lf 100066161770526))) (node (node (node (lf 92919001325703) (lf 14362894422) (lf 92919001325703) (lf 92919001325703)) (lf 123705863905425) (lf 5302214671) (lf 3162371)) (node (lf 1812111379) (lf 1417387) (lf 66526426882121) (lf 3547567)) (node (lf 101715094462613) (lf 106115288719513) (lf 139103322218709) (lf 102264245534736)) (node (lf 6936696433977169445004) (lf 1597507) (lf 2072781) (lf 12483584058))) (node (node (node (lf 9597722763) (lf 15435874382) (lf 9597722763) (lf 9597722763)) (lf 10773348927599370633250) (lf 102158438020455122562727954) (lf 3326229)) (node (lf 14161436819) (lf 63225878470707) (lf 123709622493337) (lf 3424599)) (node (lf 50029725442067) (lf 1414163272303001626) (lf 14967038111) (lf 102264782405656)) (node (lf 122606352326799) (lf 1745097) (lf 1108019665061036242) (lf 15704342563)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 53330676293663) (lf 14564270217) (lf 16577880279)) (node (node (lf 918828891648401546) (lf 15033213024) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825541159) (lf 14832804051) (lf 3162407)) (node (lf 47832447049751) (lf 1396146674501828630) (lf 8191345281055680184474) (lf 3309935)) (node (lf 120407194820755) (lf 68723839311925) (lf 6912794663) (lf 13087506460))) (node (node (node (lf 4764917767) (lf 117660629778496) (lf 4764917767) (lf 4764917767)) (lf 106113677910169) (lf 761933) (lf 68727329235005)) (node (node (lf 711647915559436422) (lf 138554169589866) (lf 711647915559436422) (lf 711647915559436422)) (lf 12550758539) (lf 8191327264458147414166) (lf 3326265)) (node (lf 100615985488007) (lf 35737953558569) (lf 68725987057693) (lf 3375485)) (node (lf 85837127663781805736280076) (lf 1135012671898615964) (lf 1925227) (lf 10603839518))) (node (node (node (lf 110512261243017) (lf 15435874371) (lf 110512261243017) (lf 110512261243017)) (lf 8265006124671624773776) (lf 6510206993) (lf 3260675)) (node (lf 5570224147) (lf 11476983951) (lf 66526963769417) (lf 3260741)) (node (lf 119307280490633) (lf 136901614297241) (lf 139103322218653) (lf 117657408552976)) (node (lf 8117414155484147122316) (lf 811075) (lf 876647) (lf 1335363))) (node (node (node (lf 11476787339) (lf 16912449614) (lf 11476787339) (lf 11476787339)) (lf 11544101026) (lf 133605361361107) (lf 3490073)) (node (lf 86321931657363) (lf 102816619585683) (lf 9150593986187843240136) (lf 3391835)) (node (lf 32437673615371) (lf 103916399583387) (lf 123710025212121) (lf 10201186328)) (node (lf 720663361889681550) (lf 47834058006599) (lf 1108019114164240562) (lf 16643981347)))) (node (node (node (node (lf 1597579) (lf 12482887738) (lf 1597579) (lf 1597579)) (lf 35736342732817) (lf 58829979623499) (lf 16577650871)) (node (node (lf 17043571204103) (lf 136354475212896) (lf 17043571204103) (lf 17043571204103)) (lf 11342766217) (lf 16443449557) (lf 3309867)) (node (lf 87421443301523) (lf 101717107957911) (lf 999919527894007962) (lf 3506547)) (node (lf 120409073868947) (lf 106115557187757) (lf 15503777959) (lf 123155772080156))) (node (node (node (lf 10134610055) (lf 126456722931776) (lf 10134610055) (lf 10134610055)) (lf 123708011454623) (lf 1810637) (lf 208915598639164)) (node (lf 79724190736521) (lf 8633913990596238000266) (lf 9076798001593970114710) (lf 3506491)) (node (lf 7895918115861830975622) (lf 66524279136281) (lf 123709890977997) (lf 3506557)) (node (lf 103914386186389) (lf 1441187618913386528) (lf 15772442795) (lf 126454441230366))) (node (node (node (lf 1006739467) (lf 16241279043) (lf 1006739467) (lf 1006739467)) (lf 417827) (lf 50033618231379) (lf 3416479)) (node (lf 10403094675) (lf 1360014) (lf 119311441764505) (lf 3342663)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 8265136760400524181660) (lf 128652524994576)) (node (lf 1288047087694594070) (lf 1859779) (lf 1990771) (lf 14362001443))) (node (node (node (lf 13624500363) (lf 126458199326806) (lf 13624500363) (lf 13624500363)) (lf 12282306727) (lf 133605092909203) (lf 3440925)) (node (lf 1237015) (lf 837769598262853778) (lf 1558296054712647754) (lf 3244381)) (node (lf 50031738707979) (lf 103366643826842) (lf 123709958095008) (lf 10201374744)) (node (lf 999887088878010510) (lf 127008023060679) (lf 66528306159669) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 53328528744465) (lf 129207314784459) (lf 206716307144792)) (node (node (lf 9961593089371192508422) (lf 16643981413) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1384585) (lf 16443416725) (lf 3277107)) (node (lf 100615985504407) (lf 828762948696850582) (lf 68725987057755) (lf 3375481)) (node (lf 8043618171440365453450) (lf 139100906021037) (lf 2040039) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (lf 106113677893777) (lf 647239) (lf 16980353213)) (node (lf 87970662170760) (lf 3020251149) (lf 48934106603545) (lf 3408193)) (node (lf 48932092911641) (lf 66524816023593) (lf 121510733455517) (lf 85771570872336)) (node (lf 121508719763613) (lf 12953551032) (lf 2072811) (lf 138549069316126))) (node (node (node (lf 5033287691) (lf 14362001486) (lf 5033287691) (lf 5033287691)) (lf 1466531) (lf 63227757748243) (lf 3383707)) (node (lf 12013723795) (lf 1369121227708629008) (lf 136903762043081) (lf 3277139)) (node (lf 17044376608787) (lf 1116998273120665752) (lf 15101321431) (lf 86871619387416)) (node (lf 88521357615247) (lf 1646787) (lf 1666395641519685682) (lf 15033172003))) (node (node (node (lf 42333143965709) (lf 138552827412566) (lf 42333143965709) (lf 42333143965709)) (lf 127005875314855) (lf 8929206032956583854226) (lf 3440927)) (node (lf 47830836387863) (lf 3825639475) (lf 122610379350227) (lf 3440993)) (node (lf 102815008792731) (lf 35738222026805) (lf 133606435250403) (lf 136349643374616)) (node (lf 18144022470673) (lf 1646665) (lf 139104664576213) (lf 12214452278))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126456051843126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528793625) (lf 1646791) (lf 16712130775)) (node (node (lf 95118293082253) (lf 133055537627226) (lf 95118293082253) (lf 95118293082253)) (lf 8486322021408760414342) (lf 6241820693) (lf 3227941)) (node (lf 47832446984211) (lf 7852171285) (lf 122610245001371) (lf 3309923)) (node (lf 120407060603019) (lf 33539064438813) (lf 958565) (lf 100066027552796))) (node (node (node (lf 2617368583) (lf 138550948364346) (lf 2617368583) (lf 2617368583)) (lf 106113677910173) (lf 1053954476615417994) (lf 136905641107641)) (node (node (lf 10671497359) (lf 138553901154406) (lf 10671497359) (lf 10671497359)) (lf 15772000427) (lf 1540279456911376406) (lf 3522871)) (node (lf 100615985488019) (lf 1515577) (lf 53332555767837) (lf 3539321)) (node (lf 51129237069845) (lf 139100905906333) (lf 2039977) (lf 102265185058846))) (node (node (node (lf 110511187370119) (lf 14631329882) (lf 110511187370119) (lf 110511187370119)) (lf 123708011454617) (lf 5302181903) (lf 3187075)) (node (lf 5570207763) (lf 12684992653) (lf 48934106505241) (lf 3178821)) (node (lf 119307280507029) (lf 136902151184567) (lf 123709890928797) (lf 105562780467216)) (node (lf 8117288054694580748428) (lf 581699) (lf 2072749) (lf 12885426211))) (node (node (node (lf 11476770955) (lf 15704342606) (lf 11476770955) (lf 11476770955)) (lf 1384611) (lf 120410953392339) (lf 3211543)) (node (lf 7748434236364146507923) (lf 63225610002451) (lf 136904298930377) (lf 3490135)) (node (lf 50029725442059) (lf 1414163272302936090) (lf 1008928926708973726) (lf 105563317338136)) (node (lf 122606218076311) (lf 1745101) (lf 1108019665061036210) (lf 15704809578)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 18143888220177) (lf 1646729) (lf 16577880247)) (node (node (lf 918828892453707914) (lf 126458870415456) (lf 918828892453707914) (lf 918828892453707914)) (lf 3825606697) (lf 16443416787) (lf 3211559)) (node (lf 47832446984199) (lf 1396146674501730326) (lf 999920078253867162) (lf 3359091)) (node (lf 102815008776331) (lf 68723839311917) (lf 15504007367) (lf 10469621788))) (node (node (node (lf 4765048839) (lf 119859653066816) (lf 4765048839) (lf 4765048839)) (lf 123705863954585) (lf 630797) (lf 208915598835804)) (node (node (lf 1187857) (lf 136355683172466) (lf 1187857) (lf 1187857)) (lf 15772115115) (lf 9076798002144061571222) (lf 3359035)) (node (lf 118208171532423) (lf 35737953558553) (lf 68725718491165) (lf 3391869)) (node (lf 85837127663781805736230924) (lf 1581121) (lf 7181459531) (lf 117658348077086))) (node (node (node (lf 900812294115631238) (lf 15436636262) (lf 900812294115631238) (lf 900812294115631238)) (lf 1335331) (lf 6510190609) (lf 3293443)) (node (lf 5570256915) (lf 1392806) (lf 66526963769369) (lf 3293509)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 139103053717661) (lf 119856431841296)) (node (lf 8117414157133615890572) (lf 1630403) (lf 876623) (lf 1597603))) (node (node (node (lf 13624270987) (lf 119861129461846) (lf 13624270987) (lf 13624270987)) (lf 1368103) (lf 120410819158163) (lf 3522841)) (node (lf 117108525703317) (lf 133603213631667) (lf 9150562459341049888920) (lf 3440987)) (node (lf 50029859659787) (lf 102816351084699) (lf 123710025212065) (lf 117657945423896)) (node (lf 8191075032088930599054) (lf 56630687948871) (lf 2007157) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 53328528777233) (lf 58829979639883) (lf 9150697582724241866934)) (node (node (lf 43432789811215) (lf 138553498501216) (lf 43432789811215) (lf 43432789811215)) (lf 1384615) (lf 14564368533) (lf 3326251)) (node (lf 100615582834835) (lf 135802102669491) (lf 1810525) (lf 3539315)) (node (lf 120409073868939) (lf 106115557187741) (lf 135805190037671) (lf 126454307012636))) (node (node (node (lf 11208351879) (lf 128655746220096) (lf 11208351879) (lf 11208351879)) (lf 88521223381137) (lf 14832738445) (lf 16980549853)) (node (lf 720655664502898824) (lf 1417261) (lf 1777753) (lf 3522875)) (node (lf 7896026202252887867526) (lf 35737953542169) (lf 139103322218715) (lf 3539325)) (node (lf 121506572230805) (lf 1441187618644951072) (lf 15772246187) (lf 128653464518686))) (node (node (node (lf 2885787659) (lf 16241942642) (lf 2885787659) (lf 2885787659)) (lf 811043) (lf 63227757764691) (lf 3449251)) (node (lf 12013707411) (lf 11409866894) (lf 123709622509769) (lf 3162443)) (node (lf 7969822190145161576584) (lf 864792845495894168) (lf 9298167940976811344028) (lf 136349106503696)) (node (lf 1288047087694594062) (lf 630857) (lf 64329148424243) (lf 14362632278))) (node (node (node (lf 7453250302387237781643) (lf 128657222615126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11342766215) (lf 133605361344659) (lf 3490077)) (node (lf 17044108140563) (lf 1089973376620322978) (lf 1558296054712647706) (lf 3318163)) (node (lf 85232590957988797898440714) (lf 103366643761306) (lf 123709958062240) (lf 126454038577176)) (node (lf 999886538786652302) (lf 127008023044231) (lf 68727597867061) (lf 105565330604086)))) (node (node (node (node (lf 1006706695) (lf 126456320278586) (lf 1006706695) (lf 1006706695)) (lf 53330676293657) (lf 120410282221707) (lf 206716307144760)) (node (node (lf 87420906365067) (lf 16912449637) (lf 87420906365067) (lf 87420906365067)) (lf 1400875) (lf 1761367) (lf 3359031)) (node (lf 118208171548823) (lf 1107986675685277862) (lf 53332555816989) (lf 3408249)) (node (lf 8043618172539877081226) (lf 139100906021021) (lf 1892553) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 639043) (lf 13356032135) (lf 13356032135)) (lf 123705863938193) (lf 5302181903) (lf 139104597278908)) (node (lf 87970662154376) (lf 4094042157) (lf 53332287348809) (lf 3440961)) (node (lf 84628054252200188107210772) (lf 66524816023577) (lf 139103053766861) (lf 86871082516496)) (node (lf 103914386137229) (lf 106115490054304) (lf 1925325) (lf 12214255651))) (node (node (node (lf 2885902347) (lf 14630469710) (lf 2885902347) (lf 2885902347)) (lf 1859747) (lf 63228026183699) (lf 3260681)) (node (lf 14161207443) (lf 1466419) (lf 119311441666201) (lf 3342675)) (node (lf 17044376608779) (lf 1531963) (lf 15101321375) (lf 10200834072)) (node (lf 122606352326811) (lf 1679555) (lf 1666395090623021106) (lf 15033720928))) (node (node (node (lf 86321394720907) (lf 123159932829786) (lf 86321394720907) (lf 86321394720907)) (lf 12282290311) (lf 1744981) (lf 3490079)) (node (lf 47830433718279) (lf 4094107701) (lf 122610379350219) (lf 3490145)) (node (lf 120407194837147) (lf 35738222026797) (lf 1053968771877191842) (lf 138548666662936)) (node (lf 35736342749213) (lf 598087) (lf 136355885498580) (lf 117659958689846))))) (node (node (node (node (node (lf 1138823) (lf 128655075131446) (lf 1138823) (lf 1138823)) (lf 35736342749201) (lf 13490512009) (lf 16712130743)) (node (node (lf 112710479126669) (lf 136354072559706) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 7852433429) (lf 3309861)) (node (lf 30238650327047) (lf 1499191) (lf 120410684874907) (lf 3342691)) (node (lf 120409073885339) (lf 68723570860077) (lf 1892455) (lf 102265050841116))) (node (node (node (lf 4764852231) (lf 13087801408) (lf 4764852231) (lf 4764852231)) (lf 123705863954589) (lf 630859) (lf 1121531563521802424)) (node (node (lf 10671480971) (lf 133056611369066) (lf 10671480971) (lf 10671480971)) (lf 102815948431499) (lf 1540278906820018198) (lf 3211577)) (node (lf 118208171532435) (lf 35737953558581) (lf 68725987057741) (lf 3187075)) (node (lf 85837127537679366701088780) (lf 1135012671898730668) (lf 1646761) (lf 105563719991326))) (node (node (node (lf 92919001391241) (lf 15033172035) (lf 92919001391241) (lf 92919001391241)) (lf 123708011454609) (lf 6510207053) (lf 3195139)) (node (lf 1812127763) (lf 1548461) (lf 66526426882073) (lf 3195205)) (node (lf 101715094462601) (lf 101717107875993) (lf 139103322218701) (lf 13087408144)) (node (lf 8117414157133615939732) (lf 614467) (lf 1679533) (lf 12886237248))) (node (node (node (lf 13624254603) (lf 16241279054) (lf 13624254603) (lf 13624254603)) (lf 1417379) (lf 133605092925651) (lf 3277079)) (node (lf 10182981059645284720658) (lf 92484965266054652776169490) (lf 123709622395033) (lf 3539287)) (node (lf 50031738724379) (lf 1414162721943142426) (lf 1843297) (lf 10201096216)) (node (lf 122606218076303) (lf 116561924391106) (lf 1108019665060905138) (lf 16241279011)))) (node (node (node (node (lf 1204363) (lf 105565599039546) (lf 1204363) (lf 1204363)) (lf 35736342732825) (lf 1663051) (lf 16577781975)) (node (node (lf 1171471) (lf 128657893703776) (lf 1171471) (lf 1171471)) (lf 3288670217) (lf 14295916693) (lf 3309863)) (node (lf 84022336846697872777953286) (lf 1396146124410372118) (lf 999920078253801626) (lf 3391859)) (node (lf 120407194820747) (lf 68723839311901) (lf 15504007335) (lf 117658213859356))) (node (node (node (lf 9597689991) (lf 123158187999296) (lf 9597689991) (lf 9597689991)) (lf 106113677910161) (lf 14832738507) (lf 208915598835772)) (node (node (lf 3288473615) (lf 138554706460786) (lf 3288473615) (lf 3288473615)) (lf 15771984011) (lf 9076770979996205891734) (lf 3391803)) (node (lf 118209782210711) (lf 66524816023607) (lf 105181121531399715324264476) (lf 3416479)) (node (lf 121506840682651) (lf 35738222010417) (lf 7181262891) (lf 119857371365406))) (node (node (node (lf 900812294652502150) (lf 15704342595) (lf 900812294652502150) (lf 900812294652502150)) (lf 319523) (lf 6510157841) (lf 3326211)) (node (lf 5570453523) (lf 11409866894) (lf 123709622509781) (lf 3342661)) (node (lf 7969714099905612644488) (lf 136902151184553) (lf 139103053652125) (lf 123154966773776)) (node (lf 1302559) (lf 1663171) (lf 843855) (lf 639011))) (node (node (node (lf 11476885643) (lf 123159664394326) (lf 11476885643) (lf 11476885643)) (lf 56628540137479) (lf 133605361377491) (lf 3244315)) (node (lf 116558434312338) (lf 133602945163411) (lf 9150593986187708924056) (lf 3490139)) (node (lf 50031738740763) (lf 846779546229620890) (lf 123709958095064) (lf 119856968712216)) (node (lf 999887088878043286) (lf 47834057990151) (lf 68727597867123) (lf 16912449571)))) (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (lf 53330676293661) (lf 50033081278475) (lf 2039929)) (node (node (lf 43432789794827) (lf 15435874405) (lf 43432789794827) (lf 43432789794827)) (lf 12416524425) (lf 16443482325) (lf 3211569)) (node (lf 118207768879251) (lf 101717107859607) (lf 53332555817045) (lf 3309941)) (node (lf 6862900449933387776138) (lf 139101174472891) (lf 127008828350631) (lf 128653330300956))) (node (node (node (lf 13355835527) (lf 133053792796736) (lf 13355835527) (lf 13355835527)) (lf 106113677893785) (lf 1679501) (lf 16980549821)) (node (lf 720655664502898824) (lf 3288703019) (lf 53332287348821) (lf 3350935)) (node (lf 7896026205551422750854) (lf 66524816023605) (lf 123709890977949) (lf 3383707)) (node (lf 121506572230797) (lf 106115557171361) (lf 129207851638955) (lf 133051511095326))) (node (node (node (lf 1812062219) (lf 16644595832) (lf 1812062219) (lf 1812062219)) (lf 1368227) (lf 63228026200147) (lf 3514795)) (node (lf 14161191059) (lf 35737416605713) (lf 136904298930391) (lf 3342667)) (node (lf 7969822190145161560200) (lf 1116998273120780456) (lf 9298167940976811278492) (lf 138548129792016)) (node (lf 1288047087694561294) (lf 696393) (lf 1666395641519816786) (lf 14630469667))) (node (node (node (lf 15944059559947) (lf 133055269191766) (lf 15944059559947) (lf 15944059559947)) (lf 15503532199) (lf 8043744303020015894674) (lf 3359007)) (node (lf 47830433718291) (lf 1089971177395601554) (lf 1558296054712582170) (lf 3375457)) (node (lf 87421711769747) (lf 102816283967642) (lf 123709823844512) (lf 128653061865496)) (node (lf 1318945) (lf 963880284776317062) (lf 112434676543674628493180980) (lf 12214362166)))) (node (node (node (node (lf 2617319431) (lf 128655343566906) (lf 2617319431) (lf 2617319431)) (lf 53330676293649) (lf 129207314768011) (lf 1693419988130136120)) (node (node (lf 9731956875) (lf 128658296356966) (lf 9731956875) (lf 9731956875)) (lf 10994736873683535806474) (lf 48934106587159) (lf 3408183)) (node (lf 100615582834823) (lf 1107986675685277846) (lf 68725718605901) (lf 3424633)) (node (lf 1286173) (lf 106115557073053) (lf 1892521) (lf 10603487262))) (node (node (node (lf 9740205152083120300038) (lf 1597518) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 123708011454621) (lf 647183) (lf 2023647)) (node (lf 1204243) (lf 12684992683) (lf 66526963769431) (lf 3506497)) (node (lf 84628054252200188107210760) (lf 94300641436780481642561560) (lf 121510733389981) (lf 10939924496)) (node (lf 121506572181645) (lf 12953551008) (lf 1925293) (lf 12215148598))) (node (node (node (lf 5033385995) (lf 15033172046) (lf 5033385995) (lf 5033385995)) (lf 368681) (lf 102157552558725185994768402) (lf 3244303)) (node (lf 12013756563) (lf 63225610018867) (lf 136903762043033) (lf 3359063)) (node (lf 32437673631771) (lf 33539064487963) (lf 14967070935) (lf 10939990040)) (node (lf 88521357582479) (lf 1745091) (lf 135805995344051) (lf 15435874339))) (node (node (node (lf 112709673787531) (lf 14630559834) (lf 112709673787531) (lf 112709673787531)) (lf 15503646887) (lf 6241820755) (lf 3522847)) (node (lf 47832447000599) (lf 3825639445) (lf 121510733439131) (lf 3514795)) (node (lf 102814874558611) (lf 35738222026781) (lf 1089997568896155810) (lf 86871887822876)) (node (lf 53328528793629) (lf 729161) (lf 138555110105300) (lf 119858981978166))))) (node (node (node (node (node (lf 1204359) (lf 133053121708086) (lf 1204359) (lf 1204359)) (lf 53328528793617) (lf 1777865) (lf 16577880295)) (node (node (lf 112711552966797) (lf 138553095848026) (lf 112711552966797) (lf 112711552966797)) (lf 3288670247) (lf 14564368595) (lf 3326245)) (node (lf 47830836371463) (lf 1396146674501828646) (lf 999920078253867210) (lf 3285391)) (node (lf 102815008776339) (lf 68723570860061) (lf 6913024071) (lf 105563585773596))) (node (node (node (lf 2617434119) (lf 12885540928) (lf 2617434119) (lf 2617434119)) (lf 88521357598865) (lf 6241755211) (lf 2072701)) (node (node (lf 10671480967) (lf 136355146301546) (lf 10671480967) (lf 10671480967)) (lf 129205167038635) (lf 9076798002144061571270) (lf 3309881)) (node (lf 118209782145171) (lf 66524279136309) (lf 53332555702301) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 1135011022429847708) (lf 136354878521512) (lf 13087522846))) (node (node (node (lf 110511187435657) (lf 15033983072) (lf 110511187435657) (lf 110511187435657)) (lf 8264866511433774596240) (lf 6510207049) (lf 3227907)) (node (lf 3422740499) (lf 1417357) (lf 66526963769429) (lf 3227973)) (node (lf 101715094446217) (lf 136901614297257) (lf 123709890863261) (lf 9664315408)) (node (lf 8117414157133615939724) (lf 680003) (lf 138554170245292) (lf 1597475))) (node (node (node (lf 10403045515) (lf 16643981390) (lf 10403045515) (lf 10403045515)) (lf 1417385) (lf 118211795902611) (lf 3375385)) (node (lf 10182981059645553156114) (lf 92487031301390908245950482) (lf 136904298930329) (lf 3359067)) (node (lf 32437673615379) (lf 103916399648939) (lf 1585320401323098144) (lf 13087473688)) (node (lf 122606218043535) (lf 1630279) (lf 1099011914909499570) (lf 16241680498)))) (node (node (node (node (lf 1335435) (lf 13087752250) (lf 1335435) (lf 1335435)) (lf 53328528777241) (lf 50033081294923) (lf 16577781943)) (node (node (lf 17043571204107) (lf 133055940280416) (lf 17043571204107) (lf 17043571204107)) (lf 12416524455) (lf 14832836821) (lf 3244331)) (node (lf 84023517546404981246148614) (lf 101717107957927) (lf 990912328639266970) (lf 3424627)) (node (lf 120409073901723) (lf 68723570745373) (lf 16577781927) (lf 119857237147676))) (node (node (node (lf 11208302727) (lf 12885729344) (lf 11208302727) (lf 11208302727)) (lf 123705863954577) (lf 1679563) (lf 1711436585662906428)) (node (node (lf 3288473609) (lf 138555109113976) (lf 3288473609) (lf 3288473609)) (lf 129205167022219) (lf 9076798002144061472918) (lf 3440955)) (node (lf 118209782145159) (lf 66524279136297) (lf 123709890978005) (lf 3441021)) (node (lf 86322065875085) (lf 1441187618913452064) (lf 15772442827) (lf 123155906297886))) (node (node (node (lf 1138699) (lf 15705071722) (lf 1138699) (lf 1138699)) (lf 352291) (lf 1728595) (lf 3350935)) (node (lf 10134659219) (lf 1392782) (lf 136903762043093) (lf 3211591)) (node (lf 7969822190145161576596) (lf 136902151184537) (lf 9298167940976811344076) (lf 126453501706256)) (node (lf 10551681742394114621454) (lf 1728707) (lf 201217742258254) (lf 1335374))) (node (node (node (lf 13624369291) (lf 14362124374) (lf 13624369291) (lf 13624369291)) (lf 10847144904496058220550) (lf 120410953375891) (lf 3391773)) (node (lf 116558702747794) (lf 133603213598867) (lf 1794139) (lf 3539291)) (node (lf 50031738707987) (lf 103366643826858) (lf 1013431976714764448) (lf 123155503644696)) (node (lf 999887088878043278) (lf 98531217785703672605851654) (lf 66528306159701) (lf 16912769148)))) (node (node (node (node (lf 873787397950750854) (lf 123157785346106) (lf 873787397950750854) (lf 873787397950750854)) (lf 35736342700049) (lf 99740291179273090748661770) (lf 66528305946681)) (node (node (lf 43432789794823) (lf 15704342629) (lf 43432789794823) (lf 43432789794823)) (lf 1515689) (lf 14832803989) (lf 3162419)) (node (lf 87421443301511) (lf 100617327796375) (lf 53332555817037) (lf 3252619)) (node (lf 8043492070650799079562) (lf 103916399599773) (lf 1108012517094375590) (lf 133051376877596))) (node (node (node (lf 11208417415) (lf 136352327729216) (lf 11208417415) (lf 11208417415)) (lf 123705863938201) (lf 647243) (lf 139104664395965)) (node (lf 87970662170764) (lf 4094009387) (lf 66526426882133) (lf 3375425)) (node (lf 1253401) (lf 35737953443865) (lf 139103053766869) (lf 83572547584016)) (node (lf 121506840682637) (lf 106115490054304) (lf 129207784521898) (lf 136350046027806))) (node (node (node (lf 2885804043) (lf 16913031292) (lf 2885804043) (lf 2885804043)) (lf 1400995) (lf 63228026216531) (lf 3547567)) (node (lf 10403111059) (lf 35737416572945) (lf 123709622509721) (lf 3162451)) (node (lf 1269787) (lf 1116994424628641944) (lf 15101321435) (lf 85772107743256)) (node (lf 1288046537603203086) (lf 11953940565911115726914) (lf 1666395641519816754) (lf 14631067738))) (node (node (node (lf 24740957921293) (lf 136353804124246) (lf 24740957921293) (lf 24740957921293)) (lf 100616656707719) (lf 8929188018558074372242) (lf 3408159)) (node (lf 30238650343447) (lf 1089973376418857106) (lf 1558295504352788506) (lf 3408225)) (node (lf 87421711769739) (lf 1548349) (lf 106993846205060452603936802) (lf 133051108442136)) (node (lf 18144022470681) (lf 1035937878814244998) (lf 139104933028083) (lf 13087719478)))) (node (node (node (node (lf 4764803079) (lf 133053390143546) (lf 4764803079) (lf 4764803079)) (lf 88521357631641) (lf 1053962173263995074) (lf 1693419988130136120)) (node (node (lf 87420906365063) (lf 133056342933606) (lf 87420906365063) (lf 87420906365063)) (lf 12550774955) (lf 1540279456911474758) (lf 3424567)) (node (lf 118207768879239) (lf 1107986675685179542) (lf 68725718605853) (lf 3449251)) (node (lf 33537319477275) (lf 139101174472877) (lf 16711999657) (lf 10940039198))) (node (node (node (lf 84122371432583) (lf 14362001475) (lf 84122371432583) (lf 84122371432583)) (lf 106113677861009) (lf 5302214727) (lf 2015454)) (node (lf 1543675923) (lf 11611234445) (lf 53332287348761) (lf 3522881)) (node (lf 84122774184073) (lf 106115288719529) (lf 139103053766813) (lf 100065222246416)) (node (lf 121508719730837) (lf 12953518240) (lf 16980467885) (lf 12482723875))) (node (node (node (lf 5033517067) (lf 827470) (lf 5033517067) (lf 5033517067)) (lf 434221) (lf 102158438002440724053245970) (lf 3277077)) (node (lf 14161240211) (lf 63225878454323) (lf 136904298930389) (lf 3408215)) (node (lf 50029859676187) (lf 1414163272303001642) (lf 14967070879) (lf 100065759117336)) (node (lf 122606352326807) (lf 1679561) (lf 133605898215603) (lf 15436374118))) (node (node (node (lf 95118293049483) (lf 126458467762266) (lf 95118293049483) (lf 95118293049483)) (lf 15503515783) (lf 7852433491) (lf 3178789)) (node (lf 30238650327059) (lf 7852204085) (lf 122610245066955) (lf 3539297)) (node (lf 120407060603027) (lf 68723839311931) (lf 1089999767919411362) (lf 10469269532)) (node (lf 18144022437905) (lf 598025) (lf 16712130803) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1adc458c7350ce9 0x1dca45ac1d11167 0x5b40e848b78996 0x1edc41082091173) (w 0x195c35f48bb910a 0x228445b888a8d7f 0xecc32a86bc916f 0x55c1b848bd8cf6)) (q (w 0x230638f871c917f 0x136c1f248c38d76 0x231e38f86f8918b 0x22c437a471d8e3a) (w 0x1c62465c1d51193 0x1cd437a48cd8e6a 0x1aae39a86aa919f 0xc72466c8cd0d35))) (q (q (w 0x195c33e48d18646 0x234e15582d28cfb 0x235608e827b063d 0x74a46bc1091171) (w 0x236e10488d982da 0x237610482050e99 0x237e12c82ef002d 0x1a5a470c22f03e1)) (q (w 0x984173867f0e4a 0x238e19683068d2f 0x22fa472c02f0099 0x3dc0ea48bf86ee) (w 0x1aac35b48e78406 0xdfc1d7835f11d3 0x8c40f848eb8412 0x19e40ea48ed8ab6)))) (q (q (q (w 0x23c62ab857091df 0x15ca479c6110c7d 0x1cb437b48f589ca 0xe6c1b848f78e56) (w 0x23ee306863e91f3 0x7b247ec11b03e1 0x1f4c00b48ff8236 0x29400b49019082)) (q (w 0x1ca2481c7ef10ae 0x1bf437d46598cb2 0x1a7a482c6bd0df7 0x196433a46538ca6) (w 0x1cac39686b88ceb 0x1b9e39a86e6920f 0x195435849098dea 0x243639686ac9217))) (q (q (w 0x242c376490f8cee 0x210c3eb80169217 0x244637387288faf 0x244e3f78857002d) (w 0x1f1641287c5002d 0x1f6e3ed8847002d 0x1f0640787c1002d 0xf9248ac17502ee)) (q (w 0xef248bc5450a82 0xd2c1344919873e 0x231626888c49237 0x23c248ec27d0595) (w 0x540ca491f8a66 0xf3c28341958022 0x1cd434d4921879a 0x2496466830a9247))))) (q (q (q (q (w 0x1ada493c8c30c39 0x184418e49299246 0x24b616d83609257 0x1b82497c6550d41) (w 0x24ce33c89318e3e 0x1cd436e49358946 0x19e249bc7190dbb 0x24bc18649398ca6)) (q (w 0x35c09a493b8cf6 0x1fdc3de8016927b 0x1fec19688768f7b 0x9f4190493f9052) (w 0x14ee29d83e49283 0x1ffc3fd84bd1011 0x251636e86f49287 0x19ea395c72d0e55))) (q (q (w 0xcb444846558caa 0x1a0233dc7ff105a 0x1a9613086a50e4e 0xe441ca87ef1235) (w 0x252649a81ce928f 0xf5a3e9c7d304d1 0x9641b7494b8d86 0x9a248dc91b04ae)) (q (w 0x193c34347ef8fde 0x182c31f464f84c2 0x253605281ee8d0f 0x61c4a7c11103d9) (w 0x254e2ac863e92a3 0xdc24aac3910771 0x24141d84957872a 0x256e0c781f292b3)))) (q (q (q (w 0xc824aec46f0955 0xb2a4afc25504b2 0x2940f949618556 0xf2c1e784b092c7) (w 0x259e486869c92cb 0x17dc2f1496986c2 0x25b60c481ec92d7 0x1b7c4b7c72d0dd1)) (q (w 0x17a24b9c4f312e3 0x166445149758af2 0x25e622b84f292ef 0x23ba4bdc59910e1) (w 0xefa34fc69f0e3e 0x6fc07748ef8486 0x24d40ea41bf892e 0x6fe06781be92fb))) (q (q (w 0x1ea24bfc27d05a5 0x1eca4c0c7b10b9a 0x1e6a4c1c7a90b96 0x22a24c2c37f06fa) (w 0x165a4c3c795071a 0xb2a4c4c3cb07a2 0x16644c0498b8582 0x25944af8016931b)) (q (w 0x1734438495f8c22 0x1f3c00b498f90b2 0xaa416747cf907a 0x134423384aa9323) (w 0x264e13882d088cf 0x206c3d8815d0f25 0x44c174831c932b 0x224c28f887a932f)))))) (q (q (q (q (q (w 0x99c1ab49998f22 0x1ab6356835e9337 0x1abc387c71f0e1d 0x18c03480b28e3f) (w 0x1cd639a870a80c7 0x46c4cec21f03d9 0x26861338354933f 0x268e3178907075d)) (q (w 0x1c344d2c72d0d39 0x196632c870a934f 0x182444f470b8c5e 0x181c43a49a98c1a) (w 0x1c6a4d4c9a910e2 0x23a41b049ab8e56 0x1c9432049ad875e 0x984001867f135f))) (q (q (w 0x17be2f7861c9363 0x1eda4d9c4cb0c39 0x1cb438649b58bda 0x26de39a87188e1b) (w 0x21c42f6860110ed 0x12a4dcc9a910f2 0x183443b49bb8812 0x180c43849bd9142)) (q (w 0x20ca4dec9bd0c02 0x1ee24dfc8a7065a 0xb6c18c49b5936a 0x190c32080029383) (w 0x190e2f685d88c83 0x18824e1c1890fb5 0x1de24e2c30b119a 0xd8a4e3c32b065a)))) (q (q (q (w 0xee24e4c3af11d2 0xd924e5c267074e 0x195c35949cd85c2 0x1ace2f6862e8caf) (w 0x273e42c860310cd 0x15f24d9c3311365 0x1aac39449d184b6 0x1b403785b693a7)) (q (w 0xcc4114876e93ab 0x275e44883050cf6 0x2766034806b0b6d 0xb3a4edc71d0c41) (w 0xddc31d49dd8556 0x259c18349df8bd6 0x278e19687a493c3 0x279630286030ff5))) (q (q (w 0x279e412832d10a9 0x27a6305860f0af9 0xc2229bc5370a75 0x142a29dc3af1252) (w 0xb0416749eb8322 0x27be15e82ce93db 0xee24f8c2e106c1 0xf3c28849f3867e)) (q (w 0x1c9436b49f5879a 0x18724fbc6c30daf 0x1c9436949f98bd6 0x27ee2f688688da7) (w 0x18ea4fec4090175 0x9ac18549ff872a 0x280e243856c9403 0xf92502c331106d))))) (q (q (q (q (w 0xe1c3c34a078a62 0x2496492861a9413 0x1ab2505c48f07c9 0x194634e829b0ca2) (w 0x1ab626684d307c9 0x1ba2271c4e307c9 0x99c1ac49a5934a 0x283e2978a06941b)) (q (w 0x17b4508c4c50c39 0x285616d83749427 0xb4a385c70b0bb1 0x1d7400b4a17855a) (w 0x26bc361475d8ece 0x5a361c3d70006 0x26c0f7426384c6 0xf8c2758572935f))) (q (q (w 0x35c47644eb87be 0xbac1ba48ed83de 0x25664ac85669433 0x154e2a983e30aa9) (w 0x1556175860b0641 0x142c50dc4950bc1 0x8ac4a8446988d2 0x14cc31d4a1d8ab6)) (q (w 0x288614b8624943f 0x288e25884010955 0x159a512c7290c61 0x28a60e88a279192) (w 0x28ae288842d0a15 0x17a2516c0f903a1 0x1cb433b4a2f85d6 0xd8448781d29463)))) (q (q (q (w 0x15f2519c37f040a 0xc222bec6090c1a 0x115c17084f3134a 0x103c20a86c2934b) (w 0x28d61c68a24881f 0x28b451bc90f06c5 0x1bc2114a3982ba 0xc2251dc50b0a0e)) (q (w 0xe341d7469f8d3e 0x249e49383ae947b 0x1fea51fc4310b8d 0x157c2b087fd08ae) (w 0x290e11a83ba9483 0xf92374ca310dd1 0x1882270c4e509c2 0x137c2714a318676))) (q (q (w 0x104c0af84f489bf 0x5c150826889c7 0x742522c27f04ea 0x12fc49a4a4782ba) (w 0x1082524ca2d01f2 0x292e1e683e508c6 0x293639b81f90ead 0x2ec05b802d0099)) (q (w 0x293e28c84f4809b 0x294627989090acd 0x1b52529c2950095 0xc20b864d0d6a) (w 0x295e11381f094ab 0x7ba52cc2eb0bc5 0xb6c2f24a5b82f6 0x297e11381e894bb))))))) (q (q (q (q (q (q (w 0xc24497c92f0dc5 0x29762f58a5c94c3 0xc22531c2db0611 0x299e0e88a659272) (w 0x1b8637088c70acd 0x231e250893303a9 0x42449ac93503a1 0x29ae1578a1894d3)) (q (w 0xc7a536c3a10775 0x290a537c277068a 0x1b341eb4a718726 0x29ce1d08a428d9b) (w 0x1a6a53ac6090c7d 0x241c318469b919e 0xdfc10d83af119f 0x1b8e37e86e2920f))) (q (q (w 0x4ca53bc2410ae5 0x29e60f781f30456 0x29ee37f86bf1479 0x12aa351c6c10d45) (w 0xd8253ec4a70072 0xa5c1df4a7f870e 0x2a0e259856c9503 0x2a1653e83f7094d)) (q (w 0x15b2543c4b30acd 0x4240e84a8989aa 0x1b2c37987149517 0x1282546c3d70bea) (w 0x2a4637c8a8f9262 0x141a363c6c707ad 0x13d2549c4190a62 0x4842764a9582da)))) (q (q (q (w 0xf5a276c4a70962 0x17f42f046cb8d96 0x2a661188572952f 0x1bb24fbc9f707ad) (w 0x64c28846ed8dfa 0x2a7608483089537 0xeba53dca7b0acd 0x2a7e31088c39186)) (q (w 0x15ca550c3770771 0xdc2551c571091e 0x181c31f4aa58726 0x2aa64e9862e954f) (w 0x74a555c33b124d 0xdc18d4aad8126 0xf444e84aaf863a 0x239614888e493a3))) (q (q (w 0x15ea558c0d301dd 0x96417b457b84b6 0x11d61e7847485ef 0xfd22bfc25b0afd) (w 0x96417a43f58796 0x11e61e7847885eb 0x1082158c2570561 0xf3c23b4421879a)) (q (w 0xa0e12a828288ef 0xbca1fbc3cb07ed 0x96417842f384b2 0x108e1e6842285e3) (w 0x27a220fc3cd083d 0x182c51749e984b6 0x15f612d857c945f 0x2a2254cc55b1531))))) (q (q (q (q (w 0x93c14e4a898ab2 0x17d62c185f4853b 0xb9a20bc3c5082d 0x94417242e784a2) (w 0x11861e3846085cb 0x117a22ec3c708b9 0x934137445f878e 0xfbe1e183ee84df)) (q (w 0x119a2bbc2530aed 0x29450b4467822a 0x29be08e8a6e942f 0x1a5a4a3c9471235) (w 0x95c522469784a2 0x29561e28a54948b 0xa207c3c5081d 0x1934001464b8c96))) (q (q (w 0x191632280028c9b 0xa323c6470005 0x19fc13040038c92 0x19fe34082608c93) (w 0x982340c68304c1 0x1b141eb42618d0a 0xf5e36483d68d07 0x19ba2e7c7090b9d)) (q (w 0x1bf4334466f8e5a 0x19ce37e86728cd3 0x1c02335c6c10cd5 0x1c9434446858e4a) (w 0x191639386448d13 0x1a0a33fc7270cfd 0x1c5c32346838e4e 0x1a0638b86808c8f)))) (q (q (q (w 0x196a360c7170d8d 0x1c1c001465b8e0e 0xf5e38383d68007 0x1b2a325c6f30c95) (w 0x1ad433046c58de6 0x1a4e35a86928cc3 0x1932354c6b50d51 0x95400b464d8d6a)) (q (w 0x96e12d801684ab 0x5a125c24b002d 0x96400b425784ae 0x996132801684b3) (w 0x5a35ac7c9002d 0x1f7c00b46c78f3e 0x1b2e3f380168d93 0x5a379c781002d))) (q (q (w 0x1f8c00b46fd8fd6 0x5e39e80168e03 0x9a2004c00904d1 0x4c134400f801e) (w 0x9a63e582688027 0xf262c083c90aed 0x27a22bbc3d10af5 0xf442be470787a2)) (q (w 0x96e1e8825a8afb 0x1ad2125c7c70495 0x1e9c36343c18782 0x1b1e42586c88d6b) (w 0x1bca364c8530d95 0x215437e46cb8f12 0x1bf642787008de7 0x246a00bc745002d)))))) (q (q (q (q (q (w 0x7dc51c4701872a 0x1c5e1018a488e13 0x12de26084b70d89 0x1c962e382670b4d) (w 0x962393c16514fd 0x15c2396c00f0012 0xdf41d7473d8a8e 0x187449b84a08f03)) (q (w 0x1f1e46086208f3f 0x57c54547c98cf2 0x1f7e2448a1a8f97 0x1f8e2f1848b0bd1) (w 0x19323f3c17906e1 0x1fae0ea81070202 0x214e094812304b5 0x18c248dc39d0779))) (q (q (w 0xcec1d746758cea 0x38423a49e986fe 0x70c06780ec9437 0x19343824a3983da) (w 0x151c11d85709493 0x2ace22785e494ff 0x1c0cc4ab585b6 0xbb4091831c956f)) (q (w 0x234616d88d09573 0x2a3e33c84c5151d 0x13ca55dc3231541 0x25c42504abd9222) (w 0x115c26280f909e6 0x1e7e07e879e92e3 0x13ca55fc6010c7d 0x2af43174ac18dd2)))) (q (q (q (w 0x18aa55ec38702ca 0x174c2794ac38e56 0x18ea562c62f0e4e 0x3e45474ac78736) (w 0x2b2607e84a0951f 0x1e7a565c03304a9 0xfa4207479f8662 0x3e40ff88c6959b)) (q (w 0x3e42504acf898a 0xebc4ef861c95a3 0x1b9436e86bf0e32 0x2b4e307863e93bf) (w 0x15b2524ca490791 0x27c0f84ad58ab2 0xfac049894895af 0xc242e9861c9293))) (q (q (w 0x19e44608a3095b3 0x2af628f8abc95b7 0x189256ec3910779 0x2b1256fc3230bd6) (w 0x13ca562c51f02ca 0xdc2570c15f0a3e 0xd42584ae385b6 0x117e4fb845e95cb)) (q (w 0x1bac4988439093d 0x27dc21b84f093ef 0x2b9e2b0863e93ef 0x12aa574c45713ed) (w 0xf92575c5610236 0xeba2a5c54b0a9a 0x36c23c454d8436 0x13ca576c4af094e))))) (q (q (q (q (w 0xe841de4aef889e 0x2bce1e485d695e3 0x2bd63038579152d 0x17d631082ff0be9) (w 0x18242fc84650bc1 0x17d62fa861895ef 0x127c25180c908c1 0x2be611c83bc8193)) (q (w 0x175c2ea80cd08b9 0x117611c83be819b 0x18bc57dc8f70acd 0xebc482856695fb) (w 0x2c062ae863e95ff 0x2c0e0c9841d0a1d 0x165a582c68d04dd 0x10ec2514b078806))) (q (q (w 0x2a4654885668877 0x2c2630683f3095d 0xdca585c2f506e9 0x37c23b4b0d8302) (w 0x14c420c8a930a1a 0x24b2587c55707c6 0x2c4628585e502ae 0x28d2589c3eb093d)) (q (w 0x6fc0aa4b158a3e 0xdca0dfc3bb02a6 0x15642b84b17854e 0x18341f88aec9633) (w 0x230430c4b1b87c2 0x2c7e211850c963b 0x28ec23b800d01be 0x182c175831a9643)))) (q (q (q (w 0x55406780ee9647 0x14e41f240cf82a6 0x1a3c14e4b258a7a 0x157c31f46818d02) (w 0x2ca647b8630964f 0xa04595c2f70641 0x16841f24b2d8252 0x136426783e4965f)) (q (w 0x2cc61a783be89b3 0x142a599c37f075d 0xdfc1d84b3582fe 0xdcc06e82f4966f) (w 0xba41904b3986de 0x2cf6289856c9677 0x2c4a59fc37f12b1 0xa9c1b74b1388ae))) (q (q (w 0x3dc0e84b4185d6 0x2d1617583709687 0x178a5a3c0830165 0x2b1250dc5e11436) (w 0xf4c1f74ac5870e 0x3143268a550da2 0x13c4279802900ba 0x1a521e9c4a1093e)) (q (w 0x105a16cc2d90cfe 0x2b2234ac94b0da6 0x2c9428646d1897e 0xf4e22b83d28da7) (w 0x29562b38b1d0df1 0x154238ec71d0acd 0x174c1844ac987c2 0x2d2e08481d49693)))))))) (q (q (q (q (q (q (q (w 0x12aa17cc2f90d2d 0xb141de4b4d88e2 0x2d4611183bc969f 0xf4a177c2ef06e9) (w 0x159c37a86dd0dce 0xb9634c82e487a7 0x27e238ac6c50e29 0xb8429d49f98646)) (q (w 0x11cc59a453b86fe 0x2cd6243847888e7 0x7aa5a9c4570941 0x115c24f4b5582ea) (w 0x2d662f6892696af 0x231a5adc8df06e1 0x7b25aec0f908ae 0x242c1b14b5f8246))) (q (q (w 0x2d8e2ff863e96c3 0x26925b2c0f70d3d 0x2ca42b349a581fa 0x2d9e302863e9653) (w 0x2bf25b4c52915f9 0x18aa5b5c5290426 0x5942794b6d95f6 0xdc06d825496df)) (q (w 0x2dce22487f896e3 0x2dd640285cb0ff1 0xdca59fc519167d 0x5d43de4b778552) (w 0x2dee26b84ae96f3 0x29ea5bec4490ffd 0x14a44ac4a7b8a52 0x112439f4959871a)))) (q (q (q (w 0x2e0619d880896ff 0xdd25c1cb730e7d 0x1b412b4b858556 0x2e262bc85b6970f) (w 0xb3a5c5c3870c61 0x5dc5bc4b8d8536 0x2e3e4678b3696f3 0x1e0a5c8c2af06e9)) (q (w 0x2e4e39f851b0442 0x2e563c1822116fd 0x2e5e265833b15fd 0x2e660b381690c99) (w 0x2e6e19a8389075d 0xebc17fc2ff0c5d 0x150c1f24b9d8712 0xccc1d74b9f8a8e))) (q (q (w 0x18f44ad433386f2 0x4c00787bc92b7 0x17b428c8a549743 0x2e8e28d8a5094ab) (w 0xd2c5d0c0091741 0xef41df82c5174b 0x80c104875f0fe6 0x27dc3fd4ba783ea)) (q (w 0x1e842b08a410ff2 0x27de28c8a55174e 0x128436e87190c31 0x16ec270875f01f2) (w 0x156c3fd87a108ae 0x17b44fb87ff0ab2 0x2dd425987f71012 0x2ea62cc880293ef))))) (q (q (q (q (w 0x27dc5d5c7f90b9a 0x16cc50a49f7900e 0x5a428785d70fe2 0x1a143f581570792) (w 0x10f44a586cd03a6 0x1bec2b38525088e 0x1c64390867d0e6a 0x123c24386190e46)) (q (w 0x202427485ed08f6 0x1e842e68ba71756 0x157c3fc87ff0ff6 0x27dc3fe85570aba) (w 0x12cc40087bb0fea 0x201c5ba85a9080e 0x1a142dc880a8d0b 0x2ba43fc468596ea))) (q (q (w 0x13643ff87fb0a32 0x16e440585bb09be 0x201c5ba84b30fee 0x1fae58e872e89b3) (w 0x17b425985190c56 0x13c421f87f893ef 0x1ca436e86e716ae 0x1fe250ac4570c56)) (q (w 0x1e845ae8ba78126 0x1e0c11d82250e7e 0x1fec0fa8a150a3e 0x138435685710ebe) (w 0x123c2f689f70ffe 0x16ec2dc83e51016 0x2dd420384b30fee 0x13644048685100e)))) (q (q (q (w 0x200c2e687f889b3 0x28562c782ca93ef 0x121c28385b30c7e 0x16ec31583e50a26) (w 0x17b430c871b0e56 0x200c20384b30fee 0x202c34288070b9a 0x2dd426c87fd0b72)) (q (w 0x17344018abf1012 0x178226cc6850ff2 0xb2a342c491090e 0x16ec1f24bad8526) (w 0x27dc30385790d0a 0x2dd420387f709b2 0x2ebe05082d089b3 0x1a125d8c2ab06e5))) (q (q (w 0x15c43ff4bb38af2 0x2ece3038bb2976b 0x20243af89e90fe5 0x2d5c22b897293d3) (w 0x281e2478a0692e7 0x2ede28680df0a0d 0x25f25dcc2b10595 0x8940f7497d81f2)) (q (w 0x1cfa5ddc55b02f2 0x179c3094b7d96fa 0x2424278457b8af6 0x61c3de49098ace) (w 0x10bc2104bbd8316 0x1c542fa4bbf8b6e 0x1c561a583be8beb 0x18f45e0c4d90ae5)))))) (q (q (q (q (q (w 0x180430689429787 0x12fc4f28808978b 0xe745d049e58996 0x71c06881ca978f) (w 0x2f2e14982829793 0x2ece5d9840707c9 0xb2a5e6c22d077d 0xe445d04bcf84ea)) (q (w 0xdcc06e836e97a3 0x2f560af81d297a7 0x175a5ebc2130ef9 0x9ac4e24bd985c2) (w 0x26dc2ea4bdb8b2e 0xf94247850a936f 0x2cd659a84ae97bb 0x9625efc12b0fb5))) (q (q (w 0xbc42f44be181b2 0x25b6092896c97c7 0x12ac5f2c40107ed 0x2fa62378be78962) (w 0x2f8a5f5c46d0bd1 0xaa45854bed88da 0x2f765158bdc97df 0xb4a5f8c27d063d)) (q (w 0x7c25f9c25704aa 0x8441d84bf58256 0x6344e14bf786fa 0x27864f083609387) (w 0x1d725fcc12503d9 0x7ba5fdc76b024a 0x10c42a84bfd831a 0x1762600c63b17ff)))) (q (q (q (w 0xb841834c0385c2 0x6de0db8072980b 0x100e2038403095d 0x2f9256fcadf0c5d) (w 0x2f9625884ab006a 0x301e01980350b2d 0x2f72604c5ed0c35 0x259425884ab07e2)) (q (w 0x302e2f6862a97bb 0x36c0f94c0d8e56 0x48c4804c0f8312 0x12242864c118252) (w 0x4ca54dca9b08ee 0x18b2099c005001a 0x122423b4c139356 0x305e39e84e0982b))) (q (q (w 0x16da60cc17703dd 0x2df43fc442f885e 0x306e08484a096fb 0x1d0a60ec0850175) (w 0x307e41687a5040e 0x20443d4815d0f15 0x308e29485669843 0x1b22612c1090d3d)) (q (w 0x1f02613c00f0012 0x7c2614c00f0012 0x30b608b8c2b814e 0xb2a617c189129d) (w 0x24618c25704aa 0x2942619c269001e 0x19c5654c35897a 0x1d02565c2cf0596))))) (q (q (q (q (w 0x30e64088c378892 0x2b2a614c0131851 0x4c6194c3b97a6 0x30ee61d83729867) (w 0x122423c4c3d853e 0x3c35a4c3f89fa 0x186a620c0130012 0x4c3e24c139826)) (q (w 0xc82621c009001e 0x17f2622c27b023a 0x1f12623c5e30fc6 0x17b455e4c49814e) (w 0x31260528c48957b 0xb4415080a704ad 0x1c7430e4c4b8596 0xdd415e8370989b))) (q (q (w 0xa3c1878354989f 0x2c1e58383f498a3 0x2efa629c5790b2d 0xa3c1654c558e0e) (w 0x31661138ad698af 0x2ce261ac4571869 0x122423a4c5b8732 0x10e021814c98bb)) (q (w 0x1d0440b84491021 0xa7c4f7837298bf 0x146428d879a98c3 0x62c0c387da98c7) (w 0x8ac0f84c65902e 0x132c3b64c678ab6 0x146c3c24c69910a 0xa3c1414c6b902e)))) (q (q (q (w 0x31b616782cb014e 0x15ca637c17517f1 0x61c5fc4c718d5a 0x29400b4bf98ac2) (w 0x108a639c0a70146 0x7ca211c5111456 0x158463ac12b014e 0x31e6224884698ef)) (q (w 0xc8263dc12d12bd 0x294263ec61104f6 0x11243a84c7f8a32 0x320e224874a9903) (w 0x219c642c4490ea5 0x1e3c2948886990f 0x112442d4c6398c6 0x27ee4fd88649913))) (q (q (w 0x1fe2441c5ed1105 0x1b845a94c8b87d6 0x32362b987fe8dc3 0x2e2647c4490ed1) (w 0xaac5df4c91808a 0x325615585b69927 0x2aca2bdc6070af5 0x11243a44ab38bd6)) (q (w 0x315c6194c9790b2 0x318c4cc4c998722 0x326e22488629333 0x317264ec34d077d) (w 0x178c2f3860909fa 0x327e13f82d098bb 0x9cc5d74ca1980e 0xaa412b8c411947))))))) (q (q (q (q (q (q (w 0x952652c7a7053e 0xb3c16580a1013a 0x1ad2652c7a7194a 0xb42653c0a1013a) (w 0x2f84654c031006e 0x18f418f831b1957 0x172413e87b0995b 0x10740c1850c995f)) (q (w 0x32ce0fa85729963 0x315c16880690561 0x53265ac28f04ce 0x9142b94cb7808e) (w 0x2dee2ac8b7a9973 0x13d265dc5c90f65 0x1c1fb4cbd8826 0x1eb2576c47915da))) (q (q (w 0x16746204cbf8a32 0x2f762ae8bdc9983 0x330e2ce85bd1881 0xf923cfc4c50f3d) (w 0x331e2dd8cc58b36 0x332641084c50ec1 0x332e40484c50ebd 0x1bca666c55b0ae5)) (q (w 0x1dba667c75d098a 0x2242668c4bd098a 0x334e6688779097e 0x335643684cb0ed5) (w 0x21da66bc33f077d 0x22a266cccd319aa 0x12fc42c4cdb8826 0x257c4804cdd8ed2)))) (q (q (q (w 0x14c420d850899bf 0x223425f877499c3 0x33961cf83b899c7 0xe9a673c0690595) (w 0x36417b4ce9858a 0x3102675c31f0636 0x339c1684ced873a 0x33be270857299cf)) (q (w 0xb42678c34d1881 0x18245f54cf38526 0x2d0e0fb8b4297d7 0xdd267ac5cd1139) (w 0xc7431e81f30592 0x264267bc12305d2 0x9d46194991814a 0x266267dc57719f3))) (q (q (w 0x1b5267ec5130a16 0xe4c1dd46938d26 0x101402546d5869e 0x1cec10e87ae880b) (w 0x14d447848dd91ba 0x34062a38cee99ff 0x1ef2503c4d3140d 0x15c2681c111022e)) (q (w 0xf442bf4d05845e 0x2dc61e78b708aff 0x304261fc0df187d 0xd045d24c11825a) (w 0x307e46e8c1e974b 0x2f12683c23f0e29 0x334466a4bc58c1e 0x25ae2ff896a99a3))))) (q (q (q (q (w 0x340a36ac2350da9 0x157c52d4cd58232 0x25b62b0896c94b7 0x303a396c0130e59) (w 0x45c62c4c0f8abe 0x30be2af8c2e98b3 0x3382681c2a3059d 0x4bc63e4ce18aae)) (q (w 0x2fb63048bec98fb 0x117a51dc9211475 0x1c596445f878e 0x1a561e28694965b) (w 0x13b24acc21512b1 0x248459044ed8c22 0x2a4e2ab8a929643 0x1cb255cc60b1571))) (q (q (w 0x183c596472d84d2 0x2fbe0068bee965b 0x2625cbc21b172d 0x274204cc6470cba) (w 0x1e6a32ec5930bba 0x2b92684c89303fa 0x9ec5954ae58062 0x34361c689a29a17)) (q (w 0x142a476c55b11d9 0x1455b4d0f8a26 0x34461628c32956f 0x21a4689c4490ea9) (w 0x1ce4224878a9a2b 0x346616082b09a2f 0x346268dc5b300e2 0x30ca68cc2cb19ce)))) (q (q (q (w 0xf7c2e34d1d867e 0x347e224874e8b8f 0x348643483eb1145 0xbda691c3f7095d) (w 0xc418f83190c16 0x171c2d342f7800e 0x171e0ba8b5e8b4f 0x349609182ed0641)) (q (w 0x2b2a693c20f0f0d 0x11244334d2980da 0xb3c15f80b69a57 0xb3c03681e8857f) (w 0x24443594d2d814a 0x34be2f68b6a9223 0x29b2698c11903d9 0x28c4704a6d8446))) (q (q (w 0x2fc63078bf091c3 0x2fca699c3870d65 0x4c3794d358026 0x165a69bc009001e) (w 0x2d4c4364b07960e 0x21e2447c88f10f6 0xc6269cc8750bda 0x1c743104d3b86ce)) (q (w 0x34f614b83568e3b 0x22a69fc2a30595 0x19c0544435886a 0x350e1c88c329a83) (w 0x24aa6a2c0d706e1 0xbac623492b8242 0x311c13c85769a8f 0x3526175860b1646)))))) (q (q (q (q (q (w 0x1ab26a5c6111601 0x147c4b84d4d8a8e 0xe3c130497182be 0x3c009825a871f) (w 0x4c12a4d4f8012 0x1e6428f88849aa3 0x35562f688089aa7 0x2f4c1b9806f032d)) (q (w 0x356607c8b529aaf 0x30ea6adcccb0ff5 0x11b42f04d5d8556 0x11b453e4d5f8c12) (w 0x5643264d618c12 0x182c2f24d6382b6 0x359e05082d29acb 0xc726b4c2eb06dd))) (q (q (w 0x35ae1758b23006e 0x12c44b284011415 0x13145a944018956 0xcc018831e9adb) (w 0x35c613d82d29adf 0x1eb26b9c9d911a5 0x9f418d4d758aae 0x113c6874d778c1e)) (q (w 0xc7c13c872c9af3 0x1aca6bdc60f063a 0x35d43d746598cb2 0x18ba6bac5290a3e) (w 0x1aca559c4f31566 0x1eca47bc56711ee 0x16743d885c912c2 0xe446208d7d8526)))) (q (q (q (w 0x36060c88aca9aff 0x2c026c1c3eb0f51 0x330c3d94d858c12 0x36261558bce9b0f) (w 0x27126c5c34b11dd 0x271619884c501fa 0xc226c6c27d160d 0x315c6a74d8f85c2)) (q (w 0x364e1a38d4e9b23 0x15ca6cac55d07e9 0x4ac5fd4d97844a 0x4c3ae4d998936) (w 0x18ea6cdc009001e 0x18f46504d9d858a 0x3c00486fc9943 0x9c418f4d9f8026))) (q (q (w 0x2f4a6d0c63d068a 0x2412b4da3853e 0x353c6234da58026 0x36a62ae885a9b4f) (w 0x4c00780090f9d 0x36b613982ca9b57 0x23646d7c15d0f1d 0x172440d4db183a6)) (q (w 0xe7c6194db3903a 0x17246cf4db58772 0x36d62d18db49b6f 0x30ca6d7c16d1b5d) (w 0x36d41a68db98b86 0x213c2e486c69b6b 0xe541b74dbb802a 0x9941418ce69b7b))))) (q (q (q (q (w 0x9ac14d82ca9b7f 0x1dac5b287fa9b83 0x42407b876a9b87 0x4c00487da9b8b) (w 0x84c00b4dc7801e 0x83c39b4dc98d96 0x5b43be4dcb8426 0x57c3c24dcd82ca)) (q (w 0x1e8c07c88129b9f 0x3e43fd4dd18ec2 0x1d326e9cdc50ebe 0x5a6eac1ff0406) (w 0x243634dd7801e 0x309a6ecc00f0026 0x10042854c278026 0x10062ae846d1456))) (q (q (w 0x2d0a515c1090615 0x8b41de4b4382ba 0x377601881ec9bb7 0x377e1958201075d) (w 0xd7c1b0805b0539 0x300e22b8c029bc3 0x378e3b982010f61 0x37961b7830f0595)) (q (w 0xf441e783dd152d 0xd461a88daa952f 0xb3a6b2c2eb1ac9 0x8ac47a4de78146) (w 0x2d865b084f49bd3 0x1b126f5c27d1315 0xcec2a64ded8a42 0x149429086cc9bdf)))) (q (q (q (w 0x37ce20e85b69be3 0x33aa6f6c5251bd9 0x9741374df58ba2 0xb8460280271bc2) (w 0x37de35589231b1e 0x193a6fcc02704dd 0x2402193c32f064e 0x1ec0e0432f82fa)) (q (w 0x253e0ba894e9bf7 0x2f6643a8d3917b1 0xb3a6fec0a303dd 0x38064ec8dff855a) (w 0x26ba701cc07160d 0x1c7c1af4e0582ee 0x3826303898e9c0f 0x2162705c1690c81))) (q (q (w 0x139c3124e0d8b96 0x15e42cf8c469c1f 0x384e2e488709c23 0x38562bc87e3198d) (w 0x1f4a70bc841131e 0x385c4394e198b7a 0xb3c0198bca9c2f 0x382470b4e1b8596)) (q (w 0xf245cc87049c13 0x363c1b08bd9004e 0x248c355873511c6 0xdfc31387d1107e) (w 0x186a5ecc87505c2 0x34e45ec8e178e32 0x20a43138877127e 0x1a446fb4bd98ff6))))))))) (q (q (q (q (q (q (q (q (w 0x34e602d864b0d1a 0x16145ec8599131d 0x2f6670487ab131e 0x2f626fbca7f19dd) (w 0x21ca5ecc8131c1a 0x181c70a4e099c1a 0x34e270ec841131e 0xd841af80c5004e)) (q (w 0x248c3558d8f180a 0x34e617083af0d6e 0x20fc69c8599127d 0x20a41bf87fb0fa2) (w 0x1cac31647d18b0a 0x26f44dc8c129a73 0x16141bf86270c7e 0x1abc3298c049373))) (q (q (w 0xa6c168835f04d6 0x8743a48de70146 0xdfc4dc855b10da 0x24fa4dcc87505c2) (w 0x16143e889b912f6 0x21cc70e8875131e 0x1f4670688290ff6 0x24fe088817503d1)) (q (w 0x25ee2f487e308e9 0x1f465ec87d11025 0x263a4dcce1310e5 0xff422f4bd9954e) (w 0x172c70a887288bf 0x18f4420898f10b2 0x8d41de4e1397b2 0x25bc5594e159ba6)))) (q (q (q (w 0xe743e94ab38e56 0x385670a88b89c3b 0xd8c70fc08d1719 0x1f4a711c1d31c43) (w 0xef41df839d0696 0x2341684e25846a 0x14d411e88f09c4f 0x38ae0ae878d1c53)) (q (w 0xefc1ce828f0fa5 0xb443a48239077a 0xb2a716c08d0126 0x195c7114e2f84d6) (w 0x1aac5124e238cfa 0x38c628c816d06c2 0x109422a83fd0d29 0x159c02f85ad086e))) (q (q (w 0x1bd41b28a4f09e6 0x19dc458890d12de 0xddc1c3878d1c2a 0xb8443785191c62) (w 0xe9a34ac16d0ff6 0x90c1de8e2513de 0x2364437cdd3011a 0xd8435886551172)) (q (w 0x5b43fd82e10c4e 0x293e409869510da 0xe1c3c6823d0779 0x1a544368a4f06ee) (w 0x1ccc31846959026 0x1e340ae85291c46 0x38b43c64a4f9c4a 0xc3270aca4711ce))))) (q (q (q (q (w 0x2434329835f1b82 0x216470a86770cf2 0xb84527876b1ba6 0x21bc0e94a4f8ff6) (w 0xd84358865503a2 0x189c527886d1c56 0x21ac40987fb05c2 0x216234ac8750d2a)) (q (w 0xc8c3a48dc30126 0xef41dc8e250472 0x204c3fd887505c2 0x1a541bb83870f1a) (w 0x387234ac7ab1026 0x8f41de83bf196a 0xc1c15e8e2e8e93 0xef41df8323074e))) (q (q (w 0x1f44709869490df 0x1e34712876a8d2b 0x33a2527c1fd0406 0x370e0fa83bd1c4a) (w 0x1d244c786071c21 0x1dac0fb878d1c3a 0x21b40fa83bd1b86 0x5744b44749949e)) (q (w 0x204c313878d10de 0x363a437c3bd06ee 0x38746e98c570ca2 0x21d4170886f1c4a) (w 0x204c31387fb0e92 0xefc19183bd06ee 0x1f4434a81f50f56 0xa5c16287d28ca3)))) (q (q (q (w 0x21b234ac3bd077e 0x1a54118822d192e 0x2c1a328c6510fa2 0x15e42de8ca119f2) (w 0x21644c785cb10e6 0x19441798bd90c7a 0x1a5608286408ca3 0x1b0a166c29b0599)) (q (w 0x121405f802107fa 0x159c317842b00a2 0x6a40d381d303a2 0x19cc32a86fb0e52) (w 0x14a41b086b10d56 0x3822028c38702ba 0x9d443843fd8b72 0x16e44398d190b92))) (q (q (w 0x194443c85c30fa6 0x1216270856e8857 0x138a328c4e10ae9 0x23416647498dd2) (w 0x1f462d283e4859b 0x19223fdc51b16dd 0x37041af46898d12 0x21d62ab850a90df)) (q (w 0xb84437c86f1809 0x293e2fb863a92d3 0x2f6635b86ab13e1 0x27c264bc2290e29) (w 0x10c41f24dc3921a 0x382a709c4071c23 0x3fc34a4e0b82ce 0x38564668d8e8d2b)))))) (q (q (q (q (q (w 0x18ba4d9c3311366 0x137c2b94e1d8a32 0x388e478853109bf 0x137e2b8854709bd) (w 0x9841e485f10bad 0x14142db42618e06 0x17c607082f08a0b 0x384a712cdd30f55)) (q (w 0x37c62e4e13891e 0x5b45594c5d8bce 0x34e435c4e2b8a32 0x2c1a716c3af1a73) (w 0x24b47154e2f8af2 0x17145974e2b82da 0x38c604180b6965f 0x2fc418d8ce71955))) (q (q (w 0x339c6564cab84fa 0x2ee2719c271195b 0x44c4804bb999ce 0x38242ce8e189c6b) (w 0x9f41684e19931e 0x33ae1388cea9c6f 0x72a71cc2410ae1 0x156c6f44e3b8106)) (q (w 0x1e5c2f6879a9bd3 0x229c2e588669c7b 0x390619683ae9c7f 0x390e45285cb10c9) (w 0x391641385cb1065 0x34aa723c32d0f05 0x14644424d2b897a 0x18a430e4e49915e)))) (q (q (q (w 0x1762314c719075e 0x24c43345d988ae 0x1b1c2e486fc9c97 0x2c13d8cac9c9b) (w 0x2c361548b0c9c9f 0x28aa46ac63d11a9 0x95419049399272 0x9a40098009001e)) (q (w 0x159a728c63d0e5a 0xaf41d44d2b9a56 0x2d2a729c37106ea 0x5ca72ac6dd0876) (w 0xb3a0b9c6470cda 0x395e154866d813a 0x396616282c106e5 0x74a72dc5c9114d))) (q (q (w 0x9ac1684e5d9166 0x11346f84e5f811a 0xca416b83b29cc3 0x4245328a8a8653) (w 0x20f42e5884e94cb 0x39961c6878a9cc7 0x172c45185791151 0x330c4c04e678b9a)) (q (w 0xea41b94e699306 0xaac6b34e6b8556 0x39b613588d29acf 0x159a737c08d1695) (w 0x12f43a94e71897a 0x3452695cd2b0ace 0x34ac739cd170a52 0x12e205804a9a57))))) (q (q (q (q (w 0x28a2570c45715c1 0x6b41b84a2982be 0x14646444e758372 0xa7c1674c898ace) (w 0x271c5c0875e9cef 0x271c50287629703 0x39e62e58774940b 0x146438e4e7b8ed2)) (q (w 0x374c07e87588e3b 0x172c37e4e7d8936 0x2abe31e8aae9cff 0x3696134800f1b49) (w 0x289e3e5851b144d 0x3a06009800f032d 0x18f418e83451ca1 0x28a628d8a289d07))) (q (q (w 0x2c5a742c9331695 0x95418d4b178732 0x3a26004800f1d0f 0x3ba72dce5b1141) (w 0x1d2a745c0d10932 0x2ac2746c7550a32 0x32fc3dc4e8f8932 0x1cb46d28374997f)) (q (w 0x3a4e1fb84ac9d23 0xdd23a4c74917a9 0x1b32740cda51d02 0x2f52293c5270a46) (w 0x1cb47414e958cfa 0x12f41968afe9d2f 0x3a662cc887e95ff 0x3a6e42d81650f15)))) (q (q (q (w 0x2a1a74ec5830c31 0x96c4bd4a878a32 0x3a7e31e82eb1ad6 0xcba152c2a506e5) (w 0x20c0e3432f8302 0x3a063968e809d43 0x375e00480131bad 0x1fc2748c3991d21)) (q (w 0x2140e14ea382da 0xe8e1d18ea09d4b 0x14e629c80eb0385 0x3a2631e872d1d11) (w 0x43a743c2591d0d 0xbac741410f8cc6 0x1ea42af885a8cc7 0x3a8631e8e029d07))) (q (q (w 0x3a9e3d0855f0ff9 0x3aa610a821d0e71 0x96a755c1130d69 0x1882756c5770502) (w 0x1b1a757c32d097a 0x3102758c011002a 0x353c5df4eb3872e 0x157c75acda5001e)) (q (w 0x391e72387989d6f 0x3ae63fc832d10cd 0x3c00480130d95 0x3af610a878a9d77) (w 0x3afe17084570bb5 0x3b0645485191101 0x3b0e1d282c30385 0x18f42f085f10bc5))))))) (q (q (q (q (q (q (w 0x5bc0b8864a8bc7 0x5c6352833c82df 0x1e1a2f8c67d03ad 0x146c27146a583fa) (w 0x3b1e0fe87849d8b 0x74a764c26b1809 0x3a543774ecb82ba 0x25ea74acec503fa)) (q (w 0x353a762c72d0026 0x81c39c4ecd873e 0x8fc1de4ecf83fa 0x3b4e396897a9da3) (w 0x157c2b0863d1d89 0x3b5616283b89d8b 0x3b12684cd090f71 0x1cb46d34ec59a9e))) (q (q (w 0x3a042ae87d29b4f 0x369e31e8da69daf 0x3a2613480131d11 0x1cea76cc23f077d) (w 0x291a5ebcecf17ae 0x7e43c84ecf83fa 0x2abc08982549db7 0x2abe31e831d0636)) (q (w 0xeea513c1fd144d 0x80c3b14edd99da 0x86c3ac4edf8412 0x353c7694ee18412) (w 0x243eb4ed38026 0x1d5a771c013001e 0x1df2772c20303fa 0x3b967728759041e)))) (q (q (q (w 0x3b9e3b484cb10cd 0x3ba6442816d1041 0x1cda775c4cb1041 0x3b9c22487530996) (w 0x86439c4eed8ace 0x376a6e5cdcb0eae 0x34c0764eef873e 0x17662f585d881db)) (q (w 0x22ba778c51910d1 0x1d82779c77b0996 0x36a442c4eeb9dd6 0x1da46108a2c9b53) (w 0x3bde29487989deb 0x3be63c5852910d1 0x3bee2b385191a29 0x3bf677685191de5))) (q (q (w 0x3bea77bcef7115d 0x8e464e4efb9dfa 0x81c10c87589dfb 0x1cec10187369dff) (w 0x12fc3b94eff9dfe 0x3c0e6d38c269e03 0x3c160e986e91979 0x25aa783c39d1dc5)) (q (w 0x293c6ce8ecd0e5a 0x24cc45c496b8bee 0xc42aa4ecd96a6 0x3c2e383863e9e13) (w 0x3a344438c691911 0x12c2634ceed1df6 0x5b444345958b2a 0x8e448d4c899046))))) (q (q (q (q (w 0x3c3603d80b69d1b 0x3c13480091aa1 0x31ae63588149aa3 0x1d42787c2071bad) (w 0x12345584f119db2 0x48449584ab029e 0x291c45c878e9563 0x17b425e8b6a9e27)) (q (w 0x227c3c9874f10e2 0x338c4394b6b9146 0x2ff604d8bfc99c7 0x221278ac18d0801) (w 0x5dc0f64ac5958a 0x10d616384349e2f 0x36626b0c55d1ac1 0xc1473e4d998236))) (q (q (w 0x34162ad8d049cfb 0x381249fc21f127d 0x157c5fe4e058442 0x3c563048f1497fb) (w 0x351217bc03305ed 0x18242004d4581b2 0x33de0c38cf68803 0x1b4a6fbc2331bed)) (q (w 0x18345ee46d393ea 0x1460fe805097bb 0x36fa558c6111561 0x3a742fa4dbf84ce) (w 0x15e430385e08beb 0x23f62b088fc9e33 0x29626b5c60b1ad5 0x8c44764a598c16)))) (q (q (q (w 0x23862ad88e091db 0x351a655c60f1955 0x7f45144d478c16 0x29ee10a8a7a9453) (w 0x5c3798d2f1225 0x159a697c6c90d96 0x48c12b4e739ce6 0xf8c58f4f1b8252)) (q (w 0xf8e21184770912 0xf0c4288b57107d 0x2b9401a8b348787 0x20fe1608da4806b) (w 0xc4e1b783130c7d 0x1d8258fc1651745 0x217259ac7410432 0x6145524f1d8b9a))) (q (q (w 0x360e6c187b0954b 0x178278fc4c50e6d 0x38143ed4f21879e 0x3c9666488129e47) (w 0x3c9e40a851f0f09 0x1d62794c1ff0e71 0x7dc3cd4a4d949a 0xe4469b4f2b8f72)) (q (w 0x38e42988cee9e5b 0x29340fb8f288a63 0x15cc4fe804c9e53 0x4c12a8b0693fb) (w 0x3cbe1348009001e 0x13143ba4f319a9e 0x3c744454f3390e6 0x1bcc25e8d2e9e3b)))))) (q (q (q (q (q (w 0x2582697c7db1202 0xba412c4f3584e2 0x204c25e88169e6f 0xb9600182e49027) (w 0x3ce643884c50ee5 0x3cee13e89891955 0xee461982c10625 0xd041dc431393e6)) (q (w 0x1e441c388168683 0x1cac37d862d1ce6 0x17b430e871b0e42 0x22a42e488a29e7b) (w 0x396c7218f3d1e7f 0x33640fa8223045a 0x3bd42e689949e7b 0x263c391867d03a6))) (q (q (w 0x396c66c86211306 0x1eca7a0c08d03ea 0x2e647304caf995e 0x1cdc3b8875b0eca) (w 0x374407c81070ede 0x1cac0ea81d30c56 0x1874391871b0cfa 0x22942e4889e8ecb)) (q (w 0x26e42f68764914b 0x396c65788a51e7e 0x23479e8f410472 0xb042de82cb059e) (w 0xc4c1dc83231866 0xd0466c89f303ea 0x9f441f82ca8627 0x34ea189c9f30626)))) (q (q (q (w 0x9c44c982cb03ba 0x3cfa1a0c3b51a86 0x36c0ea8cfd0cea 0xda418c80f10262) (w 0x2340508d7f06ce 0x3cd413889930596 0x7d41a082471a86 0xc4c1c983b506ee)) (q (w 0x32a40898d2e8683 0xb2c67383670632 0xddc11f8d4304e2 0xd023b2c393076a) (w 0xd06189876515a6 0x3be43b2c72b1715 0x173437b88110f16 0x21a2657cb6b1ce6))) (q (q (w 0x2dac6578cfd8b9a 0x3bdc5944b6b9e3a 0x2daa594c891115e 0x2dae0fa8b29045a) (w 0x1ccc33e81d51301 0x18b42948e3c995f 0x25f43b94d2f8c62 0x3bd421e84390b9a)) (q (w 0x263c69787330cfa 0x34ee0fa8f1d1302 0x208c0ae8d210e2d 0x21e43cd87b90ef6) (w 0x2ca45b58d3b1126 0xd0466c837703ea 0xbdc0544b298626 0x9c44c982f799ce))))) (q (q (q (q (w 0x8e4111839d1866 0xed41a08ad31652 0x8d467442398626 0x8e618983410472) (w 0x9ec1878d4106d9 0x30cc14f82cb059e 0x91411889f30772 0xc6465480a8861f)) (q (w 0x264c1658ce706ce 0xc3c1da8d4304e2 0x3032187c2450462 0x15b4452871b0a26) (w 0xc4e39284070c42 0xc4c79985c91e71 0x17142de8f3f1cb6 0xc8c619898b04fa))) (q (q (w 0x8e412189f30772 0xbde17b82d08627 0x18c4316851f1c79 0x19f46d88dd08683) (w 0x220a1b6c733195e 0x1d3a1a0c62d0682 0x263a38dc0930b9a 0xdb433e871b1dea)) (q (w 0xd064c083410e66 0xd041b6ccfd1145 0x17b45db86c88683 0x1c96318862d0a26) (w 0x173438d899503a5 0x19f44c789811dea 0xd061a087250e66 0x21a4690809312f9)))) (q (q (q (w 0x21e43dc87550ef6 0x1edc38488208e4b 0x1c2643b87990ef2 0x21e43bd84c50e49) (w 0xab42d987090682 0x276405443418536 0xbdc13d8341059e 0x272c4e882c50b4e)) (q (w 0xc4c1bb83b515a6 0x90c1188245061e 0x8e60fa8239047a 0x2f5c3a68edb0f5d) (w 0xc3e66b8c3285ef 0x1a1c11c8313969e 0x224c25e88788473 0xed628c85668683))) (q (q (w 0x1e52384c2931771 0x2202392c7930b92 0x3462441c87f0b92 0x7dc3c84b2984fa) (w 0xf2c1ee84ec96d7 0x2ede28c887e89db 0x2f5e167829b06c5 0x1b9c1b08ab516dd)) (q (w 0x1ab45424ab58d56 0xee2549c46d1526 0x11b42834c0d873a 0x335e0ae8360995f) (w 0x147c6994cfd870e 0x15cc70985709a43 0x32ee65d87b09a67 0x34ee2e485cb10c1)))))))) (q (q (q (q (q (q (q (w 0x34ec6a0ccf510c5 0x8e647982389a77 0xe546e8c9f31b71 0x82c39d4e5b8472) (w 0x29367948a4d0efa 0x371a730c2711771 0x3b6e3e98d37097a 0x23e293808f0c99)) (q (w 0x1eb2293c8131041 0x3982409cdcd1b5e 0x396c2e18c330b72 0xf3c27642398472) (w 0x1c416744ed87b2 0x39861388ce69cb7 0x257277ac09d1bfd 0x3b843d2495d824e))) (q (q (w 0x8643a14ef79dbe 0x48c67b83189e53 0x8746394cf785d2 0x86c3ae4c499892) (w 0x203410d87609e7b 0x29ac2bb8c469e83 0x7c27a1c2eb0c16 0x3d160fa81191892)) (q (w 0x351a7a3c12119bd 0x28c52b4f4984b6 0x146457d8e1c94af 0x3d2e04e8f0c95f7) (w 0x29644bd86370a19 0xdc41ba857700e2 0x146c370463794d6 0x182c175863694d7)))) (q (q (q (w 0x37ee1198dfa8c6f 0x95a31bc00d0c6d 0x3d361b9837105d2 0x3aaa71ac1211c69) (w 0x5e43654eab8232 0x144c5484f4f830e 0x2a46288850d089e 0x26bc794cf290ec5)) (q (w 0x52a7a8c1f51a62 0x7b27a9c0e90466 0x3aae3ae86b51d56 0x1e1c08c820f0ec5) (w 0x19c0fa817703e2 0x1a9635287a49eab 0x12f470c86110955 0x30444af4f578966))) (q (q (w 0x38d43ae495f8312 0x4643ab4c1181ae 0xab46f94f5982ee 0x3d7623285e49eb7) (w 0x7027a3cf470eb9 0xba41ba4f5f8466 0x4dc1ac4f618556 0x13b47a38e8704c6)) (q (w 0x1df2743c49b0c22 0x1a9635282150412 0x3d1e41382090f51 0x1ec27b1c53f0a15) (w 0x3aaa7b2c8310412 0xe6c7a64eab8436 0x53c4dd814a9ecf 0x1f1410486b49377))))) (q (q (q (q (w 0x1f147a28f3c9ed3 0x2f5e32b8bd69e7b 0x3d4a7a2c0470169 0x18dc7a14f6b808a) (w 0x61c0c586f28c6f 0x3db628d87249e87 0x2602698c21f1a61 0x121c6914f6f9322)) (q (w 0xea2691c47907c2 0x16e41b98f718b7a 0x17244194f73855e 0x30d44dc4f759062) (w 0x2294392851b02be 0x30d631b82391ee6 0x10fc43185c910c1 0x1b743738b5709e2))) (q (q (w 0x3dce22b85670dea 0x146479f839b1619 0x22944dc84bd1ee6 0x27641674f778c6e) (w 0x30d47bb8f79855e 0x18de31b89d11ede 0x21fc61ac5cd10b5 0x18de47986371edf)) (q (w 0xdd42db83cd04b1 0x22927bbcf610556 0x26e27bdcf3f14aa 0x3dee7bd8f7d897a) (w 0x199467b879d0005 0x37bc1d7810d0646 0x393400a8f4d06ee 0x58c0af81610052)))) (q (q (q (w 0x1b7452883c316ae 0x1bd437084570d7e 0x26e445287250dfe 0x3dd47b683050ace) (w 0x8e431b89d11eee 0xa46dd8f668053 0x18dc4e88f771ef6 0x18dc4e88f771efa)) (q (w 0x220a014c68711e6 0xa431b89d11eee 0x348c5f340298d0e 0x22dc2e68ee6821b) (w 0x22dc2e4877482c3 0xf0e1bf8afa82c7 0x199645186378bda 0x1f0436486371225))) (q (q (w 0x295441146378f8a 0x209a3cec4bd103e 0x173443489fb0786 0x38643ce84bd0787) (w 0x20c245bc0290472 0x1e7425e88b70cca 0xa601482391c32 0x199644f85cd10c9)) (q (w 0xa669d85b90052 0xa21e1c3c31145 0x36dc6ec402991e6 0x295619d8a10916f) (w 0x20c467bc5cd104d 0xa634380289a47 0x3dba6dbc2710595 0x2ddc7a640298052)))))) (q (q (q (q (q (w 0x36ee11c8f7496ef 0x3d847bb841d1535 0xa46dd8d4b1bdf 0x1cb41ba4d4b93a2) (w 0x1ac0388e6118c2 0x169a038c00d1536 0xc8c14f831904e2 0xba406d8b5906ea)) (q (w 0x352c2858e4d114a 0xa44fa8b7706ee 0x2bf42f688a48633 0x2ddc1bb83190a26) (w 0x1c479f802913ea 0xa44e88def0052 0x169e63088b68633 0x1c2a18cc8f30631))) (q (q (w 0x113c28988a50bda 0x169c03585110a1a 0x3984154837505b6 0x1c2e308895c8b4f) (w 0x1c2c74385a71e7d 0x8e45bb83771372 0x12cc01489f50aca 0x37ca18cc319097a)) (q (w 0x274418c8f770556 0x1f4400943198052 0x142c2e08e4d08d6 0x18446f780710c72) (w 0x27d45bb89d10c7e 0x1c601483190b86 0xc66286851316d9 0x169e40d85cd1021)))) (q (q (q (w 0x53a45bcb1d0d75 0xb5420387470466 0x37c432788b7166e 0x11ac06a83e507f2) (w 0x1f343b487cf01b6 0x173442f883b1df2 0xf244db861881ab 0xf941fc8ded0e06)) (q (w 0x212444a86c708d6 0x23dc2f6844f01aa 0xcec68785a706fe 0x2d6419183350672) (w 0x10742d3837f11ee 0x16a44fa85ed0632 0x348c69d86650b76 0x8e4014807106da))) (q (q (w 0x12f44798e188053 0x34ea014c02900e3 0xa601480d58b72 0xc6668c82711865) (w 0x34a2014c6870051 0xb3a1fcc011001a 0x3dcc452466580da 0x38647b78f3f0a32)) (q (w 0x1f5a038c07111e6 0x64c72646378c6e 0x14a43c348b78322 0x26145b4495d9072) (w 0x36cc7ba87250bda 0x39340bf88a51e7e 0x2ac24dbc8b707f2 0x19b44d182490646))))) (q (q (q (q (w 0x58c2f6837f0a52 0x3cfc6d98f750e4a 0x1b40c68183114a 0x12f470c84cb0aca) (w 0x1c2c72684b30472 0x26dc25984bd1c32 0xa411c8071116e 0x58e22b8c7e80e3)) (q (w 0x1f5c36489131202 0x13d469788868493 0x16dc5e9840d06ee 0x1bdc373872b0556) (w 0x5f463185670dea 0x27444ea81570492 0x22c40468bd48493 0x1eac58a82ab059e))) (q (q (w 0xcbc414878d030e 0xd0425e886b1202 0x159411c88f30492 0xa44e8807113aa) (w 0x14a425e88f68493 0x244c3e28901071a 0x6443658e870d92 0x8e44ea8249030a)) (q (w 0x1c44e880290aca 0x27444ea80288493 0x58c41c432f80e2 0xad434b4163906a) (w 0xebc1b083630672 0x17cc37f86bf0cae 0x2bec2b388f70b06 0xf0c59f837f0a32)))) (q (q (q (w 0x2f40ab879d02c6 0x18dc1828f6f1c32 0xa411c8249065e 0x58c3088be682c7) (w 0xcbc31b80df01ae 0x58e01482390492 0x30447ab80df1d0d 0x58c25e84cb1c32)) (q (w 0xa42b28239065e 0x1b1c2e687ce82c7 0xf0e1c388f6865f 0x20d441c878712ba) (w 0xe345b4440d901a 0x1b262e6878a8c6f 0x18de31b87258f26 0x195c34b82b506c5))) (q (q (w 0x207c37f833900a2 0x29ec42887e50f6a 0x17b41c68c2312b2 0x18dc2c18e3d0be6) (w 0x6240bf840d06da 0x27540ab832f017a 0x95c28240bd93a2 0x3044276870b1eae)) (q (w 0x12cc25e84cb1c32 0x9240b189d5017a 0x159411c830500e2 0xa606a89d10052) (w 0x1c624d818d12bd 0x2f606e80df0bd1 0x1cda014c6870051 0x26bc0b1c21d0436))))))) (q (q (q (q (q (q (w 0x9260fa8f510232 0x10364c082091a45 0x7b41248eab0f89 0x9260fa81cd16be) (w 0x7c410a821b1eb1 0x13b60fa80671eaa 0x153a282c2150d95 0x33dc7b245838fbe)) (q (w 0x17ce11c80290492 0x9242f982091301 0x1d0a124c2390052 0x17ce75487870426) (w 0x35c0ba81f10146 0x10340fa84ed1e7a 0xa601482390492 0x926486837f1c55))) (q (q (w 0xd82206c5cd10cd 0x1af435883af11a2 0x103620688a089db 0xd231bc2010ed1) (w 0xaa41ba4035800e 0x17e62fc8f5c8d2f 0x129e1e783cb094d 0x1c2e308812717d1)) (q (w 0x20423c6c46f13d5 0x1e763d4878b19fa 0x363a38fc71f13e1 0x39f471247ab8646) (w 0x134c42a83e48f6b 0x135425347e589aa 0x22966ab85b690a3 0x2b5a45bc2110e6d)))) (q (q (q (w 0x46c52b48d18256 0x2406262876891e7 0x256610682170e71 0x1d5a4afc1251699) (w 0x17b44d148b7916e 0x2cf24dbc38d135f 0x85c00b4a9b8966 0x189451083529563)) (q (w 0x2b5e115856e86a7 0xefc1de899b074d 0x15ee2bd85e495f7 0xf441e7801517c5) (w 0x2c56077814c95fb 0x1e1245bc959116d 0x1fca4acc761041a 0x39fc3e74a05940a))) (q (q (w 0x20442e5881c963b 0x107e216841e967b 0x10b645485cb10d1 0x1ce610281fb0e71) (w 0x1ba459fc16d09e5 0xdfc5cb4b4d9172 0x2da6641887a96bf 0x3bfc3b78dd50f5d)) (q (w 0x2dde7878dc696db 0x20ca5cbcf4710b9 0x20aa5f4c88d0412 0x172c5f44c118412) (w 0x257e304895e98ff 0x2174413821d0e8d 0x33de10e87509907 0x1eca608cc110f59))))) (q (q (q (q (w 0x172c4464d0f97d2 0x1eb40fd878e9a5f 0x1d8c0fb87a49a97 0x8043ab4d578f0e) (w 0x20cc10d87749b67 0x375604988e69b77 0x20926f7c33117b5 0x156453a4df38402)) (q (w 0x377c07b88b49c4b 0x39f63048ae69c7b 0x39fe1ef83e10a9d 0x1d3267bccf71119) (w 0x58e0b1876f042e 0x3a1e44085cb10b5 0x924755c6b91665 0x289277fc85d1d72))) (q (q (w 0x2fa40b68cbd0dce 0x304443d4a258a26 0x9241968eaa9823 0x172c4468805114e) (w 0xa6c4e442499dfe 0x32ac13e83230596 0x5b41bf8d3b0492 0x9245128b968493)) (q (w 0x3a1c722837f1cd2 0x38943048d3b0b32 0x10c42c142499cfa 0x24b42f245838af2) (w 0x1ccc24484950cae 0x144c21886310a9e 0x20c2496c16d06fe 0x173443f48318b9a)))) (q (q (q (w 0x348c4968f6e9393 0x182412485831302 0x1cfa124ce251cfa 0xee2496cbc715f2) (w 0xc3c0dc8a259a3a 0x371a187c5530b7a 0x266a65ecc9d1236 0x246c60682351652)) (q (w 0x16642a787df1a9e 0x154c69d859d0862 0x1c06c8e929a3b 0x3a4c18782f09d27) (w 0x153c24484950bca 0x182468e85830862 0x38941ad82491cfe 0x160c2e688a28493))) (q (q (w 0x21a47128609085a 0x2cfc4c142498492 0x34761a4892a861f 0x19dc715c90d1c55) (w 0x3aae68387ee9cff 0x34ea6d9c1fb1b65 0x34bc42e4eff91f6 0x246c38a8d4e9a5f)) (q (w 0x384c1244f0f846a 0x1ea410287468493 0x36ec4464f3d904e 0x1e440fd87ae9b77) (w 0x117a79fc6a5105a 0x3c4c2b380bf0902 0x19cc32a86fb034e 0x16b420883630d62)))))) (q (q (q (q (q (w 0x2fe6e6830f09ea 0x19f432b8e211b61 0x218c1be80bf0dde 0x2fe6e6885f0f16) (w 0xc8c1968cab1009 0x125455a86b7075e 0xdf42cd843107ca 0x2fc2e58795114e)) (q (w 0x144c7228e691a5e 0x182424d8dcd0ba2 0x2fe69d85610ab2 0xc3e2a5859b1a75) (w 0x3bfc05f84818492 0x3a408a814c817f 0x2fc2408f3e8ce7 0x3a1c77f85590ac2))) (q (q (w 0x10c457b8550817f 0x2ad62cd8f1c8903 0x922564c3df1591 0x1d2a05fc0bf0b72) (w 0x2747b44af78422 0x58c794882c9957 0x16642bb84809c43 0x16842a544818ab2)) (q (w 0x92405f84811e53 0x2fe12485b914ea 0x12b2240c1f9002d 0x17e417880d90b16) (w 0x182421885510fbe 0x17a22c5c35b0ab2 0x162c2bb8be31d26 0x1564564835b0c12)))) (q (q (q (w 0x162c2448bfe8b17 0x16e453a85590492 0xa5c619458b8492 0xe841dc85c31593) (w 0x162e12480bf0b16 0x15da5f1c1f50779 0x10c42a887df1652 0x16e41ad85590c12)) (q (w 0x2ca653a858b0492 0x2ca42c583a11ba1 0x245a05fc249017e 0x3af441344d389a6) (w 0x15a42478bfe8b17 0x152a594ca75017e 0x92405f8b29080e 0x153c2ac8850817f))) (q (q (w 0xf6c1ee8609152e 0xf441e785e10c66 0x2fe30480bf0493 0x36cc3ac820d0ef9) (w 0x399443443dd9aae 0x214671285528c67 0x3312594c4d70ae5 0x1cb26abc5430a8e)) (q (w 0x39d41b98db3853e 0x317c6e8c1ad0372 0x374459e4e658b3a 0x2c345ad4dd18b3a) (w 0x214405f8dd096b7 0x23ce2b088f29ba3 0x276a73ac0bf1679 0x3a4e4338c691dce))))) (q (q (q (q (w 0x534016c02d05a1 0x6cc3e7827f023e 0xdc275ec18102fa 0x36aa6d9c3731b66) (w 0x3a4c75e8db3072e 0x397c0ea4e938b3a 0x3af633e86a30616 0x31a43b486ff01ee)) (q (w 0x214475c8e929e8f 0x32062e58c809d27 0x3a4c7a384311189 0x34bc6408eb90ff2) (w 0x39d473e8e451cd2 0x320630489531ba2 0x3d2450682a91b21 0x2c8c09381211a8e))) (q (q (w 0xbac13e8c7d0642 0x166473a8c810c12 0x374613f8bae9903 0x6040be82571595) (w 0x3d1e2e58d9e9d27 0xe5c51f4f4d9b56 0x28fe6e88e9316b6 0x32064288e751902)) (q (w 0x39f46408a3f183d 0x182442889531cea 0x28fe2b08aa692a7 0x3206140812f0aa9) (w 0x2d14036817d04ad 0x15844cf4e7d9ad2 0x254e4a98d3a933f 0x369c7468e651235)))) (q (q (q (w 0x1f7c2bb85990b3a 0x18fc2ac84310a9e 0x21444a980bf0c12 0x254e2ac88fa90a3) (w 0xdba6d3c17d04b5 0x2d6c46f817d04ae 0x6046d34b5b961a 0x6040be87ce9b4f)) (q (w 0x3d4615482569ccb 0x182471285830b4d 0x30ea05fc0bf10a2 0x2f2a7aac3af06ee) (w 0x16f439682cb04e6 0x122424a8d650bca 0x38942c184310a9e 0x2fc42886090556))) (q (q (w 0x12242478a84817f 0x122424a8d648a9f 0xd4e24a83528b07 0x39d4428c5b9017d) (w 0x1e1c3a488329eaf 0x3d6611785728e93 0x159c07f841108bd 0x1bec0e884f309ea)) (q (w 0x1adc35e88b10dce 0x30ec2ce883e8823 0x11ec20883af06ee 0x1ea40af84310aa2) (w 0x209c3c588631d72 0x126c42e885f10b6 0x28fc79f85130ba2 0x237a208ce251eae)))))))))) (q (q (q (q (q (q (q (w 0x10c42a885f91cae 0x172c22487511ba2 0x117e05f86091a5e 0x10c446f85f90aa1) (w 0x395e1678dd10552 0x1044712845f1ead 0x23472b873e8823 0x28fc3d08e950892)) (q (w 0x1ff43ff87830c12 0x2fc20887f9100a 0x214469d8e251eae 0x1df4108873a8823) (w 0x162e2c5885c88bf 0x28fe44882090f6d 0x38963ff82090f41 0xc3e05f830f0821))) (q (q (w 0x3d5c187839b1ab9 0x1cb2187c0bf0822 0x15442fc84118b3a 0xee44cd86090862) (w 0x3d5c1878559072a 0x154669d8a75017e 0xe541dc8c3d0e01 0x2fc7ab830f0aa2)) (q (w 0x170c2d28c328aa3 0x154605f85510a96 0x3d5c18783951ab9 0xd4a187c551017e) (w 0x18e46004353891e 0x15642fb860906a6 0x3a041cc8c3c86a7 0x15841a984dd1442)))) (q (q (q (w 0x17dc7ab860914ea 0xc3c6da80bf061e 0x2fc1878f29017e 0x2d140368d68861f) (w 0x1546343830e86a7 0x160c2a8855917fd 0x39f22a8c30f1cea 0xbac2a8839b18fa)) (q (w 0x214418780bf1cea 0xc3e41f82ce817f 0x2fe3048249017d 0x2bb2124c73908bd) (w 0x117e05f8a850a9e 0x1c9a2a7c9fb10cd 0x2c6a2a8cd2113a6 0x1aca2c1cb9f1a9a))) (q (q (w 0x74a2d2c36113a6 0x1bbc33e85f9887a 0x95a21bc43709ea 0x18441908c7d024e) (w 0xc8c16d89ac824f 0x1c0613e8bf10642 0x39441388c57063d 0x21460188d708e73)) (q (w 0x3c8222fca0f08bd 0x1ed43d049ad87a2 0x24cc25247b59ba6 0x1fe461287a893f7) (w 0xe1c40d4a2190b2 0x8f448d4aed8f26 0x30060ca89f497ff 0x2dba6b8c0330505))))) (q (q (q (q (w 0xd346194dd39216 0x74445c8dce869b 0x394604981d49b9f 0xd2452c2ab1149) (w 0x14d42c140358062 0x23644598b328b07 0x2c1c151857e9caf 0x3d6273acdd10596)) (q (w 0x39745fb4e958ab6 0x15645944bf782ba 0x3c8670985729cbb 0x1c2a163c2c70391) (w 0x32c361470b8aba 0x3043614f2988fa 0xb140e344838906 0x4ec06081d08d87))) (q (q (w 0x6d405a40c181e6 0x6d605282ce81e7 0x15c25c8c18b1721 0x52405d4d019a02) (w 0x19420a4c0850386 0x8a40f646518482 0x3d665a9882a9eaf 0x35927aec09d1ced)) (q (w 0x35c1ba4f67889e 0x7fc3b14f6d85d2 0x3dd630785969ee7 0x3dee0c880db0845) (w 0x35b42f689371421 0x3d9e2f58f669efb 0x1f127bac27d1ee9 0x158a7bfc12b024a)))) (q (q (q (w 0x22927c0c1870322 0x155c2ad8c93161a 0x75e4fd81d6914b 0x29927c1c5c91115) (w 0x128a7c2c2e102ba 0x115c27b4f87925e 0x1c7e38f8c029f13 0x53a374c6e909ed)) (q (w 0x2469a4e8f9d1e 0x3e2e6818d35801e 0x15ea7c6c5ff0bc1 0x15ee2f385e50e0e) (w 0x1c1e3b180fd0fe5 0x2782502cb811409 0xb8418649e185c2 0x3e4625388409f1f))) (q (q (w 0x3e4e7c886031081 0x3e560b686e911b1 0x20b440b87810f21 0x3c4c6e788149f2f) (w 0x3e662de8d3a9b9f 0x3e647cdc5a31b55 0x80471e4f9d8b32 0x3e7e1a38e329c7b)) (q (w 0x1fe27d0c2ab1ea9 0x3e408487690cc6 0x3ae4413466381e2 0x2b462628ad09d73) (w 0x35cc4f78275001d 0x2e245df88a500d6 0x229615585570af2 0x105e20b86930539)))))) (q (q (q (q (q (w 0x13dc15b805f084e 0x1bb41b28361167e 0x176c38987110cae 0x147c559405f82da) (w 0x2ace1008a2c8d27 0x1afc33e83af117e 0x7ec3c548bf8402 0x213c27186ca9ae7)) (q (w 0x2a2271c00b0022 0x3e8e4c9827119ce 0xaac61d8c99077d 0x3e962c682ca9933) (w 0x3e9e050803f0171 0x350a7d4c7151a85 0xdca7d5c3bd1502 0xd2c5384fad8726))) (q (q (w 0x22f645e81d294e3 0x70a7d7c3970fa5 0x125c0774fb181d2 0x172c2de8872892f) (w 0xe4461d4fb390b2 0xe443e94fb5853e 0x3ede1628c3c8fa7 0x35c61678d710595)) (q (w 0x29da7dcc0e105e9 0x38e448b84e589ca 0x251c11f8adc94ef 0x3ef62cd89169f77) (w 0x26e2680c2371a01 0xcc462649b98556 0x13f406f84749f7f 0x26e470d44758912)))) (q (q (q (w 0x122621587d30b3a 0xff47d782c50751 0xaac5d684890856 0xff62158e0d10e6) (w 0x3822244c9db1845 0x10ac4208c3b0556 0x14a447b43fd87fa 0x202c40487ff1286)) (q (w 0x30ca215c783100e 0x185c60144fd872e 0x1a8c0848c1b1b1e 0x1bac38789310dde) (w 0x12ec36646eb88ae 0x172c40247d3896a 0x276e38c8a309373 0x28c62e585b91009))) (q (q (w 0x2eb640186011011 0x234c5c2803717c1 0x30ee5028620806f 0x200a2d9c5b3059d) (w 0x3ebe3068e0d8b9a 0x28143c04fc187fa 0x18042b981f50456 0x13642e686b71006)) (q (w 0xb3c14d83630d56 0x18f43f8837d02ca 0x1ff447687f30ff2 0x7cc01b89b891db) (w 0x18f43fb88ed177a 0x108a476c00d0ff2 0x62460785110b66 0x16ce31e800d11da))))) (q (q (q (q (w 0x26e2476c63d14f1 0x1b4169859313aa 0x1fe44fb860d11da 0x38322c9c5b30f7a) (w 0x164c3fc82d104fe 0x7645e145938f06 0x28c440545b38b26 0x20246ad8a0516b2)) (q (w 0x38343038601100e 0xdf411581f50ff2 0x1fe47d782310fe6 0x324c32e896091db) (w 0x14cc7b8465d89de 0x38432e87fd0a16 0x18f45ba8bb1170a 0x2f0c47687f10462))) (q (q (w 0x29c3de85b30f06 0x3832070c593014a 0x365a2c9c7f90c0e 0x386070863d09b2) (w 0x12946b683eb1759 0x58c7d045b388ae 0x32646f387f3140a 0x172c30088050556)) (q (w 0x1fe43fb85cd1006 0x284c405465d81c2 0x2d441df83a10646 0x1fec40487831876) (w 0x197440187f10c02 0x3843ff89e50b9a 0x25bc37286bf08ae 0x16cc36e87190dbe)))) (q (q (q (w 0x2e522d9c7f90ebe 0x242232ec1f514d6 0x23b63c1851b087e 0x29e622b81f50446) (w 0x144c31d83770a99 0x202c20785eb09e2 0x3d450985ef1422 0x1eec400875f140a)) (q (w 0x15363f9880908ae 0x29e42a6821f11d9 0x200c1f483ed0c02 0x1b9c4608b1316ae) (w 0x1bd437c86bf0dba 0x197422b81f50dfe 0x159c2248b9287d3 0x2dfa1f4c1f507d2))) (q (q (w 0xfa44f2875f044e 0xfa607087ff0ff2 0x3842a6cb730ffd 0xdf4518842a8cbb) (w 0xf8a215c7830ba2 0x256c5f780371ef6 0x1fca01bc63d031e 0x180470643e38856)) (q (w 0x88401b87f107c6 0x197439f822d0146 0x1fdc0fa83e90ffa 0x126c2e880e10ff2) (w 0x35c65487bc806f 0x28c6fe8bfd03e2 0x1fe401b8b7f0c7a 0x38321f1c0e10ffe))))))) (q (q (q (w 0xfa607087f9178a 0x1e0c28d843912e5 0x7b2215c15716f2 0x30b4215894d19aa) (w 0x3843ff87f90c7a 0xdc1f187fd07d2 0x7b4053842a8cbb 0x19742d980f103e2)) (q (w 0x18f41f187fd07d2 0xdc07087ff0ff2 0xdc7e087f8806f 0x3860538bf4806f) (w 0xde01b8593100d 0x6c15d83011361 0xecc060813b051a 0x2efa15dc1d5027a))) (q (q (w 0x180c22f43018af2 0xf8e2ac8a8909aa 0x1e021f4c60f1281 0xaec1d7442b83f6) (w 0x117e45a83ae8577 0x9f45b88577145d 0x164e15482ab1646 0x1e522d9cd4b1055)) (w 0x32ec8a90a3e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,11544100999),(7,11544101003),(9,11544101011),(11,657604719695413264),(20,74961887318280646809296993),(22,11141193863),(26,74357867130350348140667015),(27,135801901146166),(33,65289410570967669760229511),(37,92368641532038),(38,7379454322192350847116),(40,2535548817783202240660741470543901),(47,2332739577330310856690096788619295),(49,770203506942501000),(56,67103463630890739849977990),(71,1115169304938632429110081844723050369817632774),(76,193138594659002634868287946758),(94,1108019114163789971),(95,133605495619799),(96,708186330525489717430808944659),(100,846853145309220565352855535686),(102,916177787583101432530488442964),(103,65289816507427531120648328),(106,2072806),(112,999917325514956935),(118,116560246276245),(121,66799055198962212339302536),(134,4990071994998751012456905913286790),(135,118477903405421912725274630),(147,64986920965243517267132554),(153,963870386017198219),(164,544759209075167147071636709521),(176,9150621011629736468569),(177,1008889889078911009),(183,122407096840672632358789126),(184,2434136759790973803798492227059736),(185,1825580289944514897476308764278790),(202,878304192523108507),(218,11409809547),(219,547230554390646771201988477067),(223,66801121396443998319747208),(235,26297162157915291007500302),(284,136354341593271),(292,711654512695713825),(293,80273610948643),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(304,549957784193497929607120731413282958934050),(305,873791246241448070),(306,873793445264703622),(308,13087637672),(311,1324114368224616454),(321,1035927981128999046),(334,1342130966025822218),(338,846779545893945483),(344,1053944578930204810),(349,239478555724302879372056982676053456799775627191435274),(351,95118494408846),(355,8117414164280441520276),(358,11140423695),(364,30225064172449968842620944),(370,1338782651207984607975840436797446),(371,11289920813158069854226),(375,1094477525197996179),(376,102266796662930),(377,133053390700723),(378,133053122240658),(379,1008893188419747873),(380,282280554205729115229634494482),(383,14020088496554242416693),(384,8966176092743498285194),(391,1376398),(393,12953510048),(396,128655344197804),(403,123617129618052973334986786),(404,11806208971389213605905),(407,126453636219014),(409,11806208973589042167833),(416,9298167937122211668057),(422,136902151184556),(424,1121498023584800846),(425,1094478076094898315),(438,16913318012),(455,1000293334364073782189368819741),(465,76472675437228434505547921),(474,12987070831177367224352),(480,80273610948675),(481,2535600816706162261670368614023197),(484,194620672491619),(489,1282437145588709876344517400990511179273355296),(491,14794739153262386675778),(494,864778000343957537),(497,9187514500331140088002),(500,127005875388566),(503,12027736546106405347334),(506,117661167575174),(507,126457260597382),(508,1269899),(510,14362787926),(512,1094495120403939478),(513,1108007568553877654),(514,896308694488260742),(518,16644882552),(519,2028466290842674116885172300431366),(520,15503614124),(523,32039412254177978139107338),(527,128657693294795),(528,119860459298954),(529,8634076146023963771018),(533,11806208973589243486237),(534,16913350780),(535,129207784546474),(538,10470137994),(539,3394610780561505247258),(541,12617969311018599497743),(558,106115221397649),(559,19647258430245742634549270),(560,12470512453668838203410),(563,9076798001594171072659),(564,74357904041855093361516698),(569,8966117539901095518355),(570,121510397894811),(571,1089988771796639890),(572,1089990970819895442),(576,44131105699797611298676765),(577,16617236399593237087901235419493253126),(578,68010268698595699346112665),(580,37783396411920545545977885),(587,121506505072786),(595,1108007568621101251),(603,122408203798455938494070850),(617,9335065932723790733506),(620,14564114486),(623,9187491980682326179997),(624,1013429226861772953),(625,7018293137742753272594700620652575),(626,1013431975439179921),(629,74961702850856956909060248),(630,8681480432176133911903036615426074),(638,103916399558813),(642,47153494035810483368894497),(659,9150593984536695742522),(664,68010268694086599878844561),(667,1139532216458084546),(668,66196547657538609962229900),(669,309519768837001462063827255318),(677,1139532215182966941),(678,123157516566545),(679,1135043461780512846),(680,37783396492986988307562525),(681,1135030266232520860),(682,1094477526070509718),(699,15705358563),(701,614092012926716688527108096178),(702,16577749207),(703,16242262243),(705,599232802782241551683054747805),(709,1008911880116879393),(713,8965959894120512446615),(714,609136323170311566878215299222),(722,309521584070553912365539541018),(723,15436562490),(729,8043645194137707954209),(739,8191178615430451536019),(743,222108463185998),(748,13651694059681800183858),(753,9003105606939492958390),(759,13872496542212319518776),(760,1950075682826665998),(761,864776900026572833),(762,7626493056676983151066631576813634),(764,1288072926284996634),(788,8357145076113027251948350610014240),(793,1134992873239355453),(795,684590028676145183),(800,14351864145614343323654),(801,13651153631026661179442),(802,14499438098204019736582),(803,14647012050793696149510),(804,14315123789751604543522),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,8302025737250526142609),(809,3449143),(810,3514655),(811,3547451),(812,13688047119174080364604),(813,3285257),(814,9298212941231439978587),(816,3350805),(817,601706263606995279714734825495),(818,10403037323),(820,3514649),(821,3547417),(822,11409694859),(823,3416349),(825,65289927079803932852248712),(826,157788307947580),(829,9150593972441799458873),(830,3547423),(831,14499591230488700059682),(832,262473513392650549699564290058),(833,14499591248083033849922),(834,1108019114164297941),(835,16309272759),(836,10884029392041627942946),(841,8458373944670886119360202346307610),(842,117570471175457090184601610),(843,102816283836555),(845,2892087),(847,16926990841650492131688462),(849,3547447),(850,864778000343506977),(852,3350841),(853,3383611),(854,1013429227600052418),(857,14020088512500852293692),(858,711649014735487006),(863,3547457),(864,14647165200672710262850),(865,8117346603139205382284),(866,14942313105852063088706),(867,1035908187906162790),(868,10469826588),(869,702641815480746012),(870,15052993570294320398402),(872,12618009843415447429145),(873,8191340768109532520602),(874,1121502422637977753),(875,3187027),(878,3383639),(880,284755528881373903497283764246),(881,3514711),(883,3383643),(884,1292583126337929242),(885,859166961513258265664530341919),(886,3514715),(889,1116972981198831736),(893,3514721),(894,1053922586415644778),(896,4990044746110351333336389907644442),(899,7084369463005371957271),(900,128655344107689),(901,8486488680434569994374),(902,3416435),(903,3449203),(906,106114214789273),(907,3579060201952221806617),(909,1035907084434268175),(910,37783396411922196961099808),(911,287236849089221411937397956634),(914,15436316700),(915,11585118278274758623261),(917,3416445),(918,12013895848),(922,3383667),(924,9076802487598861074582),(926,1013431975707672733),(932,38883813485617791311710777597212483598),(942,684627416971264024),(946,1878069770264731677),(960,11806208973589243494429),(966,8191345281056015605907),(974,94907539740198321588387890),(975,4464634531228745654297),(981,11437814554856864014358),(986,963870386419859479),(990,819735405792378934),(992,837749804301860922),(994,864771402066083904),(995,231455318540344),(996,157788039479352),(997,86441553801710807428620317),(999,80273610948686),(1000,116561924341929),(1001,123314123386405015691821122),(1003,981864992377716826),(1005,1008886590141939808),(1007,1108019114164330709),(1009,1108019114164265138),(1010,8302012232500166361208),(1011,846779546229530781),(1013,209465086214232),(1015,138550009200764),(1021,12765583798204147130397),(1033,981871590654828571),(1048,126456722743360),(1055,1401000),(1064,100616723685511),(1065,1022417731398590602),(1079,777520040665260331767880409138),(1082,1013430877135978650),(1089,128658297274458),(1095,846824135148410040490903928854),(1106,8966176092743968481467),(1112,3383583),(1113,2629919),(1115,702645114417717281),(1116,10551947470165694996502),(1117,5801383230797183359292692140400662),(1118,19647110820264355939172366),(1119,1072112597870639041122626953241),(1120,3449209),(1121,1697892797673570336),(1122,977399330331181209),(1123,26599578134303431016497166),(1124,2892063),(1125,1589788262728384526),(1126,3088695),(1127,176480005619772),(1128,8191322730618527293575),(1129,129205166981262),(1130,1004403884255551623),(1131,86441553801713007995387935),(1132,10551947470165694996494),(1133,86441775180659589822799886),(1134,1008893187613794337),(1135,8965991420966902775942),(1136,123705729663121),(1137,11437526296992653131814),(1138,109962371203209),(1139,10551974489564368805902),(1140,2629947),(1141,309514328670813196232205615135),(1143,123708011643033),(1144,123709823869088),(1145,118208171548817),(1146,1013431975439237273),(1147,309521584070576447957808676896),(1148,1139513522008596634),(1149,15503966423),(1150,968361891486441614),(1151,8191322730618527367321),(1152,684613669787197518),(1153,9297875165764312416380),(1154,2892097),(1155,37782510945674365168451609),(1156,29319845736440270149992480),(1157,2842939),(1158,3416379),(1159,2580767),(1160,12802603403636021887036),(1161,1134987379708313724),(1162,6862904954082770862138),(1163,1139534415615557826),(1164,139101174341792),(1165,106114483224733),(1166,15503646890),(1167,139103322202272),(1168,122060556427459),(1169,3383607),(1170,4464634514184503345174),(1171,36574286084320138514333728),(1172,2629943),(1173,968375087236792473),(1174,7121262959953581621264),(1175,2810167),(1176,3449175),(1177,2810143),(1178,26599578080260235488083990),(1179,3088727),(1180,10588822942266880737311),(1181,1292563332980850710),(1182,7896026205551691227270),(1183,716158662683549838),(1185,9150593984536427307062),(1186,2892119),(1187,7121285487298574753916),(1188,2089306092920087586909012038434833),(1189,14315123807345938333762),(1190,999887088878043275),(1191,8191075032089131950227),(1192,8191196629828960985235),(1193,15503990999),(1194,106115422945453),(1195,1139516821147631770),(1196,6862891440529069260833),(1198,9298023790046486437952),(1199,8966117537701803843731),(1200,15772115110),(1201,999886538786652299),(1202,1108007568553828502),(1203,2580791),(1204,94912114339021036592758839),(1205,9335174031209676677288),(1206,986406526632845459),(1207,3416411),(1208,309521584070549423607439925273),(1210,9076892588182670557362),(1211,138555176222822),(1212,12765664863547799822362),(1213,74357904041852894002430098),(1214,26599578080260235488075790),(1215,127005875323022),(1216,15436333086),(1217,15704768542),(1218,1134992872366907451),(1219,9298212941231439749181),(1220,135255433961638),(1221,1417382),(1222,16711401502),(1223,15436791894),(1224,12550660235),(1225,12282306702),(1226,8486340030308973068315),(1227,9076640358562769608851),(1228,1135030266030686301),(1229,1116994424628682904),(1230,8191070527389791625366),(1231,968361341596418201),(1232,1116998273120780461),(1233,37783211921949166198521888),(1234,2332704912893443004169322554933273),(1235,3039543),(1236,135797337276502),(1237,3121529),(1238,135256306770115),(1239,309521584070553915114385768480),(1241,299616552599018869327990562838),(1242,9298275992726473170974),(1243,309521584070553915114117136413),(1244,128655074910262),(1245,455612715245090992391564951686),(1246,135797739929686),(1247,9150639008432972570679),(1248,828762947891413043),(1249,8265127720761850642528),(1250,544983387358937113),(1251,1116976274834137143),(1252,126458467663951),(1253,9298028310144627318940),(1254,11585073224686030372890),(1255,135797739798606),(1256,16242229475),(1257,3121467),(1258,129207784136843),(1259,74961665682618988334882871),(1260,129207784038539),(1261,1855549572836237337),(1262,15772115086),(1263,849303339624973870246088081440),(1264,34758831188952601950732314),(1265,7084261359569871495198),(1267,1116999922856960055),(1268,6490985149463174725240367836741664),(1269,8191345281055680061587),(1270,1417358),(1271,12684992654),(1272,11585073225236054728730),(1273,106115490046121),(1274,122060489121946),(1275,15436529718),(1276,1693488162481840216),(1277,1292580927314640918),(1278,68010268464384326648340620),(1279,1139544860908855483),(1280,1396207697464320022),(1281,1013431976714739923),(1282,1116998272919207993),(1283,8302030249098034733250),(1284,7084252354570109820987),(1285,995414828352340162),(1286,1116998273120706712),(1287,1013431426891710658),(1288,13872496542762007986201),(1289,113643639274792352479641625),(1290,16577781930),(1291,129203757637771),(1292,1094477526070542490),(1293,74357941011906633402073300),(1294,1013412731167121555),(1295,1139544861244612796),(1296,529893348768457662137108791310),(1297,9076798001593970139286),(1298,106115490046124),(1299,29319808829440772280672285),(1300,3579078226246335963158),(1301,11437373169657520111647),(1302,10551929440923711389721),(1303,1094498968359362743),(1305,309504657042854804172140847118),(1306,1855551772127928349),(1307,1292566082363932698),(1308,4503239689706928515274841466798220),(1309,8634076146574324023500),(1310,11806479192865420607517),(1311,9150593953745940783137),(1312,8228067599425534058550),(1313,869298094524833945),(1314,1040438178027462802),(1315,10551803340134145040406),(1316,262474119589653374185372729350),(1317,7933050323380293140618),(1318,711654513233231905),(1319,1139547611231649980),(1320,29319845736440270149648410),(1321,900821639964467334),(1322,13872496542762008059929),(1323,999886538719543441),(1324,1099011914909311159),(1325,986376289995956366),(1326,1108019113089736755),(1327,5866758253904959512718),(1328,1544765462205054998),(1329,1396214294534086678),(1330,26296202859679909463449626),(1331,16926990841650492131721238),(1332,26599578080272879938953242),(1333,284755528844466903997535723542),(1334,1139516820946149533),(1335,1107986124989735047),(1336,869297543762387097),(1337,1139516820946133145),(1338,16309272791),(1339,9335065933272002535569),(1341,4612122915974116999197),(1342,9076798002144061571207),(1343,1013431975707648145),(1344,12953395360),(1345,123709958094937),(1346,609136020754362200886062153922),(1347,12987485177736650776608),(1349,10551929453568162258970),(1350,2515308503280075497729613917339700),(1351,10588976081698453446681),(1352,4503237210804313755287719671758870),(1353,40878690077821190448496409363344851138),(1354,12765561280205473407007),(1355,1135043462049980611),(1356,123709555220639),(1357,123709957054553),(1358,11437373169657520209951),(1359,4464508418343074988064),(1360,12953518141),(1361,123709958037664),(1362,986394433817034909),(1363,16309346526),(1364,1418702609883824188),(1365,36574286084320138514137113),(1366,10551893412126692425745),(1367,67404772608979124492640394),(1368,44131105699797613446176793),(1369,10551929459065653248025),(1370,15034032224),(1371,981886983818403975),(1372,1094475876803010707),(1373,12952510521),(1374,37783396492986989851140125),(1375,16711999710),(1376,1292583676697788442),(1377,229256563949660),(1378,63145348291007673556275872826944610333),(1379,1139544860908806301),(1380,1515692),(1381,106664037671058),(1382,16617195862012337906097615151594356742),(1383,36573216146123571549315086),(1384,12618117929806504124441),(1385,15503966391),(1386,123709823844567),(1387,8302034753247350349977),(1388,7626953570371634206016490371997718),(1389,1292599619414925337),(1390,106115422855328),(1391,940909694565930950099722534969),(1392,104576695600647841765384221),(1393,103366643630131),(1394,9076798001593969664135),(1395,16510541983),(1396,4243165518152600313935),(1397,9076770979996205572249),(1398,8486340029207381065789),(1399,1558361475721682970),(1400,139101174235293),(1401,111838699131638170830815282),(1402,76171477315286115515269330),(1403,8043428983966091452445),(1404,106115489833105),(1405,623996740321928747606865051800),(1406,1108019112083669174),(1407,299610809352780439751368302624),(1408,16510574807),(1409,8670960626972128403595),(1410,1819510327235371014),(1411,9076838540038198575238),(1412,8523395679932774531207),(1413,8929066404872709161106),(1414,103366643654795),(1415,8929282601297611768013),(1416,52177188911508635928551162068634927163),(1418,534854175943384603354314457224),(1419,1139539910891774106),(1420,123709823836320),(1421,73148535482366097423524041),(1422,128652659474566),(1423,29319808829438023770046493),(1424,599233709365916789913845137612),(1425,1094477526137757862),(1426,995415927595483293),(1427,16510574751),(1428,1013431976378761369),(1429,74357866968201516813566098),(1430,8929264565456209174663),(1431,136903426326701),(1432,136902150979737),(1433,11806479192865622130720),(1434,6862873421734660751393),(1435,11806479192865622065184),(1436,1089974476467519658),(1437,9076640358011872919699),(1438,15704997946),(1439,12765561280206010277919),(1440,8966176069101918019757),(1441,10551803352778528759833),(1442,1094478076094898330),(1443,6383294111765278867592),(1444,93696068076206599713513494),(1445,10551929453568162258958),(1446,27808651527885493341773846),(1447,12953428128),(1448,106115489849501),(1449,12618090910408166268950),(1450,67101286662874168734933134),(1451,12618090910408166268998),(1452,309521584070535900715876286496),(1453,8965991421517195616390),(1454,284753715345052483775252078606),(1455,37783396411922745173434393),(1456,27808651491857247890653210),(1457,16712098014),(1458,16926990841650492131713038),(1459,16711925943),(1460,1008926172962832463),(1461,8264843959342521901081),(1462,1008893188151312417),(1463,12765561280206010277917),(1466,15704965174),(1467,8264916056526427529247),(1468,6715331001493094449206),(1469,9076811512392046551190),(1470,123157517303862),(1472,1116992773347090489),(1473,100065222598710),(1474,129205167079578),(1475,873792346357121158),(1476,1094503917571096746),(1477,1711436584052023325),(1478,1163307),(1479,37782326356633689354797088),(1480,1058448728715944075),(1483,1008911880251097121),(1484,123615100291544634567647238),(1485,11806479223652350337056),(1486,114859759342597481028821024),(1487,1013431425616593053),(1488,100067102228534),(1489,29319808829438021958082586),(1490,869296444452053046),(1491,819684821075894287),(1492,136901412306998),(1493,16711598134),(1495,11141259399),(1496,129205234262170),(1497,8966176092743431454914),(1498,8191345260711358758966),(1499,8486484127351483146333),(1500,128655344107686),(1501,1013412731167154318),(1503,1058470171877130378),(1504,1013431974164168758),(1507,7121294492848293650486),(1508,8117414157133615882380),(1509,126456052375686),(1510,106115221414033),(1511,15503540393),(1512,7121294495598012334134),(1513,103366643761299),(1514,10551947455322220896270),(1515,1950136708004012058),(1516,11843327642267988451354),(1517,4990044759108075033841701747089430),(1518,8523382168583801094294),(1519,67707778714526292569571424),(1520,873796744135131270),(1521,12953550881),(1522,74357424408490929508499599),(1523,74357424408490929508499590),(1524,8634085138372831223839),(1525,1094498968963571890),(1526,73450582456316567458594962),(1527,1089973926375932043),(1528,127005942538390),(1529,873778601589293190),(1531,160950038533970314825782403086),(1532,968376734960574611),(1533,48060409819999336426815512),(1534,986376289995858059),(1535,123708011552925),(1536,8191340764260302307484),(1537,111829918476942290041921591),(1538,11437499272096421175334),(1539,1108012517093924999),(1540,1693422187489157176),(1541,1711436585998639196),(1542,106115221528733),(1544,8265123235304366096417),(1545,563016481659912248),(1546,1089992620221554834),(1547,68010268685079400624136345),(1548,8191075032089131860107),(1549,12617969311018801094687),(1550,923325895078453384),(1551,1008911880251637793),(1552,837756402579128347),(1553,12987070831177165439005),(1554,26296202859679909463449614),(1555,133052451061874),(1556,102266125484090),(1557,999887088878010503),(1558,999887088878035079),(1559,986376289995923603),(1560,106662426919046),(1561,1409192),(1562,14630576218),(1563,837748702038319162),(1564,102264245854266),(1566,106665245892781),(1567,133055739748507),(1568,94569275572254),(1569,105564660367424),(1570,1107986125593714823),(1571,9298276041113441419442),(1572,7084265876919165919265),(1573,873793446607052946),(1574,36574286124867380446691360),(1575,102816283992218),(1576,1116998273120755879),(1577,9076892588182670459046),(1578,9113750038184000307338),(1579,12416532649),(1580,999886538719502471),(1581,9335142475223409205418),(1582,9003105606939358675099),(1583,123157785739322),(1584,102815948292238),(1585,1135026963334570077),(1586,8264857502583775559738),(1587,1013397337601654926),(1588,871585959134110364018242494496),(1589,8265123232005697019962),(1590,1035929631335989407),(1591,8191322730618527391891),(1592,8302034750497766260896),(1593,87420973473808),(1594,999917325447807111),(1595,118208171556999),(1596,123158389186577),(1597,67103315912809767085621382),(1598,118209782366343),(1599,8634085138371019284511),(1600,8966158069546815512711),(1601,1008911879311573025),(1602,1116971880478941263),(1603,136349106503777),(1604,9298140900131283918875),(1605,819711762869313590),(1606,8191327246312849276982),(1607,83569393467409),(1608,761196308224680078),(1609,1058470171877269642),(1610,129207784521915),(1611,106114214781081),(1613,128649974784017),(1614,136902151053472),(1615,15503310983),(1616,127008761438343),(1617,11342585991),(1618,842260001535959070),(1619,711649015205322782),(1620,1237127),(1621,475416733042563173506897158177),(1622,1004409381881045158),(1623,8966117539901095993546),(1624,8670969634721742692491),(1625,123709958062113),(1626,128655344214185),(1627,65289410570967669760229521),(1628,1013431976446140561),(1629,128658296782878),(1630,9187487461137498480736),(1631,9298140884736309698590),(1632,127005137027102),(1633,129208119705630),(1634,127007821758658),(1635,129208120148162),(1636,9150422813659485626426),(1637,9150404799260976144438),(1638,123709554950303),(1639,74959009283906837427200087),(1640,1008923974476701785),(1641,1117015863091470423),(1642,716156463526002742),(1643,11584825526706189361181),(1644,1117015867252736089),(1645,9298212923638247186507),(1646,963853889651286094),(1647,67102135172563114608607318),(1648,8302021236950171861131),(1649,8634085150470546735193),(1650,139101174431917),(1651,1360011),(1652,138551150198940),(1653,9076888057641853968553),(1654,7121294485151041167390),(1655,8302034744449780940953),(1656,9187347845151808798750),(1657,1384590),(1658,128658296356943),(1659,8634085111984552419361),(1660,15503556775),(1661,128658095571111),(1662,11585118260681968443421),(1663,123709756276893),(1664,1013431974969450649),(1665,15772000398),(1666,123709823377553),(1667,106114214731921),(1668,9298167906338033598497),(1669,74357866968201515739791495),(1670,37783211921949165929889821),(1671,8634085138376321482785),(1672,1548456),(1673,1134986279256858703),(1674,138548129792097),(1675,85771571437596),(1676,15704998054),(1677,13624623275),(1678,1121514516997619865),(1679,1035907085978312783),(1680,114852565094406981922807837),(1681,15436611648),(1682,9076892559591005741203),(1683,7084252339176946802713),(1684,106663030964363),(1685,871585959133831136440144814112),(1686,87971601760395),(1687,15705309280),(1688,8191178614880561479833),(1689,123709957882016),(1690,106664171995278),(1691,136350985945208),(1692,176480005816380),(1693,1917158),(1694,136351858475160),(1695,15772000422),(1696,15705358442),(1697,106115557187752),(1698,103366643605651),(1699,9298276039463032807607),(1700,623996742166819330510323900585),(1702,8302030247998388715677),(1703,15235121320),(1704,11544101031),(1705,9150566931049000927325),(1706,9150404784419448447030),(1707,1040455223813357725),(1708,103367400738063698075312153),(1709,9150548930945954291766),(1710,129205636923579),(1711,1099011914909573335),(1712,1094495120471548039),(1713,123615100178952994481725446),(1714,1099011913835569335),(1715,1058448727910523015),(1716,1094478076094898346),(1717,1094477526137757831),(1718,103367622207080622914215958),(1719,1107986675684991111),(1720,126456052400296),(1721,702604427185627167),(1722,8227959494341302665245),(1723,127005942538418),(1724,999919524135018579),(1725,1040432681274671254),(1726,102815679889438),(1727,869298644481982494),(1728,986394983572783259),(1729,1035914781552861214),(1730,16309248215),(1731,127004197077022),(1732,129208119943337),(1733,123708011520153),(1734,9076838540038198714502),(1735,11437499272096421175318),(1736,124806986301610),(1737,1121521114201645228),(1738,1004423126850265222),(1740,968361341193633816),(1741,94569275523096),(1742,139104597278893),(1743,128654404550762),(1744,1004403333560213654),(1745,103366643785875),(1746,11544125608),(1747,1022419930287661190),(1748,122601586999374),(1749,11544100942),(1750,11409891463),(1751,981870484633411611),(1752,86446239585456102966550542),(1753,103366643744922),(1754,16980582593),(1755,12282314921),(1756,2072744),(1757,8634085138375918829601),(1758,1139516821147631786),(1759,8486376072301272776838),(1760,352295),(1761,15385102504420222361626),(1762,963853886832238615),(1763,123156846411872),(1764,47153494062834282639663137),(1765,702645114417979425),(1766,711654509138894875),(1767,86446239720617418101612566),(1768,15503335559),(1769,11621863147636018077725),(1770,86441775126610894857117713),(1771,94569275457552),(1772,126455381295206),(1773,106115489849489),(1774,8191075032088930541703),(1775,11806208974138932191257),(1776,94911671576630870917136428),(1777,8486213926217247629345),(1778,846779546699489450),(1779,11409809553),(1780,123708548309145),(1781,15503646893),(1782,122408351372412926619615298),(1783,4990044759108075033841701679734806),(1784,123315045737123898500644930),(1785,878307482668359705),(1786,9076635854963142344819),(1787,8302034738949739716753),(1788,1324114368224616471),(1789,56825306493165181198278795),(1790,999887088878043281),(1791,15771746443),(1792,15772434571),(1793,9076838540038198575247),(1794,999886538987937931),(1795,1670868451063119914),(1796,15705227350),(1797,117570471193471488694116358),(1798,126456051654710),(1799,9187586568371209437337),(1800,121510263587010),(1801,14832836802),(1802,13909362977973501091862),(1803,226507516444728),(1804,1753174),(1805,15436529834),(1806,14020088509750865256508),(1807,352271),(1808,1008911879848984609),(1809,9187491980684004180128),(1810,8264961087019841667105),(1811,1359887),(1812,123709756547229),(1813,8458373944668930638387599567708191),(1814,4612208471722317774880),(1815,74357904082392437474246790),(1816,779210707002597518),(1817,1004409381881045161),(1818,6752197464743073595478),(1819,15503646862),(1820,1013431976714248337),(1821,66497856833787026402869393),(1822,2398346975798534291481),(1823,16644915320),(1824,11806461178467179749408),(1825,16242262130),(1826,15705047104),(1827,9150404801458388541468),(1828,9298276025712023183453),(1829,1116958680366063631),(1830,1053968766440915078),(1831,122607896027271),(1832,10551893412126692392977),(1833,9298023807094353002650),(1834,8377343294610189243412733665468438),(1835,309512515282083774287235506190),(1836,12550774938),(1837,13624262795),(1838,123709487841433),(1839,319503),(1840,12282306699),(1841,1917123),(1842,842259452384034894),(1843,1135040711994867791),(1844,1294366),(1845,76170997470230225832083610),(1846,129205166784551),(1847,10552181672741024563231),(1848,12987052816778924843040),(1849,106394769987741230205435936),(1850,74357867170880542945362065),(1851,12550774926),(1852,128653061644312),(1853,15704719384),(1854,73449401725068868234485894),(1855,5821660696194213483274456900526111),(1856,8043622683836958359708),(1857,122601586933790),(1858,12654858277971051143182),(1859,15705260122),(1860,1004403884255707304),(1861,134700644655253),(1862,106114483200145),(1863,606655908033303576105819775126),(1864,1139514622124294298),(1865,873801142584434822),(1866,123709554942097),(1867,8228072110175544352918),(1868,136903828226138),(1869,981870485908709403),(1870,206716307021912),(1871,4929177720839230410356922451640458),(1872,8523413698179507732623),(1873,6863008500583537827867),(1874,66498483964537087903039633),(1875,1004402778501988382),(1876,702640713217089569),(1877,9298028302445965353084),(1878,8634098644228005576842),(1879,13872496532316647596087),(1880,126456924520550),(1881,6973711525362110013470),(1882,129207247405224),(1883,1058468519522664607),(1884,1116998272918601785),(1885,94569275555868),(1886,15975132599650321948694),(1887,111829881506892948957519927),(1888,9298212975316300472413),(1889,5111711971772919562675227693629588),(1890,1094497316541628575),(1891,6862891410292029530143),(1892,11437733490063571353655),(1893,10551803340134145040398),(1894,284753715345052498618726211606),(1895,10551974491763392094230),(1896,106115489800337),(1897,9076892578835680559272),(1898,12953518253),(1899,67404514300510649351110742),(1900,106115221364881),(1901,9150593984535756865625),(1902,58337459954917691727519774),(1903,864774697848676383),(1904,711652310518341665),(1905,119858311528538),(1906,711654513232846881),(1907,1116976276981882958),(1908,9150566947541339070491),(1909,9150422813660022513722),(1910,106394622395774242019573792),(1911,1139516820207952017),(1912,1134960438653182030),(1913,9298275989428407902297),(1914,15771771019),(1915,864778000075071521),(1916,1134992874514653262),(1917,871585959133813122041635364896),(1918,1121502421430018193),(1919,15705293015),(1920,8486186877131357364311),(1921,9298276028464292495474),(1922,264946977058585738679398121486),(1923,8043649714780571410522),(1924,8965959893569615552647),(1925,15235530935),(1926,720662261774008459),(1927,124807523049625),(1928,8633945522389490941968),(1929,86446239585456102966550550),(1930,8966104026349407748235),(1931,8191075032089131925643),(1932,1099011915513651410),(1933,7158160953350030549130),(1934,15436873824),(1935,5608458783280471924752),(1936,1013431976781693088),(1937,554664238849610735929219137632),(1938,9150548933144977547322),(1939,8043618171438351753274),(1940,16617236416925606785221221818539524102),(1941,9297870667660967288857),(1942,9150454359204419666040),(1943,9076838540038198624424),(1944,1108012516288856232),(1945,8634040080387332194393),(1946,129205167120553),(1947,7158178974346951868550),(1948,8486466127797655748697),(1949,135255433871543),(1950,864777999538044961),(1951,1008911880251736097),(1952,7084387477404552478753),(1953,9150427321111833264248),(1954,7416311777693990502540),(1955,128654404550735),(1956,623996742166607659126263726214),(1957,87971467501707),(1958,15704883368),(1959,6899798441129537486876),(1960,873801143523885190),(1961,55616380669045303061651592),(1962,96721223748137526451699744),(1963,8191223650876633850006),(1964,846816880412436791966988501014),(1965,129207784661131),(1966,102815948218507),(1967,56825306493165181198278796),(1968,1058448729051447443),(1969,9335052420824926757018),(1970,8486367051903113371681),(1971,1094477526070108243),(1972,58034269170230913495998497),(1973,55616823408919120069157009),(1974,842273747041968275),(1975,15436824666),(1977,7084234306634415071249),(1978,127008761233591),(1979,71032730672954526699438214),(1980,129207784398987),(1982,309521584070549423609117614102),(1983,7932964730244871307328),(1984,8265145765399077544083),(1985,126458870456416),(1986,284752505349182113926925770781),(1987,1400667868462891030),(1988,12765664862997775466522),(1989,129205636759694),(1990,1121530463943147730),(1991,11437499272096353927190),(1992,1108007568620937302),(1993,1121518367503048790),(1994,27506087995559712257204238),(1995,792349332072929274772731658272),(1996,1884333),(1997,16711516238),(1998,2039886),(1999,1121518915782369449),(2000,96722736412686113875361824),(2001,824251651145728134),(2002,15504007338),(2003,87971199066247),(2004,869298644481999001),(2005,12953542816),(2006,869297543829495962),(2008,66496823744058005826723980),(2009,14362714198),(2010,106665581437101),(2011,13020651693),(2012,133055068422323),(2013,7121285487297299619964),(2014,1139537714419048642),(2015,299616551934913580619228512281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201e410832d1019 0x20b245ac15f0f29 0x3e0c44648ed9dbe 0x8e630282389283) (w 0x2d0c4adc90f19f9 0xa3401e497385c2 0xa7c1c88de4807b 0x24bc6c7428d92aa)) (q (w 0x3f44d8c4a3125f 0x36f2518c4c513cb 0x181c2ee85770b62 0x29e622784f68bbb) (w 0x22a544c1090949 0x8cc65b406180c2 0x2d0e08e8e349627 0x52c0a784091415))) (q (q (w 0x282e0be81c08813 0x1b423f3c39b0fcd 0x6b40794b718dba 0x6b611f80ba81e7) (w 0x96c2c28c951c99 0x26247584b73879a 0x96418b860516e6 0xc461888e4f05d2)) (q (w 0x1ec444582030ee5 0x1ebc10088ec96e7 0x2d9a476cef70ede 0x3d6441443118622) (w 0xaa41654b7f906a 0x1eba188c3170622 0x2b2c72c4317997e 0xba430282a90e72)))) (q (q (q (w 0x3442174c0110622 0x1ce61dc83671b6e 0xa3439c833f0e59 0x25541388e888e73) (w 0x1ce639c863d0636 0x1ce419f828d1865 0x1ce66c280be851b 0x1f7c2f084f91435)) (q (w 0xcfc65644f98c7a 0x26b46564b9384e2 0x30cc138833f19d6 0xe7e31e839f0c6a) (w 0x18d62e1828d144a 0xcfc6758a971959 0xcfe619863d04e2 0xcfa4d6c56110b1))) (q (q (w 0x34fa19fc28d0c6a 0x37ac69d463584fa 0xcfe19f8a258b7a 0x3a225cac4bd1845) (w 0x3e8a5d6ca250686 0xe7c1d38e4f1dfa 0x15841a18e8913e6 0x2ef6512828d067e)) (q (w 0x79c00a82350261 0xe7c1d38e4f063e 0x27cc13889931726 0x2ef419f8343175a) (w 0xa3431e8a250626 0xa361478da48263 0xb4213cc2791a9d 0xc4e13e8b07180e))))) (q (q (q (q (w 0x3cea19fc245077d 0x166440483438c1e 0xe7e195833b0646 0x12fc4c9c0fd0945) (w 0x289636e84a493e7 0x8e631f863d0471 0x19da4adc95b148d 0x4c411c47658eca)) (q (w 0x8e6188831e8263 0xe601d80390aa9 0x1ea201dc0331e11 0xaf414643118c6e) (w 0x1a4c3dc46379432 0x22c40e987ad0efa 0x19da523c6b70d72 0x20ac41c81d30d26))) (q (q (w 0x291c1d787a50f0e 0x96c1e78a2e8d27 0x35a46a28a4784ae 0xc8431b8b449727) (w 0xc86175860b063a 0xc6a1b4c3691b01 0xd1c11cc6050472 0x12f4453427784ee)) (q (w 0x11b42ca85768c6f 0x3d8c79f459597d6 0x17c62f886e4975b 0x1e1c3d281f90e85) (w 0x2ff437e42498492 0x1f9626687e4977b 0x32ba5e1c18b1e9d 0x15844af4bc58aba)))) (q (q (q (w 0x17de2fb8f8c92bf 0x13e23c6c55d0f19 0x158403844f98e72 0x1c2e003870a80e3) (w 0x6d239cc56111f5 0x87c4a741b58542 0x2e4e1a98b92929f 0x34d2542c4a71509)) (q (w 0x93c3404beb84d2 0x1a062ac8c70849f 0x138a5fac1fb17ed 0xcc451844e3802a) (w 0xc4e30783129463 0x5221e3c3c71e51 0x8cc7a541498466 0x2a4e2ac8a9297ef))) (q (q (w 0x2a4a014c6150051 0x183c3804a938c12 0x301e1a580088e03 0x303e0b980551695) (w 0x267261dc3e70949 0x179a4cec55f02f6 0x12822bdc57b07a2 0x8c448f45e793be)) (q (w 0x11d42ee85e4923f 0xe541b889ff18ba 0x177625e8c4c88eb 0x1a5a4efc3991a9d) (w 0x278c3d046978326 0x6241f9825a93c7 0x182478a84010962 0x15ba1f9c46d0aba)))))) (q (q (q (q (q (w 0x5943c84c5d847a 0x32664f783bc98e3 0x1dba656cf41102d 0x22d25b5cee516d6) (w 0x22d674384370b96 0x324a657c15f086d 0x1c545b94cb79ef2 0x32fe44581f51eca)) (q (w 0xcb447189291f41 0xb6c4018d2304d6 0x2e141758fad0596 0x5b43c985a70556) (w 0x32fc21b8caf02ae 0x212c6ec85cd1cd2 0x16e445185190b9a 0x228443f888b0b7a))) (q (q (w 0x17342b085590aba 0x32be2ce8eb49253 0x15744948d358b7a 0x35162d18eb49253) (w 0x24a42ae8d4b8b7a 0x7f448d87949253 0x30f25f4c1f517d2 0x22d40b6881d072e)) (q (w 0x172c4278e87086e 0x22d42e18ec0916b 0x22d669785cb17d2 0x22d45f4c59d1b3d) (w 0x172c4948d3b1b2f 0x158473485590aba 0x34ec2ce8daa9253 0x2344f64dbd9252)))) (q (q (q (w 0x18aa4f6c67711b2 0x113c2d6836514ba 0x25bc3958b3f152a 0x14640b689ed121a) (w 0x27b641e8fb68b5b 0x2e5c0fe891b0f15 0x27b440885ad03ea 0x218c6de85c3085a)) (q (w 0x216c2b08e690c12 0x1564494885d0aba 0x27b62dc88688b5b 0x29761bf8e7f11b5) (w 0x7d43b487151d69 0x217442d88d911ce 0x36f609887f90b7a 0x17946f2c2970e59))) (q (q (w 0xddc22785eb0772 0x1cac7158b3f0c56 0x209c6de867712de 0x217442d851914ba) (w 0x27b604689ed0b7a 0x27b42de8cf31d69 0x39a449485ad1022 0x18242ae85610ab2)) (q (w 0x3cd45e78e1a9253 0x16f449482ab1d6a 0x1ff22d6c5ad0aba 0x712494c76d01ee) (w 0x8d448d49ed9d86 0x216c0b6881094bb 0x28dc6d84dbd8f52 0xa8c6b84db19b5e))))) (q (q (q (q (w 0x393e033819a9c6b 0x3966003800d0151 0x368266dccdb110d 0x28fc41b4e7f8242) (w 0x278e4f187b6947f 0x17f2403c8070fe1 0x7d448d44918922 0x3ac61968b329d13)) (q (w 0x19ca2d8c5b11c35 0x19f46ea4ec3918a 0x219c63487530dfe 0x2bba6eac7790406) (w 0xbc0164aef82ae 0x1e141c68822805b 0x3bc442d402f930a 0x143460a8510930b))) (q (q (w 0x2e3e1bf8b8e982b 0x16da1c7c2fb071d 0x6243e24edf907e 0x242c1b24ef1831a) (w 0x3c2622b82e109ee 0xd941bf82e11159 0x4243d848ad86c6 0x1240674f159006)) (q (w 0x20b4108874c8093 0x17a22f9c5f30f22 0x142c5f080d704b6 0x11b453e841d0956) (w 0x3c525e2c5ad178a 0x128424f8c1b1916 0x93a645c49f1b06 0xd841af805b056a)))) (q (q (q (w 0x1d6419d87b69b07 0xc74495812d1e53 0x3862495c6110646 0x3cd625984bd1ac2) (w 0x3cee1ca839b07b9 0x7141b8849901d9 0x3b40be8ca481db 0x23b41ee8549158e)) (q (w 0x3b60fa8f3b077a 0x1140be84350175 0x35744c14435801a 0x315c0a54f3b8f4e) (w 0xd9e06c80d306ce 0xd9c7a0cb851305 0x11465284351e76 0x3d02076c1f501da))) (q (q (w 0x3cec1d4836702fa 0x329438a804504ce 0x3b92076c0ed03ea 0xd9e3d788ed0726) (w 0xe4419f82971881 0xf746be8eb2886b 0xd9e79d8367086a 0x10d679d82c51881)) (q (w 0x14c2076c0ed06cd 0x9fc16943678aae 0x3b6076843485a7 0x2d1a21ac0e91415) (w 0x1a02298c0a1007e 0x150c3e84a7f94fe 0x32960228c1d0ca2 0x242e5b7890b13e1))))))) (q (q (q (q (q (q (w 0x1e7a5b7c2e10aa1 0x34f41df4d7d88ae 0x3d062e687689d67 0x543d384810d95) (w 0x245a240c00b0022 0x15241a584e10092 0x3e4a024c5450a82 0x2b5a420c8410ab2)) (q (w 0x3ef406a4ad78ab6 0x1827a5c5571086 0x151405c80bb0b86 0x1e52030c5490ad6) (w 0x3d663c58f4f8b96 0x24c78285b9109d 0x4400a883d002e 0x1d227b1c15f0016))) (q (q (w 0x1d0c41380930b72 0x15242ad82490a26 0x15ac2a080ce8e93 0x3542067c5490ad2) (w 0xb44167828f0582 0x3ad47a642c1819e 0x33c18a82ca9ee3 0xc409a80a900d2)) (q (w 0x1841608e59162a 0x15ac2a085490ab2 0x1e12030c55b0ad2 0x245a067c15f1b9a) (w 0x1e2448b42c1904a 0x3b7c27143158a92 0x102c407891689c7 0x102c0304f7980c2)))) (q (q (q (w 0x144c7b189169ef7 0x3d8e18a855b1cd2 0x104c7828e1f16c1 0x20f46e685b9109e) (w 0x39a42a48513122e 0x3dec18a837d0ab6 0x1d22209cf791e96 0x104c3d282c1008e)) (q (w 0x104e0308f4b0ab6 0x39a416081fb0629 0xb062a48249008e 0x3a442e58bb1109d) (w 0x4400a883d032e 0x15242ab8045122e 0x156c03082c10826 0x1841608f4b1ec6))) (q (q (w 0x186030840b0ab6 0x4c60381351629 0x102c0df89190262 0x15042a485590ab6) (w 0x15ac03080490ad2 0x33c40a4197922e 0x25bc27141bf9b5e 0x2a2c0a786770696)) (q (w 0x1fdc09a849702be 0xf344218789107a 0x65c1e8800b002a 0x152428985570ab6) (w 0x4c41fe85690ad6 0x9a20cbc55900c2 0x9a624089191a0e 0x65c13480491ee1))))) (q (q (q (q (w 0x155c2a4856b00c2 0x1842b589190ab6 0x12448c8c40832f 0x156c03081970f4e) (w 0x18e41de40498ad6 0xe7c3c040618ad6 0x20d43bb8797103e 0x1adc06a84f308ae)) (q (w 0x373c33b88b112de 0x144c2ac8e19019e 0x1242ad806107ba 0x390a067c5570a92) (w 0x7420cbcc270b7e 0x2c5c3ca42699582 0x57c3c58ebb0b96 0x65c22b826902ae))) (q (q (w 0x65c7d98ed6832f 0xf742898559019e 0x1524024855b00c2 0x33e2ac8e1880c3) (w 0x1da42e585b90ee9 0x12403080cf01f2 0x3a1a024c55b1cd2 0x1262ab80490b72)) (q (w 0x35413a89890fa1 0x1862a285410c7a 0x170c76940498092 0x155c2ac80490c7a) (w 0x3e74433404980c2 0x1e2c1be882680c3 0x65e04682ce819f 0xb063c481fb1049)))) (q (q (q (w 0x276a18ac59d1a75 0x2aec4f8439f898a 0x194c33b890d1b1e 0x10fc252440b8cf2) (w 0x120621f8b568827 0x1cfa271c5991a75 0x1d2a279c7f3040a 0x3d1a2a0c82b040a)) (q (w 0x16747b845699d6a 0x155c31cc0d50ad7 0x1dde75187fc8e93 0x20ac4428a550ed9) (w 0x7ec3e5479790d6 0x207e6c38795100a 0x20d65ea8b4b0f05 0x1d623a4c5c30e91))) (q (q (w 0x1e1a435c7b7098a 0xcc419d87830262 0xc461888826922f 0x19e449884390945) (w 0x224410e875294ab 0x2c566d08e969583 0x16da48bc9170ead 0x2c5e15583d1079a)) (q (w 0x2d242504b619f42 0x12aa5a4c6dd1246 0x11962d6846509a2 0x20325d8c20d0f21) (w 0x18826d7c08d1cda 0x363c6d74dcd8e46 0x19f435188e70616 0x20dc2658dcd01ee)))))) (q (q (q (q (q (w 0x36be3b18a050fe6 0x16da70fc3ff0905 0x47c3e24e6d8afa 0x2aa41b14e91822a) (w 0x30b40888b869553 0x2e1e52b8dfd1bce 0x29d2629c60718a5 0x18245724a758b5a)) (q (w 0x2e12572c55d08da 0x13945074e9791be 0x7b40ba87c489cb 0xa6614c804a9d47) (w 0x3dca279c4f30f41 0x3b5e41287431a02 0x81439b87451a01 0x92460f8ed70402))) (q (q (w 0x115c3758b3e9daf 0x3c162f68c02967f 0x7aa64fc0a7193d 0x296a7a3c09f022e) (w 0x296e0bd855f1bba 0x3e826eec4870299 0x15043d64f4b8d7e 0x1de46ac87b68a83)) (q (w 0x22ae43b88ab110a 0x356659988b31171 0x28b2685c0071a15 0x32263bd87b91912) (w 0x3d8e0438431038d 0xc826eec48d1bb9 0x28bc4bd80df01b6 0x2aaa7b9c2eb0c16)))) (q (q (q (w 0x2f2c6734aab99a2 0x35c415e82b1000a 0xb2a668c3b90b46 0x32ca7bcc27b053e) (w 0x3e0e26b8f7b8ab2 0x1b2a7c6cf3f07ba 0x29da7c9c7c503f6 0x1afc3144a778e92)) (q (w 0x190a314c6e50dba 0x14ec35b849d0e6a 0x3e8e08e8d0a893b 0x245e48b8a130ead) (w 0x2c627d6c7490ae5 0x15c2269cfad09a6 0x63c5f64faf8e92 0xfce20083f30312))) (q (q (w 0x2fb60bb81750de5 0x3d5a482c9051665 0x86400b4f578236 0x3ece092812b1b32) (w 0x4a7dbc23d1631 0x3c044454fbd873a 0x8be1178dfc9e03 0x31ba7e0c6050de5)) (q (w 0x88c55b4c6f8ac2 0x158409581f103e6 0x2a40338372956f 0xb2c16782290066) (w 0x3f0e14f8add0722 0x3f0c7e2c3151865 0x3ea67d483bc9f87 0x202238ec4cb0e39))))) (q (q (q (q (w 0x323c39b4dd59baa 0x189c6ea871d191f 0x30247214dd589de 0x3bec37c88c11c7e) (w 0x37546974efb8c4e 0x1edc38e87589bab 0xee41918dd50f5e 0x3f0c09882470726)) (q (w 0x76c6d9424783ea 0xee41918efb154e 0x34ec0fa859d1a86 0x76e7e182471a5e) (w 0x35c41dc829f0699 0x76c2d185991a86 0x166470d41db8262 0x4c4564829f1336))) (q (q (w 0x76e7d581db047e 0xee4123c3151a85 0x24470541db83b6 0x35a26eac1d503a2) (w 0x8ec53f4efb8736 0x23d4507857094ff 0x155c71148f58aae 0x3f0e0bd899e9c47)) (q (w 0x25327e3c1bd02a9 0x2f845c24fc982ee 0x3f2e198830a97c3 0xae40298079082d) (w 0x25bc0d4836309ea 0x264a029c66f121a 0x99c3844079898a 0xd24302831c8353)))) (q (q (q (w 0x105e2de8e428573 0x1c2652a843d03a9 0x390e0848993897a 0x227c20b859d184d) (w 0x24d220bc8650b9a 0x155c2b548658872 0x309e08c8bf0913f 0x1c52163c499058d)) (q (w 0x183c59d4499846a 0x9f40144b3b84fa 0x10e45344fcd84f6 0x33be1218cee9f9f) (w 0x17c27e8c2ab1239 0x17c64158b7f02da 0x20b447688cb1ce1 0x143c28885130aae))) (q (q (w 0x2c1c6c985b5106e 0xa8c0788d770c1e 0x36c13e81271052 0x1e943e2811301ae) (w 0x247441282ad1e36 0x3a82288c13107d2 0x131441b8abf1b26 0x16d6098882904fa)) (q (w 0x14442da89750be1 0x35dc7e8880d0c1e 0x9f409382a301e2 0x209478d87a501b6) (w 0xab43e281130ec6 0x23409883e9123a 0xfa4654827d05a2 0xb2c1518de481b7)))))))) (q (q (q (q (q (q (q (w 0x36e13e80db0686 0x2832288c1311c8a 0x4c415882650226 0x16d660781d08563) (w 0x67e0d0819f0d65 0x39e43b385bb0d59 0x11b458841a18ed2 0x8f43ab45f1882e)) (q (w 0x25d67a087729197 0x2b7c599495392a6 0x195c4374adf86fe 0x2e2437c2e10d46) (w 0x2c462cd82d111ca 0x1da42e687730146 0x303e629841696ff 0x314e0bb817504ad))) (q (q (w 0x252a654c1750eb9 0x3b826f2c5150a2e 0x7d40b1876f16fe 0x2344637875c82c7) (w 0x21405b4b7f9c0a 0x2ece5d98bc49dc3 0x1d7404d8d2903dd 0x7c25e2c8d10ece)) (q (w 0x2f140928d298146 0x2f163b781f51dca 0x3f4677e8e8d1b35 0x34f2715ce2b082d) (w 0xee47da834d0262 0x2e9c39f4d3d872a 0x392e7258752974f 0x189c7da89471a79)))) (q (q (q (w 0x187a69ec3950772 0x1e9c0e786791182 0x11d404681d90bd6 0xc8c146836b05a2) (w 0x333c42a83bd03ea 0xf3c2fb800b0022 0x1d9c07e801507a2 0xe541dc8627128e)) (q (w 0x4c469e87f707fa 0x315c39641cf82ae 0x31e441e41d986de 0x2d943d3823118e6) (w 0xb444ab808d05b6 0x1d9c0ec828d039e 0xee41918627128e 0x541ca83bd03ea))) (q (q (w 0x73e69e81310fee 0x55c16d8a650f4d 0x266c6d9836f0452 0x7d41918267053e) (w 0x17dc0e781310fee 0xef469e83d1079e 0xe5409883fd0772 0xe5456483b8839f)) (q (w 0x76414f8c5a83b3 0x22120e7c131039e 0x129422b876d098a 0x3f444741d98946) (w 0x1884448428d8ede 0x22c446086f50ace 0xdae5b58a8b0cf2 0x105a1cac0f712a5))))) (q (q (q (q (w 0x139c4fe4475954e 0x14cc43a45f78ae6 0x17a62f484168c3f 0x2482447c40b03a1) (w 0x17da299c7490a66 0x135454242c38586 0xf3c1ec85590c06 0x5941c3890a87b3)) (q (w 0xe0416f8360870f 0xe0649d8b4a85bf 0x12a6256863d0951 0x1e621cac3951b89) (w 0x6344a644ad82ba 0x242e5b184168bef 0xea249dc2c506e5 0x251e2de83a98b72))) (q (q (w 0x10324a6c8551aba 0x25346ae8f2d1b12 0x24ec69b494d90aa 0x2f3c206493b8556) (w 0x3d0a49dc2ab1276 0x3a4c4a64957814e 0x253649d88550142 0x21544a68e591595)) (q (w 0x38fc49d89570556 0xbbe1778416929b 0xf7412481f506cd 0x331c3ef865086cf) (w 0x181c3efc5790b76 0xf741248e451a46 0x20da4abc8251e7e 0x14442cc87f316de)))) (q (q (q (w 0x209453b88391a46 0x20940fa88f51056 0x1e1c79f83dd0492 0x209a4abc957082e) (w 0x1f7c3c949fd9ae6 0x27f42e585cd0f2a 0x39a416081fb0c7a 0x1f7e12483dd1e7e)) (q (w 0x38e4659843109c1 0x39a416087df154f 0x1f7e1248f3f07ba 0xf741248825154d) (w 0x348a553c7df1e7e 0x2a9c5b1ce45114a 0x3cfc3ef8957101a 0x1fcc3b288d68fbf))) (q (q (w 0x348c5b180db101a 0x20ac28f85ad1052 0x39143a488390aae 0x16f462147658f4a) (w 0x20a425e88370b3e 0x19f472a4aa78b5a 0x31e608486ff0dea 0x31e42b385b912b9)) (q (w 0x2a9c691495d904e 0x20b441487f312ba 0x36c69148298b5a 0x1f7c3b28e451052) (w 0x38da3b2c7870f4a 0x1e545ea881f011a 0x20a63958630903f 0x261c32e8675103d)))))) (q (q (q (q (q (w 0x3c45f8465d8b96 0x1f2c0e883230ff2 0x20a435c8677147a 0x18cc3c5851f02be) (w 0x10b47438e090cba 0x1d942d687df1a76 0x197673487490aae 0x198c5c683631021)) (q (w 0x74427a808d0882 0x22c435586e717aa 0x57c1c685bd146a 0x198e2d6898f0a3e) (w 0x198c43f85571869 0x19742ab87650fbe 0x1d241b687251cd2 0x19d62bc8ca08cc7))) (q (q (w 0x198c3b2c5571a69 0x58c3b146638cba 0x80c6788edc903f 0x2db47448efd1fa2) (w 0x20a62b281f51dca 0x3cc24abc9571019 0xef24aec5590c7a 0x25cc3c54a35857a)) (q (w 0x21a43b487f91022 0x155c2b449738f52 0x1cec10087368ad3 0x85c1028758947b) (w 0x10fc0eb4a3d947a 0x24c42098f8883af 0x104e33b867912de 0x1c8c5688f671421)))) (q (q (q (w 0x105c17588bf0dca 0x2a9e2888d22917f 0x2e360b6837f06c1 0x2f5642583771ab9) (w 0xb6c4018f150619 0x1e345c28f61131e 0x9ac210825506d2 0x2774165803313b2)) (q (w 0xdb431885131aba 0x274406a8c95085e 0xaac39886a11096 0x17342e5889d17aa) (w 0xaac50c8e1a8843 0x10be2e585cd113a 0xeac2178e930751 0xb2c4ee80331aba))) (q (q (w 0x173444e884b0556 0x212c6ae82c50b96 0x10842e585cd113a 0x16e41b643a9839a) (w 0x360a217c37f0843 0x1cc614582e1064a 0x276644e85bd1bb1 0x2f562e682710b96)) (q (w 0x2fc607c84bf0e11 0xa416880a11a3d 0x173478e8b671142 0x32861a28e32986b) (w 0x2f5469f8c351bb2 0x1dcc42585cb113a 0x17344c78f1d17e2 0x153c4c28c4c97ab))))) (q (q (q (q (w 0x259e4b38364986b 0x32ce2a78ef91899 0x105a236c46d082d 0x182420b460b8c16) (w 0x17fe2ff84168c13 0x105a2f0c5e1082d 0x15e420b45e58bca 0x17ee2e885fa8af3)) (q (w 0x15fa46fc8df082d 0x177c20b457f8ba2 0xbd62e882f48bbf 0x11da23cc5d108f1) (w 0x11c420b44778ba2 0x181e303841688e3 0x105a309c5d10c25 0x174417942eb85d6))) (q (q (w 0xbb6176841685e7 0x105a4e8c5d113a1 0x11a420b4a2f945e 0x1a1e343841688d3) (w 0x105a2aac555082d 0x2ae420b4af595ea 0x1f8e3f184169573 0x2c8258dc5d11635)) (q (w 0x17445964b218ba2 0x286e50d8416965b 0x105a587c5d1161d 0x11cc20b46858d0a) (w 0x2cae2e88b2a88e7 0x30fa5f7c5d117dd 0x351c20b4c3f8ba2 0x311e6238416998f)))) (q (q (q (w 0x105a667cd61082d 0x35ac20b4d3d9abe 0x296652c84169a8f 0x105a6afcd69082d) (w 0x352420b4b239646 0x2a5e54b84169a93 0x105a6b0cd65082d 0x361420b4b419682)) (q (w 0x100620084169acb 0x105a527ca4f082d 0x2e2420b497b92f6 0x35a674f84169713) (w 0x2ce26b5ce67082d 0x178c20b4b398ba2 0x35ce76284168bc7 0x105a6c1cf19082d))) (q (q (w 0x25ac20b4a939526 0x33ae2e88cea92d7 0x43201ac5d10069 0x3d2420b410d8ba2) (w 0x2f605e84169b0b 0x105a05fc0bf082d 0x2d6c20b4c819902 0xd4e1a9841696b7)) (q (w 0x105a6c4ce7d082d 0x257c20b4afd95fa 0x153e2e8854e92bf 0x105a50cca19082d) (w 0x15ec20b4e339da6 0x38de2e88e748af7 0x105a180c301082d 0x164c20b48a5914a))))))) (q (q (q (q (q (q (w 0x2d165a284168b27 0x105a27cc4f9082d 0xc8420b4a47948e 0x2e4e5c984168643) (w 0x105a585c5d11615 0x1a4c20b45958b2a 0xee01d84168d27 0x316a01cc039082d)) (q (w 0x174460a4c5b8ba2 0x22b62e888ac982b 0x105a2d6c5ad082d 0x29d420b4e559e6a) (w 0x399e77d841694eb 0x22aa1f9c3f3082d 0x174468548ab8ba2 0x39d62e88fa29a17))) (q (q (w 0x105a73ece97082d 0x17447dc446588ca 0x3a5e7b984169d27 0x105a692cd25082d) (w 0x17442c14ae595ca 0x38be71784168b07 0xa325d9cbb3082d 0x2d8c20b428d8ba2)) (q (w 0x1f7e3ef841696c7 0x105a32ec65d082d 0x198c20b46758cea 0x198e2e88c34882f) (w 0x38e22e8c5d11965 0x158425744e589ca 0x32ce0538ab6986b 0x18342be8c931a75)))) (q (q (q (w 0x31d40c7800515ce 0x18345e54e398ac2 0x1584155863f0596 0x91e12381311c72) (w 0xd3474fc29f1c35 0x10b2762c1310b32 0x224a769ce8703b6 0x3b141ab4edd9de6)) (q (w 0x8a412383b9052e 0x1f3a123c1311f56 0x324c58e4ec58b96 0x38e40c3825b031e) (w 0x158463d4ef38316 0x3b1671c8ec498f7 0xaac58b8b0b1cf9 0x38e476286fd1cfb))) (q (q (w 0x251a762c3051de6 0x18fa3c6c78d0372 0x91c3c68c930afa 0x3b145e9856117f2) (w 0x15f62b08efe848f 0xaac2be4247848e 0xcb44db4247848e 0x1e3663d87bc8afb)) (q (w 0x34ea4a3c03715cd 0x4944a38b3b1ec2 0x3bcc71c82470f1a 0x11bc5ee42479322) (w 0x374c393478d8312 0x10740db850c928f 0x26de0528dfe836f 0x1bfa573c17712c5))))) (q (q (q (q (w 0x33a59dc56717ae 0x9525ebc37d1e9e 0x158463a896512c6 0x1adc4918d8e92c7) (w 0x25ea63dcb3d18eb 0x284a67dc2f119f6 0x25145ab4dd39182 0x251628d84bd1ce2)) (q (w 0x66e5e4819b038d 0x58a6ffc2430729 0x23447914e398436 0x1e540fe87b29d8b) (w 0xe8471d8ba49de7 0x28b422b8a8e9c77 0x30bc5fe87bc951f 0x3a9c3af873f18b2))) (q (q (w 0x29dc39f4c598f42 0x3c661128cfe9df7 0xb42791c1cf1015 0x3cc613a8f2d8146) (w 0x83c3f98af10f05 0x3a5279ac1f50436 0x7dc39f87a109b2 0x1ffc2a487830416)) (q (w 0x2f3274ac75f1e6a 0x33ba5e6ceef174a 0x84c3ff80490a8a 0x3a543fb8bcd0e7e) (w 0x151677d87fe8093 0x3bbe3fb82150422 0x1fdc0fe81f90a89 0x151402487a08a8b)))) (q (q (q (w 0x12674a8eef0fe6 0x29b477dc9191749 0x81c10e87a10fe6 0x15243ff8e9503ea) (w 0x335279ac0490f06 0x2d605a81e900f6 0x152c02380a301e6 0x20c0d640f38fee)) (q (w 0xe841dd8ba5035b 0x11c0798e250fe6 0x152c2a48f350e7e 0x1fdc74a80490f06) (w 0x51c0d6404983ea 0xe841dd8e3b174a 0x1240fa8e250fe6 0x2e82079c7f714ee))) (q (q (w 0xfc0228b790746 0x2d605180b4835b 0x2de46518b471741 0x3cc0d680a3016a) (w 0x1e8205ac04903ea 0x3bbc2a287f3179a 0x1ffa05ac0b50f06 0x1e0c10780f39f5e)) (q (w 0x2d43af804903ea 0xe8e1d08dda835b 0x1fcc10d8d050ffd 0x2d43af80490746) (w 0x80c07941ad835a 0x2d43af81ad0f42 0x305a05ac04903ea 0x1d7c3ff85750e92)))))) (q (q (q (q (q (w 0x1fdc3d081ff040e 0x2d439f804903ea 0x86477d875e835b 0x7d45368faf0ffe) (w 0x6b405a873f0092 0x1fcc10e80f2835b 0x1cfc02481f5035a 0x84c07941ad816a)) (q (w 0x2d439f81ad0f06 0x3a02024c1f50092 0x13642ba40b595ba 0x2faa0d6c1f501e7) (w 0x341c1d1c0a31932 0x2e941628dda8a8b 0x1cfc0fe87a11db2 0x1ffc107875f0426))) (q (q (w 0x31620d6c783035a 0x83c10981fd09de 0x1240fa87ff0aa6 0x2a62024c783035a) (w 0x2f02024c04909b2 0x341c05a41ad8ab6 0x154e2de8c32816b 0x341c3fc85cb100a)) (q (w 0x7dc3af81f90e7e 0x12602487a10f06 0x7d40fd81ad0f41 0x1243f982150ffe) (w 0x3f1c2ba40498f06 0x3d1c71241ad89c2 0x3a41db87bd0fe6 0x1ec0fa81bb035e)))) (q (q (q (w 0x13640aa41bb8092 0x37dc71241f983ea 0x2140d681ba94db 0x1240fa87f70176) (w 0x3d1c3de41ad83f2 0x33540a680e9035e 0x12403d84d903ea 0x20c5d287f314da)) (q (w 0x6b60d680490fee 0x6b60d681f50175 0x7040758f6307c9 0xb1402481f50fee) (w 0x3a345d241af9742 0x38943f98bc7076e 0x1240fa81af16f2 0x2c4022803f008e))) (q (q (w 0x1243fb8df7035a 0x1243fb8df68163 0x38945bc81ee835f 0x1240fa8bc70fe6) (w 0x2c40d68045007e 0x37ec66a41bb835e 0x7d45bc81eb027e 0x2c40d6803f0092)) (q (w 0x5141dd413f8376 0x6bc09f8e250fe6 0x5160d681bb03ea 0x2c60fa80b1016d) (w 0x2140418ba50811 0x1240fa87f70162 0x6bc09f8e250fe6 0x51c1db40b1828a))))) (q (q (q (q (w 0x2e941db414583ea 0x51405881cb0106 0x6ec09f8e250fe6 0x1240fa81ad035e) (w 0x1e841038bb48163 0x7d41dd8bc7192e 0x4fe058873f0092 0x1e8410384850ffd)) (q (w 0xe740e5808716a2 0x7d43fb813f174a 0x21e058873f0092 0x4fe3f9821d1769) (w 0x2c439f81f5010e 0x1ffc6f48b9e810f 0x1fdc3f984f3043a 0x21c058873f0092))) (q (q (w 0x15342a38cee828b 0x1fdc0248087028a 0x2d42043c0b10e7e 0x7d40f680870362) (w 0x6cc09f804919aa 0x1cfc0fa8cd503da 0x4fe02480870162 0x32320a2cd010ffd)) (q (w 0x50c058873f043a 0x5dc0fa808703da 0xefc3f941438092 0x5dc0f681410286) (w 0x21c02481f5027e 0x1e841038144810f 0x1cfc3fb8049010e 0x1c545d040878162)))) (q (q (q (w 0x2c602481f51236 0xb441678a451b7d 0x7d43fb8beb0a62 0x87439f80a3127e) (w 0x2c43f98e250ffe 0x18c3de413f8092 0x4fc0228ca3059e 0x389439f80a3127e)) (q (w 0x1ffc05887f3043a 0x3294031c04903ea 0x4fe3fb81f50092 0x156c09f8d8b09e5) (w 0x2e8209fc08700c6 0x1240fa84f31236 0x4fc04380630ab6 0x11c5cf80f2810f))) (q (q (w 0x21c5d080830176 0x7d43fb8063027e 0x33343d040638092 0x150c3e8892c810f) (w 0x7fc3f985750a8e 0x1240fa87f70402 0x7d404380630ebe 0x113c2f0408789b2)) (q (w 0xef45408bc681e7 0x86c3f9804903ea 0x18c3af80870ffe 0x18e7d38b5a8093) (w 0x17342ba8d571005 0x1fe411d87f709b2 0x4fe02489e8810f 0x50626c82251999))))))))) (q (q (q (q (q (q (q (q (w 0x15b20a1c5830ad9 0x13640a1414589b2 0x2d720a1c7f713ee 0x14d42cc87fd1ab6) (w 0x1d7c0a183fd028a 0x27dc02487f71a02 0x5043d08087174e 0x51e2de8f708287)) (q (w 0x172c40287650285 0x2fa0a1c9f70ff2 0x13542b681ad8a6a 0x21c5d341af8ab2) (w 0x1e8402488d90367 0x1ab20ddc7f10282 0x234667823b1dc2 0x2ab40e987bd0e7e))) (q (q (w 0x11b428581570306 0x1e8402487f707fa 0x155c29a84730282 0x6cc3d041cb8286) (w 0x34043da41b38282 0x72c24d81b303aa 0x1fdc0dd87fd0aae 0x1fe40a087a10092)) (q (w 0x201447a8d348367 0x1fdc2e685cb1006 0x15d20ddc2370ff2 0x6ec09f41cb89ae) (w 0x2eac0d988b10d6e 0x136462e413f8fe2 0x6b60a18559035a 0x23d45a78d8b1ee1)))) (q (q (q (w 0x2bd440141b3847a 0x17342278543100a 0x136456785750b96 0x6b41fe81b30ebe) (w 0x8f4043873f174e 0x1e843fb8627027e 0x2eac40481430282 0x1d240a2413f8ff2)) (q (w 0x4fe09f880b0a92 0x26e42e688a51005 0x4fc26c85730ff2 0x357440241ad8286) (w 0x4fc3fb81b90b96 0x3e820d9c7f9035a 0x172c45888050d6e 0x1243fb87b51ca2))) (q (q (w 0x1fe40d98ad50f42 0x4fc0a084d9140a 0x8f43f980870e7e 0xea20d9c1ad046e) (w 0x1ed472886550b32 0x1e8402487f9035e 0x21c39f813f0282 0x6b411e87f3046e)) (q (w 0xef2043c1430366 0x146c7ac41418726 0x172c41e41ad9d0e 0x6ce5608836835f) (w 0x20343c28215102d 0x1e2410687668373 0x188471f41bb904a 0x12f458f41f98e46))))) (q (q (q (q (w 0xdf45ec43b788ae 0x20cc40e81650f02 0x3e5a239c8810f2a 0x31c443d44858cf6) (w 0x1526461861a89e7 0x153675c8867104e 0xc1a2a4c32d0a91 0x211a2b6c3091bf2)) (q (w 0x178600580111ed2 0x22965cb8c7f1305 0x3102461c0151d85 0x2cd440b49b98e2a) (w 0x381446887c493d3 0x1f6a522c56118de 0x7d455b81f11f66 0x4945ef4a6d8ac2))) (q (q (w 0x2a6610d8bb094ef 0x207c54c8d271059 0x2b0677287ae9533 0x7ba567ca771a51) (w 0x2f12332c09b0cca 0x84c75d4ad58ac2 0x84c3a04b359bae 0x24644dc4b478f0a)) (q (w 0x1d4c108879896a3 0x2d76745814e96b7 0x74a30fc61f1759 0x1b5c04a80c91266) (w 0x1b344a58b990c9a 0x3312064c101020e 0x111c21480c908f6 0x1fd43dd88011ce2)))) (q (q (q (w 0xff427787f70092 0x1862064c5bb1aca 0x113c6c1847b8bd6 0x1be436e88c1093e) (w 0x20244a180c90dea 0x15946b283fd0b32 0x33f2064c7f11c1a 0x10ac2dc880b05f2)) (q (w 0xb5416b890d0d6e 0x2ab45fa86771162 0x90c39f8ba70fe6 0x12440088f509ca) (w 0x4040e687b50fee 0x5742ab8d6507fa 0x1ffc3f880870f06 0x16f439640c98192))) (q (q (w 0x16ec2cd83e50fc6 0x181c2bc8c0f0526 0x3241f383eb1006 0x3266b283fd0fee) (w 0xbe64048d550c31 0xdc40e280d305e9 0x29c62487da85eb 0x38c45f5442b814a)) (q (w 0xae224fc0a319e6 0x297a15cc1191d1e 0x2f2a3f1c22716ba 0x1f8c08b82d10b32) (w 0x89c05186250572 0x28d46d242b98c7a 0xb4413a8bea8fc7 0xa323fac1e10b86)))))) (q (q (q (q (q (w 0x24ce37186fb1a56 0x1ac46028abb06bd 0x317c17089330d42 0x1e0a499c13107fa) (w 0x3a9c52087ff163e 0xa6c49987f1146b 0x73416882cf04d6 0x1584098855b0abe)) (q (w 0x8a4116822303ea 0x2774769493383c2 0x7842ad855f1266 0x33623fac5990fea) (w 0x15843fa89338b32 0x2bea3fac55b0452 0x29063fa81311f56 0x2aee2cf855309c5))) (q (q (w 0x290239bc4490e6d 0x17b43cf4a419576 0x17462e888669577 0x1fe443483871021) (w 0x2d7622b85cb0f16 0x20725b4cb691d05 0x22a43ca8805070e 0x15145b4845716ba)) (q (w 0x26645208fa9039a 0x4c41fe87f50ab6 0x1c542a9855f0ac2 0x3d321c3c7f51482) (w 0x1fd41c3891b0b3a 0x22bc51888229483 0x29025aec80b0ef6 0x1fd41c3891b195e)))) (q (q (q (w 0x170c31c43878abe 0x363a1c3c3870abe 0x18e63ff881701fa 0x16f43fac59d1851) (w 0x290640885cb103a 0x374477a893f17e5 0x215459981b30146 0x40c085840e96d3)) (q (w 0x248c3738d8f09e2 0x2da444c86b708ae 0xb844a38799114e 0x12ec25a89430fd2) (w 0xe1c2b08ae9097a 0x13c622b85cb0ab6 0x13c441b84bd15d1 0x16746e344f1870e))) (q (q (w 0x22345ccc5bd16d3 0x1cb431a857e974b 0x46413e83e9160e 0x158431e8b2d068a) (w 0x156c2788ba48c6b 0x157c0a344f18b96 0x18d42cc84f0965b 0x13c62b08e190646)) (q (w 0x14645cccb991a5d 0x1fba278c55b09e2 0x13c421685bd0b3a 0x16f42ce8eb689e3) (w 0x157c2788e87174b 0x196632c8f0489e3 0x19645d3c59910cd 0x1fe4434898506fe))))) (q (q (q (q (w 0x13c442d885d104e 0xe1c2ad855f0c6a 0x2ba2278c5611c32 0x1db431ac5191266) (w 0x13c43bd876f0ed2 0x158470c855f0ab6 0xa5c75a44f19482 0x29062e587750b7a)) (q (w 0x18f43fb8ec91311 0x3a84151857e9757 0x30cc5d6c2d10596 0x2ed61a28bb184fa) (w 0x15845da829706a9 0x16645208bc1870e 0xd742ed4a418abe 0x16ac35f8735075e))) (q (q (w 0xf4c48486ff0dea 0x12f422b8e7114a2 0x2f042e1835087a7 0xd462788a410ed2) (w 0x1af437d8e71174d 0x261441e829f1eaa 0x21741cb83990b16 0x7944bf44f1904e)) (q (w 0xa7c2788b3906e6 0x157c1c3855b1b56 0x16641aa44f1935a 0x162e48e8387052e) (w 0xa5c2c5829f1b49 0x318c47b435186a2 0xddc1cc83970ef6 0x166466c8779187a)))) (q (q (q (w 0x156c3b78387103e 0xe662b087670abe 0x1dea2c5c51915d1 0x1dac3b6876f0c6a) (w 0x18d62cf8d9a8b57 0x1f9c0ab8ba30ead 0x18d466c841106e2 0x1dac3b684570ede)) (q (w 0x207c3b485ab0732 0x157c2b0855b070e 0x2b3450285ee8823 0x1be41f68d7b1182) (w 0x24244a280f1018a 0x1de45358a510ace 0x1dc43ad881f19b2 0x1dbc28d876b08ae))) (q (q (w 0x10441cd87570c6a 0x1da43b683990b56 0xe1c2af855b0ac2 0x1b74240439986a2) (w 0x115c2b389090dea 0x89c24f82b88737 0x3ae42ce84f08573 0x9fc6254411870e)) (q (w 0x1206003800b0012 0x313c58580d30295 0x12c0f281e103ce 0x354414f8de7059e) (w 0x18f42bf8481160e 0x51c2b0859d184e 0x1f1224fc55f0b3a 0x127c1cc44f18a0a))))))) (q (q (q (q (q (q (w 0xd7c59e439986a2 0x127e186869d121a 0x5c3ed821d0f89 0x9fc164893f0a0b) (w 0x42c0818a488b57 0x1b8c38784a51d7e 0x1ac43578415087e 0xb8422b83651e12)) (q (w 0x42e69a8e868207 0x172c08144158abe 0x205c3ff84f30207 0x12963ec884510ba) (w 0xd8c170837d0fe5 0x1fec377865706ca 0x34d43ca44f382ca 0x1fd22f7c78b0b96))) (q (q (w 0x17bc2798b3d0546 0x129414d8e1908ae 0x309c2af85850536 0x10541c383510ab6) (w 0x158409b83991c32 0x784167821f0bdf 0x106020814a8c6b 0x79c1688275107d)) (q (w 0x34bc25e8e3e8ddf 0x54c01682988eaf 0x4dc1a882b90c6a 0x2de44e687c0805b) (w 0x55c03680d10332 0x89c0518a5f029e 0x54a15cc29b0abe 0x4dc1a886350532)))) (q (q (q (w 0x2eaa3adc6ef193e 0x95c3e0865313ce 0x3440cc8b790d5e 0x297c15c814f00da) (w 0x327c3ad82270146 0xe641c3855f005a 0x1bbc09b8351184e 0x92c1e08102805b)) (q (w 0x40a068c7c10f9e 0x13cc1e2878b0efe 0x2942081c4571e12 0x129408181b918d6) (w 0x55c03680d102ea 0x52a036c29b08ae 0x24fc07480a30532 0x31ac1cd4103843e))) (q (q (w 0x92e40888170372 0x96a14cc0a314bd 0x3a842f78d2d0206 0x1b431a81e90592) (w 0x38641c3855f0b0a 0x1bbc20a85610732 0x309c01684d90966 0x327c09b83510ab6)) (q (w 0x1b605382d2805b 0x13a2081c02d059d 0xae624984070b32 0x26ec15c804b02a5) (w 0x28c0f081e7179e 0xd44016806d0206 0x40e2b0855b026e 0x34bc1958f4b0dc9))))) (q (q (q (q (w 0x20b442387ff051a 0x2172169c3fd1c42 0x15845d8435199ba 0x15fc75043998b3a) (w 0xe6e16582d10556 0x1b841e0c5130bcd 0x115c2c580fd0eaa 0x1d2c3a9873f0e86)) (q (w 0x28141fe87370892 0xf4c1e08662878b 0x219c408845701fa 0x209c3b487f90822) (w 0xf1442d87cd1076 0x16144998599140a 0x156c0818e210abe 0xe1c1cc856107fa))) (q (q (w 0xb4c35186388783 0x20b4195828d0dca 0x24cc3b783fd0ffe 0xe1c081855f0782) (w 0xb4e2b083990ab6 0x5d45bc80d10fad 0x7a4696815702f2 0x15841fe855f0442)) (q (w 0x34605182cf0536 0x1b8c37d85670519 0x92e125881483d3 0xa344cc85b90359) (w 0x301435086e303d2 0xff466c8a050496 0x28d412543c19532 0x157c0e68cd90782)))) (q (q (q (w 0x28c168826b07fa 0x3744068855b1532 0xe1c2b0810305a6 0x39dc6d240d18b0a) (w 0x28c167859901a2 0x2392068c2d31e62 0x2dc05c808b07be 0x2c42125c2d1057e)) (q (w 0x40c05180d103be 0x392444840d185a6 0xb4e1cc80d083bf 0x1674619438795a6) (w 0xf062ce8da48733 0xb421e2cb171ab9 0x172c31943d384ea 0x314c12543df930e))) (q (q (w 0x28c6e88ef5059e 0xbc50488388497 0x10462cc8e3e880f 0x23c220ac4d715d5) (w 0x4bc685449383ea 0x65429a8920894b 0x13a67b487da832b 0x1284279c9370c41)) (q (w 0x17be2b98c1e8bcf 0x18ce45c816d0dd1 0x70a31ac57311d9 0x22ba032c06500de) (w 0xbc406406f8682 0x22ec41b41c3880e 0x1e8c1018760880f 0x7d40328f3e8dd3)))))) (q (q (q (q (q (w 0xcec7e0831a80cb 0x87c7e4431b8646 0x1cde0358e5a8ddf 0x1ba3adca5d1865) (w 0x1dae30d86210bda 0x30ca3b8c0fd1f95 0x246c3bfc3bf196a 0x39bc16847e78446)) (q (w 0x390435b88b1108b 0xb6c135837106ee 0x4f245dca9d1456 0x2396214813b1c3e) (w 0x23c611a8a5d1371 0x2c0246ec0ed11b9 0x172c41d49378c06 0x261e38a875a928b))) (q (q (w 0x303224cc4990eb5 0x16f41cc475b9336 0x21364a2884d135b 0x34f41f284951765) (w 0x18342bc859b0b76 0x26e636e839e928b 0x213442485cd1075 0x21260c783209077)) (q (w 0x286a426cd91198d 0x2a1c56f46858d0a 0x28261be8cd6939b 0x286e20c8a4b0a15) (w 0x28d633e8e2703a9 0x2c5c7bb819104a9 0x20b2520c27b1eb6 0x2a2524c893039e)))) (q (q (q (w 0x107413f83bd047e 0x2e2416582cf058a 0x99c4cd82a31ae2 0x74a4cdc1310abe) (w 0x29fa528c09502d6 0x9dc0044a5f8ab2 0x2a1e2d6856284ef 0x9de6a382771099)) (q (w 0x80418d80f108bd 0x16b43ae825519be 0x25ec68e83cf0936 0x1ad43e28d850bd2) (w 0x6140be81571b4e 0xbac09881790302 0xddc1cb82770c16 0x292a13bcd5f1cce))) (q (q (w 0xc6e3068a7d0b36 0xf92340c1f50d01 0x2341c0497b88c6 0xa8c5d682cf04d6) (w 0x292e1338e348703 0x1e9251bca3703a1 0x28f43b1874303fe 0x1e9c6f98766947b)) (q (w 0x20c42e68de294fb 0x2b3600a85e09063 0x211c412821d0e89 0x2fcc1568cfa95bf) (w 0xb3c49f82731ea2 0x99c2d6863d05a2 0x27b421981c095d7 0x952219c267074a))))) (q (q (q (q (w 0xaac05381e505de 0x2e2177c9dd12c2 0x2e602280a3044e 0x1a162d6863d0d09) (w 0xbac6b48b910aed 0x2c0655c85ad1d2e 0x20ec28b85151519 0x224c53f8754951b)) (q (w 0x1ee4795820303fe 0x3b743104a7f90ae 0x1e02588c615026e 0x8845aa4b79841a) (w 0x5f42bc8eac96ab 0xd4c5a28e970aaa 0x31843964353823a 0xa5c75b4b8986e2))) (q (q (w 0xa8c2d18da49747 0x227445089b7177e 0x17342af82d313a2 0x15841fe85cb097a) (w 0x22845d28e3e8547 0x17342b083fd097a 0x35ca5d5c4e3174f 0x168c5d58bad8b7a)) (q (w 0x3c72151c2a3174e 0x2e96697855b174a 0x156c5d3cb991e39 0xb4c78e42a38546) (w 0x2ece2cc8f989757 0xb84601837f1c0d 0x324c5df88110536 0x1fe44348d3b136e)))) (q (q (q (w 0xb4c4e8856107fa 0x12f40304bbf8abe 0xff42ad82a310ba 0x42c43f40618ac2) (w 0x71a151c85b0b9a 0x5dc4f78073083e 0x1fc54380a5043e 0xe5c71940738542)) (q (w 0x1fe2d6863d1b12 0x2cf45a28aef1ac1 0x18ac1bb837f0bd6 0x1cac37a86e70c62) (w 0xa8628c85110dee 0x38e415089330acd 0x14642b285ad0a22 0x107e78088708543))) (q (q (w 0x1f743d880510f25 0x20ec44588a3112a 0x155c2cc8f1c8fbb 0xee41628dc6912b) (w 0x22c435b8343090a 0x12162ab8f1d0b3a 0x1ffc6e38f851335 0xc8c3c08f9701b6)) (q (w 0x205c2af87af1c32 0x157478e859d0f22 0x1adc24285571a5e 0x205c0ae8aad1162) (w 0x21742af87af0f22 0xbdc3a688950aae 0x33aa06dc5570abe 0x12162ae863d176a)))))))) (q (q (q (q (q (q (q (w 0x1c0244acc8501b5 0x1cfc28880f106fa 0x10e43a78a69126a 0x1d0439d815d0b9a) (w 0x225425e8d170892 0x157c17b855d1c32 0x39c239dc0db0aae 0x195437d8ecb011e)) (q (w 0x4c441380cf09da 0x42408381010ff2 0x157470c863d01e2 0x13bc74187cd10be) (w 0x157c610878b1022 0xddc1b0408f9076 0x17ac230863b0ba6 0x16141f786190002))) (q (q (w 0x1a0c36c86cf01aa 0x39c4289852307ae 0x24c437a84a11a56 0x19e4458890d1182) (w 0x23c0e889350cee 0x155c17b844b089a 0x20442778e8310be 0x1d1c2af8c210f16)) (q (w 0x36c39d8867097a 0x23e41d855d1c32 0x16644ec40cf9f3a 0x23c2e585cd0b46) (w 0x574432408f819e 0x36e29483c2819f 0x2fba080c23f1661 0x8e21e1cc9313aa)))) (q (q (q (w 0x34ea149c3470526 0x2ba2226c9d10786 0x14642b0887100c2 0x21fc69d85b906da) (w 0x2dcc24c8f648a47 0x1f743d8816d086e 0x16e41b685190a46 0x34ec226881b05c2)) (q (w 0x148e2b2887f1006 0x2d2c341c08d13b9 0x100e30684028e77 0x8dc3398295029d) (w 0x233a14ac0e909ae 0x155c27247b18a3e 0x1f764648e7089cb 0xcac07b82010a75))) (q (q (w 0x10f474284a290cb 0x225608488718872 0x34923c0cc750f01 0x8846fe48a384fa) (w 0x233e0fa8c6e9193 0x24ce72088b31695 0x15c249ac70d1805 0x15642b985591a9a)) (q (w 0x27663e481d09337 0x191a25bc83b096d 0x20ec00146479076 0x192e41d864a8007) (w 0x1b02326c83b0c99 0x20ec1eb46c19076 0x1b1641d86c487af 0x1b324a5c83b1295))))) (q (q (q (q (w 0x20ec32046cd9076 0x191641d86448c83 0x358a2fac83b0be9 0x20ec6f64aad9076) (w 0x2bbe41d8df095d3 0x1a52028c83b00a1 0x20ec70546959076 0x5ce41d81729663)) (q (w 0x120a0b7c83b02dd 0x20ec15d44839076 0x1f4e41d87d28577 0xb9204cc83b0131) (w 0x20ec6ea42e59076 0x16d641d85b496e7 0x23925dac83b1bc9 0x9dc50c483b9076))) (q (q (w 0x23960988bc684ef 0x2daa5e0c13117a1 0x7340df4b6b839a 0x11963048464837f) (w 0x105a117c55b045d 0x2dac56044178ab6 0x2dae2b28e389583 0x32ca468c56111a1)) (q (w 0x4c44964bc5848e 0xf661ec83e2925b 0x160a1f1c6071c5d 0x80c5f845838ab2) (w 0x228e30588a2978f 0x15da2cac55d0b29 0x2b5456045b18b62 0xa36146886c95ab)))) (q (q (q (w 0x7a2436c13115f5 0x4c466841e98936 0x183c1408b2a95f7 0x4244fd8a8a9797) (w 0x2f3629489a293f7 0x12346ee8a53029d 0x3ac4453414f890e 0x22a44028833103a)) (q (w 0x75436e843a890f 0x3e44578adb073e 0x954174869694a7 0x235431e8239132e) (w 0x16144bb42398692 0x168c6b842e986da 0x294c3bd49778556 0x20e4104886910f2))) (q (q (w 0x339c48949978262 0x10b2529c113023a 0x294c6d087ef1a7e 0x1ee44cb836d04fa) (w 0xba403788930abe 0x1c8a4cbc5570aba 0x2f6c757858d146a 0x34542cd8dd11b2a)) (q (w 0x21e4084806f0c7a 0x157c3dc82090aba 0x202c19685571126 0x294e17488af132e) (w 0x8fc1de8fbb19d1 0x224c24c8d151db2 0x9ac33e884497a3 0xcc431089c50e46)))))) (q (q (q (q (q (w 0x20e45e8877b0406 0x157c3dc887914a6 0xba403788af1126 0x265c40585570aba) (w 0x20e47448eaa80df 0x82468487550ef6 0xdb2103c2070406 0xcc441d406f80de)) (q (w 0x1906320894a85d3 0x156453f8b290ef5 0x81c449484583ea 0xc72103c7b9108a) (w 0x9dc175860b0b26 0x6146408352908b 0xaf42bb8b451b12 0xd1462387ef054e))) (q (q (w 0x1dec13b88450692 0x73442b82010fbe 0x4c441c82eb0c16 0x22c434181d2854f) (w 0x2d041bb83af0d6e 0xc8c09888390fde 0xc840ab8555051e 0x9ec48943539046)) (q (w 0xd4c3dc8b91030e 0x208c190855505d6 0x27bc046869286a7 0x21341bb836902ae) (w 0xaac1b78b8504ee 0x182c0988857039a 0x10b4191882305d6 0x2e44429835286d3)))) (q (q (q (w 0x331c21683690f72 0x2d021a9c82305d6 0x29e42f44369858a 0x25bc4ee857719b6) (w 0x1a5c0338677110e 0x3db40ab891303a2 0x35dc07885931432 0xbac3058d47063a)) (q (w 0x221c66d8a788b27 0x9ec2d6859517ce 0x1b9c2aa83e910f2 0x117c35b80f101f2) (w 0x28641bb8157075e 0x1dec14f836906de 0xd4c1a483470fde 0x182c1ad85930646))) (q (q (w 0x21a4098883905d6 0x78c62782788b27 0x182c591831d1602 0x1bc2d68e9705d6) (w 0x78c756855484f3 0x313c1b4818b030e 0x3a5c13c83531b26 0xbac1ad85ad00de)) (q (w 0x12ba0f1c5930f72 0xe452c8e970c46 0x62c0c389131d5a 0x1ee430585550642) (w 0x1fbc1b481e30b26 0xe61ad8353068e 0x244c1cb818b1ca5 0x4c409181291726))))) (q (q (q (q (w 0x212401c41e385d6 0xd4c1a387ef03c6 0xe62c987b906b6 0x351c4898b910859) (w 0x164c3dc80391572 0x86c449403985d6 0x464729877b1776 0xdd41908f1b00d2)) (q (w 0x4c441c82eb10ae 0x1a601c82a70f72 0x4a43bd8c671125 0x244c10682150076) (w 0x5e40c581870f36 0xe415387b900d2 0x2b6201cc1311072 0x8ac47a4069865a))) (q (q (w 0x16f40198d1883c7 0x9e414b8e3284f3 0xcc0188d6f1656 0x15642ab863d000e) (w 0x9e61e98f8a8067 0xcc153c27b05a1 0xcc2ac839a8067 0xec168431d8502)) (q (w 0xa0618e80330502 0x274401d431d9a76 0x9ec18e8c9311a6 0x142ab80330502) (w 0x147858c928067 0x23643cb403b8066 0x1ccc397867d1182 0x17b46d8862d1a02)))) (q (q (q (w 0x169c206842f1dae 0x16e41b68d231302 0x18143088c550536 0x1c00281311656) (w 0x23413d80330016 0xec69a80a70142 0xee01986870062 0x3082140c0330d0d)) (q (w 0x270218ec9950b9a 0xd1e1d783610646 0x1adc1a385b90385 0x74c33b88b1121a) (w 0x169c4c08131063a 0x243435b834686a7 0xd1e0e986771162 0x12342dc83a50391))) (q (q (w 0xd1c0ab887508ee 0x3b5c1a98535085e 0x34fc04489810b4e 0x348c002803b0b76) (w 0x2f2c13d8b2b0c22 0x29c14080070062 0x4c4019808d0142 0x3de46db8008800b)) (q (w 0x9ec16880050556 0xc62f580f2800b 0xee1af805b06c1 0x159a02dcbd90761) (w 0x1b7437d84a11af2 0x16d2079c6b70d7a 0x4f406084a3003e 0x1a8433486550dc6))))))) (q (q (q (q (q (w 0x5ca0e4c0f7153a 0x15409e80c10036 0x6c28b84828183 0x4f409d856707fe) (w 0x15435086690df6 0x80c5b2830914ce 0x5ac41d428181ee 0x74447385670036)) (q (w 0x19a432a86fb027a 0x188200dc0f70406 0x6e265801b0e42 0xf61ff80af0079) (w 0x2be3a782190ee5 0xc2643383310ed1 0x2bc13a891b1bad 0x38846e587470b9a))) (q (q (w 0x86409b856503ea 0x20947988f8a868f 0x28c10d8e451a46 0xd86147845c86a7) (w 0xd4c1b0891b1865 0x7ba1a9c34703ea 0x92c1df8c991746 0x1e243c387930f2a)) (q (w 0x7d42e585cd06a6 0x28c10d820f026e 0xd341ab424b868e 0x4c415f83bf051e) (w 0xd1c12588270146 0x92e10d813703ea 0x92c79682190e8d 0xafe2cc8eb2851f)))) (q (q (q (w 0x4c414785cd015e 0x7d41258f2d1c42 0x3ef2057c1370aca 0x329c4c08af90b3a) (w 0x9d4676424b85a2 0x2b04125898115f2 0x159405788ed16da 0x1dca057c203026e)) (q (w 0x12643b485cd057e 0x92e09880af03ea 0x372c38a8b4f1669 0xf8a125c1f50496) (w 0x7b408183010592 0x24fc088817518de 0x15aa147c017185e 0xafe2de86ef0abe))) (q (q (w 0x1d3c15f8c9f051d 0x320c2e585cd0ea2 0x207c2f98c1f03ea 0xa3e2b2824b015e) (w 0x30b40f6817504b5 0x17cc2bc82d3057e 0x3a8a1a3c1f5183e 0x19d45834353985a)) (q (w 0x158408183010b56 0xafc4ce83530c7a 0xd1c2f98c1f03ea 0x44415f87c48207) (w 0x348c7228103022e 0x307c2f9828f043a 0x2bc2b2824b103e 0x340c7988c328207))))) (q (q (q (q (w 0x32aa08bc1030146 0x3c347b4428f8142 0x40c14786a503ea 0x40c0fa8fa7022e) (w 0xafe2b280af103e 0xc0640682090f45 0xd1e3dc82091071 0x3e9c1b0c07b1ed1)) (q (w 0x1a9477b81f5016e 0xda62b28c1f051e 0x27b21d8cd4f1dbd 0x44c49e80d9170a) (w 0x5547a9848f0b72 0x324460f415581d6 0xf4e0fa8ef70aca 0xf4c0508155051d))) (q (q (w 0x1a9477b8045052e 0x5560fa8565183e 0xa3c08f83610165 0x55426888c3029a) (w 0x3bdc0228c1d01d6 0x7d42b28c1f0d4a 0xda400a87d08167 0x1a940228c1d0166)) (q (w 0x15940fa8c1f1dee 0xab413982568167 0x53616782d1127e 0x55612b860715f9) (w 0x1d9c3d3802d03e5 0xb607880fd0212 0xa3e37e81af04ad 0x244c78289f51085)))) (q (q (w 0x213c2cc85b910aa 0x1c341b285cb02ae 0x1f3c170869d121a 0x16e437d8d2a86c3) (w 0x87c3ed884f0b32 0x295c2e586b103ea 0x1d9c1b281f118ce 0x42407e81570f4e)) (w 0xd8418680f1005a 0x1f3c170829b04d6 0x2d84ae 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(2,129207717257351),(4,11544100999),(7,11544101003),(9,11544101011),(11,657604719695413264),(13,2454419179369517882660587839938585),(20,8486502173637977514081),(22,2576038269587748700030730979254229796477427767),(23,1135009371148263485),(24,1108009760999751763),(25,123710024900743),(26,74357129242571347149774963),(27,135801901146166),(28,1135009922716500082),(29,1414163272303001611),(30,145138823274502),(32,55616823422429918951276679),(33,65289410570967669760229511),(36,12214255649),(37,92368641532038),(38,7379454322192350847116),(40,309515236545769524621889232925),(41,567608602161276519391595796357003050434577),(45,284745856294081232413839851546),(47,2332739577330310856690096788619295),(48,122607761612889),(49,480377561656052380061754597490),(50,554663636010172039685301428257),(52,7626953570371634206016490975977494),(54,127005002817671),(55,138553432170620),(56,8080642278820653785222),(57,4746638511797748732707582929625202),(60,12618117929805699014681),(63,4523517142111253088184276723220594),(67,123707273224246),(71,1004423125910388880),(76,23575307942155871548686342),(87,6509830169),(88,869294793908731937),(89,8670834498691280936993),(90,539800194699025152093338149009),(92,92919404109969),(94,1108009763550158962),(95,121510666362994),(96,214036185039945389884543622185169514101459907418177551),(100,4766908530817115286564888622915607),(102,916177787583101432530488442964),(103,217903743965654840185186394134),(104,1040454121684197491),(106,2072806),(109,309521584070576445756839034909),(112,999917325514956935),(118,842260001467932702),(121,6511203194343999572902320936321046),(128,136902150922385),(129,9664471073),(133,15503933530),(134,4990042282019808936601927029932147),(135,118477903405421912725274630),(139,1058472916696178721),(147,64986920965243517267132554),(152,1581239),(153,963870386017198219),(159,1013412182954844214),(160,106115422748829),(161,1013409982253522998),(162,1013431976714485814),(163,15772369064),(164,66498926889056840163991697),(166,71031550000255822057382030),(167,527426234951974958342899630214),(170,571984519915842805900187320434),(176,9150621011629736468569),(177,1008889883777048600),(183,14942272559708702466054),(184,2434136759790973803798492227059736),(185,222846737750257574251306500102),(202,68010268694087151379529883),(203,1392655),(205,4462669911486872350414054800588938),(207,114852565094406978030247963),(208,1013429227599626264),(212,15704998057),(214,1053962170041901149),(215,1597547),(217,9150593972439249518625),(218,11611136139),(219,4766915968430546500521529831440523),(220,8265006138415385100321),(221,878307490923741217),(223,981886983817388059),(225,1135012671697158205),(228,1003653327783565184292127319654322263709417497),(229,1013430876867133593),(231,139102583791803),(235,215426352729881618392866275342),(236,846825948315481241548315213846),(237,8634085138928023609435),(239,9298276029017134923869),(241,1013430325702025369),(244,71284395073505132211378290059744043040),(252,1945691394170093624),(259,1135025314201567265),(279,123705729695889),(284,75263860505262524158369945),(291,14429937823),(292,864778000343892001),(293,106112536551457),(295,32040223802813787805122570),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(304,549957784193497929607120731413282958934050),(305,873791246241448070),(306,873793445264703622),(308,27808651527870649867649046),(311,1324114368224616454),(315,842273747042017394),(316,129208120000654),(320,16617317566374688207582504735411003417),(321,1035927981128999046),(326,6937138747480824195424324179132471),(327,1053936330847895686),(329,136901748514985),(330,68010010214469245141696659),(332,716157013416132753),(334,1342130966025822218),(336,4746655842957007361353084870336603),(337,1785946),(338,846779545893945483),(339,12282085511),(344,41210814433556603670356409465697288326),(348,1040454673789272213),(349,29233222134314316329594321042099601097795785900042),(351,8671010151720326799393),(352,878307490922766367),(353,616562149832678343966486429841),(355,74054823978158555487510682),(358,11140423695),(361,127008559587443),(364,30225064172449968842620944),(367,11585073224685896048666),(370,143617366974359995321851920390),(371,11289920813158069854226),(372,25577627984503713000079161318581366893230698872838),(373,102816619585650),(374,100617327632498),(375,71032620024017481192521842),(376,102266796662930),(377,102266796662899),(378,544750443698991235197847158899),(379,1008893188419747873),(380,113648177448559561736388662),(383,14020088496554242416693),(384,7084387480703087362081),(388,1116976275706552375),(391,1376398),(392,864778000074915873),(393,127008761364663),(394,1917097),(395,9298167939323516395550),(396,128655344197804),(397,571995401502796124848812802183),(398,1035930179481075739),(400,842273745968218226),(403,123617129618052973334986786),(404,11806208971389213605905),(407,126453636219014),(409,11806208973589042167833),(415,123708011643025),(416,9298167937122211668057),(417,15503655095),(419,9298023791147810037793),(422,136902151184556),(424,1008923974476439630),(425,4503170349348655976491721879011392),(435,68010157901031067291451425),(436,864777999672418337),(437,2765597323873975779425530883518521873627602970),(438,16913318012),(448,2620652018790954412792411889874485946645471254),(451,127005875232883),(455,1000293334364073784938147889181),(458,1013393482733314071),(460,1892524),(461,8523400182431011356787),(463,1855549572769128473),(465,869287097797959825),(468,15791448857819310727199),(472,129206173663400),(474,12987070831177367224352),(475,299616249703454172812820086813),(480,15503556779),(481,8670987648018593267827),(482,15772123323),(483,2028471242300489109506482273075206),(484,194620672491619),(491,1805998431794724936),(492,1121522766153703624),(494,864778000343957537),(495,1135035759427330109),(497,8671010163816297185394),(500,127005875388566),(503,12027736546106405347334),(505,69823546725023105737212018),(506,117661167575174),(507,126457260597382),(508,1269899),(510,14362787926),(512,986406526230118514),(513,1040453574143320214),(514,896308694488260742),(515,5801383230797404846343258486087702),(516,547231159739103878495264227476),(517,86747548518508491603918870),(518,16644882552),(519,2028466290842674116885172300431366),(520,15705366648),(521,710612342524821478048868286486),(522,9076811512392851906713),(523,1013432524591038578),(527,8486511197880870289497),(528,15772467324),(529,8634076146023963771018),(533,8265006123571307733025),(534,16913350780),(537,5111674833571630244241344797294740),(538,56826413324833400894414988),(539,3394610780561505247258),(541,12617969311018599497743),(550,1035947773613490291),(558,106115221397649),(559,19647258430245742634549270),(560,12470512453668838203410),(562,968391028141899890),(563,9076798001594171072659),(564,74357276834540539056701554),(566,120410953375858),(568,118211661160562),(569,38884340917427581238689006064270499872),(570,15503966322),(572,981901281160478835),(573,206724628684888),(576,127004868599943),(578,571995703844800877012016373875),(579,6490995069910369124448569723273248),(580,37783396411920545545977885),(584,138555110105305),(585,123709823868961),(587,121506505072786),(588,12953297049),(590,3579439765654531617179110517549393493321203744),(591,579412155650027063224675123222),(594,9076766460451847463027),(595,1108007568621101251),(596,972895731106496662),(598,9150287688076464742427),(603,14942407690241203429452),(617,1139534415212855456),(620,14564114486),(623,9187491980682326179997),(624,1013429226861772953),(625,2040042),(626,1013430325701976209),(628,67706930159792552986853409),(629,74961702850856956909060248),(630,8681480432176133911903036615426074),(632,58034195383254618657792033),(633,188574365057080),(636,1099002568859426930),(638,103916399558813),(642,67706930105748257946779681),(648,15503646784),(657,569519823729318576528397443151),(659,9150593984536695742522),(664,6383294111765815763079),(665,139103322202307),(667,1139532216458084546),(668,66196547657538609962229900),(669,309519768837001462063827255318),(672,8043645194136902647841),(674,869282699684290705),(676,4464634519132641353760),(677,1139532215182966941),(678,74960485185550222390427680),(679,1135043453391888462),(680,37783396492986988307562525),(681,1925288),(682,842273746773524594),(692,1013432523248959567),(693,15503933612),(694,93702598165047054264844328),(699,15705358563),(700,129208120270962),(701,74962403881174953736159346),(702,309521584070553915114050027549),(703,15705333875),(705,69823768112991732306780275),(709,37783175050993312446734415),(722,309521584070553912365539541018),(723,15436562490),(728,15436898486),(729,8043645194137707954209),(739,8191178615430451536019),(743,222108463185998),(744,5111781285532056648456095901614112),(748,13651694059681800183858),(750,36574286124867380379582496),(751,124808731189362),(752,8265019652512937033761),(753,9003029044094077157490),(754,1108019662846050418),(755,4464508430439179288598),(756,1108009767241400434),(759,67103352846830861712228385),(760,52177188911502288994206703165536436283),(761,1008911880117420065),(762,930968390707639544807938424904),(763,999919524538212491),(764,1288072926284996634),(765,136355885252723),(767,16712130674),(771,16577781874),(772,16577650802),(773,16577388658),(777,9150697576126098096243),(783,626464763342010796788405190689),(788,849264650346164774728439889952),(793,27506087995559712257204246),(794,67103352846830861712293921),(795,9150638961153368858711),(796,6288101630491383426676629151612953),(800,247613398103517339262421909510),(801,13651153631026661179442),(802,1769933346462318598),(803,1787947744971800582),(804,14315123789751604543522),(805,1823976541990764550),(806,1841990940500246534),(807,15089887040847405711394),(808,8302025737250526142609),(809,3449143),(810,3514655),(811,3547451),(812,2535600816705977789725482202652727),(813,3285257),(814,70730462486697256642904178),(816,3350805),(817,41875712444584986988392238206501191712),(818,999887088877969547),(820,3514649),(821,3547417),(822,11409694859),(823,3416349),(825,65289927079803932852248712),(826,1058472920991457394),(829,9150593972441799458873),(830,3547423),(831,14499591230488700059682),(832,1013428127350145057),(834,9003029044096224927858),(835,14899667058),(836,10884029392041627942946),(842,14351814606019314769930),(843,120409074057355),(845,2892087),(847,16926990841650492131688462),(849,3547447),(852,3350841),(853,3383611),(854,1013429227600052418),(857,14020088512500852293692),(858,711649014735487006),(863,3547457),(864,1787984033285242952),(865,8117346603139205382284),(866,1824012830304206920),(867,1035908187906162790),(868,10469826588),(869,702641815480746012),(870,1837523629186318408),(872,12618009843415447429145),(873,8191340768109532520602),(874,1121502422637977753),(875,3187027),(878,3383639),(880,284755528881373903497283764246),(881,3514711),(883,3383643),(884,6862900447730471485473),(885,859166961513258265664530341919),(886,3514715),(887,999886538988003467),(889,1116972981198831736),(893,3514721),(894,1053922586415644778),(896,571983612040409045366091284506),(899,7084369463005371957271),(900,3247018813573319352342),(901,1035948325248360595),(902,3416435),(903,3449203),(906,106114214789273),(907,3579060201952221806617),(909,1035907084434268175),(910,37783396411922194813419545),(911,287236849089221411937397956634),(914,15436316700),(915,11585118278274758623261),(917,3416445),(918,12013895848),(920,52174531574135881825911143057186021425),(922,3383667),(923,1663115),(924,15503909023),(925,86446866914381592246091807),(926,1013431975707672733),(932,16980386015),(939,1117021365481447511),(941,9150454355355189354648),(942,684627416971264024),(946,129208120254687),(949,931007081019835672894481784888),(952,11437526309087280939033),(955,8043618185727237677083),(959,1053948428160434336),(960,284745856257174233466464870422),(966,8523382168580378509459),(971,931005870987166365753912754266),(974,94907539740198321588387890),(975,4464634531228745654297),(981,11437814554856864014358),(984,1445724205970063389),(986,963870386419859479),(990,819735405792378934),(992,837749804301860922),(994,864771402066083904),(995,231455318540344),(996,157788039479352),(997,86441553801710807428620317),(999,80273610948686),(1001,15052993577442018517068),(1003,981864992377716826),(1005,1008886590141939808),(1006,10588976087196683132960),(1007,864778000343646241),(1009,106114349072544),(1010,1013429227600052344),(1011,1053948428160327837),(1013,209465086214232),(1018,127006076665914),(1021,12765583798204147130397),(1027,9150449853955188408377),(1033,981871590654828571),(1039,1008911879848075288),(1044,9187347830307059146785),(1048,8486367051906468667425),(1050,708156714351824009264122552334),(1053,3122240456195116056904715727660354541403062278),(1055,1401000),(1056,1121520016770490454),(1064,100616723685511),(1065,1022417731398590602),(1074,37783174906860529969782809),(1077,9150296712869919252510),(1078,76171477090079191346675864),(1079,15975398314778928021559),(1080,26599578120805276585287702),(1082,1013430877135978650),(1089,128658297274458),(1095,477879613958434222971333853206),(1098,3247018813574862864415),(1103,127008694329516),(1105,1040432129908039794),(1106,1053965470993203233),(1109,6937198168602709920719459677266008),(1110,777502511240898437642916806682),(1112,3383583),(1113,2629919),(1114,8634085152670979055647),(1115,702645114417717281),(1116,10551947470165694996502),(1117,51511378028583478253358502514576850975),(1118,19647110820264355939172366),(1119,3793263718511453111298992850067481),(1120,3449209),(1121,64987289796530653948436616),(1122,977399330331181209),(1123,26599578134303431016497166),(1124,999886538988011665),(1125,8301904116418267545624),(1126,3088695),(1127,968361341596360737),(1128,968361891486376071),(1129,129205166981262),(1130,1004403884255551623),(1131,86441553801713007995387935),(1132,10551947470165694996494),(1133,86441775180659589822799886),(1134,8264983605017978347550),(1135,7158178972145177116786),(1136,123705729663121),(1137,11437526296992653131814),(1138,869298643206905910),(1140,2629947),(1141,309514328670813196232205615135),(1142,1008911880251703329),(1143,123708011643033),(1144,869281600038445086),(1145,118208171548817),(1146,1013430325702033561),(1147,309521584070576447957808676896),(1148,1139513522008596634),(1149,15503966423),(1150,968361891486441614),(1151,8191322730618527367321),(1152,684613669787197518),(1153,9297875165764312416380),(1154,13023964301730452537376),(1155,37782510945674365168451609),(1156,29319845736440270149992480),(1157,16711925874),(1158,3416379),(1159,2580767),(1160,12802603403636021887036),(1161,1134987379708313724),(1162,6862904954082770862138),(1163,930978063257944152151251673116),(1164,139101174341792),(1165,106114483224733),(1166,15503646890),(1167,1139534415481282719),(1168,122060556427459),(1169,3383607),(1170,4464634514184503345174),(1171,36574286084320138514333728),(1172,8043600154838469697559),(1173,74961333740315296645193758),(1174,869287097595772944),(1175,12654984380961251581974),(1176,3449175),(1177,299607786041985620508739362830),(1178,126034796857414182844719159),(1179,16711901399),(1180,10588822942266880737311),(1181,1117021912754765944),(1183,716158662683549838),(1184,128658297323616),(1185,9150593984536427307062),(1186,8671010166568365080690),(1187,37782326473739374294351901),(1188,2089306092920087586909012038434833),(1189,1747451636638908488),(1190,136351992373368),(1191,999886538988003475),(1192,8191196629828960985235),(1193,123709487775768),(1194,106115422945453),(1195,7084387480707046834209),(1196,6862891440529069260833),(1197,37781108803955435071840278),(1198,1040455223947395240),(1199,972895727683526770),(1200,15772115110),(1201,74356870758439948632899730),(1202,1108007568553828502),(1203,1400651923061030938),(1204,94912114339021036592758839),(1205,9335174018563480813682),(1206,986406526632845459),(1207,3416411),(1208,309521584070549423607439925273),(1209,623978001565770236149292228686),(1210,15436283928),(1211,1121525515268087990),(1212,12765664863547799822362),(1213,8080642294216836841666),(1214,26599578080260235488075790),(1215,127005875323022),(1216,15436333086),(1217,15704768542),(1218,1135026959375114318),(1219,106113610784921),(1220,135255433961638),(1221,1417382),(1222,16711401502),(1223,15436791894),(1224,12550660235),(1225,36573585103549432626143254),(1228,1135030266030686301),(1229,1013428126678778013),(1230,986375740105891990),(1231,968361341596418201),(1232,1116998273120780461),(1233,37783211921949166198521888),(1234,2332704912893443004169322554933273),(1235,3039543),(1236,135797337276502),(1237,3121529),(1238,1925351),(1239,309521584070553915114385768480),(1240,284752808613717738307371589654),(1241,299616552599018869327990562838),(1242,9298275992726473170974),(1243,15771885707),(1244,1544801198480564249),(1245,455612715245090992391564951686),(1246,135797739929686),(1247,9150639008432972570679),(1249,8265127720761850642528),(1250,544983387358937113),(1251,1116976274834137143),(1252,126458467663951),(1253,9298028310144627318940),(1254,4237620758467613838740568924691081802153418784),(1255,135797739798606),(1256,15436898419),(1257,3121467),(1258,129207784136843),(1259,74961665682618988334882871),(1260,36573252922518678815326230),(1261,1855549572836237337),(1262,15772115086),(1263,1139535512979595432),(1264,34758831188952601950732314),(1265,9150449851754554531870),(1266,284752808613717738307371589657),(1267,1116999922856960055),(1268,8264979098125117898785),(1269,8191345281055680061587),(1270,623988277804297944960393756820),(1272,11585073225236054728730),(1273,12618009843414642122777),(1274,122060489121946),(1275,15436529718),(1276,1693488162481840216),(1277,26297162157928485549760538),(1278,864776895596863519),(1279,1139544860908855483),(1280,1396207697464320022),(1281,1013431976714739923),(1282,1116998272919207993),(1283,8302030249098034733250),(1284,11584848044704326213661),(1285,56826413324833400558870668),(1286,1116998273120706712),(1287,1013431426891710658),(1288,13872496542762007986201),(1289,113643639274792352479641625),(1290,16577781930),(1291,129203757637771),(1292,842273747041992818),(1293,4766915968734585979564082393727114),(1294,1013412731167121555),(1295,1139544861244612796),(1296,529893348768457662137108791310),(1297,9076798001593970139286),(1298,1860034480363323414),(1299,29319808829440772280672285),(1300,3579078226246335963158),(1301,11437373169657520111647),(1302,10551929440923711389721),(1303,1017928977057505394),(1304,36574249186331140179812377),(1305,309504657042854804172140847118),(1306,1950149900264267798),(1307,18136064199188913963876374),(1308,4503239689706928515274841466798220),(1309,8634076146574324023500),(1310,864778000075456545),(1311,9150593972440189042721),(1312,8670987648568349089959),(1313,869298094524833945),(1314,64986847074673984699244608),(1315,56524034345510701504708722),(1316,8265105218154795892800),(1317,129208052793517),(1318,711654513233231905),(1319,1139547609687883890),(1320,10551947481160811274251),(1322,1292581477406072854),(1323,999886538719543441),(1325,986376289995956359),(1326,106114483200153),(1327,1013428126678753425),(1328,1544765462205054998),(1329,1396214294534086678),(1330,26296202859679909463449626),(1331,16926990841650492131721238),(1332,26599578080272879938953242),(1333,284755528844466903997535723542),(1334,304929226585241968081910909236443270430753),(1335,1107986124989735047),(1336,869297543762387097),(1337,1139516820946133145),(1338,1761394),(1339,8265109706363072757856),(1341,4612122915974116999197),(1342,878307491057958945),(1344,12953395360),(1345,123709958094937),(1346,74357424408491479600349384),(1347,1008928926708514930),(1348,12617964804669589348383),(1349,10551929453568162258970),(1350,2515308503280075556285756197109812),(1351,299616249482075199291347124249),(1352,4503237210804313755287719671758870),(1353,581901340000777810078749704306),(1354,12765561280205473407007),(1355,1135043462049587314),(1356,1008911880117485601),(1357,123709957054553),(1358,11437373169657520209951),(1359,4464508418343074988064),(1360,12953518141),(1361,123709958037664),(1362,986394433817034909),(1363,12886401088),(1364,37783211921946417352228890),(1365,4543789635498434097596882393235481),(1366,15089589791726120427526),(1367,67404772608979124492640394),(1368,44131105699797613446176793),(1369,10551929459065653248025),(1370,15034032224),(1371,65894390138245978464043143),(1373,37783396492984790827851801),(1374,37783396492986989851140125),(1375,16711999710),(1376,1008893188419813409),(1377,229256563949660),(1378,63145348291007673556275872826944610333),(1379,1139544860908806301),(1380,1515692),(1381,106664037671058),(1382,1008913531800895521),(1383,554664240915659590130396643424),(1384,12618117929806504124441),(1385,15503966391),(1386,67707778701016043375304728),(1387,1013430876934234265),(1389,1292599619414925337),(1390,106115422855328),(1391,1008913531800780833),(1392,104576695600647841765384221),(1393,103366643630131),(1394,986406525491798130),(1395,999886538987978891),(1396,14942425704640249831496),(1397,37056652428173873624581710170916241522),(1398,8486340029207381065789),(1399,15053106169082507141192),(1400,139101174235293),(1401,111838699131638170830815282),(1402,76171477279255118197964914),(1403,8043428983966091452445),(1404,106115489833105),(1405,9187532517476952129720),(1406,1107992723200589938),(1407,299610809352780439751368302624),(1409,8670960626972128403595),(1410,1819510327235371014),(1412,8523395679932774531207),(1413,6899902032168378056819),(1414,103366643654795),(1415,8670983144970533838963),(1416,113648325211662786408939545),(1417,65289410557456870878118033),(1418,1004403333761540246),(1419,15772180667),(1420,123709823836320),(1421,69823657419017042332819571),(1422,128652659474566),(1423,29319808829438023770046493),(1424,579423041886100378984556101747),(1426,995415927595483293),(1427,16510574751),(1428,1013431976378761369),(1429,74355800919345115539062899),(1430,129207582916767),(1431,136903426326701),(1432,14351832620417824284678),(1433,11806479192865622130720),(1435,11806479192865622065184),(1436,846779546498056307),(1437,351604291002770912147912523802),(1438,15704997946),(1439,299616249518986732075724759071),(1441,824242854582894678),(1443,6862891436133170233377),(1444,1022573837773095336522956595222),(1445,10551929453568162258958),(1446,27808651527885493341773846),(1447,12953428128),(1448,9334921783996650299422),(1449,12618090910408166268950),(1450,67101249760374973569048718),(1451,12618090910408166268998),(1452,309521584070535900715876286496),(1453,9150287701274698194977),(1454,5111781294601472406989464989786182),(1455,37783396411922745173434393),(1456,11806974655895244832800),(1457,8302039241451868405824),(1459,16711925943),(1460,127008626802784),(1461,83569393803297),(1462,1008893188151312417),(1463,37783396492986988307603485),(1464,15237447501882203758617),(1465,963203790936997240536834424849),(1466,15704965174),(1467,8264916056526427529247),(1468,11806208973589243469849),(1469,9076811512392046551190),(1470,123157517303862),(1471,549710363109187390623024554008),(1472,1116992773347090489),(1473,100065222598710),(1474,129205167079578),(1475,8191228155026352578705),(1476,846779545558401166),(1477,1711436584052023325),(1478,94905288935630121780789279),(1479,4612100385331193708576),(1480,1058448728715944075),(1482,106390084357094681826557981),(1483,1008911880251097121),(1484,15503982688),(1485,11806479223652350337056),(1486,114859759342597481028821024),(1487,1013431425616593053),(1488,100067102228534),(1490,123160268890208),(1491,1835104),(1492,136901412306998),(1493,1008928922748739680),(1494,1058468519254155378),(1495,11141259399),(1496,8523400182430742937715),(1497,2039981),(1498,14315123814493904920648),(1499,8486484127351483146333),(1500,128655344107686),(1502,579422132977856125801994436714),(1503,5111719396389733605999164221145153),(1504,869298644482064438),(1505,842260551895662620),(1506,981902929220067463),(1507,436896997912600601),(1508,8117414157133615882380),(1510,309520072249075010235386822685),(1511,15503540393),(1513,103366643761299),(1514,69521499733057130297819167),(1515,8633941003390794833979),(1517,4990044759108075033841701747089430),(1518,8523382168583801094294),(1520,71031550081317866168205446),(1521,12953550881),(1522,74357424408490929508499599),(1524,128658364006506),(1526,9150301219222755262584),(1527,842273196212314227),(1529,873778601589293190),(1531,86321931624587),(1532,968376734960574611),(1533,48060409819999336426815512),(1534,986376289995858059),(1535,123708011552925),(1536,8191340764260302307484),(1538,11437499272096421175334),(1539,869296444452053127),(1540,1693422187489157176),(1541,1711436585998639196),(1544,8265123235304366096417),(1545,563016481659912248),(1546,67103463626397585247453299),(1548,8191075032089131860107),(1549,12617969311018801094687),(1551,1008911880251637793),(1552,837756402579128347),(1553,12987070831177165439005),(1554,26296202859679909463449614),(1556,102266125484090),(1557,999887088878010503),(1558,999887088878035079),(1559,986376289995923603),(1560,106662426919046),(1561,1409192),(1562,9076770979995400265878),(1563,837748702038319162),(1564,102264245854266),(1565,1540340479806816278),(1566,106665245892781),(1567,121510196109427),(1568,94569275572254),(1569,105564660367424),(1570,1107986125593714823),(1571,9298276041112300175474),(1573,873793446607052946),(1574,36574286124867380446691360),(1575,102816283992218),(1576,1116998273120755879),(1577,7158106903557298151558),(1579,12416532649),(1581,9334894774494520754291),(1582,8302034753247350628509),(1583,123157785739322),(1586,8264857502583775559738),(1588,871585959134110364018242494496),(1590,1035929631335989407),(1591,968361891486474387),(1593,87420973473808),(1595,118208171556999),(1596,106690950599804599530684447),(1597,97024930938033243708383254),(1598,118209782366343),(1602,1116971880478941263),(1603,136349106503777),(1604,5801393134317497642352485331558432),(1605,103371643899066700337438802),(1607,83572548182040),(1609,1058470171877269642),(1610,129207784521915),(1611,106114214781081),(1613,128649974784017),(1614,136902151053472),(1615,15503450247),(1616,1004409381813821593),(1617,11342585991),(1618,68009235451219798876430481),(1620,48060594305462168882036760),(1622,8265006138415116664865),(1624,8670969634721742692491),(1627,129207784652987),(1628,1013431976446140561),(1629,128658296782878),(1630,9187487461137498480736),(1631,8486511173142261317665),(1632,127005137027102),(1633,129208119705630),(1636,9150422813659485626426),(1637,9150404799260976144438),(1641,1117015863091470423),(1644,1117015867252736089),(1648,8302021236950171861131),(1649,8634085150470546735193),(1650,139101174431917),(1651,1360011),(1653,9076635854963142369395),(1654,7121294485151041167390),(1656,9187347845151808798750),(1658,128658296356943),(1659,8634085111984552419361),(1660,15503556775),(1663,123709756276893),(1664,1013431974969450649),(1665,15772000398),(1666,123709823377553),(1667,106114214731921),(1670,37783211921949165929889821),(1671,8634085138376321482785),(1672,1548456),(1673,1134986279256858703),(1674,138548129792097),(1675,85771571437596),(1676,15704998054),(1677,13624623275),(1679,1035907085978312783),(1680,114852565094406981922807837),(1681,15436611648),(1685,871585959133831136440144814112),(1687,15705309280),(1688,8191178614880561479833),(1689,123709957882016),(1690,15772475610),(1691,136350985945208),(1692,176480005816380),(1693,1917158),(1695,15772000422),(1696,15705358442),(1697,106115557187752),(1698,136904970027180),(1700,623996741834566266351730892914),(1701,16712032474),(1702,8302030247998388715677),(1703,15235121320),(1704,11544101031),(1705,9150566931049000927325),(1707,1040455223813357725),(1708,309512515282083774287235506198),(1709,9150548930945954291766),(1710,129205636923579),(1714,14698602610),(1715,1058448727910523015),(1717,1135031908989550671),(1718,103367622207080622914215958),(1720,126456052400296),(1721,1004397286179201138),(1722,8227959494341302665245),(1726,36574286205931623916429337),(1727,869298644481982494),(1728,986394983572783259),(1731,127004197077022),(1734,9076838540038198714502),(1735,11437499272096421175318),(1739,70730683852144030945763359),(1740,968361341193633816),(1742,139104597278893),(1743,128654404550762),(1744,1004403333560213654),(1745,103366643785875),(1746,11544125608),(1747,1022419930287661190),(1748,122601586999374),(1749,11544100942),(1750,11409891463),(1751,5030619471559233034823523358998559),(1753,103366643744922),(1754,16980582593),(1755,12282314921),(1756,2072744),(1757,8634085138375918829601),(1758,981886983951990811),(1760,352295),(1761,15385102504420222361626),(1762,963853886832238615),(1763,123156846411872),(1764,47153494062834282639663137),(1765,702645114417979425),(1766,237502632493112),(1767,86446239720617418101612566),(1768,15503335559),(1769,127244054745456930695086105),(1772,126455381295206),(1775,11806208974138932191257),(1776,94911671576630870917136428),(1779,11409809553),(1781,15503646893),(1783,4990044759108075033841701679734806),(1786,9076635854963142344819),(1790,999887088878043281),(1791,8301904116411758010391),(1792,15772434571),(1793,9076838540038198575247),(1794,999886538987937931),(1796,15705227350),(1798,126456051654710),(1799,9187586568371209437337),(1800,121510263587010),(1801,14832836802),(1802,13909362977973501091862),(1803,226507516444728),(1804,1753174),(1805,15436529834),(1806,14020088509750865256508),(1808,1008911879848984609),(1809,1121520016971808928),(1812,123709756547229),(1813,8458373909005213131386417303740447),(1814,4612208471722317774880),(1816,779210707002597518),(1817,9076779986643154436210),(1819,74357461265927187211624563),(1822,2398346975798534291481),(1823,16644915320),(1824,11806461178467179749408),(1825,36573585103549434169655327),(1826,15705047104),(1827,9150404801458388541468),(1829,1116971880478400527),(1830,1053968766440915078),(1831,8043618172539877081231),(1832,10551893412126692392977),(1834,8080281956762583310425),(1835,309512515282083774287235506190),(1836,86871284777103),(1838,123709487841433),(1839,319503),(1840,12282306699),(1841,1917123),(1842,842259452384034894),(1844,1294366),(1845,76170997470230225832083610),(1846,1112518315006836906),(1848,12987052816778924843040),(1849,106394769987741230205435936),(1850,9076635854411373011059),(1851,12550774926),(1852,128653061644312),(1853,15704719384),(1854,71031291804382835762086022),(1855,1004420926685913241),(1857,122601586933790),(1859,15705260122),(1860,106114483200033),(1862,106114483200145),(1864,7932964726946336424000),(1865,116010692010099),(1867,8338910223695779127410),(1868,136903828226138),(1869,981870485908709403),(1870,206716307021912),(1871,126456388042925),(1874,66498483964537087903039633),(1876,702640713217089569),(1879,13872496532316647596087),(1880,96718677800160054364004384),(1881,1116998822675087512),(1882,129207247405224),(1883,1058468519522664607),(1884,1116998272918601785),(1885,94569275555868),(1886,15975132599650321948694),(1887,111829881506892948957519927),(1888,9298212975316300472413),(1890,4543809461581083362354806909968480),(1891,6862891410292029530143),(1894,284753715345052498618726211606),(1895,10551974491763392094230),(1896,106115489800337),(1898,12953518253),(1899,8191219146726578593823),(1900,106115221364881),(1901,9150593984535756865625),(1903,129207784521896),(1905,119858311528538),(1907,1116976276981882958),(1908,9150566947541339070491),(1909,9150422813660022513722),(1910,106394622395774242019573792),(1912,8080538682834816122944),(1913,8633787881006215995425),(1914,15771771019),(1916,1134992874514653262),(1918,1121502421430018193),(1919,15705293015),(1921,9298276028464292495474),(1922,916113412467674390415538610231),(1923,8043649714780571410522),(1927,124807523049625),(1928,8633945522389490941968),(1929,86446239585456102966550550),(1930,8486322015906839584791),(1931,8191075032089131925643),(1932,123709756268701),(1933,7158160953350030549130),(1934,15436873824),(1935,5608458783280471924752),(1936,1013431976781693088),(1937,7896075761092322623542),(1938,9150548933144977547322),(1939,8043618171438351753274),(1940,9150296712868308394014),(1943,9076838540038198624424),(1944,127004935708817),(1945,8634040080387332194393),(1947,7158178974346951868550),(1948,8486466127797655748697),(1949,103366643662878),(1950,864777999538044961),(1951,1008911880251736097),(1952,10201391128),(1954,7416311777693990502540),(1960,873801143523885190),(1962,96721223748137526451699744),(1963,8191322748760469225625),(1964,15704752156),(1965,129207784661131),(1966,102815948218507),(1967,56825306493165181198278796),(1970,8486367051903113371681),(1972,58034269170230913495998497),(1973,55616823408919120069157009),(1975,15436824666),(1976,14631141544),(1978,127008761233591),(1981,123709555400737),(1982,309521584070549423609117614102),(1983,7932964730244871307328),(1984,8265145765399077544083),(1985,123709487783969),(1986,284752505349182113926925770781),(1987,1400667868462891030),(1988,12765664862997775466522),(1989,129205636759694),(1990,968379483605401633),(1991,11437499272096353927190),(1992,1108007568620937302),(1993,58034195383254618657267743),(1994,27506087995559712257204238),(1996,1884333),(1997,16711516238),(1999,1121518915782369449),(2000,96722736412686113875361824),(2002,15504007338),(2003,87971199066247),(2004,106115422748825),(2005,12953542816),(2006,139103322177696),(2008,66496823744058005826723980),(2010,106665581437101),(2011,1013430876867403933),(2015,299616551934913580619228512281),(2017,986406526565720217),(2018,1917100),(2020,999887088878067851),(2022,999899733798363233),(2023,26599578120805276585287706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16644898c0b10a9 0x1b2c28785130a7e 0x55c0b6815d1086 0x1a74486872b06ca) (w 0x34435a8109061a 0xa6c168826b005a 0xb8412b83cd079e 0xb63e087bd02aa)) (q (w 0x96c1e6859d1dbd 0x95c01682c91a32 0x233430c402d860a 0x129c07884b3061a) (w 0x274c1b240d192ca 0x1ad428c816d0c56 0x15642b087d70fb6 0x244c2f680d10aba))) (q (q (w 0x9ac2cc85b910aa 0x38643068597051e 0x96c14d82e1005a 0xb612b87c10796) (w 0x96c0168f750fed 0x552016c2570796 0xf2c12d802d1eea 0xaac58e402d84ae)) (q (w 0x20f412b402d805a 0xb601686c70b9a 0x3462ab819513e9 0x556490853f1801) (w 0xb20cac1250f19 0x49c63e8257802a 0xa3e2de8982824f 0x158473443619982)))) (q (q (q (w 0x10be2d18f7087a7 0x11de2cc8d4b1a75 0x3dc53344838aba 0x123e4e88cb6891b) (w 0x26141b685cd176d 0x1236198848c894f 0x34bc2de856b1e39 0x12322b5c5590aba)) (q (w 0x2b6c46d448d85c2 0xb4413e80d48b27 0xcec3318593011a 0x209c43387691dce) (w 0x170c7b845938262 0x1954276837f10d2 0x39fc187808d11b6 0x36a441385930242))) (q (q (w 0x120c2b58a870c7a 0x15842ae855907a6 0x2ee2090c1310936 0x13b669d88b504fa) (w 0x4842768e7f028d 0x15742ac83d306b6 0x16e42538436828f 0xf022c9c5cd10fe)) (q (w 0x164c1a1891d141a 0xd6c09084ed028e 0x15641e984830ad6 0x2472090c1310aba) (w 0x17342de887f0782 0x4840b68dbd1d0e 0x15842ae83d306b6 0x16f42ce8ee28243))))) (q (q (q (q (w 0x51e74385cd0a46 0x13b61ad816d1b7a 0x16564f888e91c81 0x39143ca84990ee9) (w 0x9d47b845ab9a6a 0x15642ae88b51772 0x111c34a8bb48b5b 0x1fb444d865514a2)) (q (w 0x37041b245b58a32 0x181635086b111c6 0x16b430285b90b69 0x12342d5832d14ce) (w 0x148c2e5835b05c2 0x51c21b851b0b9a 0x2a1c1e9812109da 0x15ac2ae85590ac2))) (q (q (w 0x16f42ce8ba0828f 0x38fa2d6c8050b57 0x148c2d681471a6a 0x15ac09085cb0b9a) (w 0x15742ac8a870906 0x259c60241478ac2 0xb44167826b0536 0x181432a81d3011a)) (q (w 0xb844338eb9104e 0x132432045ad8ff2 0x159c212805908aa 0x1bec0e98a950ff6) (w 0x16628d86550dda 0xb2c191826b060d 0xd941bb829b0772 0xb8435086b113e2)))) (q (q (q (w 0x16424c878a860f 0x223c08280ff060e 0x1fe424687690b5a 0x36a442f87cd10ce) (w 0x126c09084ed028e 0x15642b0855d150e 0x1662b5848307a6 0x34ec13a829f1ee1)) (q (w 0x2344ee82d1059e 0xf4c2ae865503a6 0x209a090c0591022 0xa7c7da8eb91eaa) (w 0x123c69d4147907a 0x3dc222ac59d084b 0x120c09086bd028e 0x2a1c02c881108aa))) (q (q (w 0xc142ae85590ac2 0x13f461e8f708243 0x36a441e815f0f16 0x158454384550936) (w 0x49a0a3c55d0ab2 0x9f414f82a90e5a 0x4843fc8425123a 0x15745438455028e)) (q (w 0x20441e985590ac2 0x34441e2412180b2 0x22d47b8412788aa 0x48422a83d3024e) (w 0x15742ac8561150e 0x3bac7df87608243 0x1a540ea41279042 0x1954222894b087a)))))) (q (q (q (q (q (w 0x51c390861a828f 0x169c69a8b3c828f 0x16602c855d0242 0x486415816d1019) (w 0x22e404b8645021d 0x230a087ca5111b2 0x1140748a0b010a 0xef46d28f3f183e)) (q (w 0x7d42b08bd31b46 0x22154c55900b2 0x307c7b48ca30a62 0xef41e9c1f51e7e) (w 0x15ac02c856103ea 0xbda154c2a90ab2 0xaa45868f3f016a 0x1640fa855d0ac2))) (q (q (w 0x11446140b58ab2 0x20c04282a99866 0xf4c60f8f3f03ea 0x156402c856b17c6) (w 0x16644d044558ac2 0x102425483f707d2 0x37406f8007118a 0x11c02280131ebe)) (q (w 0x307c07481150176 0x7d405a84550336 0x3cfc1e980150aba 0x158402c856b17c6) (w 0x11540cd84310ab2 0x2f8c79f81f50aba 0x16405a85610ab2 0x2d40068368816b)))) (q (q (q (w 0x15ac02c856117c6 0x66e76387a2816b 0x9ac0cd881313c1 0xc8c1ce82bd0596) (w 0xddc7d483bf1866 0x4c405881f50e2a 0x343c05985528163 0x2d40588b970b96)) (q (w 0x15642b0855d150e 0x3aca058c56b00b2 0x15ac41480b383ea 0x158405888ed0262) (w 0x3aca02cc55900b2 0x2c641481f50262 0x2d62b28ad51b95 0x2c405a8b7f191d))) (q (q (w 0x2c60fa8059015e 0x3b1205ac9530edd 0x29b21e9cc6f00b2 0x5ec0bb87db014e) (w 0x7d41e98c6f02f2 0x3f2453b44098162 0x7d402c840903da 0x16433244098162)) (q (w 0x10243c8820b0e9a 0x2b3c0fa80b1016a 0x10243c8820b0e9a 0x2c405a81f500b2) (w 0x13346a68a388813 0x1f94420443180b2 0xf6e1ed849b10aa 0x3aca22acf7b0811))))) (q (q (q (q (w 0x102422a813109aa 0x99c161440983ea 0xef402c83a710da 0xa5c75d42c394be) (w 0xb0c0768add03ee 0x7d420480b1016a 0x7d42698a5f067e 0x185462b835681db)) (q (w 0x4400a83db005a 0x4c419f80ed0016 0x1e9c0ff874481db 0x7fc0fa899a83ff) (w 0x3b452680b1016a 0xe4c1e240ed8812 0x363c4918e1683ff 0xcc44498a750bda))) (q (q (w 0x2d477e889115e2 0x7fe69781ff102e 0x4c465e835708b9 0x2b043d780f703fe) (w 0x1240fa80ed16da 0x102405880b50262 0x2d67468dc68163 0x3b60fa8e5d0161)) (q (w 0x30ca0ffc0590c7d 0xb0e0588d071d1a 0x3aec62081fd1b8d 0x7f468380b083fb) (w 0x2f8c16280ed0586 0x301c020800883fb 0x2ddc6764041823e 0xb0e17b839d0696)))) (q (q (q (w 0x10e26d811f0085 0x7d41df82c30779 0x3b60fe80ed0162 0x270a0fecc970025) (w 0x12640cc8dc9123e 0x91c48c8c2d03fa 0x1647ab88fd00ce 0x295c0fa80b101da)) (q (w 0x2c402c80ed0236 0x246c56e81988587 0x3d5c0338ae5000e 0x290a17bc05911fa) (w 0x10460380ef0362 0x1647ab800705ee 0x1f6a003c11b08ca 0x23f403381fd0496))) (q (q (w 0x1644798e5d1eae 0x7d405880ed000e 0x137424885e48083 0x99423880dd12be) (w 0x23f403380070082 0x25941618f5703ea 0x2c4076811b0c12 0xb4165400780b2)) (q (w 0x106098834b0506 0x18340208b4f0025 0x1647ab88fd00ce 0x7d407683bf0696) (w 0x2d1c63240418162 0x23cc165826b13c2 0xc8c0ab8377057a 0xefc1a5801317f2))))))) (q (q (q (q (q (q (w 0x10540988049000e 0x253c0208f5701be 0x3b40fa80b100b2 0x1872077c1f5077a) (w 0x1f6c2598e1d1356 0x46c02c84150956 0xf8452b814e8363 0x1643eb81b108f2)) (q (w 0x53e2f680670236 0x53c0c7817b074d 0x1bcc1328be306ee 0x1044b280ef1226) (w 0x46c1df8323069e 0x3d5c0fa88fd00ce 0xb0c058805901da 0x29c47e4007800e))) (q (q (w 0x7d405880ed000e 0x1d0c1058786800f 0x1646154041916e 0x22033c12b03ea) (w 0x2ea004c083052e 0x17bc058c1f5007e 0x19c00381f500b2 0x1c0fa80590c6a)) (q (w 0x16431a40ed80ce 0x3be033800703ea 0x15d45cf81bd0085 0x240a940438016) (w 0x47c0218c1f007e 0x1c0fa80ed01de 0x15cc79f400980ce 0x1c0fa80590012)))) (q (q (q (w 0x3d94445400980ce 0x10e1808816807f 0x2c46280850161 0x135c0038c1f1e7e) (w 0x28f2004c0670012 0x3b61ee80b194be 0x2c003800911da 0x5fc284400980ce)) (q (w 0xe92033c05908de 0x1ec0c181c7058a 0x240fa806709d2 0x189c0038c1f1e7e) (w 0x1c1b48ab480cf 0x3cfc03385e1164a 0x231458940ef800e 0x5408a80e9164a))) (q (q (w 0x23b4033853d01de 0x19e0038c1f1e7e 0x11bc0bf861f040d 0x3be0038f3f00b2) (w 0x143208fc3471125 0x13a40c1811f0a7e 0x2402c806701de 0xf92033c0071e7e)) (q (w 0x106c075812b9e8a 0x14fc03d806500d6 0x7d4077811f09d2 0x307c79f88ed0012) (w 0x19603383cd000e 0x1ac20d85390255 0x3cfc47681f500f6 0x1ae1e68007183e))))) (q (q (q (q (w 0x14f459280471185 0x1ac27480e913da 0x3cfc476800903ea 0x189c1e68007183e) (w 0x60c0bf84e8808f 0x3cfc0338065008e 0x254a023c009000e 0x1f1435a82010396)) (q (w 0x14d4004800703ea 0x14d40fa81ca80cb 0x19400880b1008e 0x1392032c047000e) (w 0x1c1ee82490022 0x19c7c986b480cf 0x11c004800700ca 0x54003836680cb))) (q (q (w 0x15bc26b8a3c80cf 0x54033853514be 0x7d402c804700ca 0x1640f64047800e) (w 0x338445b87c480cb 0x3dec3568a071a0a 0x3c640dd896d0012 0x1c0fa80650236)) (q (w 0x254c6cc8a5680cb 0x1b2c108820d002e 0x1940c6817b1de2 0x25b4004800700b2) (w 0x30fc58c401783ea 0x5e00b846d03ea 0x1b2c1068d9903d9 0x7d44b6800900b2)))) (q (q (q (w 0x19e02c88fe80cb 0x1940338bfd116d 0x2ff43a1406583ea 0x1f1403389530416) (w 0x2400380650f0e 0x5c78c81f512da 0x207c6cc899c802f 0x1c3ed87c50436)) (q (w 0x5c0fa896d0012 0x2ff47104065808e 0x1c0328fc303ea 0x1f6a032c047002e) (w 0x46c0f5809b09e2 0x1640328a990be6 0x7d44b68009000e 0x270a032c047002e))) (q (q (w 0x1940c6817b09e2 0x7d4023896d002e 0x17ca00bc009000e 0x2a6408d805914ae) (w 0x7d41e94047800e 0x2dac7bf4065808e 0x295a033c0070236 0x2912033c06700b2)) (q (w 0x1c0fa806716d6 0x1647028065008e 0x233c2824065808e 0x16478b80070012) (w 0x1c710811b03ea 0x2fea023c04700ca 0x1d144b28415042e 0x126c1e78011104a)))))) (q (q (q (q (q (w 0x196004800700b2 0x135c0bb80810861 0x19c55887c480cf 0x31bc2ba84d70342) (w 0x2400381f50a8e 0x135c02081a080cf 0x7d402c8573000e 0x1ac033868080d7)) (q (w 0x18347368e4c80cf 0x441e68065005a 0x7d40358c6f00ce 0x379a032c0470012) (w 0x240928067805a 0x1ae032804711c2 0x15cc356807d016d 0x7d404d801100b2))) (q (q (w 0x11e023806500d6 0x1966c382050ea1 0x5c2035c2bf1c89 0x29f4076407d8512) (w 0x1c04dc8ed0103 0xfa058cf83008e 0x2c401fcb970b9a 0x2e5a058c047000e)) (q (w 0x37c75240ed8b9a 0x3a423384ab07ca 0x3842077c059022a 0x2c43068467002a) (w 0x136c589412580b2 0x172c2dd8d0e8257 0x1c0a7cb97000e 0xf9409280ef09ae)))) (q (q (q (w 0x5402381f50256 0x2c43068467022a 0x19ca077c0e900b2 0x135c14a8b7b080a) (w 0x1c0fa80ef183e 0x2c430680470012 0x11c0038f8d022a 0x12404e897e81df)) (q (w 0x169455482e10536 0x5b42cc8a3f0bda 0x3bc2748c11183e 0x10c1bf85130012) (w 0x2fc58d854b023e 0x16424d8f91002e 0x3dec79f80b10c1a 0x260a04ec007008e))) (q (q (w 0x3bc04e87af057e 0x1c0238f7b0162 0x274035882c813b 0x2c40038f7b01de) (w 0x38c472786c2813b 0x2fc2ce800e817f 0x3bc274807b03ea 0x3dec60f8f3f0012)) (q (w 0x5c04e8007008e 0x11405d40178162 0x2b340a783e4808b 0x5c26b84d109b6) (w 0x11c04d8047000e 0x6041524017800e 0x20c1cb843509d2 0x23b400b800903ea))))) (q (q (q (q (w 0x11e0038c1f1e7e 0x307c0238045001d 0x3e00381f511da 0x3c27480450025) (w 0x307c476800903ea 0x13a2007c047000e 0x3c03d80850552 0x23b479f8c1f008e)) (q (w 0x26004800703ea 0xb043d3400f9f06 0x1c00780808027 0x1e00b82470012) (w 0x23446378e0500cd 0x2ef2004c22100b2 0x1cc6cf400f94b6 0x173444e8f3105a6))) (q (q (w 0x44400786fd1c0a 0x1bf2007c8630532 0x3e007817702ea 0x218c168827f19e9) (w 0x8543ca800f013e 0x20cc6878dbb19ee 0x367a007c1f50aca 0x1161ce80178e2a)) (q (w 0x3c768800f03ea 0x11c0578774808f 0x8645218774808f 0x11400780470ea2) (w 0x7d400782190eea 0x367a022c0470ea2 0x1dd4022834b1236 0x7d402387510432)))) (q (q (q (w 0x15143ba4045801e 0x3bcc109820f0ea2 0x7d400780450f2a 0x1161148544801f) (w 0x114023cc9b0ea1 0x180431b8872808b 0x16477f40678c1a 0x1ee02c88fa80e7)) (q (w 0x28a43ca82350281 0x1cc43981091102 0x1143d98131100a 0x18ec23d88a68103) (w 0x144c76083a1149e 0x22c446086f50ace 0x20440e88d70cf2 0x4240078a290f2a))) (q (q (w 0x4c4402807310e6 0x26e44080450f66 0x26c25e8599114d 0x19da04dc07310e6) (w 0x1e543e5809d9586 0x17fc31286d50bd6 0x12cc25e88a7069e 0x73c04088a91d82)) (q (w 0x20140398873001e 0x220402287b30262 0x229c1a78afa8103 0x12643ca8a27097a) (w 0x1cc439809b0102 0x1143d98131100a 0x1b543ca40819102 0x9a425e815f114e)))))))) (q (q (q (q (q (q (q (w 0x3c0e78ec10dc2 0x1ecc09888050212 0x22040408457008a 0x1e5204dc07310e6) (w 0x3b0428d832314e6 0xb840b68b4d14ca 0x20422b809b103a 0x21cc084800f1102)) (q (w 0x1ecc098880500e6 0x2a844f84081808a 0x299433b8323121a 0x1cc439800f1516) (w 0x207417080450f66 0x17ea04dc131100a 0x71431d80eb1b6a 0x5743ca82350742))) (q (q (w 0x1143d9809b02ae 0xe0c03e409b903a 0x27c416f830d1ce2 0x22c448686530dea) (w 0x3b3c7c286770cf2 0x144c29f879502ba 0x3c44b87e10136 0x21cc08481370756)) (q (w 0x20402287b300e6 0x4c4402881d05c2 0x26e080875080fb 0x306c1fd8025078d) (w 0x309402a81091362 0x2a7435086e314ca 0x12643ca409f85c2 0x1143d980510163)))) (q (q (q (w 0x207417088970fc2 0x1f44548131100a 0x1f4c1fd84a280fb 0x39c205dc52515de) (w 0x61445382f50a26 0x3c11a86d50726 0x1f403988730262 0xbec0d340bf8102)) (q (w 0xc34144833d05fa 0x19dc337810914ca 0x3ae54586790ca6 0x1d41dd823f0ea1) (w 0x3940d381a506ee 0x3ac17182dd0c9a 0xeac3f086610d52 0x2a2c33b866f026e))) (q (q (w 0x229c1a78131100a 0x3be2258f1080eb 0xdc41b781911ea1 0xb7407281a706ee) (w 0x3ac00c800105b6 0x1f4c353865f00ea 0xd3c07786c507ae 0x14a425d88a7096a)) (q (w 0x2fc3ca8c23172a 0x19dc458866f0dea 0x3c42788971516 0x201443981370756) (w 0x20402287b30262 0x1cc03e81cf1152 0x28ac32986708003 0x1d4403b826d0356))))) (q (q (q (q (w 0x3b6419e864f113a 0xddc6cf82850b3e 0xb744aa837101ca 0xeac44b87e105b6) (w 0x198409b8131100a 0x229c36a87950d52 0x2d2c011830c8033 0x1d608488b11246)) (q (w 0xa2419e838f05fd 0x1de0848a9d061a 0x1da048c0910135 0x19e407786530d8a) (w 0x1d439480911696 0x1e540ac8aad0032 0x12f425d88a70daa 0x3c44b87e1096a))) (q (q (w 0x4dc09888050756 0x22a443980450f66 0x55c039807d039e 0x193200cc6a90002) (w 0x128c02a8459004a 0x19f436e8b4b1836 0x4242b386ff0dea 0x641a788a680eb)) (q (w 0x3c3f08075097a 0x1143d98131100a 0x66000807310e6 0xd3c45385ed0bb9) (w 0x22a4439800f0646 0x1d6039807d039e 0x3c2b38c7910c5 0x1cc4398131100a)))) (q (q (q (w 0x1f4a03bc0450f66 0x6403a807701de 0x660398873112e 0x1e5411a839305e9) (w 0x55c00c85130a52 0x1f40e788a90002 0x2c2000c0730262 0x246400b40198a52)) (q (w 0x5e00c88a9046a 0x33946ce84bd13f1 0x44b58d9f114e 0x3b3c33c88c10a26) (w 0x73c40e80170f2a 0x21cc08480191152 0x1ecc098880500e6 0x22a40e781a9008a))) (q (q (w 0x11a00bc0730032 0xfac43140198202 0x11c22183ee808f 0x11841ea86450d9e) (w 0x1f8402a80030db2 0x42518b4b004a 0x1bfc33e8a8b0196 0x1b74250808109de)) (q (w 0x5c00785670dea 0x1ecc09888050212 0x60398873008a 0x425e8019114d) (w 0x229a000c07310e6 0x43ba84cb09c6 0x17342cc889c802f 0x1cdc60a401990c6)))))) (q (q (q (q (q (w 0x173444e860707f2 0x3bfc31f8863001a 0x1a8c531857a808b 0x159c2ee86ff0bd6) (w 0x207424687b2808f 0x142c4f581570312 0x1a8c6c7881c80ab 0x17ac37288a913fe)) (q (w 0xcc43cf86d11576 0x2014000877501fa 0x29c3d940758262 0x55c40e82d1091a) (w 0xdac294879480ef 0x63c0c288a90f66 0x1bf413f8077039e 0x113c285805502ae))) (q (q (w 0x114007856500ea 0x11d477f88730662 0x1dd400b8019114e 0x11609888050002) (w 0x159c2ee8b490de9 0x3c23a80450a26 0x644538331002e 0x1dd477f887301fa)) (q (w 0x350409888050002 0x10e421e897c802f 0x338c3d988630033 0x5c2ae855f10e6) (w 0x43ba800f0aca 0x159c34d8770802f 0x1f9c5dc81ad04d6 0x22a2022c1cf0b86)))) (q (q (q (w 0x220419880450e3a 0x21cc00b80190f66 0x4c440280010eea 0x173444e8411001e) (w 0xcc42798078802f 0x1cc00b886280ab 0x229c30181fe802f 0x467187750996)) (q (w 0x1aea000c565002e 0x30f424340178f8e 0xddc4278d9f0b86 0x3c30a80171c82) (w 0xc5418280011066 0x7240c28ae2802f 0x14ec53d88110f16 0x80c27787cd0656))) (q (q (w 0x216407c855710ba 0x173420f407380b2 0x17342cc841e80eb 0x2ccc5bc852c80ef) (w 0xccc32786f1066e 0x109c35b86cd0d82 0x18cc45c8b4d1162 0x1dc1a8407d81f2)) (q (w 0x27ea03bc05919b2 0x115c0b68633087e 0x3862040c88510ce 0x16742b4409180b2) (w 0x219c206809b8b7a 0x26c79940b19c7e 0x1da42e685cb0ee6 0x24402c80b1098a))))) (q (q (q (q (w 0x16642d340bf80ee 0x28b2072c16d0197 0x115c07c80e50826 0x168c1598f7081d7) (w 0x1f34408882700fa 0x159422b80eb10be 0x173474c407d8aae 0x4c42ab807d10b6)) (q (w 0x3ae2ad898c80fb 0x1f41498bb31ee1 0x2fc03b855701d6 0x1f604884b90986) (w 0x19dc21f896f1f11 0x115c0728a2d13f6 0x3ae2e68ba91d32 0x21844fd858700bd))) (q (q (w 0x1fe42cc845705c2 0x3ac6de885b1022 0x155c2ad84e30b52 0x17c2cc844c80bf) (w 0x1f42ab855b131a 0x17e03b80bf0122 0x1da42e685990ee5 0x1e6202fc0bf00be)) (q (w 0x103442a81f71aae 0x32a03ec4c510d6 0x2fe28980e5134a 0x1e3a065c5991a45) (w 0xe4459c40e597fe 0x1f8c7b880e5017e 0x32c0988c9d0092 0x1f44c6820103ee)))) (q (q (q (w 0x38642ad85570272 0x17c0fa857500b2 0x1dd202fc0770966 0x17342e587730136) (w 0x17e03b805f0ed2 0x38fc03ecd350819 0x382469a898e8137 0x34ec2de8e32817f)) (q (w 0x131404d85a30b32 0x1642ab80bf0c7a 0x1dcc69a8774817f 0x2fc3b485cd0b96) (w 0x17e02f80770aae 0x1de51681571275 0x2fe4168daf0f49 0x1032065c0590ac5))) (q (q (w 0xb6c2ec40e585a6 0x77c3cc88f9158e 0x29ac20381570a26 0x19f4516870d0dc2) (w 0x1edc37286df01f2 0x224444280e51156 0x17c048813100b2 0x19f433582ba81d7)) (q (w 0xdfc5ac40ef8d7e 0x129c5af836c822b 0x169c69185b9023f 0x4c406582d31a76) (w 0xb4c212412581d6 0x1b92092c1250196 0xcec250816b01de 0x20b422b80f9151e))))))) (q (q (q (q (q (q (w 0x222443d8bab0f5e 0x4c407581250fb2 0x1eda075c05f0122 0x3dd2077c867178e) (w 0x128c2bf8d3b07ce 0x3bc1cf86dd0b72 0x196c32f41258abe 0x30c073801f007a)) (q (w 0x4ec09e84a10946 0x19ac36e85210766 0x1c6462683890d7e 0x17b45ac8a7b0e46) (w 0xcec092806f1426 0x39a200fc55f01de 0x157c00f803d81f2 0x7e02f809101d6))) (q (q (w 0x3732061c131154d 0x3e419d827d146a 0x7c3d788911e3a 0x244075855f0186) (w 0x2814140401f80be 0x208447c81cf05b6 0x77c54588b902ae 0x289c370867d0f32)) (q (w 0x22ac3db80fd0dca 0x22643f4880901ca 0x7c1fe805f110a 0x248c1cf40e580b2) (w 0x48454740e79b1e 0x115c2f340eb9056 0x7a4214809e8243 0x1ff440a8d8f0d42)))) (q (q (q (w 0x27e09087d510fa 0x198c090c5cd0a45 0x34ec4fb85b90662 0x17c07280cb05a6) (w 0xaec52440e5803e 0x205c35b86670cfa 0x5b40b58b490dca 0x1ed4198828d1576)) (q (w 0x1ffc22b8a8f1afa 0x21ec5d587af1122 0x17c07287d91112 0x39602c801f07fa) (w 0x4963db801910cd 0x1fc40ae84390e2d 0xee44728bc10f06 0x1e842e688030b3a))) (q (q (w 0xc8c1988a050ff2 0xff4072855f024a 0x4ae02f8059003e 0x2f1c3fc80e71021) (w 0x39e02c87b507fa 0x24b209cc0191021 0x1bc06d87830892 0x200c402859d0b72)) (q (w 0x1fe43f985cd0b96 0x9441d85668283 0x1a7c0b486690df6 0x123442f87cd0d42) (w 0x644f28d8f05c2 0x1ed407381390282 0xff4072855f024a 0x4ac02f8059003e))))) (q (q (q (q (w 0xf9c4dc89f281cf 0x5046f78d3a8283 0x53e31e85b90afe 0x1bc5ac837700e5) (w 0x1ed45e387f9029e 0xff4072855f024a 0x4ac02f8059003e 0x16746a18d5c80e7)) (q (w 0x17342e58803100a 0x53e3fc87f70fe6 0x67455282db0391 0x1f3441381cf0ba2) (w 0xd6c039814f0032 0x7c1fe805f01ce 0x4ac07284ef00b2 0x39e21c89e480e7))) (q (q (w 0x3e840378dd30d75 0x35fc6ae414f8b72 0x39c3d1814f0f4a 0x1e843d387a91306) (w 0x17c092812b00e6 0x164072855f07fa 0x110c34f4073803e 0x2922095c9e505c2)) (q (w 0x230435b8a1316c2 0x205c39d86791162 0x34bc42e83310256 0x1cc3d788910ffe) (w 0xff4072855f0f6a 0x7e02c805f003e 0x2db478e859d0169 0x2bc5d588ed1582)))) (q (q (q (w 0x24141da401f803e 0x2d600f8a8680e7 0xd0a072c33b117d 0x16e418a8d3b06b2) (w 0x26145af414f8262 0x169a0acc81110d2 0xa84216411f823e 0x53c08f8d351d0e)) (q (w 0xc8413d8bc282e3 0xbac5c888530aaa 0x34ec1508e8682ef 0x53c01c8a7b02ee) (w 0x30c19d81711d2e 0x17c02c809b016a 0x16f47814039803e 0x3bc43b414f8b3a))) (q (q (w 0x11f423f85dc81df 0x9432686db08c2 0x5a40b38ad10946 0xe7c51681d50dba) (w 0x3943e6881115b6 0xcec04880f9178e 0x157c0618e6901de 0x17c02c803909de)) (q (w 0x16e40a74039803e 0x7c01c8d2f1e3a 0x30c10d8ba48073 0xe601c813111da) (w 0x38fa061c57917b5 0x1cc45780ef8b72 0x2e0402f88851042 0x6c3d1414f8072)))))) (q (q (q (q (q (w 0x6e3f887bf1032 0x1566f783e700a9 0x1fc42d380fd0af2 0x5c602c83fd0c7a) (w 0x47c6b580fd00a9 0x1cc2dc880b02b2 0xff402f863d02e2 0x5046f7405580b2)) (q (w 0x173407e887f0af2 0x18f402a885b0ffa 0x1641fe801f00be 0x1560a780391702) (w 0x11c37a844f16e1 0x38ca023c0590ace 0x2cf4039842d0b86 0x2e0402a8e87062a))) (q (q (w 0xe400f805f0c7a 0x145c2fa405580b2 0x12842b383b508a2 0x230449886f507f6) (w 0x5b433c88b10e2e 0x1ff43f887a11172 0x5b44ec41418662 0x5662c489c4829f)) (q (w 0xc2c2b3801d05d1 0x19ac35186f5027a 0x29a437286dd02d2 0x18f4061401d93e6) (w 0x17342d588028187 0xe419881718ff2 0xc0c1ff8a8c82ef 0x159c1da8e9d1422)))) (q (q (q (w 0x1bd438c813b027a 0x27cc37286dd0cd6 0x1c741b6413d81fa 0x4f41f380c30b72) (w 0xa8c02c83fd01fa 0x17c03e817702e2 0x354203ec039003e 0x167468c81df0b86)) (q (w 0x228445886f50ace 0x229c3db85c91172 0x1e820b8c8851042 0x5de3fe87f1029e) (w 0x2f6c2ce85c31a9d 0x53c1f38cbb062e 0x5dc31e801b027a 0x6e02c83fd0282))) (q (q (w 0xf9c5ed858d1a31 0x1eb440a8883003a 0x11c00d87d510fa 0x1ed40b8814102ee) (w 0xff400f805f0c7a 0x6e03e80590072 0x11c02285190859 0x2dd472280fd0662)) (q (w 0x1f400d8e871c7e 0xff400f805f00aa 0x2c4200dc0590072 0x1af446086fb076a) (w 0x15e465b40458d76 0x3e820a0c40d00ab 0x18f42dc8a97008a 0x6c0a08b8100be))))) (q (q (q (q (w 0x21fa022c039003e 0x11442d85cd00aa 0x36ca022c01b003e 0x2f6c0bc842d13be) (w 0x11c1f381ad0a32 0xc545ba813d01fa 0x2d47438e3f1a76 0x17c31e8b81008a)) (q (w 0x16401c83fd003e 0x3c8c3f940458036 0xb6c53089f280ab 0x15e40618c4707ce) (w 0x2d619880fd0c7a 0x1563f981db00a9 0x20dc0e781db115d 0x39140e7842c827b))) (q (q (w 0x4f419880470a32 0x17c03e805501fa 0x16401c83fd003e 0x3dba02ac0450036) (w 0xff400f805f016a 0x73c01c87fd110a 0x1544158e8700b2 0xf8a00dc01b008a)) (q (w 0x1a8c3b8867504d6 0x30c1f380790dca 0x1641fe80fd1e3a 0x11669787ff0662) (w 0x1567d088b30e75 0x17c00d80451121 0x1dc200dc039003e 0xb2c33c826b0ca6)))) (q (q (q (w 0x1fe2022c2ab0e76 0x39a402c83fd178e 0x564430407d8abe 0x2d619883e70186) (w 0x4ec06081a30acd 0x1b7433e866b0dea 0x29a44be801d0dca 0x1b42060c33113e6)) (q (w 0x1b740b48025078e 0x2b6c4ed8a8b1696 0x2ee2061c3fb0852 0x36e477c858d0eb6) (w 0xc5409c80c31c8a 0x18f41f38d3b17b6 0x1f3406080b5008e 0x39a400c84ef10be))) (q (q (w 0x1ed403e81250662 0xe41fe801b0abe 0x30e02f801f00b2 0x36ca09cc5c31b55) (w 0x61409dcd4f072e 0x2f6c06181391df2 0x2d469d8315008e 0x217c3e680c107ce)) (q (w 0x49403e80190662 0x7c02f863d1cd2 0x157c3da84ef07fa 0x2e9c01c80590036) (w 0x208200dcba7015e 0x3e433e88b900ee 0x221445587b70dca 0xe607587a4803f))))))))) (q (q (q (q (q (q (q (q (w 0x1e0a023caa71409 0x1ff43d0880b12e2 0xcec0234077810e 0x2d4c5098886808f) (w 0x205203ec6e50e46 0xebc644837f1efa 0x3e8455340398072 0x1afc33e8039162e)) (q (w 0x7c3a4804700fa 0x6c2ab855b0122 0xe6098805900be 0xdfc35f8fa10f45) (w 0x3ca45098b590e46 0x3e43dc87a70f4a 0x7c03b81310072 0x156c3a4855700b2))) (q (q (w 0x7e02f801b0122 0x75436e843b1b79 0x2b6c4ed80e5145a 0x27dc0988d231cd2) (w 0x155c69a855b00be 0x7c69a840d007a 0x6c048855b0aae 0x36f42218078803f)) (q (w 0x28b40ea86dd0e76 0x17c7348adb13b6 0xe62ab80fd0ab6 0x169c11e87c91e25) (w 0x348c73480451d66 0x34d420683310072 0x24400f830501fa 0x6c2ad855700be)))) (q (q (q (w 0xe60238f7c803f 0x4c401ec8310621 0x155c2ad801f1a6a 0x156c01e40458036) (w 0x7d469a80451d66 0x7e00d8557003e 0x10b201ec0591c11 0xe671f8e870072)) (q (w 0xe4022c0f91305 0x10b41988f7c8073 0x4c43da80771d0e 0x155c02c8e3f0072) (w 0x7c01e855b0e92 0x2c400d40398036 0x1fc6ac8b3c80ef 0x260c18a842d1c8a))) (q (q (w 0x155c3a480331d0e 0x22ea03ec55b0cba 0x2acc4918b3d02ae 0x391456d839f1ab2) (w 0x21c743842d1cd2 0x2a5c2ab804700fa 0xf403b863d0e92 0x156c01c865d00be)) (q (w 0x391201cc01f0036 0x156c01c8e690402 0xf4022801b003e 0xe600d855b003e) (w 0x27140fc826b1469 0xf403b8b750662 0x4c43da805f003e 0x6c2ad80590072))))) (q (q (q (q (w 0xe409889830166 0x6e00d855b003e 0x194c49880690941 0x26b43b9401f9182) (w 0x6c3b4801b0b9a 0x6c3b4801b1cf2 0xe62d1895c8037 0x105a01ec5990035)) (q (w 0x7340654045810e 0x1a622788c6808f 0x6c5d9842f0035 0x16f47cf8daa80ef) (w 0x3e2a03ec83d1a76 0x22c42d181d5011a 0x1f43fc8ddf0d6e 0x16e403780f906fe))) (q (q (w 0x155c78e8bc7107a 0x34ec00d8059131e 0x1fe419580548163 0x20f4058881100fa) (w 0x3c7469d8d23178e 0x1dc2ab803d131e 0xd8202ac01b00b2 0x2c602a807785a6)) (q (w 0x2ce2e6858b10fd 0x176c172835d0c61 0x3d407d858700ba 0x2d5c48489790da2) (w 0x3a0c430845716a6 0x1cac5ce80b30f9a 0x1afc36e86e70e6a 0x159c37f86f50dee)))) (q (q (q (w 0x2eac2dc84a706da 0x34ec691855b0abe 0x15402f8981131e 0x2eb202ec0590162) (w 0xf44c08d3b0b46 0x15602e80550036 0x156c4c082011a45 0x15401e80af1e3a)) (q (w 0x168c5258c3280ab 0x4c400d803d1a76 0x4c4525401b80aa 0x6c01e897480ab) (w 0x64c13f82548037 0x253449d88d30322 0x65c0ea403d962e 0x192c346405d8556))) (q (q (w 0xeb4398405f84de 0x121471b8c408163 0x6c02c863d04fa 0x16f461440b385a6) (w 0x1642b18b3d090a 0xf205ac01b05a6 0x2d201ec757097a 0x2d613e80590736)) (q (w 0x1641ad84851761 0x1642b180b50036 0x16ac5ba40b585a6 0x1c2440840c3816a) (w 0x2e22072c1090a4e 0x16741bb8157011a 0x19e41d781d103aa 0x219c75c801f0d76)))))) (q (q (q (q (q (w 0x1641fe81090e12 0x391452a805c81d7 0x158c01e80eb104e 0xff4061810905a6) (w 0x3b6a075c059016a 0x4243ab859d0702 0xff407580e505c2 0x3d60618059016a)) (q (w 0x5a41d980ad0131 0x299c35d802502ce 0x3ae4510801f1362 0x42438487cd10ce) (w 0x209a04cc2e107fa 0x39407a809910e2 0x30c08482d301d6 0x2b602c80b507fa))) (q (q (w 0x174075c8b316c1 0x14ec2dc806e80bb 0x34bc02e881701eb 0x424056882d0cf6) (w 0x158c05a83fd0186 0x1dc2cc82d300b2 0x6c5a18b1480bb 0x37d41a28c2880ef)) (q (w 0x9a2056c01b0c7a 0x3ac39d40b582be 0x14e40418c328187 0x1f14075c3e502fe) (w 0x166c5fb8dd10b76 0x7d400d82090b3a 0x307c79f80590ac6 0x3e6169805d159a)))) (q (q (q (w 0x37442dd80eb0fb5 0x3e42ce859b17ee 0x1640fa801b0ac6 0xb4c5668c1f1e7e) (w 0xb4c02e88a500ba 0x3c425e8bda81d7 0x16640718a3f13c6 0x11ac28782f30b5e)) (q (w 0x1ad41f280e902fe 0x37442dd83f5164a 0x2cc2cd8bf70092 0x16470c863d0ac6) (w 0x1ebc5668c1f1e7e 0x3ac3d2805d11ba 0x3ac4c1801b05a6 0x1dc1fe405d85a6))) (q (q (w 0x9c4056407780b2 0x2a446940ad9852 0xaac5208b1510a2 0x2b67ad801b015a) (w 0x140c4ee8e591615 0x30e4059c2ab192a 0x73405681cd13a2 0x44c6d040e393a2)) (q (w 0x3ae00d8bf31f16 0x541e6802d0b6d 0x39d405480eb01f3 0x3ae7ad801b0c7a) (w 0x103425e809913ed 0x38c1ad80eb1a46 0x158c7ad85bd00ee 0x1744e88059039a))))) (q (q (q (q (w 0x2b605680b281c7 0x38e02e80e31e39 0x35c406c8c511ed5 0x29045c28e6b1cfa) (w 0x27744b08d810142 0x6c1558b170b72 0x30ca06cc5bd1eb6 0x3e407dc01b1942)) (q (w 0x3d6c00d863d1cea 0x4e60848f8e824b 0x173425e8f150e11 0x4f60e6805d081a) (w 0x1fe475c810901e9 0x3d6c03b813d104e 0x16f406c81250b4e 0x1640e6856301c6))) (q (q (w 0x17478e805d13a2 0x140c6b38be080ef 0x16f464a8a41162a 0x38e7ad801b162e) (w 0x25da07ac5bd024a 0x49600d8b170472 0x3762075c0f501d5 0x3e207ac5cd0b46)) (q (w 0x3d47cd40f98016 0x1de02e80770b7a 0x2044293858b1045 0x3ad207ace19102a) (w 0x16f42b181191b42 0x3aa09ec01b00b2 0x1744e8813d0abe 0x219c75c866281d7)))) (q (q (q (w 0x158c03085b90242 0x3c7402e80eb00b2 0x157c4c0406180ba 0x1dc02e806101d7) (w 0xd246758eb480c3 0x4f600d85bd0c7a 0x4f478e81211f35 0x3ac030805d0b7a)) (q (w 0x2c52030c05d00ee 0x1642b183c30232 0xd6c05640778036 0x49406c40ad8abe) (w 0x16f40308077015a 0x33aa030c05d13a2 0x1de00d863d068a 0x34ea056c1091d99))) (q (q (w 0x2cb2030c06100ba 0x36600d81191b42 0x34ec69182091302 0x2f22075c06100ba) (w 0x13a427d82c50106 0x39d403b8edf1b8e 0x6c31e8f5b01c6 0x3ac0fa805d13a2)) (q (w 0x158c0308c1f1e7e 0x3ac4a080d900b2 0x3b47b240d980ba 0x2efc7cd854e81c7) (w 0x48442d8d030b72 0x38c2af80a31a46 0x364030805d0206 0x17478e805d1a76))))))) (q (q (q (q (q (q (w 0x1862ab8cb680bb 0x21c3fe8ae10f05 0x16ec5cf865081b3 0x172071c01b0b36) (w 0x42405a40eb8eca 0x2d640487991aa6 0x20d406c84431511 0x1c4433e86e30dda)) (q (w 0x2d42f685d50e26 0x2b43c140d988ae 0x147428f8f27096e 0x3b4488897881db) (w 0x70c2c083c90e06 0x115c05a80d9037e 0x4240408820816b 0x18f40198d8c8103))) (q (q (w 0x9ac1cd40d980b2 0xcb429d8925167a 0x17b406c8b750212 0x138c2168e451c7e) (w 0x1d2402c80eb0afe 0x3ad2076c09100ba 0x16f44e8806100ee 0x17407685571a76)) (q (w 0x1654043878280c3 0x103203bc37f157a 0x169c0b680771a8a 0x348c2de80610786) (w 0x3b44e88d3b06da 0x1743a4855708ae 0x155c15140618122 0x353a030c06100ba)))) (q (q (q (w 0x17406c85bd0b3a 0x3b42bf80d881db 0x212c07d40d980ba 0x173441e80fa81db) (w 0x3b669d85bd01da 0x4407c40d981b2 0x1b7461d859681f3 0x186c492871904d6)) (q (w 0x391471f85ed065a 0x3ac2bf84e3085a 0x42402e87490c7a 0x115c03080d90092) (w 0x1eac70740eb8122 0x17b4357840d0ca6 0xdfc38f89f10bd6 0x348c1e185a702da))) (q (q (w 0x3ac4e88d3b06da 0x1d242ab801b0c7a 0x364024810900ba 0x21fa048c09100c2) (w 0x3a1c42d85cd01c6 0x24442185b30a82 0x1742ad855700c2 0x2604147889e80c3)) (q (w 0x17602e855b00c2 0x8fc030cd110779 0x3c3c38a8f2e8123 0x16431e8a5d046a) (w 0x1c5403040d98036 0x174030c01b0486 0xe4414f8b3881c7 0x23a075c05d0262))))) (q (q (q (q (w 0x17406c801b0122 0x3ac61941218b3a 0x3cba075c59d0242 0x11a090c0590c7a) (w 0x3ae02e806101d6 0x496098883f1ae1 0x11a09ec01b1a0e 0x17424c813d011e)) (q (w 0x34ea0a0c01b01d6 0x2744098813d0166 0x7340758141008e 0xc1a023c0e300ba) (w 0x115c40987fb0dda 0x1e8447887a30efa 0xff416987af0f5a 0x11c02c805d0262))) (q (q (w 0xedc3db40b38036 0x1ebc3d687a30efa 0xff40928c970b46 0x11c02c805d0262) (w 0x17424c80b30036 0x35d462640b38036 0x26d419187b9097a 0x4041df8b510f6e)) (q (w 0x23c43be808f047e 0xff4059855f0f5e 0x11c02c805d0262 0x34445f140b38036) (w 0x17405981f50e2a 0x8a47d440b38036 0x32c02e80b30036 0x157c6bf8f3a81c7)))) (q (q (q (w 0x11c02e80b301c6 0xb2023c05d00c2 0x29bc7308db70226 0x17600d863d1b42) (w 0xf1a059c7dd11ad 0x306c18583fb0056 0x14940b489230946 0x2bfc22f86b70c52)) (q (w 0x38e196837f1d62 0x228c4c48c4b1c65 0x16431e827d00ba 0x2f5c57f40eb808e) (w 0x2dd459e8e3f035a 0x3ac02c8e191c8a 0x4065cc80cb1a6a 0x17cc79880a3061d))) (q (q (w 0x26ea080c0cb0202 0x44449f80e90146 0xd5424081b504ca 0x40410f859d1ae6) (w 0x11c31e80eb15fa 0x27da080c0cb0036 0x17cc691840d15fe 0x16e405c89990386)) (q (w 0x6c2de8eb700ba 0x16408080cb1c32 0xbb413d82588173 0x170c54b8c471316) (w 0x18f402e8d73036a 0x2e469d4125808e 0x2e60808f1d0202 0x52c14885b91771)))))) (q (q (q (q (q (w 0x2940f3826301d2 0xa5c57e8aeb014e 0x18f42e18e3300ba 0x32c10f804700b2) (w 0x10cc044413d8036 0x28c13180e90382 0xe9405380a503ca 0x87c2de8eb7029a)) (q (w 0x12544f640898036 0x17f417880dd01a6 0x15dc09285e3188e 0x87c09e8a970112) (w 0x6c023863d0172 0x35ca044c1010196 0x8a438a8047169e 0x22600d80cb0112))) (q (q (w 0x32c6b98f990b32 0x22602380890b46 0x38fc5ba83df15fd 0xae40a540b99c8a) (w 0x12c0f081e702a6 0x120414f8de7059e 0x16431e83551c66 0x6c0758089008e)) (q (w 0x12e2cc80cb0b3a 0x311450c818704b5 0x16431e8e9705d6 0xa7c6b880470036) (w 0x11c02c863d1c66 0xbbc2bb40d39322 0x3f1206ec04707a2 0x99c4c880dd196e)))) (q (q (q (w 0x22402580cb01a6 0x3ed41a78a968097 0x11c00d863d12aa 0x38ca069c059039e) (w 0x34c06582290e2a 0x16431e80890096 0x482025c01b008e 0x11c2bc80898b7a)) (q (w 0xac417683e88197 0xc64673891d04ca 0x26240238343175e 0x3be206ec63d04fa) (w 0x2dd405c81090e12 0x11c3ef8e690eae 0x16470c804b0abe 0x3ae6a781208173))) (q (q (w 0x32c06e8db90171 0x2e62cc804b011e 0x9d465183e31771 0x376023805904ce) (w 0x37405c80cb1a5d 0x17f205cc04b011e 0x16fc28184fb058e 0x3b7c18985e3058a)) (q (w 0x3ac02380590af2 0x28cc3a940cb8096 0x3aa06ec8210f6e 0x1f3407141019bd6) (w 0x2cf4084870910be 0x1d5c7228e3f16ea 0x5fc7d841219cd2 0x38642af8120824b))))) (q (q (q (q (w 0x486025806f00b2 0x166c7b48b250249 0x307c298808317ee 0x157c00d812103ea) (w 0x11c57e80b90096 0x3ac08085c30c7a 0x32c69780b90196 0x20e2ce85990172)) (q (w 0x1cb41d884ff0bd1 0x2e6023863d1a9e 0x39a2065c5bd01f5 0x16f405c40fb8abe) (w 0x17602e804b0203 0x32608480c90ff1 0x1032071c4bd01c5 0x38c43341219326))) (q (q (w 0x38e42f87cd1022 0x38c02c81211c31 0x12c03780591c32 0x11c06489f71a46) (w 0x17404180591c32 0x157c734804b0b72 0x20c2af803f0096 0x1760418f1d0096)) (q (w 0x20c03e805917a9 0xbb4557406f80ba 0x23540238ef504ca 0x3e7c05c407d8036) (w 0x6c1a4804b00fa 0x38e1e880f880fb 0x1f460f806f01f5 0x12c071805d0abe)))) (q (q (q (w 0x168c52580b880df 0x174037807d8096 0x1760418d3b0106 0x291c51785011431) (w 0xc82037c04704b6 0x311403781131f02 0x16431e82eb0d2e 0x1be025801b008e)) (q (w 0x12c722859d0201 0x15e42ce80888107 0x3af40fc4089808e 0x2dd471f8109065a) (w 0xff4025803d0106 0x174044806f00b2 0x20e344856c807b 0x34bc025803d01f5))) (q (q (w 0x237c627403d8112 0x3d7473b80a11b02 0x2860258047053e 0x383201ec5990079) (w 0x3e601e805d00de 0x1cec32a83a91a45 0x1bc1fe80f9007a 0xf469d805900ba)) (q (w 0x1284018861c81f3 0x3af42bb86e50e46 0x3ae425e81090186 0x3e441388670ff2) (w 0xf41fe80470c7a 0x3ec02e806f00b2 0xc601e8f1d0096 0xf402e806f00f9)))))))) (q (q (q (q (w 0xc601e8d3b0062 0x3ac13a89610629 0xc45668c1f0142 0xfc02e804b0abe) (w 0xc6025855f0062 0x24201ec9391695 0x12c00d808f1a0e 0x8fc7d4405d8062)) (q (w 0x3f12037c0310036 0x36402e80d30112 0x126400d407d8062 0x54202ec05d0062) (w 0x177c58184971c26 0x2e1405481351eb6 0x25846c082730522 0x277462b8a711cb2))) (q (q (w 0x157c02382ab0172 0x34c02c81310096 0x174037801b0062 0x1f469d805d162e) (w 0x155c69a8d188063 0x39a2025c27d0062 0x356202ec0310ab6 0x391471f842d065a)) (q (w 0x1740848b3d1d0e 0x38643a4804b008a 0xc42ab8d3500b2 0x3b4037c599008e) (w 0x35644e48dbc80fb 0xdb41bf832d08be 0x42469185a7081a 0x11c03e804500ba)))) (q (q (q (w 0xc42ad87490aae 0x17603780591c32 0x18f4719806f1f31 0x11c02e85a300b2) (w 0xc202ec0310aae 0x17602e806180c2 0x1fc01c83451a91 0xbac1e88da7189e)) (q (w 0x6c02c80331d2e 0xc42ab8d350e92 0xd145574039808e 0xf442bb82af00fe) (w 0xcc74b82eb04ee 0x155c023801b00b2 0x38ca019c0390062 0x2e7c2ba84e10b8a))) (q (q (w 0x166c2cc8315152e 0x8dc3a4863d1a6a 0x155c03084170036 0xe602c80470062) (w 0xe469d85b1196d 0x11c03084170066 0xe602e80310aae 0x1d2454b85bb09c1)) (q (w 0x6c018863d008e 0x150c2fe84f880bb 0x1be0188749008e 0x1bc2ba84910d09) (w 0xdf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128655813328993),(1,1805962143481282566),(2,129207717257351),(3,1761313),(4,118208171581585),(7,128649974784033),(9,878307491057991713),(11,70726625036956537153060919),(12,3247018813573319352345),(13,1826968),(14,90552084902863351710459217417332447690902122260537366),(15,1042382087327481035551121268758),(20,8486502173637977514081),(22,94018043199622),(23,1135009371148263485),(24,1835231),(25,122608097353885),(26,74357129242571347149774963),(27,135801901146166),(28,1826848),(29,1414163272303001611),(30,26296202859673312393682958),(31,1035951072483721249),(32,7084252369418885275673),(33,8265006138415519318049),(34,8302039241451532861494),(35,1826931),(36,12214255649),(37,127008559808695),(38,7379454322192350847116),(40,309515236545769524621889232925),(41,567608602161276519391595796357003050434577),(42,129208052883629),(44,1827031),(45,284745856294081232413839851546),(46,136355214254297),(47,30829084315358019092299782),(48,1827009),(49,480377561656052380061754597490),(50,70730683554865773608968225),(51,9113745541726030536793),(52,63774084003459423694667790),(53,8523260533453126893601),(54,127005002817671),(55,5111781306692317342933349368569970),(56,8080642278820653785222),(57,309514329630174497402702463008),(58,8486511197880870182991),(59,306284372701349540659086563992056210128922),(60,12618117929805699014681),(61,1892567),(64,5030577379782221039558510847983647),(65,51509653890049997393332488773183012898),(67,123707273224246),(76,2765583718229045281484811546594697111633395743),(77,16644784248),(78,157788308144220),(79,20463453957059604702082214708604249674469626601494),(86,284753715345052498620269723679),(87,6509830169),(88,6368961373795884011951493940174897),(89,2454411750218125035474440857845791),(90,103679242260488119116544672315743239088995413555801366804602028063),(93,1010262439826583786834803482646),(94,1108009763550158962),(95,5030619481231008661753662960197696),(96,11053721301619393815416615307103829986468274839574),(100,581898014015761143380039688215),(101,129207583129783),(102,916177787583101432530488442964),(103,217903743965654840185186394134),(104,1013430325769355422),(106,2072806),(109,309521584070576445756839034909),(110,41209840788751249626629652695998480398),(112,999917325514956935),(113,1925315),(114,5030592243527608045525211036254239),(115,284752808613758270704017924121),(119,16980574328),(121,6511203194343999572902320936321046),(122,5111781306087596138159010994724922),(129,9664471073),(133,15503933530),(134,4990042282019808936601927029932147),(135,389298149470488493894053819065873750753298),(138,309521584070535900715809177632),(139,1058472916696178721),(143,623991301078077651921723203609),(147,5030498141343689653481935330533408),(149,156544512056350575145378800630730953269270),(152,1581239),(153,963870386017198219),(156,93695994163116321102151711),(157,1022419931025875098),(159,1013412182954844214),(161,1013409982253522998),(162,1013431976714485814),(163,11053899711665533456799876105063947385685655412746),(164,66498926889056840163991697),(170,9335052420823920361630),(172,4464575984432851640345),(176,9150621011629736468569),(177,1008889883777048600),(183,14942272559708702466054),(185,222846737750257574251306500102),(202,1040451924875534483),(205,6862900449929494741025),(207,114852565094406978030247963),(215,1597547),(217,9150593972439249518625),(218,11611136139),(219,4766915968430546500521529831440523),(220,8265006138415385100321),(223,981886983817388059),(225,1135012671697158205),(235,215426352729881618392866275342),(236,846825948315481241548315213846),(239,9298276029017134923869),(241,1013430325702025369),(252,1945691394170093624),(279,123705729695889),(291,14429937823),(295,32040223802813787805122570),(299,107213860454534),(304,549957784193497929607120731413282958934050),(306,873793445264703622),(308,27808651527870649867649046),(311,1324114368224616454),(316,129208120000654),(321,1035927981128999046),(334,1342130966025822218),(339,12282085511),(358,11140423695),(364,30225064172449968842620944),(371,11289920813158069854226),(380,113648177448559561736388662),(387,15791282185049337159706),(388,1116976275706552375),(392,864778000074915873),(394,1917097),(397,571995401502796124848812802183),(398,1035930179481075739),(403,123617129618052973334986786),(404,11806208971389213605905),(407,126453636219014),(416,9298167937122211668057),(422,136902151184556),(424,1008923974476439630),(425,4503170349348655976491721879011392),(435,68010157901031067291451425),(438,16913318012),(451,127005875232883),(458,1013393482733314071),(460,1892524),(465,869287097797959825),(480,15503556779),(483,2028471242300489109506482273075206),(484,194620672491619),(491,1805998431794724936),(492,1121522766153703624),(505,69823546725023105737212018),(507,126457260597382),(510,14362787926),(512,986406526230118514),(513,1040453574143320214),(517,86747548518508491603918870),(518,16644882552),(519,2028466290842674116885172300431366),(522,9076811512392851906713),(523,1013432524591038578),(528,15772467324),(529,8634076146023963771018),(533,8265006123571307733025),(534,16913350780),(539,3394610780561505247258),(558,106115221397649),(559,19647258430245742634549270),(564,74357276834540539056701554),(566,120410953375858),(569,38884340917427581238689006064270499872),(570,15503966322),(571,2040026),(576,127004868599943),(579,6490995069910369124448569723273248),(580,37783396411920545545977885),(582,299616248301339463385859964953),(585,123709823868961),(588,12953297049),(590,3579439765654531617179110517549393493321203744),(591,579412155650027063224675123222),(594,9076766460451847463027),(595,1135033564565086301),(598,9150287688076464742427),(620,14564114486),(623,9187491980682326179997),(629,74961702850856956909060248),(636,1099002568859426930),(638,103916399558813),(648,15503646784),(659,9150593984536695742522),(665,139103322202307),(667,1139532216458084546),(669,309519768837001462063827255318),(676,4464634519132641353760),(678,74960485185550222390427680),(679,1135043453391888462),(680,37783396492986988307562525),(694,93702598165047054264844328),(700,129208120270962),(702,309521584070553915114050027549),(703,15705333875),(705,69823768112991732306780275),(713,581901339741973879114210467866),(714,299616248522722925113529073690),(722,309521584070553912365539541018),(723,15436562490),(726,5030513005691067746080268904292378),(728,15436898486),(730,71284962681374712409746537798017736727),(739,8191178615430451536019),(743,222108463185998),(750,36574286124867380379582496),(760,52177188911502288994206703165536436283),(761,1008911880117420065),(763,999919524538212491),(764,1288072926284996634),(771,16577781874),(772,16577650802),(773,16577388658),(777,9150697576126098096243),(793,27506087995559712257204246),(796,6288101630491383426676629151612953),(801,13651153631026661179442),(802,1769933346462318598),(803,1787947744971800582),(804,14315123789751604543522),(805,1823976541990764550),(807,15089887040847405711394),(808,8302025737250526142609),(809,3449143),(810,3514655),(811,3547451),(812,2535600816705977789725482202652727),(820,3514649),(822,11409694859),(829,9150593972441799458873),(830,3547423),(831,14499591230488700059682),(835,14899667058),(842,14351814606019314769930),(847,16926990841650492131688462),(849,3547447),(853,3383611),(857,14020088512500852293692),(863,3547457),(866,1824012830304206920),(867,1035908187906162790),(868,10469826588),(873,8191340768109532520602),(875,3187027),(878,3383639),(881,3514711),(883,3383643),(884,6862900447730471485473),(885,859166961513258265664530341919),(886,3514715),(887,999886538988003467),(889,1116972981198831736),(893,3514721),(896,571983612040409045366091284506),(899,7084369463005371957271),(901,1035948325248360595),(902,3416435),(903,3449203),(906,106114214789273),(909,1035907084434268175),(914,15436316700),(915,11585118278274758623261),(917,3416445),(918,12013895848),(922,3383667),(924,15503909023),(926,1013431975707672733),(932,16980386015),(939,1117021365481447511),(942,684627416971264024),(949,931007081019835672894481784888),(952,11437526309087280939033),(955,8043618185727237677083),(959,1053948428160434336),(960,284745856257174233466464870422),(971,931005870987166365753912754266),(974,94907539740198321588387890),(984,1445724205970063389),(986,963870386419859479),(990,819735405792378934),(992,837749804301860922),(994,864771402066083904),(999,80273610948686),(1005,1008886590141939808),(1007,864778000343646241),(1009,106114349072544),(1011,1053948428160327837),(1013,209465086214232),(1018,127006076665914),(1027,9150449853955188408377),(1053,3122240456195116056904715727660354541403062278),(1074,37783174906860529969782809),(1078,76171477090079191346675864),(1079,15975398314778928021559),(1082,1013430877135978650),(1095,477879613958434222971333853206),(1098,3247018813574862864415),(1106,1053965470993203233),(1110,777502511240898437642916806682),(1112,3383583),(1115,702645114417717281),(1118,19647110820264355939172366),(1120,3449209),(1122,977399330331181209),(1123,26599578134303431016497166),(1124,999886538988011665),(1125,8301904116418267545624),(1126,3088695),(1131,86441553801713007995387935),(1132,10551947470165694996494),(1136,123705729663121),(1137,11437526296992653131814),(1141,309514328670813196232205615135),(1142,1008911880251703329),(1143,123708011643033),(1144,869281600038445086),(1146,1013430325702033561),(1147,309521584070576447957808676896),(1149,15503966423),(1152,684613669787197518),(1153,9297875165764312416380),(1155,37782510945674365168451609),(1157,16711925874),(1158,3416379),(1159,2580767),(1161,1134987379708313724),(1162,6862904954082770862138),(1163,930978063257944152151251673116),(1169,3383607),(1170,4464634514184503345174),(1171,36574286084320138514333728),(1172,8043600154838469697559),(1173,74961333740315296645193758),(1174,869287097595772944),(1175,12654984380961251581974),(1176,3449175),(1177,299607786041985620508739362830),(1178,126034796857414182844719159),(1179,16711901399),(1185,9150593984536427307062),(1186,8671010166568365080690),(1187,37782326473739374294351901),(1188,2089306092920087586909012038434833),(1189,1747451636638908488),(1190,136351992373368),(1191,999886538988003475),(1192,8191196629828960985235),(1193,123709487775768),(1195,7084387480707046834209),(1196,6862891440529069260833),(1197,37781108803955435071840278),(1201,74356870758439948632899730),(1204,94912114339021036592758839),(1206,986406526632845459),(1209,623978001565770236149292228686),(1210,15436283928),(1213,8080642294216836841666),(1215,127005875323022),(1216,15436333086),(1217,15704768542),(1219,106113610784921),(1228,1135030266030686301),(1229,1013428126678778013),(1230,986375740105891990),(1231,968361341596418201),(1233,37783211921949166198521888),(1235,3039543),(1236,135797337276502),(1238,1925351),(1239,309521584070553915114385768480),(1240,284752808613717738307371589654),(1241,299616552599018869327990562838),(1243,15771885707),(1246,135797739929686),(1247,9150639008432972570679),(1251,1116976274834137143),(1253,9298028310144627318940),(1254,4237620758467613838740568924691081802153418784),(1255,135797739798606),(1256,15436898419),(1258,129207784136843),(1259,74961665682618988334882871),(1260,36573252922518678815326230),(1262,15772115086),(1267,1116999922856960055),(1268,8264979098125117898785),(1270,623988277804297944960393756820),(1272,11585073225236054728730),(1274,122060489121946),(1275,15436529718),(1277,26297162157928485549760538),(1278,864776895596863519),(1280,1396207697464320022),(1281,1013431976714739923),(1282,1116998272919207993),(1284,11584848044704326213661),(1287,1013431426891710658),(1288,13872496542762007986201),(1289,113643639274792352479641625),(1290,16577781930),(1291,129203757637771),(1292,842273747041992818),(1293,4766915968734585979564082393727114),(1294,1013412731167121555),(1295,1139544861244612796),(1297,9076798001593970139286),(1298,1860034480363323414),(1304,36574249186331140179812377),(1307,18136064199188913963876374),(1309,8634076146574324023500),(1311,9150593972440189042721),(1312,8670987648568349089959),(1325,986376289995956359),(1327,1013428126678753425),(1330,26296202859679909463449626),(1331,16926990841650492131721238),(1332,26599578080272879938953242),(1338,1761394),(1341,4612122915974116999197),(1344,12953395360),(1345,123709958094937),(1346,74357424408491479600349384),(1349,10551929453568162258970),(1351,299616249482075199291347124249),(1352,4503237210804313755287719671758870),(1353,581901340000777810078749704306),(1355,1135043462049587314),(1356,1008911880117485601),(1357,123709957054553),(1358,11437373169657520209951),(1359,4464508418343074988064),(1361,123709958037664),(1365,4543789635498434097596882393235481),(1371,65894390138245978464043143),(1373,37783396492984790827851801),(1374,37783396492986989851140125),(1375,16711999710),(1376,1008893188419813409),(1378,63145348291007673556275872826944610333),(1380,1515692),(1381,106664037671058),(1384,12618117929806504124441),(1385,15503966391),(1387,1013430876934234265),(1391,1008913531800780833),(1394,986406525491798130),(1395,999886538987978891),(1396,14942425704640249831496),(1398,8486340029207381065789),(1401,111838699131638170830815282),(1402,76171477279255118197964914),(1403,8043428983966091452445),(1404,106115489833105),(1406,1107992723200589938),(1407,299610809352780439751368302624),(1410,1819510327235371014),(1412,8523395679932774531207),(1415,8670983144970533838963),(1423,29319808829438023770046493),(1424,579423041886100378984556101747),(1426,995415927595483293),(1427,16510574751),(1428,1013431976378761369),(1429,74355800919345115539062899),(1431,136903426326701),(1432,14351832620417824284678),(1433,11806479192865622130720),(1435,11806479192865622065184),(1437,351604291002770912147912523802),(1438,15704997946),(1439,299616249518986732075724759071),(1443,6862891436133170233377),(1445,10551929453568162258958),(1446,27808651527885493341773846),(1448,9334921783996650299422),(1450,67101249760374973569048718),(1452,309521584070535900715876286496),(1453,9150287701274698194977),(1454,5111781294601472406989464989786182),(1457,8302039241451868405824),(1459,16711925943),(1460,127008626802784),(1463,37783396492986988307603485),(1465,963203790936997240536834424849),(1466,15704965174),(1470,123157517303862),(1473,100065222598710),(1474,129205167079578),(1475,8191228155026352578705),(1477,1711436584052023325),(1478,94905288935630121780789279),(1479,4612100385331193708576),(1483,1008911880251097121),(1485,11806479223652350337056),(1487,1013431425616593053),(1498,14315123814493904920648),(1500,128655344107686),(1506,981902929220067463),(1510,309520072249075010235386822685),(1511,15503540393),(1514,69521499733057130297819167),(1517,4990044759108075033841701747089430),(1518,8523382168583801094294),(1522,74357424408490929508499599),(1524,128658364006506),(1526,9150301219222755262584),(1527,842273196212314227),(1529,873778601589293190),(1536,8191340764260302307484),(1538,11437499272096421175334),(1540,1693422187489157176),(1545,563016481659912248),(1546,67103463626397585247453299),(1548,8191075032089131860107),(1549,12617969311018801094687),(1551,1008911880251637793),(1552,837756402579128347),(1554,26296202859679909463449614),(1557,999887088878010503),(1558,999887088878035079),(1559,986376289995923603),(1560,106662426919046),(1561,1409192),(1562,9076770979995400265878),(1563,837748702038319162),(1564,102264245854266),(1569,105564660367424),(1574,36574286124867380446691360),(1577,7158106903557298151558),(1579,12416532649),(1581,9334894774494520754291),(1582,8302034753247350628509),(1583,123157785739322),(1588,871585959134110364018242494496),(1590,1035929631335989407),(1591,968361891486474387),(1593,87420973473808),(1595,118208171556999),(1596,106690950599804599530684447),(1597,97024930938033243708383254),(1598,118209782366343),(1602,1116971880478941263),(1603,136349106503777),(1605,103371643899066700337438802),(1609,1058470171877269642),(1615,15503450247),(1618,68009235451219798876430481),(1620,48060594305462168882036760),(1622,8265006138415116664865),(1624,8670969634721742692491),(1628,1013431976446140561),(1631,8486511173142261317665),(1633,129208119705630),(1636,9150422813659485626426),(1637,9150404799260976144438),(1641,1117015863091470423),(1644,1117015867252736089),(1656,9187347845151808798750),(1660,15503556775),(1663,123709756276893),(1664,1013431974969450649),(1666,123709823377553),(1670,37783211921949165929889821),(1671,8634085138376321482785),(1672,1548456),(1673,1134986279256858703),(1674,138548129792097),(1675,85771571437596),(1676,15704998054),(1677,13624623275),(1679,1035907085978312783),(1680,114852565094406981922807837),(1681,15436611648),(1685,871585959133831136440144814112),(1687,15705309280),(1688,8191178614880561479833),(1689,123709957882016),(1690,15772475610),(1691,136350985945208),(1692,176480005816380),(1693,1917158),(1695,15772000422),(1697,106115557187752),(1705,9150566931049000927325),(1708,309512515282083774287235506198),(1709,9150548930945954291766),(1714,14698602610),(1718,103367622207080622914215958),(1720,126456052400296),(1726,36574286205931623916429337),(1728,986394983572783259),(1735,11437499272096421175318),(1739,70730683852144030945763359),(1746,11544125608),(1750,11409891463),(1758,981886983951990811),(1760,352295),(1761,15385102504420222361626),(1762,963853886832238615),(1767,86446239720617418101612566),(1768,15503335559),(1776,94911671576630870917136428),(1779,11409809553),(1790,999887088878043281),(1791,8301904116411758010391),(1792,15772434571),(1793,9076838540038198575247),(1798,126456051654710),(1802,13909362977973501091862),(1804,1753174),(1805,15436529834),(1808,1008911879848984609),(1809,1121520016971808928),(1812,123709756547229),(1813,8458373909005213131386417303740447),(1814,4612208471722317774880),(1817,9076779986643154436210),(1819,74357461265927187211624563),(1822,2398346975798534291481),(1823,16644915320),(1824,11806461178467179749408),(1825,36573585103549434169655327),(1826,15705047104),(1827,9150404801458388541468),(1829,1116971880478400527),(1832,10551893412126692392977),(1834,8080281956762583310425),(1835,309512515282083774287235506190),(1836,86871284777103),(1839,319503),(1841,1917123),(1842,842259452384034894),(1844,1294366),(1848,12987052816778924843040),(1849,106394769987741230205435936),(1852,128653061644312),(1853,15704719384),(1859,15705260122),(1860,106114483200033),(1864,7932964726946336424000),(1865,116010692010099),(1869,981870485908709403),(1870,206716307021912),(1871,126456388042925),(1876,702640713217089569),(1879,13872496532316647596087),(1880,96718677800160054364004384),(1881,1116998822675087512),(1884,1116998272918601785),(1887,111829881506892948957519927),(1898,12953518253),(1899,8191219146726578593823),(1900,106115221364881),(1907,1116976276981882958),(1908,9150566947541339070491),(1910,106394622395774242019573792),(1914,15771771019),(1916,1134992874514653262),(1922,916113412467674390415538610231),(1923,8043649714780571410522),(1932,123709756268701),(1933,7158160953350030549130),(1934,15436873824),(1935,5608458783280471924752),(1936,1013431976781693088),(1938,9150548933144977547322),(1939,8043618171438351753274),(1944,127004935708817),(1947,7158178974346951868550),(1948,8486466127797655748697),(1950,864777999538044961),(1951,1008911880251736097),(1952,10201391128),(1964,15704752156),(1965,129207784661131),(1975,15436824666),(1976,14631141544),(1978,127008761233591),(1982,309521584070549423609117614102),(1987,1400667868462891030),(1994,27506087995559712257204238),(2002,15504007338),(2003,87971199066247),(2005,12953542816),(2006,139103322177696),(2011,1013430876867403933),(2018,1917100),(2020,999887088878067851),(2022,999899733798363233),(2023,26599578120805276585287706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5c02580cb1a75 0x18f402380310e92 0x12e018855708ee 0x163416480bd1595) (w 0x21468c8149016e 0x19403ec5750ca2 0x34d42cd8e45173e 0x7d42ad801b0c7a)) (q (w 0x155c02384170072 0x304a03fc5cb0062 0x15d42d884f90bd6 0xcb402e837f010b) (w 0x348c69d85a706da 0x1d2401c81f500fe 0x18f40258afd008a 0xc42ab80470136))) (q (q (w 0x166c5cf807c808b 0x7d400d863d1a6a 0xc42ab80470072 0x34ec02e808480fb) (w 0x3ae479e837f00fa 0x114413881110d2 0xe40fa855b0136 0xc42ab8749082e)) (q (w 0x18f4023804b15fa 0x116018855708ee 0x38ca025ce9d1131 0x6c02c863d194a) (w 0x7d40188557008e 0x1d2454b85bd0072 0x16631e80470062 0x1d242ab804700dd)))) (q (q (q (w 0x17601c81f50062 0x19418a84fd00c5 0x7d42ad801b1a6a 0xc42ab80470072) (w 0x2a5c02e85b10b96 0x11c01987490c7a 0x3a7c7b840638062 0xcc03185a30b32)) (q (w 0x3992019c0310aae 0x6c18a813b1f4e 0x17402c803903ea 0x3dc42a18b2e80b3) (w 0x16427385a30aea 0x2d8c019883d1e7a 0x156c2ab801b008a 0xc420b803903ea))) (q (q (w 0x1a1c00dc061008e 0xce00d84748063 0x27c201cca751c31 0x20dc40488af06fe) (w 0x11e42b8d00808b 0x297c3a54059872a 0x18600d8ad280bb 0x1fd2031c1df086d)) (q (w 0x131c0a340658b86 0x10dc626816b0992 0x19441185ed0a32 0x1efc41087f1100e) (w 0x34da037c8171032 0x3e5203ec59d0b86 0x12ac34a844f012a 0x1324033840f176a))))) (q (q (q (q (w 0x3fc0828e190966 0x299c532801701e2 0x10dc170832d0a2a 0x34bc3f0889716ea) (w 0x6c0b685cb0b72 0x170c2ce8c42802f 0x1bc03e801700cf 0xa1c041401780c2)) (q (w 0x1af435083b3180a 0x299c1bd83790b6a 0x202c170832d0b2a 0x10dc28c87ed1136) (w 0xdfc2ca407f82da 0x1fc44987ff0107 0x146421b407f82da 0x2264168839010b))) (q (q (w 0x5b400b806300fe 0x5e2c2806100de 0x16741658e371b49 0x75a037c60f04fa) (w 0x42437584f70882 0x115c0b6806f0092 0x386476b8043147e 0x6c0e68017000e)) (q (w 0x19e4460861a802f 0x386452f87411ca2 0x34043b083951afa 0x15f203fc01b101e) (w 0x17b403f87851e4e 0x1fc440385b91046 0x172c4068821103a 0x1dd203fc061002e)))) (q (q (q (w 0x26fc24684731a02 0x3bc2dc884f16ea 0x13d2047c01b0b96 0x340446c8d530882) (w 0x1ac43bc86550dda 0x2024457804510ca 0x6c0b68855106e 0x1ccc33e810e8123)) (q (w 0x2d403b8d2108b6 0x21c3dd880b0f06 0x5b42e5833b065a 0x202c3d8878280ef) (w 0x5b40e18595075e 0x299c1bf80588137 0x26c04382e10b2a 0x6c048816d00ee))) (q (q (w 0x1d8c680878680b3 0x1fcc41c848d16de 0x23c0488059104a 0x1614030807f02da) (w 0x1ef202cc01b002e 0x203c42a806f167e 0x144c0058011002a 0x386476b85711a66)) (q (w 0x5c02c81f5000e 0x386200ac01b039a 0x1fc453a801781ca 0x365a02cc0150062) (w 0x202a03bc5cb0b72 0xd0203fc7ff010a 0xe2042c9d914ea 0x356404240398212)))))) (q (q (q (q (q (w 0x224196816d0072 0x5b403b806300fe 0xe600a803100b2 0x1e5202cc5c317d1) (w 0x35641ca87b11a02 0x164216848706fe 0x2cf44278b75137e 0xc401c8d351c8a)) (q (w 0xe600d80150b96 0x343c2de859d1c65 0xf9202cc0070c0e 0x1cf42cd884f1546) (w 0x7d43ef80591a6a 0x172c0e680150072 0xdfc2a440158036 0x5408540398bda))) (q (q (w 0x1fe47588868802b 0x166413881110ce 0x7344088dbd0b59 0x6c23a8061002a) (w 0xdfc3f5862c80c7 0x34044fe40778bda 0x734188883d172e 0x5403180858036)) (q (w 0x19dc30b8934802b 0x18e05688d714ca 0x192a043c3c90199 0x34e459b4089820a) (w 0x321468a837f0bda 0x2260b38088811f 0xdfc2e786ab0076 0x1adc17080830a76)))) (q (q (q (w 0x1643fc8eb910d2 0x161404787cd10ce 0x195434a8b72811f 0x2c419286b10c92) (w 0x1a42048c2d705aa 0x41404dc29d0c96 0x24429d88eb0143 0xb5406e816902ce)) (q (w 0x1d4c72588af05c2 0x73444c87e91012 0x9844d3856c8123 0x32c43de40b58d1a) (w 0x12ac1f8846f164a 0x1fdc30684af1612 0x1845c140b78036 0x344c1bf85ed0a92))) (q (q (w 0x317c2dc808f0122 0x22205cc5a900c2 0x20c29d85cf02d2 0x1f343fc8eb910d2) (w 0x161404780910172 0x16e462f80610b52 0x23e2f685488113 0x224444980390ffd)) (q (w 0x317c2dc80890123 0x1b5c043408980c2 0x131c362894b0e06 0x230430e8445088e) (w 0x1adc35d849b0e6a 0x13bc2c283b3002e 0x205c4088819002a 0x1f0205cc8210bda))))) (q (q (q (q (w 0x13c5ee846f1f4e 0x70c1c6823302e6 0x55c41187bf09de 0x41407b87610bf2) (w 0x249433c80f101fe 0xb64143861b1182 0xe243df88190156 0x5c04788230716)) (q (w 0x19441185ed0172 0x204441087f1100e 0x22403080150b52 0x1c0c2238ae8802f) (w 0x142c22785db0792 0x13e00d85a90a26 0x1adc0ab8735171e 0xdfc1708b3700b6))) (q (q (w 0x1ca4027863080b7 0x2c435786ab0e1e 0x55c1bf82e10b52 0x14ec15a80a0809f) (w 0x5a40b3804f11d6 0x13e02d82e10b52 0x11435886550bf1 0x22bc3f48899009e)) (q (w 0x21a027c8671012 0xf5c25e87030db2 0x111c29082f915d2 0x1cac46086b3088a) (w 0x1adc35c86bb0e6a 0xbe202dc5ed1002 0x75407880b71286 0xd8c0ae8783087a)))) (q (q (q (w 0x1cbc33e86571182 0xb6415a862d0e66 0x2e6c59b8b330516 0x202c1bf85ed00b6) (w 0x161440087bb09b2 0x1b4a02dc5a909de 0x21e00d8cb11436 0x55c45e82cd1159)) (q (w 0x1e6c2018b25010e 0x282413580f11c32 0x1aac4718d8f153a 0xb841d986b71246) (w 0x28600d8857065a 0x12bc1f88b25010d 0x183421e869f01e2 0x1c64310876b0966))) (q (q (w 0xb641438c051246 0xb84055837b06f2 0x215c44d87ed065a 0x6c0ae879b02ae) (w 0xad432580b4810f 0x363c1af8027050e 0x1adc49186ab11c6 0x5a40b380871c82)) (q (w 0xcb417085a90b0a 0x26a043c89b0fda 0x24340e988ad012a 0x3014350869d0caa) (w 0x3fc08282d9050e 0x1654533837b06f2 0x1fb444d80a1010e 0xcb417080ab0b52))))))) (q (q (q (q (q (q (w 0x16e4027805b0072 0x18404480ab002e 0xf1a02dc585002a 0x41432184c90a4a) (w 0x1cd45ac89a302d2 0xb841bf80830a76 0x3ae42a788690d6e 0x217c3e680590ff2)) (q (w 0x16e42c2804f00b6 0x24400a8061002e 0x5e03080170b72 0x11a4083806915e9) (w 0x15e430381571662 0x5c23a404f8036 0x6c31f40178036 0x1a6084853a80b7))) (q (q (w 0x3f3a00fc109003d 0x12f40848a9102ae 0x14443f9807b1c32 0x209c4168837002a) (w 0x1f12043c01b002e 0x3a4418d84ab08de 0x6c412860d118a 0x2247218e188113)) (q (w 0x107428887f3017e 0x540e680870832 0x5c413882d106e 0x252c0278a68810f) (w 0x11142908439087a 0x1fcc2238c791ce2 0x20e470c84bd0a22 0x5404385b9128a)))) (q (q (q (w 0x203441787c3104a 0x5c413882d106e 0x13e2cd8a0e802f 0x256c3bc8d010f31) (w 0xb8403e88af10ca 0x34441088090212 0x21e00d8e19039a 0x130429583c71449)) (q (w 0x56c04b84430d6e 0x390422f8b591346 0x20640e187851266 0x208c2f681090f7e) (w 0x2a2c0ab88748113 0x7c55d8679089e 0x2246808cc90ec2 0x6c0e680d11046))) (q (q (w 0x20443f888070b72 0x1ec043804f1c32 0x5c0e680d100c2 0x1a43cd401f802a) (w 0x512034c7831c8e 0x70c034815d0b2a 0x110c5ae40698036 0xb8429d8c2510d2)) (q (w 0x34040a18a051b8a 0x13c00f85b900d2 0x34403d8e19010e 0x1840e68015002e) (w 0x1e1a00fc0330036 0x1314095404f92b6 0x42441b8763140a 0x13c41c40698fe6))))) (q (q (q (q (w 0x73406885b91a02 0x6c40687f305c2 0x1ec70c810900d2 0x5c00a85110fe6) (w 0xcc00f8827101a 0x1c0378c1e802f 0x2da200fc017039a 0x248c38c876b0b86)) (q (w 0x12433d82e1153a 0x28fc0218e19003e 0x5c0e68209000e 0x124a00fc01b08ea) (w 0x3441b3804f8a6a 0x5c0e68015003e 0x1a62cd8b24803f 0x3a44f6406f904a))) (q (q (w 0x7d4033806b02fe 0x255c037882d11da 0x5400b801f039a 0x1ac027895680d7) (w 0x5c00f81cd002a 0x7e00d8c00802f 0x38fc216832d135d 0x166c29b81c316ea)) (q (w 0x5400f8513002e 0x1a200fc061039a 0x5c00a801f1cc6 0x7e00b81cd114a) (w 0x5542e0897b1475 0x262027c59b0036 0x1a60e68e19097a 0x1a402780390859)))) (q (q (q (w 0x34bc59e806116ea 0x5c00a81cd1c7e 0x5c0e688a5003e 0x1da00fc0171c8a) (w 0x7c0194069897a 0x1ae2008e18803f 0x166c29a8013141d 0x7c00a81cd0926)) (q (w 0x166c7318a0e8027 0x1be00b801f002a 0x13c51d8a031641 0x5c00a81cd0b82) (w 0x21e00d806f003e 0x38fc5ba808f0859 0x18400b80870386 0x22663d83ae810f))) (q (q (w 0x287c51d848b1641 0x13e00d85c1009e 0x13c59e853b0859 0x28141ca808906ee) (w 0x73404381431a02 0x18400b801f002a 0x20a027c01b00de 0x215c284808782ae)) (q (w 0x203c29988550fee 0x1bc02783cf079a 0x6c030801f002a 0x5c722801b08ea) (w 0x5606a80138026 0xa400fc6110949 0x383402c404f8036 0x12f435f8e19009e)))))) (q (q (q (q (q (w 0x268c47b8733065a 0xdfc20685ed0d66 0x3862037c5a706da 0xdb478e804f00d2) (w 0x23c401404f8b4e 0x13c2a6837f0b9a 0xdb420685ed06fe 0x5600a80130b4e)) (q (w 0x1dca027c0130819 0x1a600d87931a02 0x1a2044c0130841 0x4c69d40699096) (w 0x4c2d340898112 0x25619d89748123 0x25408a8a9b1345 0x25600d837f0bda))) (q (q (w 0x144c00d8a8300ed 0x1ae4395862f012f 0x2661bf85ed166e 0x15c15a885f049d) (w 0xc740e983630e36 0x1ccc33e8657039a 0x12cc2b9862d0482 0xdfc2f685a900ee)) (q (w 0x26400d8339066a 0x540448091012a 0x20f203bc04f0026 0x340403480998b9a) (w 0x26e00d8137033a 0x26c03b80971345 0x17b4048837f012a 0x22400a8013009e)))) (q (q (q (w 0x348a00ac0131a76 0x5600a804f8026 0x6c3058fcd063d 0x6c097802880ef) (w 0x1dc08e8768812b 0x1aa04bc3230676 0xa9a035c0f10212 0x34043b440a195ca)) (q (w 0x1da055c01b0f16 0x383475c4077812a 0x55c0794095865a 0x395c1a2876c8163) (w 0x34fc191808d0e5a 0x3f3403b82a718fa 0x16203bc01b0052 0x182403b8e2b0d72))) (q (q (w 0x47c00a8d3b06fe 0x3dbc0b68437081a 0x189c00984a70122 0x25c01440598112) (w 0x2bfc25e87f900e6 0x129c21b80591c32 0x189c206837f002a 0x4c7b7816d0112)) (q (w 0x1b2202cc01b0122 0x38f41ca80690136 0x1a6414e825f05ce 0x1ec432380030d1e) (w 0xd8c12880c700ae 0x1adc01086ab171a 0x2545998e571ab2 0x5b402c8f1d0d0e))))) (q (q (q (q (w 0x34ec20685a91ede 0x2241bf80150026 0x2a7a001c01b0122 0x39540508bd5012e) (w 0x6c78e837f0052 0x12f4058845e8043 0x2ccc6b28e190192 0xdfc78e8021012a)) (q (w 0x2440448003081a 0x34ec00d8013002a 0x2b443b440218026 0x8ec285871b089e) (w 0xc7467f809b0a6a 0x32422f81d502ae 0x1adc70c88b10dba 0x1a1c04a8b331aca))) (q (q (w 0x2241bf8013081a 0x73400a80030122 0x4c69d801b0042 0x288c5494003809e) (w 0x5600d860908da 0xc10480131e39 0x2142e680688043 0x4c010820103f6)) (q (w 0x11c3bd40038006 0xc69140218036 0x6c5b340038026 0x118c2678a848027) (w 0x37fc2b940478036 0x93402f404f8036 0x6c65c40578512 0x17e12188f480b3)))) (q (q (q (w 0x363c0b380570619 0x1b14582405785c2 0x114c1fd802b0852 0x231c02584a30ace) (w 0xc342e9861880ef 0x23043298d1904d6 0x4245a588c70cf2 0x20ec7764085897a)) (q (w 0x9457c86690df6 0xc3406083770d42 0x9ac3b48309093e 0xb3c16884990536) (w 0x23442f87cd1842 0x425e80850b96 0x5a41708e3f039a 0x4c45ba8109111e))) (q (q (w 0x23bc4654085967a 0x2261918331077e 0x26c42218e291841 0xef412188ca8123) (w 0x2441af84c506ee 0x1a74167890d0536 0x2246128d8f011a 0x223c0ae80851a5e)) (q (w 0x2cf45ba82e10212 0x13bc0e681311c7e 0x202c06d8782810b 0x11242ce85b9125a) (w 0x4c43fc88091286 0xa2403b40918aca 0x194c49886f50272 0x1a7c33c88b11182)))))))) (q (q (q (q (q (q (q (w 0x1de17081091696 0x8c0128f870619 0x962c782d08047 0x1dc046801b0c7e) (w 0x12b444740778b0a 0x1dc66984bd0932 0x386404280910212 0x149c44a40778aca)) (q (w 0x159403b88110fe2 0x33a03bce190262 0x1e0c02f87b51996 0x1fdc3fc87ff027e) (w 0x21670c81cd0262 0xd9417d82b70cfd 0x1a2c32281690076 0x934015828904de))) (q (q (w 0x24c402581390946 0x116448688c10ca6 0x231c34f86770cf2 0xae17081091696) (w 0x110c28585351841 0x1b8c60d84a3089e 0x55c0b480570d42 0x4241708023039a)) (q (w 0x102c54540238036 0x8e01581090046 0x1d343b783231db1 0x110c0498a311362) (w 0xac011885d1122 0x12643c840238212 0x2404433402b99a6 0xefc11e87988097)))) (q (q (q (w 0x3c7a02bc3230112 0x15c6128e4b0126 0xac02c805f0096 0x223c0ab815d13ea) (w 0x42417080230966 0x8e00d8e19010a 0x19e42e988c11421 0x4245a588c70d3e)) (q (w 0x234012402b8662 0x17c66487610056 0x20843f888170c7e 0x4c403b8023101e) (w 0x23ec00d8e190b0a 0x18b2011c01b0066 0x19dc193872b070a 0x2bca012c1d50d3e))) (q (q (w 0x9433b87050e1a 0x3eda012c2e103aa 0x17b4442402b8b06 0x27a02bc5d7110e) (w 0x12f424c876d0662 0x223c77481bf02da 0x16608485650262 0x221c03bc5ed1365)) (q (w 0x1fa042c8850eda 0x1fe43fe87770b72 0x1fe2b2813116ea 0x164044c8fb1c31) (w 0x16600d802300fe 0x1fe2b285b901e9 0x1fa048c499037d 0x8c02c8b3d11f6))))) (q (q (q (q (w 0x20202cc0330036 0x18e0b682e100c6 0x13e02784d70729 0x1ffc43d80630111) (w 0x6c02c80230262 0x202c1218fac80ff 0x115c5478abd0ebe 0x22409881430f06)) (q (w 0x136440487fd0eee 0x6c03f80230262 0x9404682788113 0x172c2dc88870bda) (w 0x1f5443e885b1d0e 0x42404080631086 0x18e04480230b0a 0x943c7809300b9))) (q (q (w 0x221c02785ed12b6 0x221474385cb0b72 0x210c3ea887d10b6 0x223a012c2e10b0a) (w 0x3864012816d009e 0x8c03f808900c6 0x6fc7938268804b 0x115c6be87610932)) (q (w 0x4c43f888150212 0x2746e7405d8bda 0x3864027802b1e4e 0x16e441185ed00ba) (w 0x20843f88817167a 0x8c0988025101e 0x6c55f803300b2 0x21a462e879c8047)))) (q (q (q (w 0x19dc21f8513121a 0x27ec3198b4d0966 0x115c08480ad11ae 0x6c170816d039a) (w 0xae28f8946804b 0x261a02cc1f5077d 0x2f3c688405d83ea 0x1a74486835f0536)) (q (w 0xef419183771b1e 0x4240fa82e100b2 0x1c70c81310092 0x17437440638046) (w 0x73403188170336 0x203c699405d8046 0x8c0fa805d00c6 0x3c44640238036))) (q (q (w 0x6c0118474801f 0x6000888c8047 0x4c403580911251 0x8c69d405d82ae) (w 0xc7424c897480c7 0x3dc035c023039a 0x36b405482ce80ff 0x12fc5488c331a36)) (q (w 0x1dc20689371c32 0x7342dc806b06da 0x3d6c03f815700aa 0x20600d802313a2) (w 0xd341dc85a31e0d 0x6fc24c85b9010a 0x5b4011807f00aa 0xdb403b840c810b)))))) (q (q (q (q (q (w 0x1ac22e85b9069a 0x1fc0428081063a 0x8c0318055039a 0x1f340ac801c80ef) (w 0xcc400c886110be 0x8c035840d097e 0x17448586091c32 0x6c0b680770c7e)) (q (w 0x153c316836c8033 0x25d200ec71b0b72 0xee41bb801d1db2 0x345a00ec023126e) (w 0xdb424c823f00a2 0x16e442f87cd0ed2 0xc8c1df801d0b26 0x1aac3298729180a))) (q (q (w 0xa6c13583650d5e 0x74c04682cf05a2 0x42407b86551c32 0x18c170888f060e) (w 0x386a00ec0190046 0x144c22785071a36 0x103425e8e711916 0x6c01181cd0262)) (q (w 0x18fc3048e191216 0x16e425340518036 0x1447b7840d0166 0x22c437a86791262) (w 0x18fc3048e191516 0x18c00c801d1216 0x28da00cc01b0046 0x8c4fb401d8536)))) (q (q (q (w 0x3c7200cc0190262 0x3d0200cc0190046 0x1546198cbf0696 0x80c03181cd00b2) (w 0x8c78e80230032 0x14601185a68033 0x5470c40198032 0x3c40e680d10192)) (q (w 0x5600c80230262 0x17c098839513ed 0x8c714831c80bb 0x27da035c1cd0032) (w 0x14402e806b111e 0x6406880230262 0x12c310405d839a 0x28da025c40d0612))) (q (q (w 0x1dcc57687711b82 0x194c460804b0b9a 0x1de20681d10cf2 0x200c3fc8d5b1291) (w 0x21b412280770e7e 0x38642dc836d1c52 0x1440358d651216 0x34402f805d002a)) (q (w 0x6401181cd0262 0x90c59440158036 0x123202ec01b0032 0x137c7b7840d02da) (w 0x1e4a02fc01b047a 0x25cc2e6836d12b6 0x13c02e895300be 0x16e40988019039a))))) (q (q (q (q (w 0x14417080150046 0x8c0128f6e809f 0x16e40278e190032 0x4c44fb8051002a) (w 0x26442540258046 0x960118025009f 0x30cc1bb801d18ad 0x1da00ec3bf077a)) (q (w 0x42400e8243047a 0x18242dc8e1906da 0x5b431f80551216 0x6401180511ede) (w 0x27dc00d8025002a 0x34ca00ac0230262 0x7d400c801d8036 0x18c011804f002a))) (q (q (w 0x6656483be802b 0x1c9c35587291715 0x21fc28c881b0f26 0x662e180188047) (w 0xb2012c0151301 0xef463683a714b6 0x4c47ad8055077e 0x1464e8801912da)) (q (w 0x17602a834d077d 0x18fc09880510c26 0xb2028c01b004a 0xef463683a718de) (w 0x26dc02a8bc5077e 0x17e2dc8131004a 0xef420683770cb1 0xdb47b784a700ba)))) (q (q (q (w 0x17c70c85b90b4e 0x17da028c0511e3a 0x107460a405f8036 0x3600d800d031a) (w 0x142031c4bd01b5 0xd455b4051935a 0x3afc02b40358036 0x6c070405785c2)) (q (w 0x4c463683be80d7 0x544c140778fc6 0x2dbc6178e8680ff 0x21b43c58c31085a) (w 0x1dfc3f381b50b86 0x2cf42e58e3f193e 0x469d859900fe 0x54734405180a2))) (q (q (w 0x11d4540807680ff 0x14600d805100fe 0x21a477c8b8b0f15 0x6c23a8d3a8103) (w 0x1e8401b863e810b 0x14400d8131002a 0x2044c0e300a3 0x14441e80890b96)) (q (w 0x2462948b8a8113 0x92049c33101cd 0x49a04ac0151986 0x1e1441085290bda) (w 0x36c39240979046 0x25c1b6840d02c2 0x22404a82230452 0xcc424440978b72))))))) (q (q (q (q (q (q (w 0x208c3b087851042 0x173404887928133 0x1be439588c10096 0x2641b68d2b0dee) (w 0x18fc3048e1919b2 0x88c1168229012e 0x6c2dc8089012a 0x1e2c2598b1e812f)) (q (w 0x2f942e68c35089e 0xb84168802303ba 0xa0c1b685a71ede 0x16842d1803507ee) (w 0x88c0988603126e 0x25c2dc8089012a 0x1d41a840358036 0xd7c35886fb1ce6))) (q (q (w 0x272c1bb8d710536 0xb8402a834d0772 0x8a409880350b4e 0x22404a8223045a) (w 0x25c48580970b72 0x24c43440358036 0x1e6202ac77b115e 0x230402a8091122e)) (q (w 0x34ac37b86f90e56 0x317c47d8e1919b2 0x224111822d0452 0x25401a84750b72) (w 0x6c01a8abf0036 0x1d600d84b0806b 0x7ca048c01b03e1 0x6c0f640938036)))) (q (q (q (w 0x25e00d81ee812b 0x13aa04cc01b12a1 0x6c616409d8036 0x28600d8422813f) (w 0x137a054c01b0b8d 0x6c01440ad8036 0x2c600d810c8053 0x34c2059c01b1831)) (q (w 0x6c6fe40b58036 0x2e600d894e816f 0x242a05ec01b1a01 0x6c5c340bf8036) (w 0x30e00d8fc88183 0x17c2063c01b1e41 0x6c37740c98036 0x33600d81b68197))) (q (q (w 0x2d52067c01b15cd 0x6c46440d18036 0x35600d835281a7 0x34ea00dc01b1855) (w 0xd44c140d9806a 0x33e45dc40db802a 0x3762e180d9006a 0x3b9c71f83090911)) (q (w 0x172c3c58599085a 0x37406d82290446 0x22401a800101b2 0xd62dc8d2e8003) (w 0x386431c88cd1425 0xcc44889d700f6 0x3c7401a88930b32 0x43d782290ede))))) (q (q (q (q (w 0x600a81310112 0xd64108ac5115d 0x95a03dc2310039 0x3862005c00b0022) (w 0x1c547594011800e 0x40fa813100ee 0x40fa805d004a 0x14a42d240259a76)) (q (w 0x1df43dc8733033e 0xddc4788b5110de 0x7d405783bd0eb2 0x3a24560405d85c2) (w 0x1743db834f19e2 0x1e8c3d780590646 0x940198001002a 0x17679883a280b3))) (q (q (w 0x27c05c80c30f81 0x7d440b89e9168e 0x40fa801880ef 0x21bc391861c8033) (w 0x30bc191837719b2 0x327c61883bf077a 0x211c03b800700be 0xcc00c88930bda)) (q (w 0x16402e81031122 0x22600081f5004a 0x35f43c884990edd 0x17b4044887b16de) (w 0x40c44880191126 0x17403b80330022 0x402c81f5004a 0x6608880948003)))) (q (q (q (w 0x601285990001 0x1ffc028822d1705 0x4c400087f70f42 0x603f807b002a) (w 0x560d780e3109d 0xdc02d40018002 0x40018980804b 0x1660008d2280a3)) (q (w 0x6202ec42b17e5 0x3aa402e807782ea 0x86c0b180c1013e 0x243a7407b83ea) (w 0x3abc1fe407f8892 0x1aec460803914ea 0x169c18284211d62 0x2b7a01ccf1d00b2))) (q (q (w 0x2e03d800b1bce 0xe402c807b936e 0x17ca01cc00100a2 0x3043ed808980ee) (w 0x2e642381f5013e 0xe620680391e39 0x27c06a81110f89 0x2f438383fc81ab)) (q (w 0x36641282251336 0x1882029c51f00a5 0x12c2e680db9e72 0x266a06ec30507fa) (w 0x1aec46080dd009e 0x89404d836d1d62 0x3a6c02940dd865a 0x3040f187471ede)))))) (q (q (q (q (q (w 0x16c30483fd0096 0xc142e68c090f16 0x147c31840538b52 0x3863c981e310fe) (w 0x23c02d860901b5 0x1cac196805301c2 0x390435d88c10d72 0x14e06e836d009e)) (q (w 0x30240258a7507f9 0x1e2025c3050b9a 0x23c02d89a90872 0xcb402588610ee6) (w 0x1aec46086b70dba 0x14c115836d1c82 0x1642d380dd005e 0xbe01c80510b72))) (q (q (w 0x3043c582110e8d 0x3412025c1f50136 0x85c3a38053818e 0x7d42e6804b0ed2) (w 0x1a4108874e8097 0x1e60fa81370182 0x1dcc10b80530e9d 0x1640fa804b00f2)) (q (w 0x38c01c8051005e 0x2454069402f881a 0x6e410e809f0e82 0x440b880d195a) (w 0x243c5c6403983ea 0x1ca44e6404b91ae 0x1ac435586fb0d6e 0x168402383e480a7)))) (q (q (q (w 0xa6c70d40478c06 0x397c09c407986be 0x1abc32a86531696 0xc1403c408f8d62) (w 0x23c03cc37f05c2 0x16ec071804707fa 0x260418285b906da 0xbc00085a71a46)) (q (w 0x14a023c001007e 0x12c5c68593139e 0x3dbc253836d02da 0xb8402c8f1d1302) (w 0x16e401786150b4e 0xfe000803f008e 0xdb2023c2270181 0x469185b900f2))) (q (q (w 0x267407880ba8097 0xc9432780810c62 0x2cdc599832905aa 0x1aac37186b70e52) (w 0x11c3a3804b0d62 0xc1449b83fd01c6 0x16e41b6837f1e3a 0x4017803f1a46)) (q (w 0x12e3e6885f0b4e 0x14e19580fd0a75 0xdb4029804b0ed1 0x169c0008d230b72) (w 0xc14017893707fa 0x1dcc0238d1e8097 0xdb4029804b0b9a 0x169c78e8d230b72))))) (q (q (q (q (w 0x449b80e307fa 0x12e01f802f060a 0x16e30a89cf00b5 0x87c04f80770f9d) (w 0x16c22b802b0f16 0x1da4195890680b7 0x1b1a02dc2e100b6 0x1e610f809f00ee)) (q (w 0x1dcc029807f07f9 0x16c2e6802300f2 0x348c7b784a706da 0x16e42d382e11e3a) (w 0x26dc01780010096 0x348a011c305007e 0xfc0118f1d00f6 0x8e01780bf0002))) (q (q (w 0x2aa01fc5a107b1 0x256a025c0690b9a 0x12c0f189810212 0x12a02dc97501c6) (w 0x3dbc22b802b0f12 0x14c4ba809b00b6 0x16e41b6803f07fa 0xc1402c85a705c2)) (q (w 0xbc05f8023005e 0x12e0718e22807f 0xac392804f0159 0xdb47b782e108ae) (w 0x3c404a404f8b4e 0x442dc804e80b3 0x8c01f81f50096 0x8e01780bf005e)))) (q (q (q (w 0x32c017c21f01a9 0x12e4978d6c807f 0x8bc09980d70331 0x13e00388b711c2) (w 0x378202dc37f1c59 0x1a34348856d04ba 0x5c73440698c96 0x30e200bc0010046)) (q (w 0x30da03cc8170012 0x20540bd881101a6 0x1e41fe85dd0a32 0xc144038821102e) (w 0x2f343c240798002 0x208c2f680790386 0x208440688070b72 0x1e60008305102e))) (q (q (w 0x346c7802f0e0d 0x1464391882b0d46 0x17b425e85dd0c3a 0x19c39c883907fa) (w 0xfc502400d860a 0x3641b8305001a 0xbe011800100cd 0x1ce441c806307f9)) (q (w 0x20b40068787005e 0x40118305106e 0x244a006c01700f2 0x267c0358c6f010e) (w 0x332017c21f0196 0x244c481805f055a 0x33c3ae403f82f6 0x45429d84cb01e2))))))))) (q (q (q (q (q (q (q (w 0x6540bd8c77007e 0x31a201fc02f065a 0x345475886bd0df6 0x16a017c02f007e) (w 0x2401788930bda 0x1dc4894009865a 0x15410f80cb013e 0xbe19684bd022a)) (q (w 0x224c758849d0229 0x16e400483fd005e 0x2619682e1060a 0x93401380c500d1) (w 0x1aac6028d8f0076 0x39042ca86b71246 0x242dc81c3004f 0x8c2c285a9065a))) (q (q (w 0x5c03c82e10002 0x1aac4b44009801a 0xbe59986b71246 0x1bca01dc8af06fe) (w 0x32c04f8bed0032 0x1f401d89c7043e 0x271c0238c868033 0xdf403e88af005e)) (q (w 0x2444880190f32 0x5c0118079001a 0x3608b882c8013 0x379c05b8dd118a5) (w 0x3400580b91c42 0x2a62005c1f50186 0x2c006c5f3008e 0x5c01180010012)))) (q (q (q (w 0x17b46be88148013 0x208c3b08f1907fa 0x8942dc80bd1336 0x20840048017060a) (w 0x6603280228017 0x12cc56b87391e49 0x208c2be8b590a26 0x2c3c280190386)) (q (w 0x4410880d100e 0x2400b8023060a 0x1d8c7be882a8033 0x281441b80d91072) (w 0x221c07e804a805f 0x55c02c40218042 0x89401080830a76 0x22bc02987788077))) (q (q (w 0x3c641fe802f0076 0x16e405e899b140a 0x284a01dc305044a 0x28143b187071c2a) (w 0x2dbc1fe882b03c6 0xc143c388390e72 0xfc1968026807f 0x16142d485b90386)) (q (w 0x6401d82e10046 0x9e00080170012 0x2c9c3bc80fd1379 0x1b9c395803503c6) (w 0x1e0435b86b90d56 0x1f41be8585075e 0x9c41b803b0f32 0x400b80090032))))) (q (q (q (q (w 0x26f420a40358046 0xac227845707fa 0xd44e381e3110a 0x20dc3cc807d115e) (w 0x64170803b004e 0x40118585060a 0x1d0200cc009002e 0x25643c280470422)) (q (w 0x5c000880d0016 0x3c64017400b8032 0x132013c5b9017a 0x22c0208f310b36) (w 0x17c58785bd0ec6 0x20e45b7882b03c6 0xc1441b80270f0e 0x9e008800703ea))) (q (q (w 0x3f404a801b1951 0x1e5a015c0c301e2 0x281401085ed1e0a 0xfb40b74021860a) (w 0xf2443388850e06 0x15c010804504a6 0x2434386871903b2 0x1a8434e89230dc6)) (q (w 0x281478c802b1b1e 0x862d48305017a 0xae3cd82110ea9 0xf92017caf70f1d) (w 0x274682859b0a5e 0x1c0fa88b7009e 0x3c144378712806b 0x2d6c015802f065a)))) (q (q (q (w 0x70c01a81e3008e 0x2c2dc80270042 0x640fa80070022 0x161418280170012) (w 0xcc07180010046 0x166401140078046 0xe40214007800e 0x22471040098002)) (q (w 0x2e05181f50856 0x2440788a0105a1 0x460fa80010016 0x5e00380011c89) (w 0x260a00cc0071679 0x8600380010006 0x3f12011c0071a75 0x212013c0070b86))) (q (q (w 0x11c0d9402b800e 0x4419689c713ce 0x302471f40118002 0x1c59986bb1182) (w 0xbc1968e3e805f 0x5c0038027085a 0x11c3b1402f8032 0x1e9441680af0206)) (q (w 0x9c2164035904a 0x55c6e14027800e 0x4400580970d3a 0xd4013837f1306) (w 0x1c01781f50012 0x18c201cc0010006 0x46c1f98e870a32 0x39e4773403b86fe)))))) (q (q (q (q (q (w 0x32201fce3f0996 0x159c74385eb0a26 0xec01f8073124e 0x1af4355872b0df6) (w 0xcb475886b70d72 0x181c1828d2f1c7e 0x1afc0fc403b86fe 0x38fc3ab832d1d62)) (q (w 0x9c010803b07fa 0x1c18280170032 0x17ca00bc0230072 0x1f3c14d80b30cda) (w 0xb4406b836304fe 0x25c048890d02ae 0xdfc008800b0d3a 0x260c00480350b96))) (q (q (w 0x5c0fa800f004e 0x40018023000e 0x2e017802a8013 0x1c0048e630039) (w 0x8c2cc800b03ea 0x1c2c0388962800f 0x2cac13e80b1025a 0x1c2c308801f025a)) (q (w 0x2e094801a8013 0x400180610f41 0x27da001c051000e 0x46009800f800e) (w 0x14443f940138006 0x4a00bc0070002 0x3c72001c0030b32 0x4e4cc8d2300de)))) (q (q (q (w 0x34404981890b72 0x477a8f1b005a 0xb44007827b1bce 0x34a007c0030146) (w 0x3c69d401998a6 0x6e0038b7c801f 0x3c741b680630e49 0x267470c85a7081a)) (q (w 0x7e00d81190012 0x2a45f680290fb5 0x33c10f80b5013e 0x400f80130232) (w 0x17b455540138036 0x10341b6897506fe 0x240008d230b4e 0x1ba009c0130036))) (q (q (w 0x4c6918f1d094e 0xc00780010b72 0xdc593400f9a76 0xc05182d104fa) (w 0xe1c0014013800e 0x6e1c3801a803f 0x4e00780030026 0xdf428d81651675)) (q (w 0x1ff43af87830996 0x9f43f887ff1012 0x11c6e8801905a2 0xc0038de70146) (w 0xc009801b002e 0x1c012400f801e 0x400b8d228027 0x13145ac836c802f))))) (q (q (q (q (w 0x38642dc837d0676 0x34ec2d3872512ea 0x4c78c81e30012 0x18400b8003001e) (w 0x1032004c0030026 0xc0098009003e 0x2c061832e8013 0x3c00182250152)) (q (w 0xc0038143070e 0x24ac70c4019801e 0x2af468682db08ae 0xdb42f6851f0aa2) (w 0x169c7b787250b72 0x73400980611a76 0x6400b80030012 0x285c09186f28027))) (q (q (w 0x594002827d0e02 0x38fc206888506fa 0x4c3cc88211012 0xc00380170032) (w 0x1d72002c009001e 0x1f1463980bd042e 0x2a40618bf300ba 0x1c024800b0002)) (q (w 0x32004c1f50006 0x7400480030002 0x42000c00503ea 0xa000c0010b32) (w 0xc2001c007004a 0x212a000c0030002 0xf2c1e88f750b9a 0x441e80070fee)))) (q (q (q (w 0x2fbc74980a08003 0x2001c00106ea 0x62c00040058556 0x260c38000800f) (w 0x2005c17d0001 0xdd4000400d86e6 0x4614f8000801f 0x2009c0990001)) (q (w 0x324c0004017943a 0x6e6c080008033 0x200fca190001 0x316c0004021970a) (w 0x966a180008047 0x2013c94d0001 0x3eac0004029848e 0xb652080008057))) (q (q (w 0x2017cf370001 0x1469d400193ba 0x274401640359c36 0x6c002801f0596) (w 0x1601a8d3b000a 0x6200fc9d50031 0xc400289d11c02 0xba002cd3b006a)) (q (w 0x401080a7014a 0x660fa801c8003 0x7600883c10009 0xb14396400f801e) (w 0x1400e8bcf001a 0xcb401e400d801e 0x1d5c1968a7a801f 0x38fc722842d1a5e))))))) (q (q (q (q (w 0x37c03a402196ea 0x6c006402d81ae 0x3e9400f401b803a 0x14006801d0036) (w 0x18342c8802c8037 0x7e0028acb0596 0x16443da8cd917b5 0x8fc1228323142a)) (q (w 0x2f3c01580250772 0x9616780270596 0x94722800f1305 0x39645ba801f07fa) (w 0x2b2c135808d004e 0x3400282cb059e 0x3e00d857f003a 0x6479f800b1595))) (q (q (w 0x3400781f50056 0x1840028033003a 0x2e0028599000a 0xd5a006c5990009) (w 0x1b4132400f8452 0x2400380050022 0x3c76a40078016 0x34133800b0056)) (q (w 0x8410f8f588013 0x35f473d80170026 0x2dd42168e870bda 0x8c1fe89ad0006) (w 0xe6400882cf004e 0x120413280090052 0x99c0da8007001a 0xcc00580050732)))) (q (w 0x15fc7014003800a 0x44003897f0002 0x183c00580290732 0xcc002800304fa) (w 0x15000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h40 h55 h59 h61 h87 h88 h90 h95 h103 h120 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u118 := (R (R u120 (R (R (R Z2909 u88 88) u104 104) u119 119) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2910 u88 88) u104 104) u119 119) 120) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u114 := (R u116 (R u98 (R u82 Z2583 82) 98) 116)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4042,(R u1 Z9 1),(R u1 Z9 1)⟩,Z783,(R u98 Z1827 98),(R u127 Z3049 127)⟩,⟨⟨Z282,Z4128,Z282,Z282⟩,Z963,(R u34 Z2132 34),Z3489⟩,⟨Z525,(R u18 Z1305 18),Z2315,Z3765⟩,⟨Z652,Z1506,(R u34 (R u18 Z2551 18) 34),Z3942⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4063,(R u1 Z99 1),(R u1 Z99 1)⟩,Z805,(R Z1900 u103 103),(R (R (R Z3096 u52 52) u59 59) u64 64)⟩,⟨⟨(R u87 Z332 87),Z4156,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u87 Z1052 87),(R (R Z2193 u47 47) u59 59),Z3578⟩,⟨Z548,(R Z1393 u95 95),Z2341,Z3863⟩,⟨Z675,Z1542,(R u120 (R u116 Z2690 116) 120),Z3964⟩⟩,⟨⟨⟨Z175,Z4082,Z175,Z175⟩,Z821,(R u55 Z1974 55),Z3317⟩,⟨(R u1 Z411 1),(R u118 (R u82 Z1109 82) 118),Z2231,Z3620⟩,⟨Z594,Z1426,Z2367,Z3902⟩,⟨Z718,Z1659,(R u120 (R u118 Z2793 118) 120),Z3986⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4108 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 (R Z900 u2 2) 18),Z2089,Z3420⟩,⟨(R u65 Z452 65),Z1248,Z2262,Z3719⟩,⟨Z625,(R (R Z1470 u31 31) u61 61),(R u127 Z2427 127),Z3924⟩,⟨Z759,(R u98 Z1736 98),(R Z2959 u125 125),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,Z787,(R u98 Z1840 98),(R u127 Z3056 127)⟩,⟨⟨(R Z296 u66 66),Z4133,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z972 18),(R u98 Z2148 98),Z3498⟩,⟨Z531,(R (R Z1364 u31 31) u59 59),Z2324,Z3824⟩,⟨Z657,Z1513,(R u55 Z2613 55),Z3948⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4068,(R u1 Z103 1),(R u1 Z103 1)⟩,Z809,(R u40 (R u34 Z1916 34) 40),Z3196⟩,⟨⟨(R Z348 u103 103),Z4161,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u87 Z1063 87),Z2218,Z3587⟩,⟨Z555,Z1399,Z2345,Z3873⟩,⟨Z695,(R Z1552 u90 90),Z2700,(R Z3969 u103 103)⟩⟩,⟨⟨⟨Z187,Z4091,Z187,Z187⟩,Z827,(R u40 Z2020 40),Z3323⟩,⟨(R u1 Z421 1),(R u87 Z1167 87),Z2240,Z3637⟩,⟨Z606,Z1430,Z2371,Z3907⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2817 55) 63),Z3991⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4113 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R u82 (R Z916 u66 66) 82) u90 90) u114 114),Z2096,Z3437⟩,⟨Z486,Z1273,Z2270,Z3735⟩,⟨Z632,Z1481,Z2462,(R Z3928 u103 103)⟩,⟨(R Z771 u95 95),Z1751,(R Z2964 u125 125),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4053 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,Z791,Z1860,(R u127 Z3063 127)⟩,⟨⟨Z305,Z4139,Z305,Z305⟩,(R u82 Z999 82),(R u98 Z2157 98),Z3524⟩,⟨Z539,Z1370,(R Z2328 u125 125),Z3840⟩,⟨Z663,Z1528,(R u116 Z2630 116),Z3952⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4073,(R u65 Z125 65),(R u65 Z125 65)⟩,Z813,(R u118 (R u98 Z1948 98) 118),(R (R (R Z3201 u54 54) u61 61) u64 64)⟩,⟨Z380,Z1074,Z2222,Z3595⟩,⟨Z560,Z1404,Z2357,Z3878⟩,⟨Z703,(R (R Z1630 u31 31) u64 64),(R u118 Z2733 118),Z3975⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4097,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 (R u1 Z838 1) 18),Z2065,Z3331⟩,⟨(R u65 Z437 65),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2253,Z3651⟩,⟨Z615,Z1440,Z2377,Z3913⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),Z2912,Z3995⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4118,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u87 Z948 87),Z2106,Z3454⟩,⟨Z512,(R Z1282 u90 90),(R (R Z2297 u47 47) u61 61),Z3745⟩,⟨Z638,(R (R Z1496 u95 95) u125 125),(R (R Z2485 u104 104) u128 128),Z3932⟩,⟨(R Z775 u95 95),Z1780,Z2969,Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,Z795,Z1886,(R (R (R Z3092 u52 52) u59 59) u64 64)⟩,⟨⟨(R Z323 u23 23),Z4149,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u116 (R u82 Z1012 82) 116),(R u98 Z2163 98),Z3559⟩,⟨Z544,(R Z1388 u95 95),Z2332,Z3858⟩,⟨Z669,Z1535,(R u120 (R u116 Z2678 116) 120),Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,Z817,(R u55 (R u40 Z1964 40) 55),(R u118 Z3223 118)⟩,⟨(R (R Z404 u88 88) u104 104),(R u18 Z1082 18),Z2227,Z3615⟩,⟨Z584,Z1412,Z2362,Z3896⟩,⟨Z713,(R (R (R Z1654 u88 88) u95 95) u128 128),(R u120 (R u118 Z2781 118) 120),Z3980⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4103 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 (R u65 Z864 65) 82),Z2080,Z3341⟩,⟨(R u65 Z446 65),(R (R Z1205 u23 23) u56 56),Z2257,Z3703⟩,⟨Z619,(R Z1446 u90 90),(R u127 Z2414 127),Z3919⟩,⟨Z752,(R u98 Z1730 98),(R (R Z2935 u59 59) u61 61),Z3999⟩⟩,⟨⟨⟨Z262,Z4123,Z262,Z262⟩,Z952,Z2115,Z3463⟩,⟨Z519,(R u18 Z1290 18),Z2303,Z3760⟩,⟨Z647,Z1501,Z2525,Z3938⟩,⟨Z779,Z1799,Z2997,(R Z4038 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4044,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z784,(R u116 (R u98 Z1828 98) 116),(R u127 Z3050 127)⟩,⟨⟨Z287,Z4130,Z287,Z287⟩,Z967,(R u34 Z2135 34),Z3491⟩,⟨Z528,(R u18 Z1308 18),Z2317,Z3773⟩,⟨Z653,Z1508,(R u34 (R u18 Z2561 18) 34),Z3944⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,Z806,(R Z1901 u103 103),Z3113⟩,⟨⟨(R u87 Z334 87),Z4157,(R u87 Z334 87),(R u87 Z334 87)⟩,(R u87 Z1053 87),(R (R Z2195 u47 47) u59 59),Z3579⟩,⟨Z550,Z1394,Z2342,Z3864⟩,⟨Z678,Z1546,(R u120 (R u116 Z2691 116) 120),Z3965⟩⟩,⟨⟨⟨Z176,Z4084,Z176,Z176⟩,Z822,(R u55 Z1977 55),Z3318⟩,⟨(R u1 Z415 1),(R u82 Z1119 82),Z2232,Z3632⟩,⟨Z595,Z1427,Z2368,Z3903⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R u120 (R u118 Z2794 118) 120),Z3987⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4109 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z901 82),Z2091,Z3424⟩,⟨Z455,Z1251,Z2266,Z3722⟩,⟨Z627,(R (R Z1471 u31 31) u61 61),(R Z2430 u103 103),Z3925⟩,⟨Z763,(R u98 Z1739 98),(R Z2960 u125 125),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4049,(R u65 Z27 65),(R u65 Z27 65)⟩,Z788,(R u116 (R u98 Z1841 98) 116),(R u127 Z3057 127)⟩,⟨⟨(R Z298 u66 66),Z4135,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z981 18),(R u98 Z2151 98),Z3500⟩,⟨Z532,(R (R Z1366 u31 31) u59 59),(R Z2325 u125 125),Z3833⟩,⟨Z658,Z1515,(R u116 Z2623 116),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4069,(R u1 Z104 1),(R u1 Z104 1)⟩,Z810,(R u40 (R u34 Z1918 34) 40),(R (R (R Z3198 u54 54) u61 61) u64 64)⟩,⟨⟨Z353,Z4165,Z353,Z353⟩,(R u87 Z1064 87),Z2219,Z3589⟩,⟨Z556,Z1400,Z2349,Z3874⟩,⟨Z697,Z1606,(R u55 Z2712 55),Z3970⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4092,(R Z190 u66 66),(R Z190 u66 66)⟩,Z830,(R u40 Z2026 40),Z3325⟩,⟨(R u1 Z424 1),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2242,Z3639⟩,⟨Z612,Z1437,Z2374,Z3908⟩,⟨Z723,(R u98 (R u65 Z1689 65) 98),(R u63 (R u55 Z2820 55) 63),Z3992⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4114,(R u65 Z233 65),(R u65 Z233 65)⟩,Z917,Z2097,Z3439⟩,⟨Z498,Z1274,Z2273,Z3737⟩,⟨Z633,Z1490,Z2465,Z3929⟩,⟨Z772,Z1763,Z2965,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,Z792,Z1866,Z3068⟩,⟨⟨Z309,Z4140,Z309,Z309⟩,(R u116 (R u82 Z1000 82) 116),(R u98 Z2158 98),Z3525⟩,⟨Z541,Z1371,Z2329,Z3841⟩,⟨Z664,Z1529,Z2635,Z3955⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,(R u65 Z126 65),(R u65 Z126 65)⟩,Z814,(R u98 Z1949 98),(R u118 Z3220 118)⟩,⟨(R Z400 u88 88),Z1076,Z2223,Z3596⟩,⟨Z562,Z1406,Z2358,Z3879⟩,⟨Z704,(R (R Z1631 u31 31) u64 64),(R u118 Z2736 118),Z3976⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4098,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 (R u1 Z840 1) 18),Z2067,Z3333⟩,⟨(R u65 Z440 65),(R (R (R u87 Z1181 87) u95 95) u119 119),Z2254,Z3661⟩,⟨Z616,(R Z1441 u90 90),Z2378,Z3916⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1719 34),Z2922,Z3996⟩⟩,⟨⟨⟨Z244,Z4119,Z244,Z244⟩,(R u87 Z949 87),Z2109,Z3456⟩,⟨Z513,(R Z1283 u90 90),(R (R Z2299 u47 47) u61 61),Z3756⟩,⟨Z643,(R (R Z1497 u95 95) u125 125),(R (R Z2486 u104 104) u128 128),Z3934⟩,⟨(R Z776 u95 95),Z1792,Z2978,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4059,(R u1 Z89 1),(R u1 Z89 1)⟩,Z796,Z1887,(R (R (R Z3093 u52 52) u59 59) u64 64)⟩,⟨⟨Z328,Z4151,Z328,Z328⟩,Z1023,Z2170,Z3572⟩,⟨Z545,(R Z1389 u95 95),Z2333,Z3859⟩,⟨Z670,Z1536,(R u120 (R u116 Z2679 116) 120),Z3960⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4079 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,Z818,(R u40 Z1965 40),(R (R Z3226 u125 125) u128 128)⟩,⟨(R (R Z405 u88 88) u104 104),(R u18 Z1087 18),Z2228,Z3616⟩,⟨Z588,Z1413,Z2363,Z3897⟩,⟨Z714,(R (R Z1655 u95 95) u128 128),(R u120 (R u118 Z2782 118) 120),Z3983⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4104 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 (R u65 Z866 65) 82),Z2083,Z3355⟩,⟨(R u65 Z447 65),Z1235,Z2258,Z3706⟩,⟨Z620,Z1447,(R u127 Z2418 127),Z3920⟩,⟨Z754,(R u98 Z1731 98),(R (R Z2938 u59 59) u61 61),Z4000⟩⟩,⟨⟨⟨Z275,Z4124,Z275,Z275⟩,(R u87 Z960 87),Z2117,Z3465⟩,⟨Z521,(R u18 Z1299 18),Z2304,Z3762⟩,⟨Z648,Z1502,(R Z2537 u114 114),Z3939⟩,⟨Z780,(R u40 (R u34 Z1800 34) 40),(R (R Z3015 u90 90) u114 114),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4045,(R u65 Z24 65),(R u65 Z24 65)⟩,Z785,(R u98 Z1829 98),(R u127 Z3051 127)⟩,⟨⟨Z288,Z4131,Z288,Z288⟩,Z970,(R u34 Z2137 34),Z3495⟩,⟨Z529,Z1341,Z2320,Z3774⟩,⟨Z654,Z1509,Z2594,Z3945⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4066,(R u1 Z101 1),(R u1 Z101 1)⟩,Z807,(R u40 (R u34 Z1906 34) 40),(R Z3120 u128 128)⟩,⟨⟨(R u87 Z340 87),Z4159,(R u87 Z340 87),(R u87 Z340 87)⟩,Z1057,(R (R Z2196 u47 47) u59 59),Z3582⟩,⟨Z551,Z1395,Z2343,Z3866⟩,⟨Z693,(R Z1548 u90 90),(R u120 (R u116 Z2692 116) 120),Z3966⟩⟩,⟨⟨⟨Z184,Z4085,Z184,Z184⟩,Z823,(R u40 Z2013 40),Z3319⟩,⟨(R u1 Z417 1),(R u118 (R u82 Z1120 82) 118),Z2233,Z3633⟩,⟨Z599,Z1428,Z2369,Z3905⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),(R u120 (R u118 Z2795 118) 120),Z3988⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4111 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z902 82),Z2093,Z3427⟩,⟨(R Z483 u2 2),Z1256,Z2267,Z3724⟩,⟨Z628,(R (R Z1473 u31 31) u61 61),Z2435,Z3926⟩,⟨Z765,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2961 u125 125),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4050,(R u65 Z28 65),(R u65 Z28 65)⟩,Z789,Z1852,(R u127 Z3061 127)⟩,⟨⟨Z300,Z4136,Z300,Z300⟩,(R u18 Z982 18),(R u98 Z2152 98),Z3505⟩,⟨Z533,(R (R Z1367 u31 31) u59 59),(R Z2326 u125 125),Z3835⟩,⟨Z659,Z1516,(R u116 Z2624 116),Z3950⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4070,(R u65 Z115 65),(R u65 Z115 65)⟩,Z811,(R u98 Z1936 98),(R (R (R Z3199 u54 54) u61 61) u64 64)⟩,⟨⟨(R u40 Z363 40),Z4166,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u87 Z1065 87),Z2220,Z3591⟩,⟨Z557,Z1401,Z2355,Z3875⟩,⟨Z701,Z1617,(R u55 Z2716 55),Z3971⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4093,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 (R u1 Z833 1) 18),(R u40 Z2029 40),Z3327⟩,⟨(R u1 Z426 1),(R (R (R u87 Z1178 87) u88 88) u119 119),Z2250,Z3641⟩,⟨Z613,Z1438,Z2375,Z3909⟩,⟨Z724,(R u98 (R u65 Z1692 65) 98),(R u63 (R u55 Z2823 55) 63),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4115,(R u65 Z237 65),(R u65 Z237 65)⟩,Z937,Z2102,Z3445⟩,⟨(R (R Z509 u66 66) u90 90),Z1277,Z2275,Z3739⟩,⟨Z634,(R Z1494 u95 95),(R (R Z2482 u104 104) u128 128),Z3930⟩,⟨(R Z773 u95 95),Z1764,Z2966,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,Z793,Z1867,Z3071⟩,⟨⟨Z315,Z4141,Z315,Z315⟩,(R u82 Z1010 82),(R u98 Z2160 98),Z3546⟩,⟨Z542,Z1375,Z2330,Z3848⟩,⟨Z665,Z1530,Z2636,Z3956⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,Z815,(R u118 (R u98 Z1950 98) 118),(R u118 Z3221 118)⟩,⟨(R Z401 u104 104),(R u18 Z1077 18),Z2224,Z3613⟩,⟨Z564,Z1407,Z2359,Z3881⟩,⟨Z706,Z1644,Z2745,Z3978⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4100,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R u65 Z859 65) 82),Z2070,Z3337⟩,⟨(R u65 Z441 65),Z1196,Z2255,Z3670⟩,⟨Z617,(R Z1442 u90 90),Z2379,Z3917⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1720 34),(R (R Z2933 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨Z249,Z4121,Z249,Z249⟩,(R u87 Z950 87),Z2112,Z3460⟩,⟨Z516,(R Z1285 u90 90),(R (R Z2300 u47 47) u61 61),Z3758⟩,⟨Z645,(R (R Z1499 u95 95) u125 125),(R (R Z2487 u104 104) u128 128),Z3935⟩,⟨Z777,(R Z1794 u103 103),Z2990,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4060,(R u1 Z91 1),(R u1 Z91 1)⟩,Z797,Z1898,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u87 Z329 87),Z4153,(R u87 Z329 87),(R u87 Z329 87)⟩,(R Z1046 u23 23),Z2174,Z3574⟩,⟨Z546,(R Z1390 u95 95),Z2337,Z3860⟩,⟨Z671,Z1540,(R u120 (R u116 Z2680 116) 120),Z3961⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4080 u103 103),(R Z164 u2 2),(R Z164 u2 2)⟩,Z819,(R u55 (R u40 Z1968 40) 55),(R u127 Z3258 127)⟩,⟨Z406,(R u82 Z1107 82),Z2229,Z3618⟩,⟨Z590,Z1420,Z2364,Z3899⟩,⟨Z715,(R (R (R Z1656 u88 88) u95 95) u128 128),(R u120 (R u118 Z2783 118) 120),Z3984⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4105 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z890 18),Z2086,Z3385⟩,⟨(R u65 Z449 65),Z1239,Z2259,Z3716⟩,⟨Z621,Z1453,(R u127 Z2420 127),Z3921⟩,⟨Z755,(R u98 Z1732 98),Z2953,Z4005⟩⟩,⟨⟨⟨Z277,Z4125,Z277,Z277⟩,(R u87 Z961 87),(R u34 Z2122 34),Z3467⟩,⟨Z522,(R u18 Z1302 18),Z2309,Z3763⟩,⟨Z650,Z1503,(R Z2538 u114 114),Z3940⟩,⟨Z781,(R u40 (R u34 Z1810 34) 40),(R (R Z3017 u90 90) u114 114),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,Z786,(R u116 (R u98 Z1839 98) 116),(R u127 Z3055 127)⟩,⟨⟨Z293,Z4132,Z293,Z293⟩,(R u18 Z971 18),(R u98 Z2145 98),Z3496⟩,⟨Z530,(R (R Z1363 u31 31) u59 59),(R Z2323 u125 125),Z3823⟩,⟨Z656,Z1510,(R u55 Z2606 55),Z3946⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4067 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,Z808,(R u34 Z1910 34),Z3177⟩,⟨⟨(R u87 Z343 87),Z4160,(R u87 Z343 87),(R u87 Z343 87)⟩,Z1058,Z2217,Z3586⟩,⟨Z554,Z1398,Z2344,Z3868⟩,⟨Z694,(R Z1551 u90 90),(R u116 (R Z2697 u114 114) 116),Z3968⟩⟩,⟨⟨⟨Z185,Z4086,Z185,Z185⟩,Z825,(R u40 Z2016 40),Z3321⟩,⟨(R u1 Z420 1),(R u118 (R u82 Z1121 82) 118),Z2235,Z3635⟩,⟨Z605,Z1429,Z2370,(R Z3906 u103 103)⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),(R u118 (R Z2804 u114 114) 118),Z3990⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4112 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z906 82),Z2094,Z3432⟩,⟨(R Z484 u2 2),Z1259,Z2268,Z3733⟩,⟨Z630,Z1478,(R (R Z2458 u47 47) u64 64),Z3927⟩,⟨Z768,Z1746,(R Z2963 u125 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4052,(R u65 Z29 65),(R u65 Z29 65)⟩,Z790,Z1854,(R u127 Z3062 127)⟩,⟨⟨Z302,Z4138,Z302,Z302⟩,(R u82 Z998 82),(R u98 Z2154 98),Z3521⟩,⟨Z536,Z1369,(R Z2327 u125 125),Z3837⟩,⟨Z660,Z1520,(R u116 Z2629 116),Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4071,(R u65 Z117 65),(R u65 Z117 65)⟩,Z812,(R u118 (R u98 Z1937 98) 118),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u40 Z372 40),Z4167,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1069,Z2221,Z3593⟩,⟨Z558,Z1403,Z2356,Z3876⟩,⟨Z702,(R (R Z1629 u31 31) u64 64),(R u118 Z2732 118),Z3972⟩⟩,⟨⟨⟨Z194,Z4094,Z194,Z194⟩,(R u18 (R u1 Z836 1) 18),Z2064,Z3328⟩,⟨(R u65 Z434 65),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2252,Z3644⟩,⟨Z614,Z1439,Z2376,Z3912⟩,⟨(R Z746 u47 47),(R u98 (R u65 Z1694 65) 98),(R (R u55 (R Z2829 u23 23) 55) u56 56),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4116,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z940 u23 23),Z2103,Z3452⟩,⟨(R (R Z510 u66 66) u90 90),Z1280,Z2276,Z3741⟩,⟨Z637,(R (R Z1495 u95 95) u125 125),(R Z2484 u128 128),Z3931⟩,⟨(R Z774 u95 95),Z1769,Z2968,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4056,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z794,Z1875,Z3087⟩,⟨⟨Z318,Z4143,Z318,Z318⟩,(R u116 (R u82 Z1011 82) 116),(R u98 Z2161 98),Z3553⟩,⟨Z543,Z1381,Z2331,Z3854⟩,⟨Z666,Z1534,(R Z2646 u119 119),Z3958⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,Z816,(R u55 (R u40 Z1961 40) 55),Z3222⟩,⟨(R (R Z403 u88 88) u104 104),(R u18 Z1081 18),Z2226,Z3614⟩,⟨Z565,Z1411,Z2361,Z3895⟩,⟨Z712,(R (R Z1653 u88 88) u95 95),(R (R Z2752 u119 119) u125 125),Z3979⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4102,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 (R u65 Z862 65) 82),Z2076,Z3339⟩,⟨(R u65 Z443 65),Z1199,Z2256,Z3697⟩,⟨Z618,(R Z1444 u90 90),(R u127 Z2411 127),Z3918⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R (R Z2934 u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨Z261,Z4122,Z261,Z261⟩,Z951,Z2114,Z3462⟩,⟨Z518,(R Z1286 u90 90),(R (R Z2302 u47 47) u61 61),Z3759⟩,⟨Z646,Z1500,Z2511,Z3937⟩,⟨Z778,(R Z1795 u103 103),Z2992,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4062,(R u1 Z92 1),(R u1 Z92 1)⟩,Z804,(R Z1899 u103 103),(R (R Z3095 u52 52) u59 59)⟩,⟨⟨Z331,Z4155,Z331,Z331⟩,(R u87 Z1051 87),(R (R Z2191 u47 47) u59 59),Z3575⟩,⟨Z547,(R Z1392 u95 95),Z2339,Z3861⟩,⟨Z674,Z1541,(R u116 Z2682 116),Z3962⟩⟩,⟨⟨⟨Z172,Z4081,Z172,Z172⟩,Z820,(R u55 Z1970 55),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R u1 Z408 1),(R u82 Z1108 82),Z2230,Z3619⟩,⟨Z593,Z1425,Z2365,Z3901⟩,⟨Z716,(R (R (R Z1657 u88 88) u95 95) u128 128),(R u118 Z2788 118),Z3985⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4106 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z894 18),Z2088,Z3417⟩,⟨(R u65 Z450 65),Z1242,Z2261,Z3718⟩,⟨Z622,(R (R Z1469 u31 31) u61 61),(R u127 Z2424 127),Z3923⟩,⟨Z757,(R u98 Z1735 98),Z2958,Z4006⟩⟩,⟨⟨⟨Z281,Z4127,Z281,Z281⟩,(R u87 Z962 87),(R u34 Z2125 34),Z3488⟩,⟨Z524,(R u18 Z1303 18),Z2313,Z3764⟩,⟨Z651,Z1504,(R Z2539 u114 114),Z3941⟩,⟨Z782,(R u40 (R u34 Z1812 34) 40),(R u127 Z3045 127),Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
