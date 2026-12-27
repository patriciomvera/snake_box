import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 193520221224992) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 2214846493) (lf 3408207) (lf 2214846493) (lf 2214846493)) (node (lf 133603213631667) (lf 10604118046) (lf 133603213631667) (lf 133603213631667)) (lf 127008023109831)) (node (node (lf 1269911) (lf 1044962122311188646) (lf 1269911) (lf 1269911)) (node (lf 10773348927599370633250) (lf 3408231) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 101167352037526) (lf 12214337590) (lf 101167352037526) (lf 101167352037526)) (lf 14832738507)) (node (node (lf 14429708439) (lf 1666395641519685682) (lf 14429708439) (lf 14429708439)) (node (lf 15637749927) (lf 3506553) (lf 15637749927) (lf 15637749927)) (node (lf 103916399648939) (lf 119859250413626) (lf 103916399648939) (lf 103916399648939)) (lf 14698602707)) (node (node (lf 120409073901723) (lf 3162371) (lf 120409073901723) (lf 120409073901723)) (node (lf 97318524477583) (lf 86871887822876) (lf 97318524477583) (lf 97318524477583)) (node (lf 483375) (lf 917568) (lf 483375) (lf 483375)) (lf 8120901705))) (node (node (node (lf 1812062219) (lf 63229100089443) (lf 1812062219) (lf 1812062219)) (node (lf 35736342732825) (lf 3424599) (lf 35736342732825) (lf 35736342732825)) (node (lf 12416622771) (lf 12482723875) (lf 12416622771) (lf 12416622771)) (lf 15638012103)) (node (node (lf 1728667) (lf 66528037642343) (lf 1728667) (lf 1728667)) (node (lf 1876141) (lf 3375473) (lf 1876141) (lf 1876141)) (node (lf 66524816023607) (lf 119858981978166) (lf 66524816023607) (lf 66524816023607)) (lf 114363102445710)) (node (node (lf 119309428072601) (lf 1099011914909499570) (lf 119309428072601) (lf 119309428072601)) (node (lf 1400875) (lf 100065222246416) (lf 1400875) (lf 1400875)) (node (lf 103366643826842) (lf 128655343566906) (lf 103366643826842) (lf 103366643826842)) (lf 1761367)) (node (node (lf 1302559) (lf 3293443) (lf 1302559) (lf 1302559)) (node (lf 96768768655502) (lf 117658213859356) (lf 96768768655502) (lf 96768768655502)) (node (lf 385055) (lf 119861129461846) (lf 385055) (lf 385055)) (lf 1794139))) (node (node (node (lf 113810124972175) (lf 133056612303075) (lf 113810124972175) (lf 113810124972175)) (node (lf 2214797329) (lf 3375457) (lf 2214797329) (lf 2214797329)) (node (lf 16443187381) (lf 11677466670) (lf 16443187381) (lf 16443187381)) (lf 58829979639883)) (node (node (lf 1237015) (lf 1630361895557480490) (lf 1237015) (lf 1237015)) (node (lf 100617059377319) (lf 3506545) (lf 100617059377319) (lf 100617059377319)) (node (lf 101717107974297) (lf 128655075131446) (lf 101717107974297) (lf 101717107974297)) (lf 5436465169)) (node (node (lf 50029859676187) (lf 66528306159669) (lf 50029859676187) (lf 50029859676187)) (node (lf 129205167055019) (lf 9664659472) (lf 129205167055019) (lf 129205167055019)) (node (lf 103916399599773) (lf 548928) (lf 103916399599773) (lf 103916399599773)) (lf 118761685926038)) (node (node (lf 720663361889681550) (lf 3277083) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 62126769446929) (lf 102265185058846) (lf 62126769446929) (lf 62126769446929)) (lf 1679561) (lf 1558295504352788506))) (node (node (node (lf 1187857) (lf 1612345848116068390) (lf 1187857) (lf 1187857)) (node (lf 88521357631633) (lf 3490145) (lf 88521357631633) (lf 88521357631633)) (node (lf 101717107859607) (lf 11677859886) (lf 101717107859607) (lf 101717107859607)) (lf 128657491853515)) (node (node (lf 14429659287) (lf 15906726061) (lf 14429659287) (lf 14429659287)) (node (lf 126455515512999) (lf 3252619) (lf 126455515512999) (lf 126455515512999)) (node (lf 101717040758936) (lf 12482773050) (lf 101717040758936) (lf 101717040758936)) (lf 114912858284177)) (node (node (lf 102815008792731) (lf 1693419988130136120) (lf 102815008792731) (lf 102815008792731)) (node (lf 7315234829) (lf 102264782405656) (lf 7315234829) (lf 7315234829)) (node (lf 532535) (lf 827456) (lf 532535) (lf 532535)) (lf 8120901719)) (node (node (lf 87421510402190) (lf 3547567) (lf 87421510402190) (lf 87421510402190)) (node (lf 11289668611578937106466) (lf 119857371365406) (lf 11289668611578937106466) (lf 11289668611578937106466)) (lf 56630151028807) (lf 6241869909)))) (node (node (node (node (lf 4764803079) (lf 193520221159456) (lf 4764803079) (lf 4764803079)) (node (lf 35736342749209) (lf 3440975) (lf 35736342749209) (lf 35736342749209)) (node (lf 16308953267) (lf 133051511095326) (lf 16308953267) (lf 16308953267)) (lf 117661570236615)) (node (node (lf 1466519) (lf 127558852591782) (lf 1466519) (lf 1466519)) (node (lf 1417385) (lf 3359083) (lf 1417385) (lf 1417385)) (node (lf 100617260679318) (lf 12214362166) (lf 100617260679318) (lf 100617260679318)) (lf 1504246261309063182)) (node (node (lf 14429905047) (lf 1666395090623021106) (lf 14429905047) (lf 14429905047)) (node (lf 12416589993) (lf 3187075) (lf 12416589993) (lf 12416589993)) (node (lf 102816351084699) (lf 12483076154) (lf 102816351084699) (lf 102816351084699)) (lf 16309215443)) (node (node (lf 14698373275) (lf 3187075) (lf 14698373275) (lf 14698373275)) (node (lf 96218744414351) (lf 100066027552796) (lf 96218744414351) (lf 96218744414351)) (node (lf 483359) (lf 16241279040) (lf 483359) (lf 483359)) (lf 8120901657))) (node (node (node (lf 1171471) (lf 133606435250403) (lf 1171471) (lf 1171471)) (node (lf 2214830097) (lf 3359067) (lf 2214830097) (lf 2214830097)) (node (lf 12685058227) (lf 524323) (lf 12685058227) (lf 12685058227)) (lf 13490512009)) (node (node (lf 1728691) (lf 66528037642313) (lf 1728691) (lf 1728691)) (node (lf 1876149) (lf 3441009) (lf 1876149) (lf 1876149)) (node (lf 66524279136281) (lf 12214640694) (lf 66524279136281) (lf 66524279136281)) (lf 113813011087502)) (node (node (lf 7969822190145161576596) (lf 133605831098546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102816082665643) (lf 102264245534736) (lf 102816082665643) (lf 102816082665643)) (node (lf 103366643761306) (lf 12483166266) (lf 103366643761306) (lf 103366643761306)) (lf 1540279456911474758)) (node (node (lf 10551681742394114621454) (lf 3482023) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 96218677297294) (lf 10469965852) (lf 96218677297294) (lf 96218677297294)) (node (lf 614467) (lf 14362280022) (lf 614467) (lf 614467)) (lf 1558296054712647754))) (node (node (node (lf 113811198713999) (lf 1876195) (lf 113811198713999) (lf 113811198713999)) (node (lf 4362346521) (lf 3408225) (lf 4362346521) (lf 4362346521)) (node (lf 31339772796951) (lf 113261375242286) (lf 31339772796951) (lf 31339772796951)) (lf 50033081278475)) (node (node (lf 47830433718279) (lf 129207851638955) (lf 47830433718279) (lf 47830433718279)) (node (lf 127005338443943) (lf 3359091) (lf 127005338443943) (lf 127005338443943)) (node (lf 101717107875993) (lf 12214730806) (lf 101717107875993) (lf 101717107875993)) (lf 62127843434513)) (node (node (lf 50031738724379) (lf 66528305913909) (lf 50031738724379) (lf 50031738724379)) (node (lf 128654538801323) (lf 85772107743256) (lf 128654538801323) (lf 128654538801323)) (node (lf 12685107373) (lf 13825065024) (lf 12685107373) (lf 12685107373)) (lf 118761685827734)) (node (node (lf 87971601793174) (lf 3440927) (lf 87971601793174) (lf 87971601793174)) (node (lf 97318524526737) (lf 10603724830) (lf 97318524526737) (lf 97318524526737)) (lf 125358554317000) (lf 120960977617050))) (node (node (node (lf 82209907429036952849072140) (lf 1612345298024710182) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 88521357598865) (lf 3514795) (lf 88521357598865) (lf 88521357598865)) (node (lf 828762948696850582) (lf 133052584837166) (lf 828762948696850582) (lf 828762948696850582)) (lf 7315497035)) (node (node (lf 100615985504407) (lf 1657386792527724592) (lf 100615985504407) (lf 100615985504407)) (node (lf 126456052383911) (lf 3375481) (lf 126456052383911) (lf 126456052383911)) (node (lf 101716906541208) (lf 12482797626) (lf 101716906541208) (lf 101716906541208)) (lf 1728595)) (node (node (lf 12550643867) (lf 1693419987324829752) (lf 12550643867) (lf 12550643867)) (node (lf 11879686315) (lf 10201071640) (lf 11879686315) (lf 11879686315)) (node (lf 532527) (lf 1876032) (lf 532527) (lf 532527)) (lf 5973401625)) (node (node (lf 1318945) (lf 3178821) (lf 1318945) (lf 1318945)) (node (lf 102816619602099) (lf 15369224222) (lf 102816619602099) (lf 102816619602099)) (lf 56630687948871) (lf 6241869853)))) (node (node (node (node (lf 109962438246537) (lf 193519952724000) (lf 109962438246537) (lf 109962438246537)) (node (lf 2214846489) (lf 3457359) (lf 2214846489) (lf 2214846489)) (node (lf 16308986035) (lf 10604183582) (lf 16308986035) (lf 16308986035)) (lf 126457663258823)) (node (node (lf 1728663) (lf 127008761233574) (lf 1728663) (lf 1728663)) (node (lf 1482921) (lf 3391851) (lf 1482921) (lf 1482921)) (node (lf 1515577) (lf 113261912113206) (lf 1515577) (lf 1515577)) (lf 1504246261309030414)) (node (node (lf 118209782210711) (lf 134156727894194) (lf 118209782210711) (lf 118209782210711)) (node (lf 15637815465) (lf 3416479) (lf 15637815465) (lf 15637815465)) (node (lf 846779546229620890) (lf 15369453626) (lf 846779546229620890) (lf 846779546229620890)) (lf 16309248211)) (node (node (lf 1286173) (lf 3227907) (lf 1286173) (lf 1286173)) (node (lf 96768768688294) (lf 102265050841116) (lf 96768768688294) (lf 96768768688294)) (node (lf 450607) (lf 983104) (lf 450607) (lf 450607)) (lf 119311441764505))) (node (node (node (lf 43431850270727) (lf 128658297356515) (lf 43431850270727) (lf 43431850270727)) (node (lf 4362346525) (lf 3391835) (lf 4362346525) (lf 4362346525)) (node (lf 12685090997) (lf 100067235512366) (lf 12685090997) (lf 12685090997)) (lf 1663051)) (node (node (lf 945853788618670228) (lf 128108407095464) (lf 945853788618670228) (lf 945853788618670228)) (node (lf 125356406571176) (lf 3457393) (lf 125356406571176) (lf 125356406571176)) (node (lf 66524816023605) (lf 15369420854) (lf 66524816023605) (lf 66524816023605)) (lf 1712209)) (node (node (lf 7969822186296669536392) (lf 2007157) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 129204361732267) (lf 9664200720) (lf 129204361732267) (lf 129204361732267)) (node (lf 102816283967642) (lf 133053390143546) (lf 102816283967642) (lf 102816283967642)) (lf 1540279456911474710)) (node (node (lf 88521357615247) (lf 3522833) (lf 88521357615247) (lf 88521357615247)) (node (lf 1450033) (lf 95668115193886) (lf 1450033) (lf 1450033)) (node (lf 680003) (lf 16242221170) (lf 680003) (lf 680003)) (lf 1558296054712647706))) (node (node (node (lf 113811198828687) (lf 1908965) (lf 113811198828687) (lf 113811198828687)) (node (lf 4362346513) (lf 3440993) (lf 4362346513) (lf 4362346513)) (node (lf 101717107957927) (lf 117659421818926) (lf 101717107957927) (lf 101717107957927)) (lf 129207314800843)) (node (node (lf 10671562903) (lf 129758144512170) (lf 10671562903) (lf 10671562903)) (node (lf 127005875314855) (lf 3391859) (lf 127005875314855) (lf 127005875314855)) (node (lf 101717040857256) (lf 133053121708086) (lf 101717040857256) (lf 101717040857256)) (lf 7583965257)) (node (node (lf 10404224882845128286218) (lf 16443662517) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 128655344107691) (lf 86871619387416) (lf 128655344107691) (lf 128655344107691)) (node (lf 12685107357) (lf 14362001472) (lf 12685107357) (lf 12685107357)) (lf 118211594469526)) (node (node (lf 87971601793166) (lf 3309861) (lf 87971601793166) (lf 87971601793166)) (node (lf 97318524493969) (lf 113260301500446) (lf 97318524493969) (lf 97318524493969)) (lf 1630279) (lf 120410617757850))) (node (node (node (lf 82209907429036952849072136) (lf 127558852821190) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 88521156264080) (lf 3539297) (lf 88521156264080) (lf 88521156264080)) (node (lf 101167352135846) (lf 11677925422) (lf 101167352135846) (lf 101167352135846)) (lf 7315496973)) (node (node (lf 118208171548823) (lf 1657386792259289136) (lf 118208171548823) (lf 118208171548823)) (node (lf 7046766601) (lf 3424633) (lf 7046766601) (lf 7046766601)) (node (lf 1531963) (lf 113262180548666) (lf 1531963) (lf 1531963)) (lf 50033618231379)) (node (node (lf 12550660251) (lf 2007229) (lf 12550660251) (lf 12550660251)) (node (lf 12684992683) (lf 117657945423896) (lf 12684992683) (lf 12684992683)) (node (lf 532511) (lf 15435874368) (lf 532511) (lf 532511)) (lf 66526426882073)) (node (node (lf 18144022470681) (lf 3293509) (lf 18144022470681) (lf 18144022470681)) (node (lf 12282405043) (lf 126454441230366) (lf 12282405043) (lf 12282405043)) (lf 47834057990151) (lf 14832853205)))) (node (node (node (node (lf 5033271307) (lf 1859683) (lf 5033271307) (lf 5033271307)) (node (lf 4362346527) (lf 3359063) (lf 4362346527) (lf 4362346527)) (node (lf 3825639475) (lf 12214255651) (lf 3825639475) (lf 3825639475)) (lf 14564270279)) (node (node (lf 1466523) (lf 1908841) (lf 1466523) (lf 1466523)) (node (lf 1876137) (lf 3285391) (lf 1876137) (lf 1876137)) (node (lf 35737953558553) (lf 117659958689846) (lf 35737953558553) (lf 35737953558553)) (lf 114363102478478)) (node (node (lf 101715631349909) (lf 134156727763122) (lf 101715631349909) (lf 101715631349909)) (node (lf 15637881001) (lf 3383707) (lf 15637881001) (lf 15637881001)) (node (lf 103366643826858) (lf 126456320278586) (lf 103366643826858) (lf 103366643826858)) (lf 14564368533)) (node (node (lf 121508719763613) (lf 3260675) (lf 121508719763613) (lf 121508719763613)) (node (lf 96768768688270) (lf 10469507100) (lf 96768768688270) (lf 96768768688270)) (node (lf 450591) (lf 13825409102) (lf 450591) (lf 450591)) (lf 119311441666201))) (node (node (node (lf 96217938927759) (lf 133056343867619) (lf 96217938927759) (lf 96217938927759)) (node (lf 35736342700049) (lf 3318163) (lf 35736342700049) (lf 35736342700049)) (node (lf 12416622741) (lf 102266258800686) (lf 12416622741) (lf 12416622741)) (lf 50033081294923)) (node (node (lf 954862087519273109) (lf 1630362445917470762) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1368103) (lf 3482023) (lf 1368103) (lf 1368103)) (node (lf 66524816023577) (lf 126456051843126) (lf 66524816023577) (lf 66524816023577)) (lf 7583965263)) (node (node (lf 1269787) (lf 66528306159701) (lf 1269787) (lf 1269787)) (node (lf 129205167038635) (lf 15369109520) (lf 129205167038635) (lf 129205167038635)) (node (lf 12685107381) (lf 12483231802) (lf 12685107381) (lf 12685107381)) (lf 1540279456911376406)) (node (node (lf 88521357582479) (lf 3244315) (lf 88521357582479) (lf 88521357582479)) (node (lf 62125695639569) (lf 100066161770526) (lf 62125695639569) (lf 62125695639569)) (node (lf 11953940565911115726914) (lf 15436021862) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 1558296054712582170))) (node (node (node (lf 113261375783055) (lf 1612345848116297766) (lf 113261375783055) (lf 113261375783055)) (node (lf 88521357631641) (lf 3473761) (lf 88521357631641) (lf 88521357631641)) (node (lf 101717107957911) (lf 15369355310) (lf 101717107957911) (lf 101717107957911)) (lf 128656686547147)) (node (node (lf 12282175639) (lf 129758144315562) (lf 12282175639) (lf 12282175639)) (node (lf 127005875364007) (lf 3473779) (lf 127005875364007) (lf 127005875364007)) (node (lf 101717040857240) (lf 12214796342) (lf 101717040857240) (lf 101717040857240)) (lf 7583965201)) (node (node (lf 10671595675) (lf 1693419988130267192) (lf 10671595675) (lf 10671595675)) (node (lf 1417261) (lf 100065759117336) (lf 1417261) (lf 1417261)) (node (lf 532539) (lf 14630469696) (lf 532539) (lf 532539)) (lf 1777753)) (node (node (lf 87971601760398) (lf 3309875) (lf 87971601760398) (lf 87971601760398)) (node (lf 1466419) (lf 117658348077086) (lf 1466419) (lf 1466419)) (lf 47834058006599) (lf 1810525))) (node (node (node (lf 1466517) (lf 127558852821158) (lf 1466517) (lf 1466517)) (node (lf 417827) (lf 3359079) (lf 417827) (lf 417827)) (node (lf 101167352135830) (lf 102266795671606) (lf 101167352135830) (lf 101167352135830)) (lf 14027432139)) (node (node (lf 12282224791) (lf 1990771) (lf 12282224791) (lf 12282224791)) (node (lf 12416524455) (lf 3449251) (lf 12416524455) (lf 12416524455)) (node (lf 3959840811) (lf 117660227125306) (lf 3959840811) (lf 3959840811)) (lf 63228026216531)) (node (node (lf 14698143899) (lf 1810621) (lf 14698143899) (lf 14698143899)) (node (lf 15906250925) (lf 10201530392) (lf 15906250925) (lf 15906250925)) (node (lf 483383) (lf 15704342592) (lf 483383) (lf 483383)) (lf 8120901717)) (node (node (lf 35736342749213) (lf 3359055) (lf 35736342749213) (lf 35736342749213)) (node (lf 12550856883) (lf 128653464518686) (lf 12550856883) (lf 12550856883)) (lf 56630151012359) (lf 14832853197)))))
set_option maxRecDepth 65536 in
private def p1872410 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7421b8c2c7053d 0x57418240398072 0xdd6010814886e7 0xaaa1bbc2bf0579) (w 0x5ca155c2bd057e 0x56418641e783ce 0xafc14a437982b6 0x81415ec2bd06f7)) (q (w 0x5740ac82ee86fb 0xdfe163829085df 0xcc21c0c3710575 0x40408f438382b2) (w 0x1dc0108074870b 0xe2602e8148870f 0xce21c5c037023d 0xc421c6c32102be))) (q (q (w 0xb6a1c7c33902c2 0x7640f183550072 0x59c179403983ae 0x56418f41678642) (w 0x17c0f9439182ae 0xc3c00a82f08727 0xe560ad815d02ae 0xe5e0ad8157061d)) (q (w 0xb740fd809705d1 0x80c0ec81e306d2 0x1e2174c07b040a 0x2dc10f4369808a) (w 0xe6e0aa83388733 0xc921cec1550291 0xa621cfc30d002a 0xabc14243a18536)))) (q (q (q (w 0xa2e163828a850b 0x7940f342af8522 0x79e15f828883cb 0xb1c143427384e6) (w 0x9640e782bb050f 0x55c0b182f2857f 0x79e0f382828747 0x5ca141c0b70245)) (q (w 0x76419b417383fe 0xa1c14841ff864e 0xe9e13d816e874b 0xea60a58027028d) (w 0xd403943ab8196 0xce41d7c05d075b 0x5960b283108763 0xece1a98321002a))) (q (q (w 0xecc0ad8159073d 0xed600a80788767 0xa4413fc2c704fd 0x80c1dcc1a5076f) (w 0xa36162828c8777 0xbb21dec0b70445 0xc42176c2f302b6 0x5a6176815d02d2)) (q (w 0xbb6181820905fd 0xdc1dfc0ff023d 0x9ae13582ac8783 0x96a151c2c70545) (w 0x29409b42ad8556 0xb1c15941378272 0x7d40d081968273 0x68600a819783e6))))) (q (q (q (q (w 0x96a159c0ff0291 0x4340a442c78576 0xb0c13043c38212 0xf1612782588587) (w 0x215ac2c50569 0x352130c26304c2 0x4a416f40db81b6 0xc403c4127824e)) (q (w 0x83e109820e8253 0x8f2131c22904b5 0x7f40b942ad855a 0x7f6012807282e7) (w 0xa920f9c06303e5 0x6e40b942a5858a 0x46008809c82e7 0xd920dcc24d04b1))) (q (q (w 0x71c017412b8256 0x1e2017c02d021e 0x7041ab410f80be 0xb160a48338838f) (w 0x2e21e3c0150355 0x48c1e4c11f017e 0x4161827a8797 0x404091427b82de)) (q (w 0xf36080814c8587 0x812106c2130419 0xa6c15843cf836e 0x3f607e811e8537) (w 0xf460c7819304f5 0x1840fa82330299 0x73c1d2820487a7 0x6f60de827a874b)))) (q (q (q (w 0x8a40f1837d04b5 0xdf604c838684f7 0x8020c0c18103a9 0x1da1eac1ed055e) (w 0xa6c14c43d78136 0xa241bd82008533 0xa6e15782028513 0x5ba1bdc0b5043d)) (q (w 0xe5c188416f84fa 0x68c1db820284fb 0xee61dc820487b3 0x1ca14fc37f053d) (w 0x854116437f8046 0x27e04f80f8845b 0xf4207cc3b102cd 0x5b40de416b82d6))) (q (q (w 0x6f6134800082db 0x2132c2650001 0x9d4050400184ce 0x99e13c826c8143) (w 0x2132c2b904c9 0xa3c0de4001854e 0x5be147816e837b 0xa02108c2130421)) (q (w 0x3740694269851a 0x34e014814d0292 0x47a136c2070495 0x9cc0354275807e) (w 0x9ce18b80ac80d7 0x74a13cc03d03a1 0x44c04f428f807a 0x8940c4821e813f)))))) (q (q (q (q (q (w 0x62612f81488227 0x34a153c027023d 0x54c13940d38056 0xec607f81228573) (w 0xf4610082af03dd 0x5221edc2990405 0x43415c43dd8202 0x8ee14c823a8573)) (q (w 0x8021efc2870395 0x4140a642bd857a 0xf3c14c823c87c3 0x6fc0e64299836e) (w 0x7960f2828e87c7 0x5220e5c1bf0395 0xfc039428f820a 0x6dc11d83ce87cb))) (q (q (w 0x6d4115823c8477 0x8ae01a82d6836b 0xeb604b80570759 0x1ec047822b00e5) (w 0x94c09682588457 0x6f413080a1074e 0x3640ce8003017a 0x68c0da823d000e)) (q (w 0xddc00d801d034a 0xa54133827f04d6 0x8ec14e8291052e 0xccc0db80f1079e) (w 0x17411581ff066e 0xe7c00782c90722 0xc1c191815b061a 0xc840e4800b0656)))) (q (q (q (w 0x1cc02b82e28007 0xc82003c07b0116 0x78c19b401b82b6 0xf601e82d6803b) (w 0x7540fd81750775 0x17c01482e30652 0xe7c0d8800b00ae 0xc1938041000e)) (q (w 0x6c186800f0592 0x75c0ba83b8817b 0x53206cc1d103aa 0xcc418f812d81a2) (w 0x68c0f6819100a6 0x80c148827f0516 0x4b41c8419d83f6 0x9fc0d181910662))) (q (q (w 0x70419483210522 0x6c400380d90056 0x2c1cf800f0592 0x6c1868041017a) (w 0x8120dac003064e 0xeb416b81b5003a 0x704194819d05c6 0x2f406c81bb0056)) (q (w 0xe7c00581b1000e 0xc34020800f0592 0xe00183270036 0xf2003c3910641) (w 0x6e19b81ff03c6 0xca200ec05d000d 0xb8c0fb81fb0726 0xb2414880990402))))) (q (q (q (q (w 0xe940e781b7050e 0xb5c19381db0666 0xc401a80250082 0x7403a807b00f2) (w 0xf600181a902ea 0x8440df81950651 0x6ac123821d066a 0x5d4113824d065e)) (q (w 0x73412d825904f6 0xa1c1bb812f074a 0xa4414a82d7064e 0xd401280230082) (w 0xcdc00d8333040a 0x1e4018803d035a 0xc00e807500f6 0xf4c1c8403d8642))) (q (q (w 0x84419a81bf0652 0x89c126821d048e 0xddc0e6825b04b2 0xa4414a8175050e) (w 0x9ec10283a5065e 0xcdc199812f035e 0xc8403a807b0062 0x8c012803d064a)) (q (w 0xc9c01a82d70036 0xc00e80790082 0x6e19680ac8007 0x3aa00ec1fb07a9) (w 0x6a201ec0e901b6 0xa1c16340bd802a 0x36e0cf819881b3 0x66610082af03d5)))) (q (q (q (w 0x8620cec3b70345 0x8a40cfc25b0702 0xc020e6c12f036b 0x6240f941eb84c6) (w 0x43e020810e8313 0x36e1e380db0351 0x7540e881870309 0x61e05b8120830b)) (q (w 0x4720ffc04100e5 0x8ae090821d8046 0x91a11dc02b023d 0x6cc11e4253804a) (w 0xde40b2832084c3 0x6bc0ce820482cb 0x7ec14d81ee833b 0x7bc13481a284c7))) (q (q (w 0x9a60ec83d484cf 0x2b2135c1bf07a9 0x59a14bc2fb0756 0x54c056416785de) (w 0x4cc0988169052e 0xbec0b383a305e2 0xa6e17d80ac852f 0xa761ad80cb0159)) (q (w 0x5a409881330752 0x5740b383a30672 0xd6c05642af852e 0xce40a982ae858f) (w 0xa5c0ae82c70746 0xa5e0b381310266 0xd4157c05d00f1 0x6440d8826285af))))))) (q (q (q (q (q (q (w 0x9e4024807685df 0xc1e01480728603 0xb9c166805305dd 0xbbe03d80970136) (w 0x1dc05cc0150171 0x42408682c48647 0xb16190813502be 0xc960a680dd0291)) (q (w 0x2fc08481150269 0x1740b083388657 0xce2196c0b70622 0xc840af832f80ba) (w 0xac0fa432d865a 0x6c40c883d88663 0x60e08981828667 0xcde1ae817b06a9))) (q (q (w 0xb1c0af81310641 0x33406183798672 0xe0607580e901a2 0xde606880cd06f1) (w 0xec05d832d0589 0x2ee1c080bf052e 0x4d4162c10d028d 0xc840af83390656)) (q (w 0x4d61c080bf06f2 0x95c1268029048d 0x85c1b882bb00f2 0x8d41148207041e) (w 0xd941ae80df06c2 0x4c408a80b7058e 0xde407380bb026a 0x4941c080af017e)))) (q (q (q (w 0x7ec13340bb852e 0xb9c1ab83610366 0x2c027805700be 0x7ec0e3835481bf) (w 0x80c173803903b2 0x1cc03d8097033a 0x68c13f8291006a 0x4d60c683530366)) (q (w 0x8dc0c680df06c2 0xb1c1b283790472 0xd4c00581310266 0x2ec00782cd002a) (w 0x2fc07240bb852e 0x54c16380df8186 0xce406883a9021a 0x2ee05d832102be))) (q (q (w 0x33c0a9805d0295 0x4c40998339058e 0x2ec188816502c2 0x3fc1c440bb852e) (w 0x4cc1638153052e 0x3bc050414b8262 0x6dc0cd823d02de 0x4fc166822f0462)) (q (w 0x6ec18382430136 0xe40f081df04a2 0xaa415d825b04ae 0xa841b882a5056a) (w 0xd641a88209042e 0xd5201cc2290616 0x8140ba81d903a6 0xdc41d081b70432))))) (q (q (q (q (w 0x12415d82c1059a 0xc1c12b807b0136 0xd8c122824b049a 0xd7410682290072) (w 0x49409180af016e 0xa5c01d80bb06be 0x4cc16380d706ca 0xd840b083110262)) (q (w 0x4d40fa83568073 0x3c1a982cd05de 0xf4039800b002a 0xe408a80270056) (w 0xec05d835f06c2 0x5841888365052e 0x9a201cc14b0672 0xccc1d940a1837e))) (q (q (w 0x4341c440d78016 0xc840af83390212 0xa72077c2970072 0x4d607580e90186) (w 0xb1c14e81530751 0x3bc09ac135017e 0xb9c16681fb01ae 0xa5c03d80970136)) (q (w 0xce40b280bb06be 0x25e01c832102be 0x25c190815f01f1 0xb204bc3570072) (w 0x3e401a81c5008e 0xa5c04b8061020a 0xe4190815f0672 0x5ec110835c81af)))) (q (q (q (w 0xa4413f81a502ea 0x7041aa81d9040a 0x11c0a0802d0362 0xb34072836500f6) (w 0x31c05f80f9006a 0x2c00783b30186 0x4340a98135058e 0xa5c04b806102ca)) (q (w 0xe4190815f0672 0x35e05d80d70422 0x42401581a10269 0x25c03080d70292) (w 0x594190815f0672 0xe605d82970072 0x5ec11383bd068d 0xddc0d2825b02ea))) (q (q (w 0x814148829504fe 0xcf40d8833f03b2 0x2c00a82cb04f2 0x1e403d809b0092) (w 0xd3c14b812500e6 0x12601c839702ae 0xf607580cd0079 0x48c07f802b0091)) (q (w 0x53406780d2812f 0xe5c19282728177 0x4cc098803902b6 0xb5a067c097022a) (w 0xcca069c14d01c6 0x5ec1ef40d783f6 0xba419f829103b2 0x3be0dd81c50386)))))) (q (q (q (q (q (w 0xd2406682390469 0xaa41b882170412 0xd2c11480f1047a 0x6c4077820f069a) (w 0x3be0ab8347069e 0xb207cc39500f1 0x26c02382cb01de 0xa5c07c833d00e2)) (q (w 0x122016c03902ae 0x3c165807301de 0x2b407c833d005a 0x33c05b80d3068a) (w 0xa5c04b80af022a 0x4cc098803902ae 0x5640018296805b 0xd401680478072))) (q (q (w 0x424162402d852e 0x7ec1ed823c8093 0xd0411481b7012a 0xd2c1a382cb05ca) (w 0x17402b805f069e 0x3b407980b702ae 0xb401c80e701d6 0xcfa04bc297008e)) (q (w 0x6140bf817902da 0x2dc0d281ed068e 0xa44091827f0516 0x98c101818f0326) (w 0xd0404a81b103f6 0xc24165833d05ca 0x9c02f80290686 0x13c0ab805d00ae)))) (q (q (q (w 0x25c00a800f0016 0x11c01d802d0072 0xec1804095852e 0x25402e8396812f) (w 0x25614b802d0072 0x33e02e83450159 0xb401c8157012a 0xa5c02381330262)) (q (w 0x33e0ab80ce812b 0xd341bb81b90491 0x804050820d052a 0x7640fd808d016e) (w 0xd3c0278125007a 0x33c1cb80cd067e 0x9c02381310266 0xd0402b82e50052))) (q (q (w 0xb414b809500be 0x48a01ec03902ae 0xe5c013803d01c6 0xe401680470076) (w 0xa5c02e8095052e 0x38c04b403d805a 0xe5c01380290246 0xec04a803d00ba)) (q (w 0xa5c01c802d008e 0xe619683ca805b 0xd1c1a781cd0695 0x2bc016815705b2) (w 0x48c05b817503ae 0xa40ea81d1004e 0x6d41b0403d808a 0x49401e835d06ca))))) (q (q (q (q (w 0x5d40e881d7015e 0x48c05b802903aa 0xe201ec045004e 0x9c091803d072e) (w 0x2dc00b4039808a 0x60405c4017830a 0x11e0f18364807b 0xe3a04ac1e3069d)) (q (w 0x6cc13d4097872e 0x2e6016809c8143 0xda4007804500e6 0x6c41dc40cd8072) (w 0x7540eb8175019f 0x48c01580d383a2 0x1cc03d800b016e 0xb2c00a833d008a))) (q (q (w 0xf52073c369001e 0x40fc827100aa 0x9fc0d1819302d6 0x33c148817f02f2) (w 0xd0404a81b1040a 0x3340dd81c100ca 0xb2c0738185068e 0xd0c18482d9067a)) (q (w 0x2c034802d0676 0x54007807300f6 0x6022803906d2 0xb4023c04705b5) (w 0x1ec1b4800b019e 0x1140e9817500e6 0x5400782cd06a6 0xb32066c15706d2)))) (q (q (q (w 0x40ab8369001e 0x33c1a940e78072 0x48c01581d502ea 0x3be0eb807b016e) (w 0xd741b280a106c1 0xb409282db06a6 0x1140ab807300f6 0x114039800b01de)) (q (w 0x39c0ab8369002a 0x60008039019a 0x25a01cc1b704f5 0x24401c40018002) (w 0x2461c8838c8073 0x242050c1fb05c9 0x17403a40018002 0x24602e81fe80eb))) (q (q (w 0xb409b40cd8002 0x2740a880ac81cf 0x2fc0718145021a 0x742077c0ff0246) (w 0x564166402f805e 0xb3c07780f98592 0x1740208079001e 0x3be000802d019a)) (q (w 0x1840e081a1021d 0xe0c1af410581a2 0x3bc00c80b8821f 0x4c602080788173) (w 0x1bc07183b101cd 0x405c80590262 0xeca037c0010122 0xec205cc00b01a6)))))))) (q (q (q (q (q (q (q (w 0x3bc00c80b9002e 0x1e400a80cd00f6 0x66020800100ba 0x17400c802b0299) (w 0x9ca00cc00100de 0x532037c2c702b6 0x26400b40b980ba 0xbc03c80bf007a)) (q (w 0x17404880ff0762 0xf0c0374017808a 0x2fc0b280ff0176 0x5c022805d0762) (w 0xb4000801902ca 0x5e14483e28003 0x35a00cc08b0665 0x5ec067402f8116))) (q (q (w 0xb1c0ac801a807b 0xb8c0ac82e68037 0xca40ac83568117 0x33602e839c8177) (w 0x65a06bc1fb0115 0x35c00c40e783fa 0x34408780e70176 0x54005805d029a)) (q (w 0x1d400780f90766 0xdfc066808b02ca 0xbf200cc16700ba 0x35406f4075842e) (w 0x41c04f408b8146 0x2ee0c881ee813f 0x12a066c195034d 0x77416c404b805a)))) (q (q (q (w 0x76c16f40d7869e 0x78c16e40e783b2 0x742073c0e706d6 0x11a077c0450476) (w 0x7c025404782ae 0xd540ec83648097 0x140b8818b03ca 0x26c1ad801f009a)) (q (w 0x48408f80b10096 0x55c0eb80030076 0x57c0238097005a 0x55c0b182f3027a) (w 0x31406080e8800b 0x11e071814c803f 0xe92025c03f077d 0x5641aa404d82f6))) (q (q (w 0xecc0b340c1864e 0x36e00a80da81f3 0x4a2083c1bf0039 0x43e06783a50016) (w 0x14e002805304d5 0x1e0af813d000d 0x61207ec03f01f9 0x4a6000811f0056)) (q (w 0xf92085c10b023d 0x40c091413180ae 0x79c0e54103807e 0x14a09ac357034a) (w 0x17c1d1405383f6 0x4fe00082a6826f 0x2f419181ad05d1 0x8640ba817b06a6))))) (q (q (q (q (w 0xaec16083710742 0x4941ae822904b6 0x47c057832d0162 0xd9400281370246) (w 0xd8409f8355004e 0x1c1d1813d012e 0xe8c003803f02ae 0xe8c01f8006826f)) (q (w 0x81414f8218827f 0xd740d7822902f6 0xd5403d80af016e 0x141b4807101d2) (w 0xd4c1b08365000e 0x25c09b813f076a 0x1c60ab83a3027a 0x8cc0ba81f50269))) (q (q (w 0x31c045821f077a 0x42401583550276 0x48c1b1802d0002 0x1c00281030242) (w 0x3c16681b30016 0x4fc1da835300e2 0xd8407283a3026e 0x4d609e809702ae)) (q (w 0x4a41aa817b021d 0x6cc003800506ba 0x4f404b83b506a6 0xe8c039807b02ae) (w 0x43c05b8134821f 0x4fc038800f059a 0xe8c1b08097026e 0x1c60038157027a)))) (q (q (q (w 0x43e10f81130459 0x73a01ec03d05a1 0x5ec11480d981b2 0x1360d7804c8227) (w 0xc42094c03b00e5 0xf4209ac16102ae 0x3f4003413783f6 0x3d407982c70746)) (q (w 0x3f60ab8071026a 0xd5c123805306c5 0x1ec173805f0052 0xfc1c3837d076a) (w 0x424000811106aa 0x3d407982c701fa 0xe8c1668353001e 0x4d4038800702ae))) (q (q (w 0x812029c1b7035e 0x14156405f80f6 0x3f6029807101da 0xd9209ec1830449) (w 0x17c03b413f82ae 0x8a411e82b10742 0x61c090835d01c2 0x3b40038157000a)) (q (w 0xe8c029813500e2 0x2dc1ae4005827e 0x3f408482290246 0x49401680c30276) (w 0x1c40038157000a 0x1c01f813f026a 0x64411840058746 0x140ab8360800f)))))) (q (q (q (q (q (w 0x14e000811e800b 0x2b202fc2bd04b5 0xcc40a4407181f6 0x5d415f40e180c6) (w 0x31c18283bd03ba 0xf0c126820d0536 0x8417b82470496 0xb0c0188043004a)) (q (w 0x32c06881670202 0x49400282f102d2 0x362076c02d05aa 0xc1401882f703ba) (w 0x89c0ba83b10086 0x14178821f044a 0x36601682d5024a 0x1c409180210785))) (q (q (w 0x59c06582fb0536 0x3f60b4800505e2 0xc1414382bb03d5 0xf8c0c482f8826b) (w 0xc417b81dd026a 0xec402180250042 0xb416a812501fe 0x84406c82fd0606)) (q (w 0x1417880d102ce 0x36618280ed02d2 0x6340c880e105f1 0x7aa070c00505e2) (w 0xbd209ac305024a 0x5d40c680e10356 0xdc4151821b0462 0xa6c08681350576)))) (q (q (q (w 0x36405780b101c6 0x34417f80cb0192 0x59c0b4800505e2 0x3841cc82fc81c3) (w 0x34411f821102ce 0x3860b4800505e2 0x2bc05b837100e9 0x31c12d80fd0576)) (q (w 0x4940b48167044e 0x4441224075860a 0x2c405b829b041a 0x3440b3810101da) (w 0x1417881690196 0xbb403a80e081db 0x3440b380b705fa 0x8fc0b4800505e2))) (q (q (w 0xb416a830503c6 0x7741f1407581b2 0x3b403a830281b3 0x14178814700eb) (w 0x3b60a9829a81c3 0x3ec09d40fd821a 0x38400282f1005a 0x38600282f101fa)) (q (w 0x30c05f807501c9 0x1d60b380e102d2 0x46c058814f01d9 0x1d41d4814d0042) (w 0x14178816701fe 0x8408f40e182d2 0x1d400282f10286 0x59a076c0e102ce))))) (q (q (q (q (w 0x3b400282f10566 0x2c40a7829a81db 0x32c0b38075023a 0xbc40b480ed0282) (w 0x47a03ac0e1000a 0x2d403840cb8086 0x61a038c11f0242 0x53c0a440e1808a)) (q (w 0x3ee011825281db 0x91a07ec15d00e9 0x7c08741118202 0x16c0a4401f843e) (w 0x48c07182ae821f 0x1419f80b9007e 0x56c18a80fd0182 0xcfc06080ff06aa))) (q (q (w 0x3c413040b9800a 0x4d6063837a8183 0x49e093812b05b5 0x43a095c0b50455) (w 0x9bc02a410f81fe 0xe6c173405584ca 0x21c04282da827f 0x21c04982d4810b)) (q (w 0x25604a82d88283 0xd1c1a580390595 0x2841a04143869e 0x50e0a182d88143) (w 0xdd2029c04500a5 0x43408541458046 0x4360d881a28217 0xcfa0a3c2290531)))) (q (q (q (w 0x14403540d781ae 0xd1c0a382ca80a3 0xcfa035c0050696 0x17c1a7414783b2) (w 0x52e07f805280bf 0x362072c0d501c9 0x51c1a7405180a2 0x32e07f80ca81b3)) (q (w 0x216042814105e5 0x1ec042805d07c9 0xce404982d8810b 0x57402580748127) (w 0xf020a0c02d06c2 0x1ec1d74147805a 0x54600783d6829f 0x1ae16580f100d5))) (q (q (w 0xfc07f83c90761 0x4c16640f182d2 0x494061803901d2 0xa741a980b1023a) (w 0x3b41aa814d009a 0xc401180430042 0x38c0d48352809b 0x1240ba81ad035e)) (q (w 0x49409d819f04f6 0xec408f80af0162 0xb6c114804d01fe 0x7ec00b4049810a) (w 0x6bc0098352802f 0xe413d80e9059a 0x2c408d81250186 0x534076829c8027))))))) (q (q (q (q (q (q (w 0xd5c08382e68073 0xe4027806300b6 0x126024835c809b 0x46c1aa80b10099) (w 0xb401b80ff0196 0x1360aa810e806f 0xb6a01bc0370091 0x1d202dc1e3028e)) (q (w 0xdc040c14f0102 0x134173805b0092 0x3c04e403786c6 0x52403c807302aa) (w 0x12607f803f00ba 0x1d4024802d0095 0x97407d405b82ba 0x95408840cb828a))) (q (q (w 0x4c01c813b0052 0xd7416d80cb070a 0xe2a009c10100b6 0x4e0808013005a) (w 0xb9c00980810109 0x3c402d804d006e 0x33402b80a08027 0x3cc01f80d5076a)) (q (w 0x73405780e901d6 0x6bc19e80bd02ea 0x17c13d800f035a 0x8a416c812f0286) (w 0x57403a8005068e 0xec0a8806a8053 0x57403a80970052 0xa600280130672)))) (q (q (q (w 0x25406c802d01dd 0x57403a800503ae 0x4a402b82e4806f 0xa403d8093011a) (w 0xce40ae8075006e 0x122009c0050026 0x57418c80750282 0xa61b0834b02b6)) (q (w 0x532009c0050026 0x56c18e403781fe 0xf2024c01306ca 0x39c1b3800b001e) (w 0xdac01683b500f2 0xc140a5804b007e 0x4c1b7836502ba 0x141a7403d8092))) (q (q (w 0xf6009803d0093 0x4c1b2805d06e5 0xf60098049007a 0x21c17581310609) (w 0xd9401e807b011a 0x2fc09d40138026 0x53201ec3c3005a 0x49c1904049820a)) (q (w 0xb6c03e82f28097 0x20c169404d85ce 0x224170405780fe 0x136026805705aa) (w 0x2ec004800d00a9 0xa4413f828b0346 0x260c881b10406 0x1ca006c0430245))))) (q (q (q (q (w 0x482008c0790022 0x10e0b481670162 0x59c0b480b10439 0x940cb40438086) (w 0x8401c405580c6 0xce40b480430046 0x61c0094043800a 0x10e0b381690086)) (q (w 0x59c0b480b70025 0xce407f81670246 0xe202bc167000a 0xce40b38043022e) (w 0x15c0108169000a 0x13402883628073 0xbcc1cd80cb05ce 0x514005803105b6))) (q (q (w 0x34016835506ca 0x59c02181170232 0x3602b80050672 0x341ab825f03e5) (w 0xce402b8025028a 0x30c01c400d800a 0x4640b4800d01d2 0x36021816700ae)) (q (w 0x73c0ba81730179 0x76c1008291050e 0xb6c006835b013a 0x15403381f700f6) (w 0x7cc0a6814901a2 0x94011805d0062 0xfc00c803502ca 0xe600680050672)))) (q (q (q (w 0x36c1a9826d000d 0xa1c15181cf02ea 0x91c12682590576 0xd7c1ab8165001a) (w 0x5c173400786ca 0x77400383630736 0x53406483650096 0xd5c00c807b05b6)) (q (w 0x3402e8165025a 0xe40a480050672 0xfc0118025006a 0x34002833900ba) (w 0x37403740078062 0xf7405b80b50216 0xec2012c2c3079a 0x1c41e182c7016a))) (q (q (w 0x1c006806106b6 0xda01ac0050672 0x18401a82b301ba 0x4c00680050672) (w 0x2c0ec80ce806b 0x3c166807300f6 0x59407c81c9066e 0xce40308079006a)) (q (w 0xd940068007000a 0x80c1db810c806f 0x7d40fb818d0362 0x2c096802b03e6) (w 0xb3407c807300f6 0x1e401a8165001e 0x1c002833900c2 0x4f201cc357001a)))))) (q (q (q (q (q (w 0x7140a6821101c6 0xdc01c81970056 0x1e401a8165076a 0x1419c835700c2) (w 0xd600381c9001a 0x7c402782e900e5 0xa0413f828d0522 0x1c0e4800d0346)) (q (w 0x6c401a81bf03d2 0xe602e8072806f 0x10e00680050672 0x93c13b809f0481) (w 0x140b581bd078a 0xddc1f1804b8326 0xa540bb817d050e 0x1ec17480cf0522))) (q (q (w 0xc2c1ac81d90086 0x1c0e4800d06a2 0x6c401a81bf03d2 0x3201bc2b5006e) (w 0xd40f481c905d2 0x6c401b82930072 0x1c00680050672 0xe60038042806f)) (q (w 0xddc0e581770095 0xa4414a82870272 0x7ec01981990402 0xb6c0ec82e7002e) (w 0xd6403d809b0132 0x6fc00683510616 0xaba00bc039006a 0x5c16680370016)))) (q (q (q (w 0x1c00680050672 0x1ec0ec801c802f 0x13c02c807705ce 0x1419c83b5002a) (w 0x3401a81bf000e 0xb41e1813a803b 0x3fc1d8811f016a 0x740b2805d0026)) (q (w 0x1419c801706a6 0x5e1b28007001a 0x341e5832d0049 0xce40b282c30202) (w 0x1c157401d800a 0x960028339001a 0xce00281fb027d 0x344012806d07c1))) (q (q (w 0x34002833902ca 0x47c02e803c804b 0xce400681010586 0x9400c4037800a) (w 0x1c0028339006e 0xa3c0198332804b 0xce4005800f059a 0x59403d800d000a)) (q (w 0xd4003800d00f2 0x5c1b1802506be 0x16409b82e68073 0x340028339009e) (w 0xdc00c803900f6 0x764012835f0322 0x1c002833906ca 0x6600b8363006a))))) (q (q (q (q (w 0x960068005065d 0xd4c01283b50039 0x3400b83630032 0x1040064007800e) (w 0xd5200bc00706aa 0xce400680070296 0x34c1664019800a 0x2c07c800f0056)) (q (w 0x594048807b00f2 0x1c1aa80230032 0x17400680050672 0x660028339001a) (w 0x9400bc01700f1 0xd5400c805301f2 0x52200ec00d000e 0xd4418580090066))) (q (q (w 0xd7c00e807b00d2 0x640298165025a 0x24404c82cd00ca 0x1419c800706aa) (w 0xbc1664009801a 0xd7c00e800b001e 0xd5c00482e7025a 0x6402981650092)) (q (w 0xce4006800706aa 0x1740068017000a 0x1e0028339001a 0x9c0fa400981fa) (w 0x5e0d7827a801b 0x69200cc15b000d 0x564003401d8366 0x1402e830e8047)))) (q (q (q (w 0x1418782b3004b 0xb403880128057 0xfc008402f8076 0x54c0aa8317005e) (w 0xac0128005061e 0x8c03a830d0626 0xc03a40118032 0x9c14140258046)) (q (w 0xfc1da80278026 0xae012801100ea 0x1d4002805d0679 0xbe03a80790056) (w 0x1419e80470021 0x17407f81230056 0x14015833d005e 0x9401f802500ea))) (q (q (w 0x1a4004401180ea 0x2c407240118022 0xfc0914025815a 0xbe15c827c8057) (w 0xd3a019c1130021 0xa0a01ac2d9025e 0x81c107824301ee 0x40044037847e)) (q (w 0xcd4058802a8003 0x2400c81590636 0x37407680ad06c6 0xd341b68149029a) (w 0x3fc19a402b800a 0x141a6836302b2 0x174004402b8056 0xae0158005069a))))))))) (q (q (q (q (q (w 0xaa01cc03b030d 0x40c015403d8416 0x3d400780e88057 0x5409e40418166) (w 0xe640094015803e 0x6c0378213042a 0x9405480ab014e 0x7e00280288037)) (q (w 0xe5c1f28021004d 0x24011831f000e 0x42409d4021800a 0xaac0604025805a) (w 0xd3c01a822904b6 0x9e0038011000a 0x8c0028013063d 0x8ac01282828027))) (q (q (w 0x4c05b8009007e 0xe5c0118005063e 0x5d41d24025800e 0x35c111808f0366) (w 0xc416c801f0172 0x61c01c80e1018a 0x294008808b0036 0x8c18f80b10146)) (q (w 0xe5c00480410596 0x6e0028025000e 0x6fc141800d0681 0xf401f80b90466) (w 0x8ac09a800101be 0x9405880090036 0x1418f8007072e 0xcc00f400d8046)))) (q (q (q (w 0x11401a80b901ae 0x2409080310076 0x8c18f80250162 0x141a78007072e) (w 0xa6002801b868e 0xb641a780170021 0x7c010807b000a 0xd1c01481250266)) (q (w 0x1418f8025001a 0x2c4015400d8046 0x8c002831f004a 0x5e00383970012) (w 0x5d415b82850039 0xd1c00a8223006e 0x5c01f82cb004e 0x35c074800b001e))) (q (q (w 0x4cc00080c3018e 0x9405880090022 0xc7c00f8007072e 0x92000c023000a) (w 0x8c002831f0256 0x3400280010036 0x40958012800f 0xc7c01280070376)) (q (w 0x3fc000c023000a 0x2002c00904ea 0x1e4003c00900ba 0x2e004803f0012) (w 0x24000803f0761 0x3fc003814c801b 0x38c006400f8002 0x522005c00b001e))))) (w 0x1c0008019005e 0x140068115017e 0x2401180030016 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872410 : (runProg 5 (evenMask 217) (s1872410,get4 s1872410 0) p1872410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  intro h31 h48 h55 h59 h61 h67 h73 h95 h97 h112 h125 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R u48 Z781 48),Z3682,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1274,(R Z3977 u120 120),Z1274,Z1274⟩,Z1789⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z2643 u119 119),(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u18 (R Z900 u2 2) 18),Z3786,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z4035 u96 96),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u98 Z1936 98)⟩,⟨⟨(R u73 Z551 73),(R (R Z2935 u59 59) u61 61),(R u73 Z551 73),(R u73 Z551 73)⟩,⟨(R u82 Z1000 82),Z3863,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1478,Z4055,Z1478,Z1478⟩,(R u73 Z2103 73)⟩,⟨⟨Z660,Z3317,Z660,Z660⟩,⟨Z1161,Z3940,Z1161,Z1161⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z4075 u96 96) u120 120),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,(R u48 Z2240 48)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z2499,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z789,Z3719,Z789,Z789⟩,⟨(R u82 Z1316 82),Z3985,(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u98 Z1828 98)⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z2652,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨(R u82 Z912 82),Z3826,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1401,Z4040,Z1401,Z1401⟩,(R (R Z2009 u111 111) u119 119)⟩,⟨⟨Z610,(R Z2962 u123 123),Z610,Z610⟩,⟨Z1023,Z3901,Z1023,Z1023⟩,⟨(R (R Z1496 u95 95) u125 125),Z4060,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2170⟩,⟨⟨Z724,Z3325,Z724,Z724⟩,⟨(R (R Z1180 u95 95) u119 119),Z3950,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1573 31) 63),Z4114,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩,Z2276⟩⟩,⟨⟨⟨Z335,(R (R Z2539 u81 81) u97 97),Z335,Z335⟩,⟨(R u48 Z795 48),Z3758,(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R u82 Z1329 82),(R Z4019 u96 96),(R u82 Z1329 82),(R u82 Z1329 82)⟩,Z1866⟩,⟨⟨Z512,(R (R Z2726 u55 55) u61 61),Z512,Z512⟩,⟨Z948,Z3831,Z948,Z948⟩,⟨Z1423,Z4045,Z1423,Z1423⟩,(R u48 Z2020 48)⟩,⟨⟨Z622,Z2969,Z622,Z622⟩,⟨Z1064,(R Z3916 u124 124),Z1064,Z1064⟩,⟨Z1534,(R Z4065 u96 96),Z1534,Z1534⟩,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨(R Z771 u95 95),Z3446,(R Z771 u95 95),(R Z771 u95 95)⟩,⟨Z1202,Z3965,Z1202,Z1202⟩,(R u98 Z1735 98),(R (R Z2302 u47 47) u61 61)⟩⟩,⟨⟨⟨Z353,(R (R Z2619 u55 55) u59 59),Z353,Z353⟩,⟨Z805,Z3762,Z805,Z805⟩,⟨Z1375,(R Z4030 u120 120),Z1375,Z1375⟩,(R (R Z1903 u69 69) u97 97)⟩,⟨⟨(R u73 Z542 73),(R u126 Z2788 126),(R u73 Z542 73),(R u73 Z542 73)⟩,⟨(R (R Z966 u67 67) u81 81),Z3854,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z4050 u96 96),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2044⟩,⟨⟨Z647,(R (R Z3094 u59 59) u64 64),Z647,Z647⟩,⟨(R u18 Z1095 18),Z3924,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z4071 u96 96),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,(R u48 Z2229 48)⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z3620,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1256 u9 9),Z3971,(R Z1256 u9 9),(R Z1256 u9 9)⟩,Z1752,(R u48 Z2330 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z783,Z3683,Z783,Z783⟩,⟨(R u73 Z1277 73),Z3978,(R u73 Z1277 73),(R u73 Z1277 73)⟩,(R (R Z1794 u67 67) u97 97)⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z2645 u119 119) u123 123),(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨(R u82 Z906 82),Z3801,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z4036,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R (R Z1982 u47 47) u55 55)⟩,⟨⟨(R u73 Z554 73),(R (R Z2938 u59 59) u61 61),(R u73 Z554 73),(R u73 Z554 73)⟩,⟨(R u82 Z1007 82),Z3866,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1490,Z4057,Z1490,Z1490⟩,(R u73 Z2106 73)⟩,⟨⟨(R u73 Z663 73),Z3318,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨Z1167,Z3944,Z1167,Z1167⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z4076 u96 96),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,(R u48 Z2242 48)⟩⟩,⟨⟨⟨Z300,Z2525,Z300,Z300⟩,⟨(R u48 Z792 48),Z3733,(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R u82 Z1319 82),(R Z3987 u96 96),(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u98 Z1829 98)⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z2664,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨(R u82 Z914 82),Z3828,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1404,Z4042,Z1404,Z1404⟩,(R (R Z2010 u111 111) u119 119)⟩,⟨⟨Z614,(R (R Z2964 u123 123) u125 125),Z614,Z614⟩,⟨Z1051,Z3902,Z1051,Z1051⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4061 u120 120),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R Z2191 u47 47) u59 59)⟩,⟨⟨(R Z746 u47 47),Z3335,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z3959 u124 124),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z4122 u124 124),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨⟨Z336,(R u98 (R u82 Z2577 82) 98),Z336,Z336⟩,⟨(R u48 Z796 48),Z3759,(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1344,Z4022,Z1344,Z1344⟩,Z1867⟩,⟨⟨Z521,Z2745,Z521,Z521⟩,⟨Z950,Z3833,Z950,Z950⟩,⟨Z1428,(R Z4046 u120 120),Z1428,Z1428⟩,Z2021⟩,⟨⟨Z628,Z2981,Z628,Z628⟩,⟨(R (R Z1072 u69 69) u81 81),Z3918,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u126 Z1535 126),(R Z4067 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3463,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1211,(R Z3966 u96 96),Z1211,Z1211⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2325 u111 111) u125 125)⟩⟩,⟨⟨⟨Z377,(R (R Z2620 u55 55) u59 59),Z377,Z377⟩,⟨Z808,Z3763,Z808,Z808⟩,⟨(R Z1388 u95 95),Z4031,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u34 Z1911 34)⟩,⟨⟨Z544,(R (R Z2883 u55 55) u64 64),Z544,Z544⟩,⟨(R (R Z967 u67 67) u81 81),Z3858,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1446 u96 96) u124 124),Z4051,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2064⟩,⟨⟨(R u73 Z650 73),(R (R Z3096 u59 59) u64 64),(R u73 Z650 73),(R u73 Z650 73)⟩,⟨(R u82 Z1103 82),(R Z3925 u96 96),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z4072 u96 96),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,(R u48 Z2230 48)⟩,⟨⟨Z777,Z3632,Z777,Z777⟩,⟨Z1262,Z3974,Z1262,Z1262⟩,Z1763,(R u48 Z2333 48)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u48 Z784 48),Z3684,(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u73 Z1280 73),(R Z3979 u124 124),(R u73 Z1280 73),(R u73 Z1280 73)⟩,(R (R Z1795 u67 67) u97 97)⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z2646 u119 119) u123 123),(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨(R u82 Z907 82),Z3803,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1394,Z4038,Z1394,Z1394⟩,(R (R Z1983 u47 47) u55 55)⟩,⟨⟨Z557,(R (R Z2960 u123 123) u125 125),Z557,Z557⟩,⟨(R u82 Z1009 82),Z3875,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1494 u95 95),Z4058,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u73 Z2109 73)⟩,⟨⟨Z671,Z3321,Z671,Z671⟩,⟨(R (R Z1177 u95 95) u119 119),Z3945,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z4077 u96 96) u124 124),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,Z2253⟩⟩,⟨⟨⟨Z307,(R (R Z2537 u81 81) u97 97),Z307,Z307⟩,⟨(R u48 Z793 48),Z3735,(R u48 Z793 48),(R u48 Z793 48)⟩,⟨(R u82 Z1325 82),Z4017,(R u82 Z1325 82),(R u82 Z1325 82)⟩,Z1852⟩,⟨⟨(R u73 Z455 73),(R (R Z2699 u120 120) u124 124),(R u73 Z455 73),(R u73 Z455 73)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z3829,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1407,Z4043,Z1407,Z1407⟩,Z2011⟩,⟨⟨Z615,Z2965,Z615,Z615⟩,⟨Z1053,(R Z3903 u96 96),Z1053,Z1053⟩,⟨(R (R Z1499 u95 95) u125 125),Z4062,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨Z752,Z3399,Z752,Z752⟩,⟨Z1182,Z3963,Z1182,Z1182⟩,⟨(R u34 (R u1 Z1668 1) 34),Z4148,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨⟨Z346,(R u98 (R u82 Z2583 82) 98),Z346,Z346⟩,⟨(R u48 Z797 48),Z3760,(R u48 Z797 48),(R u48 Z797 48)⟩,⟨Z1369,Z4023,Z1369,Z1369⟩,Z1892⟩,⟨⟨(R u73 Z539 73),(R (R Z2748 u119 119) u125 125),(R u73 Z539 73),(R u73 Z539 73)⟩,⟨Z952,Z3835,Z952,Z952⟩,⟨(R (R Z1442 u96 96) u124 124),Z4047,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,(R u48 Z2028 48)⟩,⟨⟨(R Z639 u9 9),(R u126 Z2998 126),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R (R Z1074 u69 69) u81 81),Z3919,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u126 Z1536 126),(R Z4068 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z3495,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1214,Z3969,Z1214,Z1214⟩,Z1746,(R (R Z2328 u111 111) u125 125)⟩⟩,⟨⟨⟨Z378,(R (R Z2641 u119 119) u123 123),Z378,Z378⟩,⟨(R (R Z829 u96 96) u112 112),Z3764,(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z4032 u124 124),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u34 Z1924 34)⟩,⟨⟨Z545,(R (R Z2884 u55 55) u64 64),Z545,Z545⟩,⟨(R u18 Z986 18),Z3860,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1447,Z4053,Z1447,Z1447⟩,Z2065⟩,⟨⟨(R u73 Z656 73),(R u128 (R u126 Z3216 126) 128),(R u73 Z656 73),(R u73 Z656 73)⟩,⟨(R u82 Z1107 82),Z3929,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z4073 u96 96),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,Z2233⟩,⟨⟨Z778,Z3639,Z778,Z778⟩,⟨(R u73 Z1264 73),Z3975,(R u73 Z1264 73),(R u73 Z1264 73)⟩,Z1764,(R u126 Z2361 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z2488,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u48 Z787 48),Z3716,(R u48 Z787 48),(R u48 Z787 48)⟩,⟨(R u18 Z1290 18),Z3983,(R u18 Z1290 18),(R u18 Z1290 18)⟩,(R u98 Z1827 98)⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z2647,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,⟨(R u82 Z909 82),Z3823,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1400,Z4039,Z1400,Z1400⟩,(R (R Z2008 u111 111) u119 119)⟩,⟨⟨Z603,(R (R Z2961 u123 123) u125 125),Z603,Z603⟩,⟨(R u82 Z1011 82),Z3881,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4059,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u98 Z2158 98)⟩,⟨⟨Z713,Z3323,Z713,Z713⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3946 u96 96),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z4112 u124 124),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,Z2258⟩⟩,⟨⟨⟨Z334,(R (R Z2538 u81 81) u97 97),Z334,Z334⟩,⟨Z794,Z3756,Z794,Z794⟩,⟨(R u82 Z1328 82),Z4018,(R u82 Z1328 82),(R u82 Z1328 82)⟩,Z1854⟩,⟨⟨(R Z511 u66 66),(R (R Z2722 u55 55) u61 61),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z917,Z3830,Z917,Z917⟩,⟨Z1413,Z4044,Z1413,Z1413⟩,(R u48 Z2019 48)⟩,⟨⟨Z618,Z2968,Z618,Z618⟩,⟨Z1058,Z3911,Z1058,Z1058⟩,⟨(R u126 Z1533 126),(R Z4063 u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨Z755,Z3445,Z755,Z755⟩,⟨Z1201,Z3964,Z1201,Z1201⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z4156 u124 124),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z2616 u55 55) u59 59),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z804,Z3761,Z804,Z804⟩,⟨Z1370,Z4027,Z1370,Z1370⟩,(R (R Z1901 u69 69) u97 97)⟩,⟨⟨(R u73 Z541 73),(R (R Z2750 u119 119) u125 125),(R u73 Z541 73),(R u73 Z541 73)⟩,⟨Z961,Z3839,Z961,Z961⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z4048 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R u48 Z2031 48)⟩,⟨⟨(R u73 Z645 73),(R (R Z3093 u59 59) u64 64),(R u73 Z645 73),(R u73 Z645 73)⟩,⟨Z1076,Z3923,Z1076,Z1076⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z4069 u96 96),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2223⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z3560,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1235,Z3970,Z1235,Z1235⟩,Z1751,Z2329⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z2642 u119 119) u123 123),(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,⟨(R u18 (R u1 Z838 1) 18),Z3784,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z4034,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u98 Z1932 98)⟩,⟨⟨(R u73 Z550 73),Z2912,(R u73 Z550 73),(R u73 Z550 73)⟩,⟨(R u82 Z998 82),Z3861,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u31 Z1458 31),Z4054,(R u31 Z1458 31),(R u31 Z1458 31)⟩,Z2076⟩,⟨⟨(R u73 Z657 73),(R u128 (R u126 Z3219 126) 128),(R u73 Z657 73),(R u73 Z657 73)⟩,⟨(R u82 Z1115 82),(R Z3938 u124 124),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z4074 u96 96),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,(R u48 Z2235 48)⟩,⟨⟨Z780,Z3680,Z780,Z780⟩,⟨(R u73 Z1273 73),Z3976,(R u73 Z1273 73),(R u73 Z1273 73)⟩,Z1765,(R u126 Z2363 126)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872410 ok1872410)
