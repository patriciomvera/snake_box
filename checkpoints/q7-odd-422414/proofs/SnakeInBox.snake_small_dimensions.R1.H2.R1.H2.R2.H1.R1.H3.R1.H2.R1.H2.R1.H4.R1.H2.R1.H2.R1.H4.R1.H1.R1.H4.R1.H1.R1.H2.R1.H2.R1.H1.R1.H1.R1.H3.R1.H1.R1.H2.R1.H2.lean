import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 97318524477583) (lf 118761685926038) (lf 3441009)) (node (lf 1812127763) (lf 3825655861) (lf 63229100089443) (lf 102266795671606)) (node (lf 14698143899) (lf 5436416071) (lf 133605831098546) (lf 14698143899)) (node (lf 30239724199943) (lf 5436465229) (lf 3440943) (lf 30239724199943))) (node (node (lf 1171597) (lf 32439284441139) (lf 119311374647496) (lf 3539321)) (node (lf 30238650327059) (lf 103916399648923) (lf 127558852821158) (lf 1917034)) (node (lf 8117414157133615890572) (lf 14564270217) (lf 1810621) (lf 8117414157133615890572)) (node (lf 2751782921) (lf 50033618231379) (lf 3178821) (lf 2751782921))) (node (node (lf 112710479126669) (lf 3825639475) (lf 6241869901) (lf 1179664)) (node (lf 48929945346057) (lf 12685107357) (lf 1630361895557480490) (lf 48929945346057)) (node (lf 88521357582479) (lf 15772278987) (lf 3547567) (lf 88521357582479)) (node (lf 1342130966160048171) (lf 1744981) (lf 3359063) (lf 1342130966160048171))) (node (node (lf 11745353871) (lf 31339772796967) (lf 778271) (lf 119857237147676)) (node (lf 32437673631771) (lf 47834058006599) (lf 202317387923504) (lf 32437673631771)) (node (lf 10625473221738958618640) (lf 15906611405) (lf 3522847) (lf 10625473221738958618640)) (node (lf 4094042157) (lf 16443482325) (lf 3490145) (lf 4094042157)))) (node (node (node (lf 2617368583) (lf 96768768655502) (lf 5973401685) (lf 3539313)) (node (lf 5570256915) (lf 101717107974297) (lf 133606435250403) (lf 119858981978166)) (node (lf 1286173) (lf 7047094345) (lf 1675403390463148084) (lf 1286173)) (node (lf 10847144912192706764806) (lf 5436465169) (lf 3162419) (lf 10847144912192706764806))) (node (node (lf 1269903) (lf 63225878470707) (lf 51133398212635) (lf 3359103)) (node (lf 47830836371463) (lf 103366643826858) (lf 860263) (lf 126457662455886)) (node (lf 18144022421519) (lf 58829174317131) (lf 25636356158) (lf 18144022421519)) (node (lf 11342766217) (lf 50033618214931) (lf 3342661) (lf 11342766217))) (node (node (lf 43433863553039) (lf 7852204085) (lf 12839352759550854397980) (lf 128652524994576)) (node (lf 119307280507029) (lf 4228341807) (lf 129207784521898) (lf 119307280507029)) (node (lf 87971601793166) (lf 5436448843) (lf 3162383) (lf 87971601793166)) (node (lf 129204361732267) (lf 6241853525) (lf 3490135) (lf 129204361732267))) (node (node (lf 82209907429036952849072140) (lf 11437260579666835947542) (lf 6376054863) (lf 100066161770526)) (node (lf 50031738724379) (lf 47834057990151) (lf 64329148555315) (lf 50031738724379)) (node (lf 88521223381137) (lf 43435743043599) (lf 3195173) (lf 88521223381137)) (node (lf 15906218155) (lf 48934106587159) (lf 3309923) (lf 15906218155)))) (node (node (node (lf 4765048839) (lf 3288719401) (lf 5973401625) (lf 3506547)) (node (lf 116560313417877) (lf 101716906541208) (lf 1892455) (lf 113262180548666)) (node (lf 51131384569883) (lf 7047028745) (lf 206715971502168) (lf 51131384569883)) (node (lf 127005875364007) (lf 663569) (lf 3424567) (lf 127005875364007))) (node (node (lf 1663131) (lf 11289920815357093109778) (lf 12765570287405265141786) (lf 3473791)) (node (lf 118208171548823) (lf 102816283967642) (lf 860201) (lf 118208171548823)) (node (lf 34636696838159) (lf 120410416455883) (lf 3227907) (lf 34636696838159)) (node (lf 15637815465) (lf 120410953392339) (lf 3342667) (lf 15637815465))) (node (node (lf 43433863667727) (lf 12685058227) (lf 121510733389981) (lf 113259898847256)) (node (lf 6789122479188201341064) (lf 4228243487) (lf 1639370194860736556) (lf 6789122479188201341064)) (node (lf 18144022470681) (lf 7315529805) (lf 3490065) (lf 18144022470681)) (node (lf 12550791339) (lf 7852433429) (lf 3440987) (lf 12550791339))) (node (node (lf 114910844690577) (lf 101717107957911) (lf 6241853473) (lf 117658348077086)) (node (lf 50031738707987) (lf 118211393167559) (lf 1666395641519685682) (lf 50031738707987)) (node (lf 160532187676712) (lf 12322848423038629232654) (lf 3326245) (lf 160532187676712)) (node (lf 1433647) (lf 12617996333166656897046) (lf 3424615) (lf 1433647)))) (node (node (node (lf 92919001391241) (lf 97318524493969) (lf 729161) (lf 3375481)) (node (lf 30238650343447) (lf 11584834534455804051498) (lf 1612345298024710182) (lf 1687630)) (node (lf 8117288054694580748428) (lf 13490512009) (lf 2007277) (lf 8117288054694580748428)) (node (lf 126456052433063) (lf 114912791199888) (lf 3391803) (lf 126456052433063))) (node (node (lf 10537279629) (lf 133603213631667) (lf 120960977551514) (lf 85771570872336)) (node (lf 117658348617879) (lf 103916399665309) (lf 59930564976683) (lf 117658348617879)) (node (lf 86441664369572614550765582) (lf 14698520779) (lf 3350935) (lf 86441664369572614550765582)) (node (lf 32438747504683) (lf 119861130461395) (lf 3457359) (lf 32438747504683))) (node (node (lf 11745239183) (lf 12416622741) (lf 995415378645057692) (lf 102265050841116)) (node (lf 7969822190145161576584) (lf 1745097) (lf 7315726385) (lf 7969822190145161576584)) (node (lf 2214846481) (lf 14832738507) (lf 3408159) (lf 2214846481)) (node (lf 1417261) (lf 14295916693) (lf 3375457) (lf 1417261))) (node (node (lf 7674638256168252850316) (lf 101167352135830) (lf 1585318752055656480) (lf 133051511095326)) (node (lf 12550643867) (lf 117661570236615) (lf 134156727894226) (lf 12550643867)) (node (lf 12081004712) (lf 114363102445710) (lf 3244331) (lf 12081004712)) (node (lf 11142112670088899674150) (lf 119311441748119) (lf 3457387) (lf 11142112670088899674150))))) (node (node (node (node (lf 17314234374) (lf 792729753094504590) (lf 118761685827734) (lf 3457393)) (node (lf 3422740499) (lf 3825655849) (lf 194620672491619) (lf 1490998)) (node (lf 120409073901723) (lf 5973286983) (lf 2007157) (lf 120409073901723)) (node (lf 56628540203047) (lf 5436465225) (lf 3457327) (lf 56628540203047))) (node (node (lf 1269901) (lf 63225610018867) (lf 119311240331416) (lf 3187075)) (node (lf 47830836371475) (lf 103916399583387) (lf 127558852591782) (lf 1982578)) (node (lf 1302559) (lf 15638012041) (lf 16443482301) (lf 1302559)) (node (lf 3825606697) (lf 63227757764691) (lf 3195205) (lf 3825606697))) (node (node (lf 1171471) (lf 4094074931) (lf 6241869853) (lf 113259361976336)) (node (lf 84628054252200188107210772) (lf 12685058205) (lf 129758144512202) (lf 84628054252200188107210772)) (node (lf 720663361889681550) (lf 15772377291) (lf 3383707) (lf 720663361889681550)) (node (lf 1342130966965354539) (lf 5973385299) (lf 3408215) (lf 1342130966965354539))) (node (node (lf 13892837519) (lf 31339772796951) (lf 6376087639) (lf 126454307012636)) (node (lf 50029859676187) (lf 56630151028807) (lf 202317119488048) (lf 50029859676187)) (node (lf 88521357631641) (lf 8707854109071898132620) (lf 3178785) (lf 88521357631641)) (node (lf 7315267629) (lf 14832803989) (lf 3514795) (lf 7315267629)))) (node (node (node (lf 4764852231) (lf 96218677297294) (lf 5973401685) (lf 3359091)) (node (lf 99516339658901) (lf 101717107875993) (lf 15705358563) (lf 126456051843126)) (node (lf 33537319477275) (lf 5436416009) (lf 16443662549) (lf 33537319477275)) (node (lf 100617059377319) (lf 5436465169) (lf 3277107) (lf 100617059377319))) (node (node (lf 1400975) (lf 63225610002451) (lf 12765570287955625001034) (lf 3383707)) (node (lf 47832447049751) (lf 103366643826842) (lf 7047274569) (lf 128656685744206)) (node (lf 17044242358287) (lf 58829979639883) (lf 3162371) (lf 17044242358287)) (node (lf 15637749927) (lf 63227757748243) (lf 3162439) (lf 15637749927))) (node (node (lf 25840603750407) (lf 7852236853) (lf 14832853205) (lf 86871619387416)) (node (lf 119307280507017) (lf 4228341791) (lf 1941613) (lf 119307280507017)) (node (lf 87971601760398) (lf 6241755211) (lf 3211535) (lf 87971601760398)) (node (lf 12550774955) (lf 7852466261) (lf 3539287) (lf 12550774955))) (node (node (lf 82209907429036952849072136) (lf 11437260579666835849238) (lf 6376054815) (lf 102265185058846)) (node (lf 32437673615379) (lf 56630687883271) (lf 64329148424243) (lf 32437673615379)) (node (lf 88521290514584) (lf 12322848423588720623686) (lf 3227941) (lf 88521290514584)) (node (lf 12685025453) (lf 48934106488855) (lf 3342691) (lf 12685025453)))) (node (node (node (lf 13745036271623) (lf 3288719377) (lf 5973401673) (lf 3309941)) (node (lf 1237015) (lf 1531963) (lf 1612345848116297798) (lf 119859250413626)) (node (lf 51131384602653) (lf 14027399367) (lf 206715971502136) (lf 51131384602653)) (node (lf 100067236446375) (lf 114912858316945) (lf 3473719) (lf 100067236446375))) (node (node (lf 1663147) (lf 102816619602099) (lf 121510733439131) (lf 3506559)) (node (lf 118209782161559) (lf 1548349) (lf 15638003880) (lf 118209782161559)) (node (lf 86441664234464075638292494) (lf 129206509478091) (lf 3285391) (lf 86441664234464075638292494)) (node (lf 15637881001) (lf 133605092925651) (lf 3359055) (lf 15637881001))) (node (node (lf 9961593097067841052678) (lf 12148170901) (lf 14832853149) (lf 117657945423896)) (node (lf 7969714099905612644488) (lf 630857) (lf 15906726093) (lf 7969714099905612644488)) (node (lf 2214846493) (lf 7315628109) (lf 3522833) (lf 2214846493)) (node (lf 129205167055019) (lf 14564368595) (lf 3490139) (lf 129205167055019))) (node (node (lf 6493974569610265067656) (lf 101717107859607) (lf 6241787937) (lf 119857371365406)) (node (lf 10671595675) (lf 127007486189767) (lf 1666395090623021106) (lf 10671595675)) (node (lf 1417385) (lf 114363102478534) (lf 3162407) (lf 1417385)) (node (lf 26941189316623) (lf 12617996333166656798742) (lf 3457383) (lf 26941189316623)))) (node (node (node (lf 110511187435657) (lf 97318457409704) (lf 729113) (lf 3424633)) (node (lf 47830836387863) (lf 11584834534455804051482) (lf 128108608643271) (lf 1753174)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 2007229) (lf 8117414157133615939732)) (node (lf 1384489) (lf 114912791167120) (lf 3522875) (lf 1384489))) (node (node (lf 13758505101) (lf 102266796671155) (lf 120410617757850) (lf 86871082516496)) (node (lf 117659959230615) (lf 12685107381) (lf 1630362445917470794) (lf 117659959230615)) (node (lf 86441664369572064459407374) (lf 15772262603) (lf 3449251) (lf 86441664369572064459407374)) (node (lf 58827026571307) (lf 133055269994707) (lf 3490127) (lf 58827026571307))) (node (node (lf 13892722831) (lf 12685058197) (lf 778331) (lf 1277980)) (node (lf 7969822190145161560200) (lf 1745101) (lf 7047094321) (lf 7969822190145161560200)) (node (lf 2214830105) (lf 15906480331) (lf 3440927) (lf 2214830105)) (node (lf 3288703019) (lf 14832836821) (lf 3408225) (lf 3288703019))) (node (node (lf 7674638256168252850312) (lf 101167352037526) (lf 1585318752055590944) (lf 100067235512366)) (node (lf 14698127515) (lf 126457663258823) (lf 134156727894194) (lf 14698127515)) (node (lf 1368103) (lf 113813011087502) (lf 3309867) (lf 1368103)) (node (lf 11142112670088899674126) (lf 119311441649815) (lf 3539307) (lf 11142112670088899674126))))) (node (node (node (node (lf 2617319431) (lf 96768768688294) (lf 118211594469526) (lf 3482023)) (node (lf 5570224147) (lf 3825655833) (lf 194621209362531) (lf 113261912113206)) (node (lf 14698373275) (lf 7047028807) (lf 7852679253) (lf 14698373275)) (node (lf 56628540137479) (lf 5436465225) (lf 3506479) (lf 56628540137479))) (node (node (lf 1400973) (lf 63225878454323) (lf 1794139) (lf 3219847)) (node (lf 47832446984211) (lf 102816351084699) (lf 127008761233574) (lf 117661569302606)) (node (lf 18144022454295) (lf 1663051) (lf 134156258083004) (lf 18144022454295)) (node (lf 11879653543) (lf 63228026200147) (lf 3227973) (lf 11879653543))) (node (node (lf 25840603766799) (lf 7852171315) (lf 6241820701) (lf 119856431841296)) (node (lf 84628054252200188107210760) (lf 12684992669) (lf 129758144512170) (lf 84628054252200188107210760)) (node (lf 720663361889681550) (lf 1053962173398221003) (lf 3211529) (lf 720663361889681550)) (node (lf 102816082665643) (lf 6241820755) (lf 3424599) (lf 102816082665643))) (node (node (lf 13892968591) (lf 30239992635415) (lf 6376087631) (lf 128653330300956)) (node (lf 32437539397651) (lf 56630687899719) (lf 1990771) (lf 32437539397651)) (node (lf 88521357631633) (lf 1695823) (lf 3244321) (lf 88521357631633)) (node (lf 11879686315) (lf 9003002018649834406036) (lf 3539297) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 5973401673) (lf 3391859)) (node (lf 117108525703317) (lf 833265998702641304) (lf 16242229475) (lf 128655075131446)) (node (lf 51129505521691) (lf 7047159881) (lf 16443662517) (lf 51129505521691)) (node (lf 127005338443943) (lf 663629) (lf 3309875) (lf 127005338443943))) (node (node (lf 1663119) (lf 11289668611578937106450) (lf 12765570287955625000986) (lf 3408255)) (node (lf 47832446984199) (lf 103366643761306) (lf 7047274537) (lf 119861129461846)) (node (lf 34636696870935) (lf 1486237360290627659) (lf 3187075) (lf 34636696870935)) (node (lf 12416589993) (lf 63228026183699) (lf 3211591) (lf 12416589993))) (node (node (lf 43432789794823) (lf 7852171285) (lf 121510733455517) (lf 100065759117336)) (node (lf 119307280490633) (lf 4228309039) (lf 7315742797) (lf 119307280490633)) (node (lf 87421510402190) (lf 7315497035) (lf 3244303) (lf 87421510402190)) (node (lf 129205167038635) (lf 7852499029) (lf 3359067) (lf 129205167038635))) (node (node (lf 114910844559501) (lf 11437260579116744491030) (lf 6375989279) (lf 1294366)) (node (lf 50029859659795) (lf 12027664488512367419398) (lf 63228563054643) (lf 50029859659795)) (node (lf 88521290514576) (lf 12322848423588720623630) (lf 3260709) (lf 88521290514576)) (node (lf 11879686285) (lf 12617996333166656897094) (lf 3359079) (lf 11879686285)))) (node (node (node (lf 40133852274697) (lf 3288670225) (lf 5973401625) (lf 3342709)) (node (lf 17044108140563) (lf 34638576115755) (lf 1612345848116297766) (lf 126456320278586)) (node (lf 121508719730837) (lf 14564270279) (lf 206715971371064) (lf 121508719730837)) (node (lf 126455515512999) (lf 114912858284177) (lf 3522871) (lf 126455515512999))) (node (node (lf 909820593553129612) (lf 133602945179827) (lf 120960977617098) (lf 3539327)) (node (lf 118209782210711) (lf 33539064504349) (lf 1925227) (lf 118209782210711)) (node (lf 86441664369572614550798358) (lf 13893214411) (lf 3293443) (lf 86441664369572614550798358)) (node (lf 15637749897) (lf 133605361361107) (lf 3408207) (lf 15637749897))) (node (node (lf 9961593105863934074886) (lf 16443154611) (lf 14832803997) (lf 126454038577176)) (node (lf 7969822190145161576596) (lf 178126521466952) (lf 15906726061) (lf 7969822190145161576596)) (node (lf 18144022437905) (lf 7315496973) (lf 3522841) (lf 18144022437905)) (node (lf 15772016811) (lf 14832804051) (lf 3244381) (lf 15772016811))) (node (node (lf 7674566190327676371080) (lf 100617327796375) (lf 5973352481) (lf 126454441230366)) (node (lf 102815008792731) (lf 127008023060679) (lf 134706483585203) (lf 102815008792731)) (node (lf 1482921) (lf 936862535504150670) (lf 3211559) (lf 1482921)) (node (lf 25841409253391) (lf 12617996332616565440534) (lf 3539303) (lf 25841409253391)))) (node (node (node (lf 109962438246537) (lf 97318323159184) (lf 119311441764505) (lf 3449251)) (node (lf 47830433718279) (lf 11584834534455803985946) (lf 127008828350631) (lf 1785946)) (node (lf 8117414157133615939724) (lf 15638077641) (lf 1941725) (lf 8117414157133615939724)) (node (lf 3288670247) (lf 114912656949392) (lf 3350935) (lf 3288670247))) (node (node (lf 13758603405) (lf 133053122248883) (lf 1810525) (lf 100065222246416)) (node (lf 117659959279767) (lf 103916399599773) (lf 1630362445917470762) (lf 117659959279767)) (node (lf 88521357615255) (lf 129207314800843) (lf 3482023) (lf 88521357615255)) (node (lf 58827831894059) (lf 133055538430163) (lf 3539279) (lf 58827831894059))) (node (node (lf 96217938927759) (lf 16443220149) (lf 778327) (lf 113260167282716)) (node (lf 1269787) (lf 14228750536) (lf 202317388120144) (lf 1269787)) (node (lf 2214830097) (lf 14832771277) (lf 3473695) (lf 2214830097)) (node (lf 4094009387) (lf 16443449557) (lf 3440993) (lf 4094009387))) (node (node (lf 7674638256168252833928) (lf 100617260679318) (lf 1585318751787155488) (lf 102266258800686)) (node (lf 120409073885339) (lf 126458200129735) (lf 134156727763122) (lf 120409073885339)) (node (lf 30239724216359) (lf 1712209) (lf 3326251) (lf 30239724216359)) (node (lf 11142112670088899641358) (lf 118211661586583) (lf 3244397) (lf 11142112670088899641358))))) (node (node (node (node (lf 1543626759) (lf 96768768688270) (lf 1777753) (lf 3506545)) (node (lf 3422773267) (lf 11511025036863824265240) (lf 194621209395299) (lf 117659958689846)) (node (lf 981886983952629915) (lf 5973352521) (lf 7852679221) (lf 981886983952629915)) (node (lf 10847144907794660253702) (lf 663631) (lf 3522863) (lf 10847144907794660253702))) (node (node (lf 1663117) (lf 32439284424723) (lf 51133398278171) (lf 3416479)) (node (lf 30238650327047) (lf 846779546229620890) (lf 1908841) (lf 119860592590926)) (node (lf 18144022454287) (lf 50033081294923) (lf 778303) (lf 18144022454287)) (node (lf 12416524455) (lf 63228026216531) (lf 3293509) (lf 12416524455))) (node (node (lf 43432789811215) (lf 4094107701) (lf 6241755165) (lf 126453501706256)) (node (lf 84122774184073) (lf 4228341815) (lf 129758144315562) (lf 84122774184073)) (node (lf 87971601793174) (lf 1679437) (lf 3326221) (lf 87971601793174)) (node (lf 11745468587) (lf 7852433491) (lf 3473751) (lf 11745468587))) (node (node (lf 113811198828687) (lf 11437260579666835947558) (lf 6376087583) (lf 95668115193886)) (node (lf 50029725442067) (lf 56630687948871) (lf 64329148555347) (lf 50029725442067)) (node (lf 88521357598865) (lf 44535523106831) (lf 3178789) (lf 88521357598865)) (node (lf 12684992683) (lf 1761367) (lf 3162467) (lf 12684992683)))) (node (node (node (lf 4764917767) (lf 3288719405) (lf 729175) (lf 3424627)) (node (lf 116560313385109) (lf 101717040857256) (lf 16242262243) (lf 1523770)) (node (lf 51129237069837) (lf 5973286921) (lf 134706416484532) (lf 51129237069837)) (node (lf 127005875314855) (lf 663625) (lf 3359031) (lf 127005875314855))) (node (node (lf 1400987) (lf 11289920813158069854226) (lf 12765570287955624935450) (lf 3441023)) (node (lf 100615985504407) (lf 846779546229620890) (lf 860233) (lf 128658296356966)) (node (lf 34636696870927) (lf 1486246157188956235) (lf 3195139) (lf 34636696870927)) (node (lf 11879653513) (lf 12470512453668838203410) (lf 3342663) (lf 11879653513))) (node (node (lf 43433863536647) (lf 12416622771) (lf 14832853197) (lf 1245208)) (node (lf 119309428072601) (lf 4228309023) (lf 7315742765) (lf 119309428072601)) (node (lf 1318945) (lf 6241787981) (lf 3375377) (lf 1318945)) (node (lf 15772000427) (lf 6241820693) (lf 3391835) (lf 15772000427))) (node (node (lf 114910844559497) (lf 101717107957927) (lf 6241853521) (lf 113260301500446)) (node (lf 50031738740763) (lf 12027736546106405347334) (lf 1666395641519816754) (lf 50031738740763)) (node (lf 88521156264080) (lf 12322848423588720590862) (lf 3309861) (lf 88521156264080)) (node (lf 15906250925) (lf 103366625961301253300994070) (lf 3408231) (lf 15906250925)))) (node (node (node (lf 9740205152083657170950) (lf 97318524526737) (lf 729173) (lf 3252619)) (node (lf 47830433718291) (lf 32439015923739) (lf 1612345848116068390) (lf 128655343566906)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 206715166064696) (lf 6936696433977169445004)) (node (lf 126456052383911) (lf 114912791199944) (lf 3211577) (lf 126456052383911))) (node (node (lf 1207006484530167821) (lf 133603213615283) (lf 120960977617050) (lf 83572547584016)) (node (lf 100066162573463) (lf 33539064438813) (lf 59930565173323) (lf 100066162573463)) (node (lf 86441664369572614550798350) (lf 129207314784459) (lf 3326211) (lf 86441664369572614550798350)) (node (lf 1400875) (lf 133605361377491) (lf 3440975) (lf 1400875))) (node (node (lf 10671497359) (lf 12685090997) (lf 14832738461) (lf 86871887822876)) (node (lf 7969822186296669536392) (lf 1679561) (lf 7315726417) (lf 7969822186296669536392)) (node (lf 2214846489) (lf 14027432139) (lf 3359007) (lf 2214846489)) (node (lf 15772115115) (lf 16443416787) (lf 3318163) (lf 15772115115))) (node (node (lf 7674638247921714299016) (lf 101167352135846) (lf 1585318752055656528) (lf 128653464518686)) (node (lf 120407194837147) (lf 127008023109831) (lf 133605898215603) (lf 120407194837147)) (node (lf 1482925) (lf 114363102478478) (lf 3309863) (lf 1482925)) (node (lf 34637770711055) (lf 119311441748167) (lf 3391851) (lf 34637770711055)))) (node (node (node (lf 109962438312073) (lf 1466419) (lf 119311441666201) (lf 3506553)) (node (lf 47832447000599) (lf 11584834533905444192282) (lf 127558852821190) (lf 1884262)) (node (lf 8117414155484147122316) (lf 15638143177) (lf 1941693) (lf 8117414155484147122316)) (node (lf 3825541159) (lf 1728595) (lf 3547567) (lf 3825541159))) (node (node (lf 95118293082253) (lf 133053390684339) (lf 6241869909) (lf 102264245534736)) (node (lf 1253401) (lf 12685107373) (lf 1630362445917274154) (lf 1253401)) (node (lf 88521357615247) (lf 14698537163) (lf 3514795) (lf 88521357615247)) (node (lf 1342104577880981547) (lf 133055538446547) (lf 3162451) (lf 1342104577880981547))) (node (node (lf 113810124972175) (lf 1499191) (lf 778319) (lf 117658213859356)) (node (lf 17044376608787) (lf 1630279) (lf 202317388120112) (lf 17044376608787)) (node (lf 2214797329) (lf 15906513101) (lf 3490079) (lf 2214797329)) (node (lf 7315234859) (lf 14564368533) (lf 3473761) (lf 7315234859))) (node (node (lf 1812111379) (lf 1515577) (lf 1859683) (lf 1425454)) (node (lf 12550660251) (lf 1646665) (lf 1099011914909499570) (lf 12550660251)) (node (lf 56628540153895) (lf 5436465229) (lf 3359023) (lf 56628540153895)) (node (lf 11142112669538808283150) (lf 118761685926086) (lf 3375473) (lf 11142112669538808283150))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19fa358c3b707fd 0xdaa359c6410426 0x1ade1c386b588be 0xdda35cc31b05b9) (w 0x124a35dc37b0626 0x18ac2f646bd85be 0x155e31585568d7f 0xdda32ac41b0ca9)) (q (w 0x187430d46c18056 0x186c30e86008d87 0x127a362c4e30c03 0x107c16e46c78912) (w 0x15fe315857e8d93 0x186c365c61d0bb9 0x1442366c47d0c37 0x155c2ec46cf8952))) (q (q (w 0x14a2369c1390da3 0x18622a1c5430c52 0x18ac2ec46d58c56 0x176431586288daf) (w 0x1b6e23e86d98a52 0x186236ec3910c75 0x1b8628a86df8a86 0x1264371c53d0be5)) (q (w 0x1b7e36f86ce8dcb 0x12ca36ac6d50b1d 0xedc21a46e78356 0x1bae1ab86b88dd3) (w 0x18ac2ff46ed86f2 0x138c378c6290ddf 0xb72379c4a90a52 0x52237ac393072a)))) (q (q (q (w 0x1aec17e46f78062 0x15042b046f986f6 0x169430b85fc8df7 0x1542268c2d509a2) (w 0x17f630385518bc6 0x7e237ec1d30415 0x1b1436746ff8306 0x1c0611c82a88d8b)) (q (w 0x18d2381c6330a51 0x15862b085290a82 0x11f2382c39506f1 0x19fa383c39102be) (w 0x1bd41b947098592 0x1c36167866c8e17 0x2cc058870f8d06 0x106c34d864f0802))) (q (q (w 0x1ab2388c407081e 0x4da389c45b08ba 0x1bb41bd471581de 0xdec01484388ddb) (w 0x6cc13b4717867e 0x7ea38cc18f0946 0x58c32f471b837a 0x106c35686530886)) (q (w 0x53c23e847b081e 0x159c31185888cbf 0x5322c4c171045e 0x26409c471d816a) (w 0x8ea38fc2cf02ae 0xf4c3754721849e 0x1c8e0c884a08dd7 0x52a392c2c10d1d))))) (q (q (q (q (w 0x19c0a447278162 0x1cae2f185e08e53 0x16ea2dcc6050b71 0x1cb62c285bb8bc6) (w 0x11ea2c8c53b0b21 0x118c339472f8da2 0x1cce163866a8e63 0x17642e6c62b0b99)) (q (w 0x166631385988e6b 0x14a239bc2f706e5 0xcfc34c462f8c5e 0x113c19884388e73) (w 0x1b2620e86c88e77 0x1a6a39ec53d0b05 0x11ac352473f88ba 0x11a433846a58cde))) (q (q (w 0x163a352c6a508da 0x18742e2458f8c56 0xfcc3a1c55b0e83 0x1d1e31585c08e8b) (w 0x1d2627185410c11 0x18c23a5c2cb0cd9 0x160e29485830c0a 0x15042c3474d83fa)) (q (w 0x1d463a085b68e9f 0x9f23a9c1c7040d 0x113c16e47558322 0x1d6620786868eaf) (w 0x157a3adc7470bb1 0x178423d455f8a7e 0x18c0a4453f8a7e 0x1d7e03382068ebb)))) (q (q (q (w 0x15b411885330b15 0x15b62d082d48a67 0x14e60b885390ae1 0x82a2b8c0650415) (w 0xaa4137858b8052 0xfca3b0c1c5055a 0xcfc21c45c18b82 0x1d9603081488ec7)) (q (w 0x1d9e155802f0551 0x15fe0fe857f0bb1 0x8123b4c0630d31 0x1840a6476b83a6) (w 0x19fa3b7c0ff0edb 0x74c2634771859a 0x1dd6033814c8ee7 0x16ca3bbc4890989))) (q (q (w 0x1dee2ec87798c56 0x189c2e7477d86de 0x125a3c0c5c30eff 0x16e42ae47838be2) (w 0x14ee29d87828f0b 0x125c3c1c6e30b8d 0x454048478787e6 0xdca08ac25b07c6)) (q (w 0x19f23c4c379005a 0x19aa33ec6670596 0x19f633e82d10592 0x1ab2398c7310ce1) (w 0x1ab6398846b08ce 0x82a398c1910945 0x744105478b8322 0x1a741d386a28f1b)))))) (q (q (q (q (q (w 0x19b4168867e8f1f 0x1e4e25484968f23 0x18ca3cac2530121 0x158409c46338bc6) (w 0x180e29e86028f2f 0xe7616c82db0739 0x183a300c6010a2d 0xac039460f8c3a)) (q (w 0x18ac3054799804a 0x2c40b181468c17 0x1e7630c85168f37 0xaaa3cfc37d06f1) (w 0x14aa3d0c24f04ae 0xc2b387a38c46 0x1e9e0dd87a582e2 0x18323d4c5050a29))) (q (q (w 0x6f40ff460d8c4e 0x1eb61ef80908f57 0xa3d7c3210039 0x145a295c52d0a56) (w 0x166a296c26b0daa 0x14f42c945418a82 0xbc01884c88a7b 0x166e19e837a8b27)) (q (w 0x1ec6015802d0991 0x1ece1c8821309c5 0x138a2d9c6ef0b65 0x112c3ab46018c02) (w 0x17e23abc4350ddf 0x7ac10345f98c0a 0x694103460583ce 0x14f629e85f28f6b)))) (q (q (q (w 0x17da2f9c1bd097d 0x150414c45f78c4e 0x1ee622f86988f6f 0x10e22dfc6230b7d) (w 0xbc420147bb8202 0x1efe1db843a8f7b 0xdea2f8c61d0be1 0x116c34e461d85ee)) (q (w 0x1f0e230866c8f83 0xdda3e2c3db05b9 0x1ce434e47c780ce 0x8723e4c45b08be) (w 0x1bac20147cb82ee 0xa1413d86828dd7 0x4043e147cd84fe 0x53433647c38f82))) (q (q (w 0x19b23e1c7c308c2 0x1f0c1b284610ed2 0x5ce0b982908f87 0x1a3a3dcc7c30f71) (w 0x114c0b747c38556 0xd7416e8149072a 0x18c1fe83d506ea 0x1f243dd81010162)) (q (w 0x117c34c84610cda 0x1f24080843b0f72 0x1a823dcc4610cda 0x17fa3e4c69f0902) (w 0x754105458f8b1e 0x1cfc3dc87c08f9f 0x1ee6033837a8e7f 0x6522c3c7490b0d))))) (q (q (q (q (w 0x1f0613c8749834e 0x1e8c2d047d184fa 0x1e922d0c2d50006 0x522110c221044e) (w 0x8e413e47a380ae 0x1f5611c82b08fa7 0x11f23ebc31505f1 0xc41bd47d98722)) (q (w 0x1f762f186068fb7 0x10e23efc3b70801 0x13e2227c44f066e 0xcf41b947e187c2) (w 0x101418a84008fc7 0x19ec022863c8fcb 0x14ce29981708fcf 0x1fa609a86d108f1))) (q (q (w 0x1fae21d8359086d 0x12323f6c2390a01 0x189c2ac47ef893a 0x1b6636c84788c4f) (w 0x10ac3f8c77f0c59 0xc9c2d047f38a52 0xc7418984a28feb 0x10dc01884348fef)) (q (w 0x95427a850e8ff3 0x130414b84f289eb 0x1ff618c801e8ff7 0x1ffe1f9875b08f9) (w 0x200607782cb0269 0x16822e7c6270b9d 0x10ba313c3a90742 0x11f2401c32b01c6)))) (q (q (q (w 0x38409a46d18da2 0x1b3428b48058596 0x1012366c4a90836 0x1ed4105480785ee) (w 0xc401483768f6b 0x10b439a84789013 0xccc26984c29017 0x203e02f8378901b)) (q (w 0x13ea2f0c7dd0bc1 0x1b2c23c47dd8472 0x1b4409a45c58b8a 0x1b461c384dc8d97) (w 0x124a3a2c7450269 0x75c3ea48118952 0x205628584f89027 0x11e240bc38308f9))) (q (q (w 0x6940ca48198836 0x14a431985c89037 0x200240ec3f30c67 0x18b429445618ac2) (w 0x170631585c08c5b 0x19ea2d4c5a905a9 0x18c1bd462b859e 0x18a436b84768cf7)) (q (w 0x17262f185c88c53 0x207605582cf1039 0xa7c40fc5410c69 0x53c0a448218a52) (w 0x16562cf85949047 0x209629482690c6a 0x9b2413c09f050a 0xbec1ff48298b2a))))))) (q (q (q (q (q (q (w 0x20b626982dc9057 0x11ea417c40708ed 0x2ac09a48318e6a 0x1bc637885289067) (w 0x14242d385d70c25 0x6b413d483585aa 0x17743a083f0906f 0x20ee0c784a09073)) (q (w 0x11f22d2c5a505a9 0x1b9c252483d829e 0x3bc14f46e7893e 0x20fe077842e853f) (w 0x108a420c0b10845 0x108e1ff84050166 0x13422d3c5a705a9 0x186c288484383c6))) (q (q (w 0x18a631485288c37 0x174a3bec77d08f9 0x41421d45d38bc6 0x207e40f85288bc7) (w 0x130a1f2c08d07c9 0x211e26288458066 0x199a40fc81f0535 0x1b5c2f6462b8c56)) (q (w 0x14a43f8842c8bdb 0x1fc6173836a8daf 0x2112424c2f707fd 0x1252422c7770912) (w 0xb7c1b7484b82f6 0x1c7e230871e909b 0x1f3a400c4671001 0xb3c41947cf80c2)))) (q (q (q (w 0x197e389865e9067 0x1b2a22ec45d0ffd 0x116c40546cb88c2 0x14d629a80028e27) (w 0xa29bc5370005 0x14c4001452f8a5e 0x14c62b381708007 0x5c22b3c56902e1)) (q (w 0x15bc0b845698ad6 0xb562d182d482e3 0x14a22b5c6350a51 0x167c2a945298c62) (w 0x15562cf85548aa7 0x16aa2b7c6230bcd 0x188c2a4459f8c46 0x15ce31185728a93))) (q (q (w 0x159a297c6250a5d 0x189416a45678c4a 0xe30b800285ab 0x16922b4c6170ad1) (w 0x175c29a45a38c2e 0x16962eb85a68a6b 0x15f22a3c59d0a8d 0x167429b457d8b3a)) (q (w 0x13d61eb84f48a6f 0x20722cec46b1065 0xcac3f845a788d6 0x175e3bf85b48b57) (w 0x1f822f3c5350b19 0xf5c280461787aa 0x1e1409b43d789f6 0xb842d0462386e2))))) (q (q (q (q (w 0x1dfc316462585d2 0x18d630184e08c63 0x10023f0c5370bd5 0xe7c21b47f18166) (w 0x1c0c2af81348fff 0x20762eb842a9017 0x20ce17482e10fe9 0x10e23f0c7e10905)) (q (w 0x16bc177484f8206 0x183c2e848518a6e 0x2156195842a90a7 0x18a23f9c32b0fe5) (w 0x2c42004629870e 0x115422b82dc90af 0x142c1d983e490b3 0x52c014814687cb))) (q (q (w 0xb7c1cf83fe90b7 0x217e35b842b10bb 0x100a430c3bd07fd 0x122426148638162) (w 0x145c124850890cb 0x142c1d984f890cf 0x219e433851090d3 0x128a435c0b30805)) (q (w 0x143427d486d85ea 0xd2c1b5486f846a 0x98c1164871869e 0x168c2ea8448845b) (w 0x168e07d84388893 0x137427183531085 0xb7c20145d58952 0xd4c1a584ba90e7)))) (q (q (q (w 0x21de17a83fe90eb 0x35a43cc3430871 0xc5c250487b8f2a 0x20e423c487d894a) (w 0xab4128823c9073 0x4d2440c2b110ff 0x87c134472f8e5e 0x143411b84fa9107)) (q (w 0x221e07c82ac910b 0xb9c1f6488983ae 0xb6417a88609117 0x223e11c8276911b) (w 0xdb2448c2bf02f1 0x113416e48938f0a 0x15e40e0444d88a2 0x14fc38144518ad2))) (q (q (w 0x12822bcc3870a7f 0x93c11f48958326 0x213244bc27d04f6 0x21360a684030086) (w 0x22661d580a307e9 0x1ae61ed835d0d71 0x30603580c10271 0x36244dc4a7093d)) (q (w 0x1cd4217489d8032 0xe9c445489f88f2 0x173442f46338c66 0xd7416e45cd8ef2) (w 0x222e11c82aa90bf 0x13e2450c1030559 0xbdc24f48a38772 0xb7c2408492914b)))))) (q (q (q (q (q (w 0x22a602d837a914f 0x22ae39b802d06f1 0x3cc0a448ad85ee 0x97612e82aa915f) (w 0xbba458c5e109c1 0x3e1f883ed001e 0x1b9a177c3410c39 0xc7437348b3863e)) (q (w 0x22d617b88a5115a 0x116216ac2d50b59 0x5fc24a45ad85b2 0x2ac09c417f895a) (w 0x22e61928376916f 0x128a45dc3590f89 0x1bec40048bd894e 0x16c1a08376917f))) (q (q (w 0xb5c16d84209183 0x230e37b837a8843 0xdea462c2510475 0x169430948c7864a) (w 0x13742f0847c9193 0x23361e983bc9197 0x1752467c34106f5 0x22cc24f48d18832)) (q (w 0x186e30d847c9167 0xde2308c5c90c21 0xd7c16e48d380b6 0x1f642f084e291ab) (w 0xcfc35d45e18722 0x23661d383f091af 0xfb246dc6c910c5 0x1e041fa48dd874e)))) (q (q (q (w 0x20742d547818856 0x150414e48df8656 0x1b1625486c491c3 0x238e0bd847f0929) (w 0x10b2472c05f0295 0x122437348e781d2 0x23ae038816e91d3 0x1322457c057115d)) (q (w 0x75c15848ed8912 0x23c6076853491df 0xab4479c2510561 0x23de07e82ac91eb) (w 0x13e2389c4430e25 0xab21eec3dd07a6 0x12241ee48f983a6 0x23ee032837a87bb))) (q (q (w 0x82a47ec3d30771 0x1fba47fc7b5032e 0x63425047ef89ca 0x240e03383789203) (w 0x1cd623c87350855 0x1ff2464c8c910cd 0x1ff603a8079035e 0x4da482c18d0409)) (q (w 0xb72483c0e308ce 0x242e39d890985e6 0x10da486c15d0cad 0x17c424a490f8dde) (w 0x161e2c381fc9223 0x10142008315121d 0x82c13a82b0921f 0x24560e882ac9227))))) (q (q (q (q (w 0x10ec21c83d510bd 0x8ea48bc31310bf 0x246628084f904aa 0x82a48dc02f11fd) (w 0x1bac1bc491d805e 0x247e08081488dd7 0x1014200831505f5 0x248e1db85009243)) (q (w 0xedc27c82550a01 0x95411d850084ab 0x744440423b876e 0x2496030871c84ab) (w 0x532493c19104f5 0x18c46149298062 0x12940d581929187 0xbdc252449f893e))) (q (q (w 0xdec48b83769257 0x24b617b849e922f 0x9e2497c39f09e5 0x6540ba81a7047e) (w 0x84c31f4931912e 0x24d611484f09267 0x13c216ac2d505d9 0x1d3c0fc49378c1a)) (q (w 0x24ee11482669273 0xbdc30e86eb100d 0xf4c1fb86ec8dd7 0xc7c18b840287ef) (w 0x24fe17a849e927b 0x100a439c40710e5 0x114c21c494185ea 0x13824a2c0f71287)))) (q (q (q (w 0xcfc48b494786fa 0xeec1ea84389293 0xf541dd45e38bc6 0x14bc2ba81889297) (w 0x253e18a82fc929b 0xd6e262835b0991 0x254602480510c75 0x254433780450c85)) (q (w 0x25561c584e292a7 0x232a3b8c7710d05 0xb3433448cb870e 0x1443cb495785a2) (w 0x256e05583f092b3 0x257633681590c81 0x15aa4afc38706d9 0x14433647b78f6e))) (q (q (w 0x7dc2a149618d32 0x1de435f836f092e 0x20c4217496385ce 0x19a2418c5270886) (w 0xa410347338e66 0x18ae4ab862a92cb 0x1d824abc0ff0559 0xf541de496783d6)) (q (w 0xafc3b044338866 0x1e44144828b02f2 0x1d86387874b0d1e 0x1f0a4b4c0610295) (w 0xa3c163824f04ae 0x9bc14747c38d06 0x1a3a4b5c1a7049e 0x64433f80ff0592)))))))) (q (q (q (q (q (q (q (w 0xb1c07f868e92db 0x1a3a4b6c96d0d06 0x21f417c496f8e12 0x1a7c173869a92e3) (w 0x25d624484a092e7 0x5e416382890d05 0x7240d689778d1e 0x25e6105820903a6)) (q (w 0x25de0e981c912ed 0x2bc0cb896d0f85 0x25ee4bc81a70ec2 0xa3c4bec2570551) (w 0x1a0c163868f12d6 0x25ae4bc81a712ee 0x5e40f78929098d 0x81c4bd896b0512))) (q (q (w 0x1d844bc81a712ee 0x6b40d382049253 0x1d84030892892d7 0x25de15f89569253) (w 0xa2c3478179039a 0x19fc3b882c90512 0x25da494c7611252 0xa2c0bc87610396)) (q (w 0x1afc24a49778512 0x169410a817092f3 0x13041c8834d09c6 0x59c14a8641097a) (w 0x141c1cf896909e6 0x144c3888419082e 0x18342ff86190a2e 0x12542f786bf0bee)))) (q (q (q (w 0x12a4164867f0902 0x103c201869a842b 0xe4424b847d05be 0x187c32086bf0e56) (w 0x53c0b380cf0c32 0x13ec28189690a26 0x122c25482150d46 0x9f40bd81910d3e)) (q (w 0x24a4350827f0a4e 0x5e40ec8761015e 0xb2433f82890516 0x18448e876c819f) (w 0x1d8405780cf04de 0x25dc34782c90cfe 0x5d407f87c2819f 0x856030877083b3))) (q (q (w 0xa563c681a7051d 0xa52164c3d50771 0x1dc43b0821503b2 0x33c34182c70d1e) (w 0x76626a84c4819f 0x181415641c98392 0x93c4be4295838a 0x6b40d382028bdf)) (q (w 0x2d44b687d08c3f 0x1a7420d87128ec3 0x374067864f0cb6 0x52c0a7810101e6) (w 0x644490839f0052 0x1e3605a826f0ec2 0x1e3440488eb12c9 0x3cc01780cf0ec2))))) (q (q (q (q (w 0x9bc05a80290296 0x1d84105896e8ec3 0x1df23b0c029005e 0x24923bec5270712) (w 0x1a0a3b0c96f0ec2 0x1f0e347878d858e 0xdaa3e8c4430cb1 0x1d843e148eb8656)) (q (w 0x93c12b82a68ec3 0x1d82146c61f051a 0x1c7414642a783a2 0x1d8415380ff00c2) (w 0x3fc158428d819e 0xa343b8876104de 0x51c160816e854f 0x9f4150814d00ae))) (q (q (w 0x1dc43b080cf016a 0x1d841538957051a 0xa9e015814c8543 0x1dc415087c3816a) (w 0xa363b080ff051a 0xa86293881d06e1 0xab23b0c1cb0559 0x207607f81490056)) (q (w 0x1a2a2e2c5c511b1 0xb43df468b8902 0xdbc18284e2924b 0x153c2a887790c0e) (w 0xe2c293801500d6 0x3643d680d0802b 0x153e1938626860b 0x1eb607f87650ee1)))) (q (q (q (w 0x24a60e88059040d 0x168a3d6c7ad0e1d 0x1400b45a38686 0xb5c1cd4005861e) (w 0xe1c23d40178732 0xe6e25484de8733 0xdae1f6875106d5 0x8b23a8c2c111ed)) (q (w 0xdb2116c2410106 0x119419587030b76 0x255e195842e91ef 0x1b1a4b6c1bd0979) (w 0x21924bbc31f062a 0x47a4bdc33309a6 0x3a414c86570566 0x19f431688210b32))) (q (q (w 0x75401780250cd6 0xd0426481b703ae 0xed41ec86730d5a 0x12241eb821f0c2e) (w 0xbcc4bd82dd102a 0xee208fc48905ee 0x146427c42f38686 0x131416c82f505e6)) (q (w 0xbe2179c4890066 0xd6c17982dd10d2 0xbce08f84890066 0x2194416848910d1) (w 0xbe608f82f905e6 0x7e44a9820d00ed 0xe241b7451983fe 0x1ab603b863b12a2)))))) (q (q (q (q (q (w 0x6940bc886f1129 0x14642c285bb0d5a 0x75c01286670cfa 0x19bc16f87b103aa) (w 0x13240db886503d2 0xc6418b831305e6 0x5ec17a811f0d4a 0x47e24482f910fa)) (q (w 0x73c24f886f02f1 0x122425281ab03aa 0x127a0e7c11f0d8e 0x1dc31d42f383e2) (w 0x137c26e820d0716 0x19bc23285430bfe 0x1ec41a080270ce6 0x8d411b87330686))) (q (q (w 0xc74191850d09f6 0x129c26a84b302f2 0x47c36384a50356 0x73c26284cb0992) (w 0xcf41bb411f8912 0x12043728528839f 0x135618e84b285f3 0x192a286c41b0ca5)) (q (w 0x1ee434c45198836 0x1436207850c8b0b 0x199e1ff83171055 0x9da33ec02b0409) (w 0x106c32746a5847e 0x1e541ec87108d5b 0x236c207869a8dcb 0x35c00e82d70632)))) (q (q (q (w 0x25a40b381630dca 0x2bc13d82790316 0x25bc06784070d06 0x19b414982c70d5a) (w 0x19f410442c78596 0x47e08f86788cfb 0xe9c46c861109e5 0x6c40d582088c23)) (q (w 0x1b9607f871c8cf3 0x532388c2e708b9 0x684002473381fe 0x686233883e800b) (w 0x236240ac46b12b5 0x1194401482d88c6 0xf9620e83e49007 0x1c522d5c4650b55))) (q (q (w 0x11ac44c446788ce 0x11ae23588b68e2b 0x18ca41fc45f1195 0x118c3c0463388ca) (w 0xdae234836a8f03 0xf9210ac2150e1d 0xb2c23343e588aa 0x119e23188dc8597)) (q (w 0x257a235c2cf08d5 0x117c1cc489988be 0x18a622f86288733 0x237a3f9c4650fe5) (w 0x11a44b148b788d2 0xc2a680549197 0x15361d387128007 0x125246cc43d086d))))) (q (q (q (q (w 0xcf448b48dd8902 0x25462f5848691bf 0x100a4a9c25104f1 0x71c0bc495b85f6) (w 0x176438341c7846a 0x257e01986f88e0f 0x25924b1c15b0cb5 0xa4c4b7897b805e)) (q (w 0x1e1e293878692fb 0x1e1c16f82e70b09 0x644019869f0952 0x184104820702f6) (w 0xb1c04980b50d36 0xa4c4b7874b0f1a 0x11f42f684968b0b 0x1a7c1c384a905ce))) (q (q (w 0x1a6c0a7817b0322 0x149c38e81430412 0x1dd434c878d058e 0xa4c4b7897d0b0a) (w 0x25bc3a580610e96 0x21f425945858526 0xb7c39845ed8942 0xe1c1b74787894e)) (q (w 0x1c461c3871092df 0xa1e2b38597050d 0xbf22cbc4430c89 0xbc1bd86bb0e3a) (w 0x2bc0a342fd8066 0x25fe172862692fb 0x1a740748443113d 0x53c0b2865b067e)))) (q (q (q (w 0x17416385270dee 0xc94384874b0d32 0x1d2c32086990f8e 0xdf41c883870e12) (w 0x83416386c480bb 0x1802362c05d0b0a 0x1742c2820d058e 0x12964b884a48c03)) (q (w 0x10ea37bc3410df1 0x10c244fc48f09ee 0x20f40a549718656 0x12a427186070e56) (w 0x249c13d869f0402 0x8343c682c70a4e 0x1d2c02e87090b0a 0x9f40c8869e8403))) (q (q (w 0xa44300824f0952 0x80413f80cf035a 0x80638485850f1a 0x53c0ad81170cb5) (w 0x1a7c39882df08ba 0x129c254802f004a 0x180412b82590416 0x9fc0d6829104e6)) (q (w 0x24c02e8585058e 0x1c2403080af0c9e 0x1e3410080b50d36 0x123c2f640258e96) (w 0x1d1c3834273838e 0x190439882df07e6 0x149c13982190362 0x193c0498585058e))))))) (q (q (q (q (q (q (w 0x9dc05a869b015e 0x1f3c030820b004a 0x1c243c6874b0402 0xb9c2e085fe804b) (w 0xbf4254869909c6 0x149c10580250d3e 0x1742c2820d058e 0x1a6c38480610126)) (q (w 0x1d2c3c68201016a 0x11fc27f86a2804b 0xfc424a839f09ce 0x138c2ff87470d7e) (w 0x1a7c36284a90a06 0x940bd819104ea 0x83416385270d36 0x24c02e87090b0a))) (q (q (w 0x1d2c3c68201016a 0x17619584c0804b 0x224a100c28d04f1 0x9e2139c1330656) (w 0x17f403542c78166 0x139e119817885fb 0x144a27fc0310559 0x37c29b45138952)) (q (w 0x161607e843881bf 0x12322e0c39f0fe1 0x7443c845fd8f16 0x181e4b587908c03) (w 0x1f12293c5271031 0xc562008405062a 0xaa415880290c09 0x1c1e15d88908d8b)))) (q (q (q (w 0x192a384c7b10df9 0x84c31d474b8166 0x1fc60d885ec8f1b 0x236240cc19104ed) (w 0x63c252483d873e 0x105404f852c9123 0x8a4134452d850a 0x17bc4b5817884d3)) (q (w 0x224e15d82aa8bdf 0x1efa12ec25d0fb9 0x198246cc02f0066 0x194a4c0c0ef01c2) (w 0x1a32329c0ab0132 0x24ea4c1c681037a 0x3bc32b493b804a 0x38c32c465781d2))) (q (q (w 0x193404d8686930b 0x1dfc401409b8ca6 0x7ec396836c8c9b 0x1a1e49c856a8ca7) (w 0x1ac2396c3b7121d 0x1ac218bc317063e 0x199a18fc3130636 0x185c358849b067e)) (q (w 0x1efc18b82dd1176 0xc5e1db84370fd6 0x207a24dc46d0c45 0x7340ec4617804a) (w 0x14f629e849483b3 0x5c2311c22704d9 0x24d2333c19f0492 0xb4433646b1874e))))) (q (q (q (q (w 0x1d40d7821a8fd7 0x8e427e421b80f2 0x22ee173836e903f 0x4720b9c17702e5) (w 0x1cfc2a1490f887a 0x8e428d8766926b 0xd0c26449398fba 0x205e20c8816930f)) (q (w 0x1fc24c4c1910cf9 0x1c8e4c487230322 0x17b23f8c1b11311 0x14e233cc4a10cf2) (w 0x1b124c5c2830502 0xe408b46c583a2 0x263e0218378931b 0x1d9a45cc0431171))) (q (q (w 0x75410349918472 0x14fa4cac7b11327 0x1643a949978886 0x26662fc84bc8ea7) (w 0x266e20b841905a9 0x131a470c8e10ad5 0xf5c1dc43338666 0x5ec10143d78a02)) (q (w 0x267e053852a933b 0x239a4d0c5cf1005 0x15cc29849a38886 0x269639f862c8ae7) (w 0x50a4d3c73f0ad5 0x1cfc30b41438126 0x26ae15b85309353 0x265a4d6c3870d99)))) (q (q (q (w 0x5f41334997804a 0x2844cf49af8506 0x26c62438494933f 0x1eda4d9c41908ed) (w 0x50a3dbc025037a 0x133c4b641438086 0x120c28384ee936b 0x14d24dbc5e902e2)) (q (w 0x26c33849b98096 0x1ec401789169377 0x7bc26349bd8992 0x6f414c49bf83ca) (w 0x270624084f28533 0x20ea4e1c43d0db1 0xc941ba483b8366 0x94412b8276938b))) (q (q (w 0x27261718492938f 0x150a4e5c0510595 0xcac2f949cd804a 0x273e0c586a48be7) (w 0x9ea45cc8b9097d 0xb44df49d18126 0x8c62f3823093a7 0x221a2f3c6d308f9)) (q (w 0x82433f46d383a2 0x834021817b03e6 0x8c60438230910f 0x1e5a4eac0650f69) (w 0x275e336867f12c2 0x190a4ecc0450c71 0x1fa2321c391070e 0x104432747e981c6)))))) (q (q (q (q (q (w 0x71410b820693b7 0x2776142864e838b 0xf9c04d809f0c95 0x2786028813893bf) (w 0x10b2199c4d30665 0x1d321f4c5d307d2 0x12c2d0474d8306 0x241c1d683c30692)) (q (w 0xc1c37d842d085e 0x14fc2b586d90efe 0xc1e07184430c5a 0x202a1d6c9790bb1) (w 0xfa636c870307d2 0x131a3f4c4430fd1 0x12432049798686 0x268448349e38d32))) (q (q (w 0x111c22285a89343 0xfa607783e8888b 0x1682223c18f0d49 0xd2421746a581da) (w 0x1104316853f0efe 0xfe01f811c93cb 0x224e0bc84e71125 0xfa3b0c2bd0ec1)) (q (w 0xc41b1403f858a 0x27a6046811893cf 0x22724d8c56f1361 0x160c0ff489d8516) (w 0xa2411a82c68b07 0x344190885893d7 0xe403a49ed81aa 0x279e4f3811c93df)))) (q (q (q (w 0x26ca30bc2290c2d 0xae40bc49b38706 0x23406a49f1857a 0x8a41d384f293e7) (w 0x27de21f85a893eb 0x1b420cac1a90329 0x196a44dc2df1136 0xe8c2d049f98e4a)) (q (w 0x14dc4f285a88747 0x27ee02581290256 0x25fe1f8897f07e5 0xa7a4fec1530cb5) (w 0x110c32d429f837a 0x200e221880293ff 0xe9c41681250859 0x280e0f281789403))) (q (q (w 0x18e2502c18311b9 0xb1a503c15302b2 0x18ea43dc0b310f6 0x19aa486ca07121a) (w 0x2012348c69100a2 0x6c1cb4a0782a6 0x282603c807306ae 0x193a505c2d910f5)) (q (w 0x106c3284a0d82ae 0x7f4258894c8ca3 0x302258c21309c6 0x2192060c6fb0aa6) (w 0x18fa0f4c8ed03d2 0xe1c3284a0f808a 0x192a328c47908f6 0x18da325c15902be))))) (q (q (q (q (w 0x55e325863b02ae 0xd3c36183cd1191 0x18bc25486df071e 0x1b6a31bc6db0db2) (w 0xd6401a464b870e 0x284e45984029423 0x11432280ef0c7d 0x284a31fc139026a)) (q (w 0xd04454464585ee 0x223419f87369427 0x229445986e709aa 0x5d422344d585ee) (w 0x179e1c385e6888f 0x1322459c2f70805 0x150c3ce4a1583ae 0x1bb250bc4a90f3b))) (q (q (w 0x1f443494a1985ee 0x286e10781708fa3 0xe1c23e88cb0bb1 0x12c600684b09197) (w 0x100406a83d90f29 0x2552163c0b3058e 0x1eca50ec2130de2 0x3ac25847b38952)) (q (w 0xe443cb813703fa 0x157c0ac80450426 0x17fc3a787b30e06 0x1782258c5430ad6) (w 0x20043304a1f8426 0x6c42504a21900a 0x282c17d4a23831e 0x18e61c886389417)))) (q (q (q (w 0x247a3aec0f30eb9 0x4043964a2580ae 0x216e05a885a944f 0x802514c0630299) (w 0x7c43594201816a 0x1d4e10b87528d67 0x1d824efc25f13bd 0x9414d476181f2)) (q (w 0xa76012829c8537 0x22ea38dc0250e35 0x1194475446988d2 0x23ae22d89a29177) (w 0x22ba4d1c461140d 0x8cc12e48af82ca 0x205e22f881684bb 0x1d324a9c25712a5))) (q (q (w 0x94410474d859a 0x1186230872e9043 0x2562397c45b0fd1 0x94470446d88da) (w 0x171622d85c48fd3 0x2802060c1550181 0x118c4bf48e188c6 0xc1e22d830692b3)) (q (w 0x9a222dc48909f1 0xb344d74269804a 0x117e22f89b292ff 0xa62232c46512ad) (w 0x9414f4299804a 0x118e2318610853f 0x11b2308c1530e5d 0x54c183446d85a2))))))))) (q (q (q (q (q (q (q (q (w 0x1cbe1c4836c860f 0x1b924abc02d0bc5 0xe442cb413f827e 0x165e36c86db0c72) (w 0x178610984a90bc1 0x192231cc63111d5 0x1daa4d7c1bd0426 0x6442f6476b8316)) (q (w 0x280603286f69367 0xbb2139c0e304e5 0x5d44e742ed8b5e 0x24ac0d584d48b5f) (w 0x21dc16e41ab914a 0x15d4000818889ab 0x674000c5670b12 0xa740ff81e10486))) (q (q (w 0xa760de871b053e 0x15642ae85990e7a 0x5ec3c9429f81de 0x12438d455985be) (w 0x159e0ac87d88093 0x19b22bac2df1021 0x17843204589941a 0x178633f85998d3e)) (q (w 0x1ec03b803902d5 0x1ee0af864080ef 0x53c03080ff0291 0x1f043e9416b8b12) (w 0x2bc3b747c18472 0x53c05789688edf 0x2cc1f9869a90ef 0x22bc4ff49698126)))) (q (q (q (w 0x24c05a869b0b8a 0x281e02b814c939f 0x1ce42f14a2b8f22 0x273c34d869d0e22) (w 0x17845158093016a 0x1e4407f86a30d3e 0x52402b86408bc3 0x3fc2f0814f02be)) (q (w 0x16622f0c64f0f22 0x17844be814f02ce 0x16663c880ff0cfe 0x58c03181951415) (w 0x100c146885b04f6 0x1a6c32780b30dca 0x1664203840f0836 0x148c21c45998f22))) (q (q (w 0x122c01987dd07ae 0x148e40982ab0562 0x166411c820101fe 0x27242d445998f22) (w 0x92428285390d7e 0x186c26684cf0bb2 0xe1c41f847d0d9a 0x275435086990902)) (q (w 0x9d427387090336 0x12a448a82b1057e 0x212c10545e183a2 0x149c24085d90d7e) (w 0x1a7426484430d42 0x41401480310cb6 0x12a40e885e101f2 0x1f344d686988bc3))))) (q (q (q (q (w 0x224a30dc18b13aa 0x1af2366c2ad057e 0x12042ec84050d7e 0x1a84293869b073e) (w 0x1324221854d0e26 0x414018865b0d3a 0x186c36680dd01f2 0x193c2f084a903a2)) (q (w 0x110c2e2452782d6 0x1be401886cc8b8b 0x178634c806513aa 0x1782293c5270d3d) (w 0x2cc34d871103a2 0xeb22f0c69f0126 0x110c35084790902 0xc432d869d0992))) (q (q (w 0x62c36680f9020a 0x178413d81d102f6 0x1b4a2f0c0cf0d3e 0x1784293461b8582) (w 0x5e22f0c69f0952 0x8cc0c5816d0ea6 0x33c13c827b058e 0x1a6c327876f0166)) (q (w 0x186c203840f0836 0x21dc0a9866c8467 0x196c11985270bc2 0x8ce24686a30c36) (w 0x5e40c5861f111d 0xac415d82bf0052 0x8cc11c81d10e02 0x8ce012868f0b32)))) (q (q (q (w 0xcfc163c64b0d31 0x1a8c2e2869d0bc6 0x8e429145278d36 0x22bc32d85270a47) (w 0x166604980ff016a 0x178601989c30871 0xff4377839506e9 0x16c19f843b0872)) (q (w 0x1afe04989d70d7b 0x11041c7804b0d49 0x1b6c3cb880b0a0a 0x1afc34e86df0db2) (w 0x19fc2548a1f0c82 0x1a9631b866d0126 0x41432d86110d39 0x2e4352861181f2))) (q (q (w 0x19b4049864f0836 0x12a450f86410b32 0x19fc327841b0d3e 0x1a9607f8a068b33) (w 0x206c0ca805b00ed 0x1b6c3e6869906fa 0x287c3208a170c96 0x193c20d869f0952)) (q (w 0x19042cc86a50cfe 0x106c34f84a9143e 0x1a7203bc67f0c9e 0x3e4082865b060e) (w 0x1666160881c832b 0x53c0ad85890cb6 0x1da203bc64f00ee 0x103c3bc869b109a)))))) (q (q (q (q (q (w 0x1ecc50f85ff080e 0x5340b386410722 0x12a407f80af12fa 0x270c08e46a58d3e) (w 0x196c16081690072 0x148c293c5270d7f 0x184604980b30c22 0x141443a838f0b51)) (q (w 0x1b7c36c86db0bee 0x1bdc35084810c5a 0x2a434c853700b6 0x1a6c29388cb0146) (w 0x1a7c2548a1f0c82 0xc1c35f45278d46 0x1b2408a80d68d7f 0x35e19f873b0872))) (q (q (w 0xb1a08ac4c70d41 0x1b34145801901ae 0x1afc34e85e1055a 0x287c32086110a4e) (w 0x1f04351869f0952 0x12a450f86410c22 0x1a7c33f86a50cda 0x18443e086a3032a)) (q (w 0x1a7c2548a1f0c82 0x35e33f86a50cda 0x19fc32086f10f65 0xb040b4898c858f) (w 0xef418383d90cb6 0x149e35181950d3a 0x178636681cb1125 0x6444e816910f5)))) (q (q (q (w 0x149c1d885e10516 0x1f043518195058e 0x103c34d80b30802 0x1a9433680d7080e) (w 0x1a6206bc69f0cfe 0x10f442c86290d76 0xe4019802b023a 0x54c32d82c1055a)) (q (w 0x53c4be866d12ba 0x54c07c865a832b 0x149e07f82c78cda 0x1a6c059889d0bc1) (w 0x6544ae8407081e 0x35c0a7852712fa 0xb7203bc23300ee 0x18da06bc2f10e76))) (q (q (w 0x12a450f8641139e 0x1d8a0cac67f0d3e 0x1b64308c699087a 0x654352c69d1196) (w 0x1a6c33f869f0952 0x8cc05a850d016a 0x1a644b085e6832b 0x19042b0869d0d7a)) (q (w 0x19b4254841b143e 0x24c34f868f0c9e 0x8cc33f81950172 0x1584352419580ee) (w 0x1a7c347866d0952 0x10f441c45e7881e 0x1a9621d8439073e 0x2bc05985e70d35))))) (q (q (q (q (w 0x8cc33f8093032a 0x12a450e419580ee 0x19fc34f87690c82 0x27da2f3c14d00ae) (w 0x11f423c8537071e 0x86a04ac41b012a 0x196c0b48039007e 0x11e41be843d0886)) (q (w 0x7d441046bd88fa 0xb544fd87930106 0x1af420784170832 0x10c02580950c9e) (w 0x17c432082cb1396 0x12c44f285d90abe 0x15842a187030c5e 0x1a3c336869d01de))) (q (q (w 0xfa04ac67f0d3e 0x86c00d84b190b2 0x97c04a46bd80ea 0x1dc0ca82330bce) (w 0x1b643258610812b 0x1a642dd896e8c23 0xb7c06b870312c2 0x1a6c20084030762)) (q (w 0x1afe3088407081e 0x252366c3b71261 0x19fc0ca85e70d7e 0x27a416e40958466) (w 0x1af41ca839310b2 0x17520cac03900b6 0x20bc20145e7887e 0xb8c19585e70126)))) (q (q (q (w 0xdbc44c82df12e6 0x258434c813b070e 0x54c077865b032a 0x19043d185890cda) (w 0x17fc2af85bb0f66 0x1a742a187030bb2 0x53c33f869f0d1e 0x1af603d864e8bcf)) (q (w 0x1afe0a7897d0f46 0x28241c3820d0de5 0x65421c8699005a 0x54c32d84530072) (w 0x1afc2c4895d0cda 0x2542f3814f0d3e 0x1a8204ac0770466 0x1a644608375114e))) (q (q (w 0x1b6c31b864b06fa 0x65631785f10952 0x11bc26e84b70ba9 0x105c2548431085a) (w 0x1b3434e446f8832 0xb7c1cf849308de 0x193c05984030802 0x101c207841b0d36)) (q (w 0x17c43d98641032a 0x1c0c31785ff0ba6 0x1a7c254867f0a86 0x12de06e80310052) (w 0x101c20784010d35 0x2bc0ad864e8bcf 0x3cc0adc14b0cb6 0x149235fc029029e))))))) (q (q (q (q (q (q (w 0x86c0f5801b10b2 0xdf4265807900ea 0x150c2ff86f30736 0x84410782868437) (w 0x1b7c12485030436 0x2fc254825f0f3a 0x150c2ff87b30c82 0x10b210dc69f0cfe)) (q (w 0x103c238869b0b82 0x1c0c2e9821b080e 0x1a740a9865b029e 0x19b40a9865b01f6) (w 0x8c01486bf0b12 0x19b210dc4b701ba 0x86c04a424993fa 0x1aa203bc23300ee))) (q (q (w 0x20b416f86371206 0x192c2e4837d07e6 0xfc204ac7030db6 0x172421e869d0ffe) (w 0x1a6c38186d9012a 0x1c7404980af0a1a 0x1dc1198061029a 0x1a743ff84f2812b)) (q (w 0x18b421e84430c1a 0x1a841c384810a7e 0x62c4ea87090d32 0x1a7c32d81790d46) (w 0xac411c848d043e 0x83433e421b83a2 0xaec15f821a850f 0x86e0e882ad0582)))) (q (q (q (w 0xe3c21f85490ad9 0x1b6c36c87d900aa 0x1562a185d90c96 0xe7c201846f0ae9) (w 0x101c20785e70d36 0x24c00389e500aa 0x1a3c2b082cb01de 0x174c2af85430bfe)) (q (w 0x15631785f10e06 0x11be2018559112d 0x1a6c32780b30e5a 0x1844203840f0836) (w 0x18bc2f880550d3a 0x86c0f8869f0cda 0x12de0ea89868437 0x1dc11980950435))) (q (q (w 0x1a7c0ca8596812b 0x196c31c869c8437 0x2d42f3839f0d1e 0x40410d840f0d36) (w 0xa401880ff01e6 0xe1c40486988437 0x1a74221853f06fa 0x152608280f90cb6)) (q (w 0x17640ca87d90c81 0xedc23741958a86 0x101c20785e70d36 0x1a742f88093032a) (w 0x19b402a862f1016 0x8cc10d85490d3e 0xc406e807703e2 0x13f202ac0950052))))) (q (q (q (q (w 0x27fc34e40958766 0x21dc30d8248832b 0x2634124421b82d6 0x944129814f0f46) (w 0x1e3c1f8446f847e 0x114c21b4549881e 0xfc42a4839f0ab3 0x257423782790126)) (q (w 0x15d634d840f0492 0x11fc23b88750ba9 0xf1c46484f9071a 0x25a41f882e5073e) (w 0x140c20784a90126 0x23f44f9459789ca 0x5e227cc4f91146 0x21bc22985c1807e))) (q (q (w 0x62c24a847f09f2 0x15d42cb827b02f6 0x1d94124895d0b12 0x18642ff85d9029e) (w 0x17dc38185c90a86 0x12a431785f10c5a 0x1b7c2818a1704fe 0x285a2bac69b081e)) (q (w 0x5ec13f849710e6 0x12a4237889704f2 0x5e2237c62f0be2 0xb7c201841f0962) (w 0x53c0bd818b092e 0x1624059824912ba 0x11d414384e28963 0x12c413d827f142e)))) (q (q (q (w 0x15d4059846f13d6 0x150c31785ff0be2 0x25742c4821b0952 0x8cc34f814f0eca) (w 0xb1a10dc05500ee 0x15220b5c16b10ee 0x17642c480930b2e 0x17242a186190bfe)) (q (w 0x1b7c31685f70e06 0x482143c69b081e 0x8fc128825313da 0x9242c4814f04f2) (w 0x9ec47184f884a7 0x9fc281828704a6 0x1a6c2078a170dbe 0x12a41248589029e))) (q (q (w 0x1a62129c62f0be2 0xa1e350869d12e2 0x10141bd84c9073e 0x125c24a82df08fe) (w 0x2cc13f827b02f6 0x267424b446f8b12 0x100c27182df041a 0x11bc50b840708ea)) (q (w 0x174c2f882530166 0x150c381862f0bfe 0x3ec34f85890952 0xbc0b586bf0492) (w 0x37401880230052 0x3543d780d082d7 0x8cc0b5821a84a7 0x87202ac05500ee)))))) (q (q (q (q (q (w 0x6c03a4077937e 0x86e28f84c682d7 0x244a119c16312f9 0x256a237c14d0066) (w 0x11d61de82d907a6 0x270224bc0330d81 0xbe435044b1874e 0x248227cc69f0d46)) (q (w 0xcc2f1447588ea 0xd0c2f145499142 0x178c016846e8aeb 0x33c0d3829088df) (w 0xb7c46d42918f42 0x179e4b986988b2f 0x184601880290df1 0x18e632d815d0c81))) (q (q (w 0x15262a487c31141 0x28a21d1c3ab0745 0x142c04a46a98202 0x178e08285e2812b) (w 0x178a223c83b088d 0x277c4dd46bf867e 0x1b360e882b08d83 0x21e236fc0bb0299)) (q (w 0x74447f46e58202 0x1c263d881488de3 0x34c06c82590121 0x1c464ee86828123) (w 0x19da389c0ef0d39 0x1cb6339866f0fe6 0x1ce639f80ef0859 0x1c44327841b0f39)))) (q (q (q (w 0x544336473b8e7e 0x51a0a8c65b0c9e 0x60c2c1475381e6 0x1ce439645838e7e) (w 0x173639f85cc8e5b 0x19923b1c8550ced 0x1cfc01287f311ce 0x100405a89188ccb)) (q (w 0x18b43bf86648edf 0x2882332c73f004a 0xe7c33b84010126 0x1dfc32b866508ca) (w 0x94381855f0c5a 0x2094341478f8e7e 0x1a823d7c73f0e22 0x10f434e87c18fe6))) (q (q (w 0x1f3602b81448f87 0x1ada3e0c43d0f81 0x16ec1cf83ff05be 0xcac01287030cca) (w 0x1a6434e86a10e7e 0x1a9c475865c8ccb 0x199621e86648cbb 0x115426a839f0f81)) (q (w 0x1a74012869908ae 0x2c43e646658cca 0x943e186988d6f 0x1994245876f073e) (w 0x9243c746658526 0x15e4353476f8d32 0x9421e82490ede 0x1cb22bcc73f0cca))))) (q (q (q (q (w 0x2cc48c46a7804a 0x2462396c39f0802 0x100426a80b30916 0x1cac32886a7073e) (w 0x9431687030efe 0x1d8a3b7c73f0526 0x1dba39cc73f0e72 0x1d8e22a8457087a)) (q (w 0x13541cf86310e71 0x115422b8025087a 0x1cb42c446318e7e 0x94316877f0d4e) (w 0x18c4245873f0526 0x199421e87630d32 0x21122bcc69d0af2 0x21a422c46318a3a))) (q (q (w 0xd86422848906c2 0x16b2332c3990d31 0xe1c34c42d785ae 0x15639f80548b5b) (w 0x138a337c3870cdd 0x12a420b86d11086 0x198c22f83870c52 0x17fc2e988e70cba)) (q (w 0x942a187030bb2 0x11641a3869d0e7e 0xb5c415839f07aa 0x15e425a843d06c2) (w 0x20442cb873a88bf 0x211c23f869f0952 0x15431785f10a3a 0x117c3188457004a)))) (q (q (q (w 0x13422cbc73f0af2 0x138c0d081e3064e 0x17fc2e984170da2 0x1c0c1c386290952) (w 0x1cfc012866d0a86 0x10f42cb86990d3e 0x216431882ff096a 0xbfe34e857908be)) (q (w 0x1a62193c489127d 0x9421e845f8c52 0x18b217fc2ff080e 0x1a8432d866d0c9a) (w 0x18f2268c73f0d32 0x1a0a2a1c6470306 0x1fac4b0869f0b06 0x165e07a879a8af3))) (q (q (w 0xcac3f9885d06e1 0xf6c415462d8e7e 0xbfc347463187aa 0x14a42dc862c85ff) (w 0x196c4d086a08c5b 0x165404988828c9b 0xe7c2b583150a02 0x15ae39f843d0fe6)) (q (w 0x101c20d88570c9d 0x1a843f9839f0c52 0x197634c843d0d3a 0x10f432e84d10d39) (w 0x5341ed884089a3 0x20c42ec80dd0b9a 0x1a6419583870732 0x53c387843d042a)))))))) (q (q (q (q (q (q (q (w 0x196c350869d0f5a 0xf6e17f82d709a2 0x11641ac81d7098d 0x14741b082d70c62) (w 0x135216bc2ff07b6 0x1fcc1cf86d9080e 0xd6639f86990d42 0x1a741ac86d3064d)) (q (w 0x1b4c04989d6864f 0x27741cf8597062a 0x122c350856b0fe6 0xc5639f8699087a) (w 0xe64254847f0759 0x19fc0c1851d108e 0xc9c34f83150c36 0xb0422a8457087a))) (q (q (w 0x1a0c34c869d05fe 0x18b218ac2d710b2 0x222435043278e7e 0x1b4c33f8961064e) (w 0x53c40e8589083e 0x1a7434c8859062a 0xb5c17f82c1087a 0xc543698770862b)) (q (w 0xb5e17f82d70582 0x1d9a18ac73f0dad 0xb5c17f82390a42 0x4d639f813485af) (w 0xfb209cc73f0271 0x1cfc23e42ff8e7e 0xd6639f8478864f 0x4ca09bc73f026d)))) (q (q (q (w 0x1cfc09d41338e7e 0xd8639f842e8277 0x10aa1d6c73f0859 0x1cfc23d43db8e7e) (w 0x10ae39f847687db 0xfd21f9c73f07e5 0x1cfc1f843f58e7e 0x10b639f843087e3)) (q (w 0xdb21f7c73f07dd 0x1cfc1b7436d8e7e 0xdc639f837086df 0x1b62217c73f0f2d) (w 0x1cfc3ec44318e7e 0x116639f880488af 0x209a23bc73f1049 0x1cfc37044798e7e))) (q (q (w 0x11f639f862e88f7 0x14a2268c73f0e05 0x1cfc41044d58e7e 0x15ae39f880a8a53) (w 0x27322e6c73f10e1 0x1cfc007462d8e7e 0x18be39f86da801f 0x14fa17cc73f05f1)) (q (w 0x1cfc329453f8e7e 0x194e39f87b68c63 0x1a1a32ec73f132d 0x1cfc1f446638e7e) (w 0x1a1e39f874c87d3 0x2792353c73f13ad 0x1cfc3f446d78e7e 0x194639f86508db3))))) (q (q (q (q (w 0x185a060c73f0181 0x1cfc31b46178e7e 0x1b6e39f8a168c6f 0x1cba139c73f04e5) (w 0x1cfc51046e18e7e 0x18fe39f863e8e07 0x13e2396c73f0f39 0x1cfc14344f98e7e)) (q (w 0x192e39f864a850f 0x1d12379c73f0de5 0x1cfc2b0472f8e7e 0x1ce639f89e08ac3) (w 0x159a352c73f0d49 0x1cfc39a45678e7e 0x1cee2e483f28e6b 0x1b0604d86c10cd1))) (q (q (w 0x261239fc74307e9 0x4e23a1c1351002 0xe408c4745808e 0x1d8e16f836e8e9b) (w 0x1dbe19581bd0c61 0x6b441d876b091d 0x249c13e817309ce 0x1441b741738322)) (q (w 0xdfc22083ec8f1f 0x1e7608285e08f2f 0x16ba3dbc0e1026d 0x176419345af835a) (w 0x1f0639c83870aae 0x1f0e1e280890b41 0x1fe1e7807f0b41 0x51a1e7c77b07d9)))) (q (q (q (w 0x10aa3ecc0f502ca 0x1f7620784d10e56 0x1fa608c86b901b5 0x269a036c06d0241) (w 0x1ffe09d87f38df6 0x131a402c0ff11dd 0x16c4f7480b86be 0xe407981189037)) (q (w 0x20862698362903b 0x1a6a412c1bd0a51 0x209e04980b50b8a 0x37409f854d0d35) (w 0x1a3c3b4814d0296 0xd9432d8827004a 0x1f644ff47eb8fd6 0xa1c2eb83708fb3))) (q (q (w 0x4b61b2812d0262 0x1dfc1b8812f050d 0xfd42e385c30b72 0x27fa096c365025a) (w 0x4b4336814902ca 0x16e41b880430f02 0xa1c06e832b0b8e 0xb9c1fa85c30efe)) (q (w 0x4be25a8365084a 0x4bc098c3890c81 0xfd42e385b91176 0x103c1b5412f85ce) (w 0x170e173832b0712 0x1a3c2e187d90c81 0xcac096866d004a 0x24c1738425096a)))))) (q (q (q (q (q (w 0x59c4ed45c3825e 0x12d4096866d0296 0x10c0978093084a 0x17443a082ff0542) (w 0xb9c19585c307b6 0x4be2e188b70262 0x2014351821f08c5 0x24c23f84111026)) (q (w 0x1a74057864f0d36 0x2d407f88130aea 0x118e05789da8543 0xab4150851f108d) (w 0x1a72150c0ff03ae 0x1cc44b94575905a 0x86409845c385be 0xdbc19586a10ed6))) (q (q (w 0x1e44012868f06e2 0x27441fa41318e1e 0xe9c09885b70e82 0x1e440c5888f0d46) (w 0x4c6012868f0e1e 0x16de4b987f10b85 0x1bf4350832b0259 0x19b42db81310086)) (q (w 0x1a8c34d83a7084a 0x1c3c3c8818b111e 0x1e42096c0250d1e 0x1804347413193aa) (w 0x1a6409885b7804a 0x12a4271412d825a 0x4144ab820a8263 0x4b434e818b111e)))) (q (q (q (w 0x1c3c2db80250d1e 0x16cc1b7412d8f22 0x132c1c582df09c2 0x12343b986410e62) (w 0xb402c820d0362 0x1bf43b587b10086 0x7444ea86990316 0x1c3c3c880250d1e)) (q (w 0x2241e385a08b67 0x13bc27083550026 0x4cc034806b09e6 0x1bec2a9860d0bfe) (w 0x5542de85b50ef2 0x10e429089148027 0x4c1b6832b0d3a 0xe2c0aa8481002a))) (q (q (w 0xa401686410d3e 0x83410c8a230086 0x62c33682050416 0x1a3c0e889d50d32) (w 0x123c3878791004a 0x2cc32785b30d42 0x9dc13d821f0126 0x62c44786a3025a)) (q (w 0x1c3c3c880250d1e 0x1a3c2f0870e8027 0x1c1c3474015804a 0xe2c139412d804a) (w 0x80c10b8641008e 0x4b4154827509ce 0xa407c865b02a2 0x744387866d002a))))) (q (q (q (q (w 0x24c3c880250d1e 0x4b43ce869c825b 0x1a3c009870f0166 0x1e2c34f412d804a) (w 0xe9c00a812f0052 0x4b434d879d0d3a 0x1a3c0e880130e1e 0x563518791004a)) (q (w 0x9434787070551 0x8144e9820a825b 0x4ce0e8827509ce 0xac401485fd0b25) (w 0x1c3c00a86a10266 0x9434781d10026 0x248434d40158f22 0x10b20aac39f074e))) (q (q (w 0xcac0aa84f310a6 0x1a7426486a10902 0xd9406e81050062 0x87c493848d0d3e) (w 0x7443518015025a 0x4c3c880250d1e 0x4c38785e10e1e 0x4b200ac0250d1e)) (q (w 0x1a3c0e880150472 0x4c3878791004a 0x4be1d3812e802b 0x19410582750259) (w 0x1e44012868f03a2 0x5434c80130e1e 0x4c49380548027 0x152009c70f0f22)))) (q (q (q (w 0x1c3c012868f02e6 0x1f5400980cf0f22 0x1a3c0e8870f0052 0x4b200ac791004a) (w 0x187c387820b04de 0x1a3c0e88013002a 0x4b200ac791004a 0x4c387801504e2)) (q (w 0x1a3c0e880130c0e 0x5e2009c791004a 0x8dc00ac7b5052a 0x9434781d10562) (w 0x4f410a877104aa 0x4c012868f0f5a 0x560e88014819f 0xc441a683d11069))) (q (q (w 0x12f428b8515049a 0x186406180c50982 0x171c3a385550bf2 0x11fc20a83f30b96) (w 0xb7c447827f1076 0x5e42918719031e 0x2bc327809307ce 0x13940a782a10d42)) (q (w 0x1f540f381b70472 0x1a3c00980ff1116 0x222c15d80cf004a 0x33c012868f01fe) (w 0x118c067412d8026 0x178c34e41558026 0xa8435083e7025e 0x4c012868f019e))))))) (q (q (q (q (q (q (w 0x22442f041738d46 0x1a640b9818b8d3e 0x4b4150848f01fe 0x1a3c1f38013019e) (w 0xdf422e4203804a 0xdec1bb824d85be 0x53c04981550406 0x19fa0aac0130282)) (q (w 0xab43da87250fd6 0x9434780ff0bc2 0x5540198141029e 0x4b43518013019e) (w 0x33c057864f0822 0x4bc0c542038026 0x3fc1f382030d32 0x4b424786a30d42))) (q (q (w 0x33c012868f0542 0x7dc24c412f8026 0x171c2dc86e306e2 0x179c240841107e6) (w 0x1a6413a84a50d3e 0x11bc19f82b10cfe 0xc94019812f0d3a 0x4b4351848f02aa)) (q (w 0x193c07f809307ce 0x33c15086a1015e 0x4b600980250d1e 0x5cc13a84a50d3d) (w 0xac3ea82b1091e 0x524031802d0ed2 0x1a3c07f82a107ce 0x4b400980cf004a)))) (q (q (q (w 0x254c0f38178819f 0x1f4c3ea888b031e 0x4b41f38956825b 0x33c0098103029a) (w 0x4b602a80250d1e 0xe241f6877b0dc1 0x5340968214825f 0x94347869d0206)) (q (w 0x51a081c0cf0026 0x176421680dd0cbe 0xdb42da87790efe 0x109406783e70026) (w 0x4b61c48103074e 0x1a3c0aac0ff028d 0x193a0b9c013004a 0x196c3fa8233012e))) (q (q (w 0x40c07f8443087e 0x25e00980250d1e 0x14142c6822d09e1 0x943fa85350f52) (w 0x1a0c04b83ac8317 0x20b40c580a50102 0xb8417487470d86 0x197c3be85d90bba)) (q (w 0x4c2078173029e 0xe9c21280cf07ce 0x1dfc09683890206 0x197c00940978c1a) (w 0x554081842507ce 0x1a3c1c480970bb6 0x25e0678013004a 0x62a096c0cf02e5))))) (q (q (q (q (w 0x182c361846705c2 0xd642ec85dd0e8e 0x110c073809d0e6a 0x103c32d85c50a9a) (w 0x53c0b381650c9e 0x4b408183a70026 0x94399868e813b 0x10c073c0cf0026)) (q (w 0x25e04e8641012e 0x25c07f87690299 0x33c00980250d1e 0x27610a80e6812f) (w 0x1f4c13c80ff0521 0x9434780130472 0x53204ec0cf013a 0x27435140cf842a))) (q (q (w 0x216c3d64097812e 0x24541288014813b 0x1a3c04e8141027a 0x4c05a8771004a) (w 0x152073c0970d36 0x9ec09f85e1031e 0x25c34d809d051a 0x39c012868f0026)) (q (w 0x3fc00980e7019e 0x276012868f0026 0x27410086cd0ee1 0x1a3c00980970d36) (w 0x1a3c00980ff004a 0xe9c18a4013804a 0x27639f813a812f 0x33e07780e313f1)))) (q (q (q (w 0x10b2073c3a70859 0x1bec09b41038b9e 0xeb2096c36d0b7a 0xe9c1fa413d874e) (w 0x1c0c3a18692827f 0x13bc307847c8283 0x5ce21e83ec82ab 0x124a0c5c60309a9)) (q (w 0x17241fa41f785ca 0x80e49b89a48403 0xfd210ac0510275 0x8b6216813b06d2) (w 0x128a128c5f909a9 0x82c0d880430ec6 0x73a137c18d120a 0xcc448441cf80be))) (q (q (w 0x9c637a837706f2 0xc9a139c39107d9 0x13b42164277870e 0xa461ce8374851b) (w 0x37a150c5bb09a1 0x37e09b8139014e 0xe9c188c32b0859 0xc5634486850d1a)) (q (w 0x24ca198c73d09a9 0xcc40fe81ff135e 0x19fc3fb817b0562 0x23b4315885f113e) (w 0x18c02d8029093e 0xdec02183730056 0xd36408869e8663 0xd56204840d0b51)))))) (q (q (q (q (q (w 0x16a21e8c2a10b55 0x13421c0c3850702 0x117617383858e76 0x872231c3250991) (w 0x11be33e820b00b2 0x2692249c2750b15 0x94426044998026 0x20140eb887e84a3)) (q (w 0x130641489a6897b 0xeba276c2290a51 0xebe1f983f50786 0xc9a1e1c33d1379) (w 0x114c2c243f58eb6 0x145622985a289e3 0x74c10381a50df9 0x35419087c4840f))) (q (q (w 0x1c403640d181a2 0x2ac39f846a80db 0x148e488847c81ab 0xfc20aac48102a9) (w 0x11f43a08431107a 0x4fe173813e8a9b 0x202a2bac5750d35 0x4c268458586ae)) (q (w 0x257407c874c8b17 0x25722d5c14f0492 0x123a2d9c14f00e6 0x16d6495861d0682) (w 0x15822dbc7f30595 0xe2c1b74561804a 0x69c3d081788b7b 0x48c38687fe8b87)))) (q (q (q (w 0x104404f83f28b8b 0x28040ea878a8823 0x18422e3c067016a 0x20222e5c02f0f16) (w 0xde2038c97b00e2 0x11f22e7c37b06ae 0x202415845d18e82 0xfd41f745d7892e)) (q (w 0x103c28d881f073e 0x24e4245861d0d36 0x5e21f7c9910126 0x208c05c43f58516) (w 0x24e4245861d07de 0xcc1bd82df07ea 0xa8c0f381d70056 0x223c11c85d706fa))) (q (q (w 0x1182151c991138e 0x19b434e865b0886 0x3e407f81050492 0xa8c15883ef81ba) (w 0x24c11c85d706fa 0x175c1be83ee8547 0x1fb21f7c0930472 0xdec37c848b07fa)) (q (w 0x127412e817887eb 0xcc1bd83f5031e 0x1f5440981e70056 0x9764c882a307de) (w 0x79e3ea81e70b85 0xa8e11c851b09f5 0x12740bc86c50e91 0xc4014837b0546))))) (q (q (q (q (w 0x9e40d3825703ce 0x8e44c8825d04fa 0x222a0d3c0130d32 0x8e413c827d03ce) (w 0x1a8c258869c83cf 0x95e350869f0d36 0x1a8434f81550d45 0x97620786ce82ab)) (q (w 0xc9a151c40f06b1 0xed427e43ef881e 0x156412443f58a16 0x2832258c0dd08c3) (w 0xb4439c40bf817e 0x170e0b2881c8a37 0x1eda2ebc2cd0dfd 0xb4431f45db804a))) (q (q (w 0x13e600984f88bbb 0x124a2f1c0250edd 0xa42e542a5854a 0xfa601283e88927) (w 0x522a4c0ff0a91 0xb3c06f401581fe 0x556009815481bf 0xa7a167c0130d4d)) (q (w 0x4c326429f804a 0xc1e16883068b97 0x160a012c0250539 0xb443e0429d859a) (w 0x5603080148b07 0x922fec0130f5d 0xb40a2402581de 0x23541bb4601928a)))) (q (q (q (w 0x140c23d46078d76 0xf6c06e890e8c17 0xd5c1a2461f885a 0x1a640ca85ca868b) (w 0x46c0a845cb8d3a 0x24d42ec462b829e 0x41c01181208c7f 0x41e142847a8047)) (q (w 0x193648081b11209 0x20da188c0ef0621 0x8c315465f834a 0x904118462b829e) (w 0x1a16136826b0463 0x19b434788010d39 0x1a9e00984d10abe 0x1b360a7811d0491))) (q (q (w 0x17ea370c55f026d 0x5b418245fb917e 0x8e011811a860b 0x10ea37cc2e705fd) (w 0x252237fc4391296 0x1322381c0670202 0xbc3e788ff093a 0x5242e388c30062)) (q (w 0x1d722e3c0670296 0x196c4ae870d829e 0xfc2387c64102ba 0x75423747198a1a) (w 0x1cce05a874a88df 0xa0c05680a50f49 0x85c10c81788e6b 0x1cee0ba89290e73)))))))))) (q (q (q (q (w 0x1cec12489f10da5 0x4c6098869e8da7 0x1cee06c825901a5 0x196239fc0290559) (w 0x260434980e30cae 0x195e0de86d881c7 0x188a349c7bf05ad 0xd4425d4623814a)) (q (w 0xbf427147438692 0x1a217ec30d061e 0x15443958273021e 0x1074200430d8722) (w 0x258c327430f8766 0x1a2e345868c8e8f 0x23fa3a4c40f0c5d 0x6f42eb474b80ce))) (q (q (w 0x1d8e00989a68eb7 0x9ac004830b00fd 0x1c7c09a80c50186 0x1d8c37d85550b2a) (w 0x4c1938359069e 0x18fc04c80bf0836 0x1c44341864f0026 0x1fe2dd83708013)) (q (w 0x152205fc4e51101 0x2d40f3884f0a42 0x1782061c71d005a 0x28a40618475031e) (w 0x23da061c0b503ce 0x1a84021869d0716 0x15c32087690026 0x139c145816e818b)))) (q (q (w 0x22841498725057e 0x9f413d8057018a 0x2d40a3871d0186 0xab4016821a8187) (w 0x31605a871d054e 0x1c74062802b0185 0x31608086928187 0x3142f3802b11d9)) (w 0x251431c40c586ca 0xdbc3bc85d907da 0xe2421e8043018a 0xc58c82))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,2877899250978227609606),(2,1188999232510689289),(4,12215058463),(7,846849518089030855946956030024),(9,63),(10,102816418226335),(11,14027440272),(17,544759510679549847462653173908),(18,427444833521999235499864098696168592367630),(31,8117346603139205382289),(36,91277847339953085911261201),(42,1884343),(46,13355924648408021327914),(54,66498631664601462463430801),(56,932341340938920081),(59,1058456974986117264),(61,9663946777),(63,1932087675817869326),(72,65289816399338940839149704),(74,133605092925618),(75,4243165518152533000218),(77,963870386016215063),(78,215426352397781678270938529806),(95,842273197286178931),(96,8782503735888970096005641551355918),(97,968376736504078490),(98,4929207432307052159175476905107535),(103,103909955985435),(104,66800678634040638034854036),(106,26297162157928485549760526),(107,8080642294766793973914),(111,123623216840921568749264910),(113,8043618172539943247899),(115,12765664862997775466522),(129,1292583126337929242),(131,522465939447799833),(138,129755929460842),(143,1058472916629209118),(150,198094285300995596590237564942),(151,3394556734617197617166),(152,202325575204912),(153,71031291808900181231206551),(154,10551816850933027127318),(155,10551816850933027127310),(156,10551816850933027094542),(157,10551816850382935736334),(158,12765664863547799822362),(159,103367400792108542871592982),(160,708167595791297905581151739926),(161,720663361888641039),(168,86871888822305),(170,1089999768120098866),(171,86871620321313),(173,6752228994339719725089),(181,62871558931738411075223692),(184,222104838832168),(185,193528878202912),(191,1612345298024587305),(197,3022910),(202,14631010397),(208,12765561280205473407007),(211,133603213631566),(213,1089998118585032911),(226,842269349196734606),(227,8965941876972687024296),(228,129207784300717),(231,8670956117324985524369),(236,129207784399021),(243,1094477526070411414),(244,1094503917571096749),(251,13208337187768711700553),(256,1932092074401251350),(257,522480784197009458),(259,1058448728514699406),(266,86441110967258649601458198),(272,2176963526717732093958),(278,471007626116393116615566973361070117437462),(280,4206118888923669422086),(281,824246153520562329),(285,8966135553749580988598),(292,10604478497),(294,7711635287520789659670),(296,481939041164967978),(297,55616786528941771532173456),(298,1089973926376104090),(299,111834567592453645356679218),(302,206715971493975),(308,11437499272096421175318),(311,100953829121806994521063503),(312,8523382166934332252302),(313,193520220766225),(315,193519952715808),(323,12766200861180406939674),(326,104576326593708772664172570),(328,7859245331587097821326),(330,842269349196808334),(332,11585037196439035723823),(333,1414163272303001626),(334,463901001343385614),(335,47688366808428672603897123629693132814),(336,2744382),(337,193520221216800),(338,6899906540717217112215),(355,102814941667361),(356,121510666354899),(357,10551947470165694996494),(359,927837191353401366),(362,25995004526041467670028294),(363,1094496220117393614),(374,15052930516600733884422),(375,1058472920455176334),(377,1040455772025569327),(380,4243233078742872473638),(382,26901551294266455890206734),(383,1540279456911474758),(386,455616341948776372432534634632),(387,517963988081041437),(390,129659065185231187910729742),(391,1094492921246458006),(392,104576031409769848825667615),(394,7018293144695921571928420030791706),(395,1094502817254269082),(399,1094495120404390089),(408,601708682639383818907426406574),(409,129206509478058),(418,1053962173599563979),(422,196828017213510),(426,224306345467980),(429,129207784546474),(432,1558296054712582170),(437,26599578134329822517215302),(438,1504246261309063182),(439,1504246261309030414),(448,224306009874511),(450,396364600662540310),(460,193520221151264),(461,202317388111920),(462,14295900304),(465,4243142995755611521030),(470,1558296054712647706),(471,846853145309220564801958363154),(481,129207784661199),(487,184174372323360),(488,32342566113845914806902846),(491,1094498968896454834),(493,1558296054712647754),(494,1094503917571219669),(498,1094492921246490777),(500,3394610784961363705887),(502,193520221159456),(503,193519885615136),(504,1540279456911474710),(505,1540279456911376406),(506,133605361361074),(507,977399330801049742),(520,1540278906014588953),(528,14564376781),(529,7933054830278254051511),(533,193520221225040),(534,1558295504352788506),(535,279240771163570190),(536,50583440965664),(537,133055739748507),(546,224306613780509),(547,8929264587446643253417),(548,3431499767861029175324),(550,121510733349021),(551,129207314784410),(552,3910943956098768789544),(555,193519952330769),(556,10551803340134145040406),(557,1099011915513651410),(558,3800425643785434152982),(559,113255872397374),(560,986403777719517217),(561,129207784259659),(562,12765628834750780792858),(563,12618090910408166268998),(564,12322888959833724805134),(565,10551929453568162258958),(566,355810211233259542),(567,1058442131243597990),(570,8929260079450915717270),(571,279253966913945622),(572,391847256133091353),(573,63777580499000),(574,3440702),(585,963884131993116827),(587,13960339627),(588,416),(589,195616893917576365164294520846),(591,1040455772025569454),(594,1040455773099507878),(600,986403777718525979),(603,129207784661167),(606,8929282580404407361690),(608,279253416822489110),(616,3506238),(618,3473470),(627,842273747646120104),(630,517946396431958042),(632,120410080764061),(634,16443400371),(636,1089999768119722022),(639,111613048217770),(646,14362542169),(649,206715971493944),(650,15772377245),(652,86871619870750),(653,10551893420373096783894),(657,468430992672538662),(659,12550627361),(660,32438948806682),(661,26105495558),(662,3837314614587719729177),(663,26373931014),(664,213308745809960),(665,34456525915544702910005266),(666,27179237382),(667,27447672838),(668,224853617901608),(669,1896072624640409638),(670,1400676665629884454),(671,50582904094752),(672,3547451),(673,8486322008206566809616),(675,3350797),(678,66194370617440249982484502),(679,27506272503543844001349638),(680,3514641),(681,3547409),(683,3383583),(684,120410617389210),(687,3514655),(688,409860003831472150),(691,193519952322577),(692,218256548134952),(693,279240771163602966),(694,213310893555784),(695,3187043),(696,113811198918822),(697,162181455118376),(698,12618554848791562485782),(700,8486430115495793778730),(702,3350827),(703,13023680565607273906190),(705,3246982767184114343958),(706,129206643695786),(707,31435023068281720401084430),(708,10604445729),(709,428),(711,3023159),(712,3449143),(713,15772434587),(714,3547447),(715,968376734893449369),(716,102815075917981),(717,1058466322848465038),(718,10551929453568162258970),(719,3187015),(720,378344154972962822),(721,129207382007965),(722,222656742391880),(723,396364600662482975),(724,224306009833544),(725,990894732963119137),(726,1687633),(727,8929061901823307538601),(729,6493965560761608634401),(730,8929264581400738447502),(731,3357586677029776121870),(732,3481935),(733,3514703),(734,1504245710948802574),(735,3187027),(736,66497561663363848913240209),(737,990879339733221521),(738,247715023680618510),(739,1058459723630903455),(740,3514711),(741,70730204155699231377842190),(742,1504253408134668358),(743,113813212414094),(744,2809918),(745,3514715),(746,111225086578211405045563464),(747,11142297321521979711530),(749,10551803340134145040398),(750,708167595791243854139286085654),(752,102816619495578),(753,264946674421302480245042307086),(755,126458200178759),(758,127008760987814),(759,842274846889312426),(760,3449191),(761,109411771653779054783848495),(763,3416427),(764,3481963),(765,13392746057516965945366),(766,100065759084566),(768,8080394567646874648726),(769,3481969),(770,103915594293390),(771,1067469673812541582),(773,134696080490552),(774,3416435),(775,3449203),(776,126458200187035),(779,517946946456313882),(781,12550791325),(782,1040449725315760270),(783,856711332602670283501880361034),(785,93694961032858202682998803),(786,3210111814629971255314),(787,3357699280217553043462),(788,50583441104958),(789,544759510679549846362738819105),(790,3383355),(791,48383880839200),(792,198094285300995605387404460046),(793,34760417753075723381891134),(794,233653469315120),(795,513466988275154976),(796,10470162465),(799,2891838),(801,13825605713),(802,1040455773166624918),(805,48383813730336),(806,1040455770481967273),(808,1585380328733376544),(809,481918149437308975),(810,126454038577241),(811,481918149437284378),(814,409871550515511325),(815,100617193595030),(817,279249568330498086),(818,193527871668256),(819,1819518574713471015),(823,113260301525022),(828,1040455770481934478),(829,113813011087519),(830,11812593830),(834,6287829246201465172184499453345798),(835,463901001410535438),(837,8634112154473641828406),(840,7600896314764337471503),(841,8966113033551817031834),(850,66196141802109452939427862),(851,981886983951613974),(852,120410416078998),(854,1245273),(856,111829918476942290041921591),(857,9664077871),(858,1504246261309063238),(859,7932820615056996901009),(860,14832836817),(861,113813011112078),(862,10201727009),(863,1089991520709894331),(864,963870386419859479),(865,3449209),(866,102816284008621),(867,1094503917638443206),(868,119311441690777),(869,26599319789814406535397398),(870,8117414156033902870561),(871,206715971493976),(872,202317388120143),(873,842269348190101537),(874,3088695),(875,409869901449396250),(876,32989308600346),(877,56630754918456),(878,86871082934302),(879,7896026206101379940494),(880,15827585656013958889486),(881,3481959),(882,129207382007967),(883,127008761249990),(884,1094495670428688586),(885,1040449725315334286),(886,977397681265098894),(887,14832853192),(888,1035930730847658126),(889,56630218047536),(890,116562259992721),(891,1058472370632253582),(892,12618036865563303231567),(893,3547423),(894,1058448728514674830),(895,1089991520709853338),(896,1094478076094898346),(897,120410416210079),(898,932355637073027214),(899,12685107368),(900,1058470167984726170),(901,954876934013632657),(902,113810125070369),(903,13892714529),(904,12215058489),(905,119850727104539),(906,12618090908207934595091),(907,120960977592518),(908,12618536800306313445398),(909,11142315338119512449038),(912,102266998014131),(913,127008761110703),(915,968361891486441614),(916,932341340871843994),(917,3514721),(918,57180510732344),(919,217903743633626957657296551958),(920,1044962120432017583),(921,968374535332282392),(922,3209990204244281884695),(923,1040449725382910154),(924,98967926202513),(925,7969808679346279465096),(926,3481903),(927,103366643761295),(928,3449175),(929,1630361895557537869),(930,86441110967250403264217105),(931,10470228001),(932,47834125025312),(933,8486434619096563007647),(934,8117288054694580748433),(935,3547439),(936,120409073991837),(937,87971601817750),(938,1040432131183337622),(939,120410617757896),(940,117659958714422),(941,91277847448039477437923375),(942,113810192195741),(943,932341891634380959),(944,12550774941),(945,432),(946,96218006151322),(947,12617998514),(948,10671480910),(950,96217939001494),(953,1062978718233223343),(954,932341340804694166),(955,1094504467595583658),(959,3416411),(961,2941271),(962,2744607),(963,1040432130981437511),(964,13960339654),(965,1040432130981970062),(966,711647909250457630),(967,12322785372643577421855),(969,196819494158374),(970,116560246309013),(971,1585317101915709472),(972,792727553399988360),(973,968361341596418201),(975,113812742193233),(976,102816753819802),(977,87971601793169),(978,234211372563578886),(979,32340684347767820887670790),(981,91277847263391892178780174),(984,15772434575),(985,202317052108817),(986,96218677321870),(988,932356186829086879),(989,120960977551519),(990,972895730905194646),(991,1094495120404332698),(993,3431468238265322266630),(995,936862535503962271),(996,128658296430691),(997,99517681959056),(998,720663361889681553),(999,129204361674911),(1000,981886983817895994),(1002,1094477526070542490),(1003,119311374598343),(1005,113812742299790),(1006,50583374004286),(1007,1094495120471548054),(1008,477437642238214150),(1009,1058466322915647686),(1010,118211594494102),(1011,6715398548333900587023),(1012,4239479217460481894408915371786376),(1015,124807925784691),(1017,2351166),(1018,27506161805062804009533446),(1019,127007620407462),(1020,14765744338),(1021,7505387856700126030729720984199195),(1022,62871485144761566481203340),(1024,10551947470165694996502),(1025,12765628834200219279389),(1027,1040449725517127830),(1028,13960339611),(1030,129207784562893),(1031,936862535235395729),(1032,196819494387782),(1034,12617969311018801094687),(1035,193519348686880),(1036,1040432681274720431),(1037,7674777867757506666632),(1040,8670960620924479029388),(1042,481917599077490714),(1046,12618090910408166268950),(1049,27506272508047443628711954),(1059,15839617250),(1060,1040450275608510671),(1064,3763487111394866905094),(1068,14832697501),(1071,986403230916870298),(1072,8929206035155875692742),(1073,972895730300870809),(1074,1094504467595583690),(1075,13873626945170107465812),(1076,133605831139541),(1077,972895730301067417),(1078,1044962121573015718),(1081,118207567044679),(1082,1630361895557636173),(1086,127008761258150),(1090,133605830910133),(1091,3288653839),(1094,8929264583050610270409),(1098,8560329705972183711912),(1100,183623744045070),(1101,13577844094016214917191),(1102,65288746528717261354746001),(1103,8634098664021563957402),(1106,1044962122311327951),(1108,113813011087505),(1109,1040449725382910150),(1110,127008023118031),(1111,10671595665),(1112,194071050715184),(1113,1040450275608486038),(1114,127008761372879),(1116,109415461452963107158966287),(1117,12322906976431257542726),(1118,127006881923177),(1120,129206576603281),(1121,113812742340767),(1122,103916332564659),(1123,113812742193227),(1124,113643233369846693596069960),(1126,133055538471123),(1127,129206509420686),(1128,111225086578211405381140560),(1129,114363102445713),(1131,120410416423054),(1132,133605361377451),(1134,13208386729564038815782),(1135,1058466322848104590),(1136,7018560508610361091499881717309471),(1138,932333094467453073),(1140,1094503917571080390),(1141,1558295504352665629),(1142,1094503917571096746),(1144,1824007878944710662),(1145,851283146058317978),(1146,102816485294234),(1148,1058449279075868826),(1149,113813011087535),(1151,1035927981598785678),(1153,936862535235526815),(1154,1040428282691272873),(1155,86441553689108172293513230),(1156,1040448076048335047),(1157,8523382166934332694682),(1158,86871888756769),(1162,103366643802266),(1163,986402131404865678),(1164,1094498968359354550),(1165,1035927981598662798),(1166,96218408771726),(1167,120407261962382),(1168,1035946125889749142),(1169,1094498968963571890),(1170,1094495120403939471),(1171,1040432681274695830),(1174,8523413693780991590574),(1175,1666447868322136114),(1176,8929260061856581927062),(1178,3383358),(1181,11437499272096421175334),(1182,128107534688406),(1184,1040450275608436886),(1185,120410080518298),(1186,120410080534685),(1187,202324166148144),(1188,120410416038030),(1190,3763379007409476485126),(1191,126458401571015),(1192,224308023345251),(1194,1657381842778980369),(1196,846782120068758970748452913158),(1198,10604380193),(1199,1035945575932321934),(1200,113260301246479),(1202,96768768688283),(1203,6899915550115629490349),(1205,101716571013289),(1206,13355929156955920621615),(1210,1094503917638443174),(1211,1094503917571219657),(1212,129758144454826),(1213,11812593819),(1215,1396146124410445865),(1217,8633913996085943459883),(1220,127005875372207),(1221,224853953536044),(1223,114363102445583),(1224,133603280773303),(1225,129204428857486),(1226,129207784308911),(1228,1914089222441812010),(1229,3283907797574308388870),(1231,213858702843927),(1233,1288061931101593622),(1235,3539006),(1236,32989308665882),(1237,14314948153214964662301),(1240,117581244339748101895807014),(1241,1040455771018879144),(1242,13355924648405873582125),(1243,1000367381624130189909299658792),(1244,1823983689688825871),(1250,936862535235256395),(1251,103916131229862),(1258,113811198918825),(1260,5756032695184325312527),(1265,113259361722383),(1267,584374197137547170308611612812),(1269,1094492919233421465),(1271,7674566196924947480712),(1274,111829881506892948957519927),(1281,98967926169768),(1282,108203104088588605979025455),(1287,6862837345655286128655),(1288,8154384211972057055372),(1289,129206509420689),(1290,129207784521915),(1292,8523373161384681005198),(1293,1819482840048721960),(1298,120407261962385),(1299,1094495120403980438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9409784530c71 0x10f40218641018a 0x1da4016843900ae 0x180c09840c58202) (w 0x10f41f686b30bbe 0x1f8c1be833d0872 0x5be2d68468825f 0xbfa10dc28902f1)) (q (w 0x176c2ad8741081e 0x35434181a70d1e 0x243433f812f05be 0x10c1b2805b00ca) (w 0x196c24880c50cda 0xb421d839f0a2a 0x16e41a48468825f 0x176c24d855d065e))) (q (q (w 0x14dc2d8824901c2 0x38404e80a30152 0x196c33684250026 0x1a0c12480d4813b) (w 0x179c04e868f0faa 0x10ec1cf812f0d32 0x12d4021802b005a 0x12441f380c50cda)) (q (w 0x1ec204ec0290a2a 0x27604e869f0912 0x27434d80291249 0x1cb41f5826a813b) (w 0x125424385eb1316 0x269c2ca84d50dc6 0x4be2548a04818b 0xbdc13dc34111f5)))) (q (q (q (w 0xf744bb82dc8513 0x193c20d862e8517 0x472153c0130162 0x23e01c808f04b6) (w 0x57e1c4815f0c5d 0x34a12dc18b09c5 0x17241f840d387a6 0xc9e22b86408617)) (q (w 0x1bc2069c3d901a5 0x125c01a432f80ca 0x16c40483350076 0xd2602b87268077) (w 0x13fa1acc1750f95 0xdc63bb88ed0a3e 0x35616f804301a9 0xe2625081b30bd9))) (q (q (w 0x6d619181b50965 0x2462191c0f30f99 0x23ca1e9c49f07fa 0x5648a801503a2) (w 0x28621eec5cf05b9 0x59419143e780c6 0xf7617b83dc8647 0xf5a24bc8490766)) (q (w 0xb04380449b846a 0x84c2bf82728943 0x151629785448a43 0x135421785f91171) (w 0x15ac042842c8a93 0x155626885d301da 0x156e173840f07e5 0xc9421e83cf06d9))))) (q (q (q (q (w 0x10d21e7c43b086e 0x155c19285d902e6 0xf3c06e8137025a 0x5ce0798764825b) (w 0xa1413543cf82c6 0xea4051822c8aff 0xe1c1f5836e845b 0x93c3aa43eb8c96)) (q (w 0x16e6019837a849f 0x6960d881a50945 0x30a0f5c1eb0bdd 0x7ac15440c381fe) (w 0x7ae0c882051032 0x8140d6896709cd 0x9ba273c1d30322 0x24341c587450f0a))) (q (q (w 0x16409982c10c82 0x249c04982a511f2 0x18434c866d09ce 0x64437e80130ae2) (w 0x4ce0e981eb03a6 0x25ac0c880770409 0x1e2c01680591032 0xa842de407783aa)) (q (w 0x8fc0bb846e84df 0x5de03b81910b5e 0x280c0bc81ef0eed 0x25d411a89890362) (w 0x4cc0bb80770322 0x17b203bc67f1312 0x1dc2478191088e 0x4ce33f81d10cfe)))) (q (q (q (w 0x1dc247864d1365 0x19fa099c67f0266 0x1e1c1f9417780ca 0xa964c4867e847f) (w 0x4c253818b12a9 0xb7c137418b8c82 0x4c106818b0e62 0x19040bb86990cfe)) (q (w 0x4c1374177854a 0x1c3c3a4418b85be 0x1a6c32080130722 0x1cc40c5869905ee) (w 0x794320821d0362 0x6440bb82090f16 0x53c12641778cfe 0x10543b287c70f72))) (q (q (w 0x193c30e869b0172 0x62e019802f0126 0x86a126c0470d31 0x245c389421b835a) (w 0x86c40c821f0a52 0x19b405c80470d32 0xbc10481e5036e 0x19040e8868f0066)) (q (w 0x5dc021878b0322 0xda41f940b98cfe 0x134423f85c904a2 0x10540c58699094a) (w 0x24c05c80af0c9e 0x6440db86a10026 0x19fc0bb80430f16 0x71a05cc69b00ee)))))) (q (q (q (q (q (w 0x1e2c09987550cbe 0x2e433f81910412 0x93205cc1770086 0x2d4398866d05ee) (w 0x10c104865f0362 0x11c33641b18322 0x1d540c580b50d32 0x6c40bc823513d6)) (q (w 0x1e2c10481e50172 0x64432081770086 0x172023c1330cfe 0x1a7434c862b0bf6) (w 0xcc46c861d0d26 0x1a3c3c581b7005e 0x2d44c8866d00b2 0x24c4e380770d42))) (q (q (w 0x11fc12c821b0eaa 0x8d440c81910712 0x85c10c81790266 0x8fa03bc0470cfe) (w 0x1054268872d0b92 0x86c32780770d36 0x1d5440c809304fe 0x85c10c8179046a)) (q (w 0x11c099867f0026 0x11e33f81910cfa 0x194a03bc55f0b15 0x196a05cc8250216) (w 0xc943fd410b81d2 0x237426c866282ef 0x22ea0c5c4d50dc6 0x11042b641b18542)))) (q (q (q (w 0xf7c04741c7887e 0x10aa047c0f30b86 0x1a8a0f2c44106fe 0x384507421b9246) (w 0x10bc4ec856b085e 0x16043a08958846b 0x93628086a2847f 0x96615a82250535)) (q (w 0x1492137c1010ec9 0x134214dc4cb0a06 0x6cc06d42a18dc2 0xa8206dc1b50966) (w 0x3b411641b380a2 0xa86419836c845b 0x1302152c0510f1e 0xb34276822903ea))) (q (q (w 0xe263bb86a2859b 0x1a8a1dbc3b70d45 0x13ec3514237846e 0x111e27e86a287bf) (w 0x143a237c4890d45 0x1394247448989ca 0x12ce27b86a2891f 0xef211ec4e50479)) (q (w 0x142c35143bd89ca 0xece1d986a289cf 0xeea1dac3b50d45 0x13941df43bb89ca) (w 0x8e611c86a2877f 0x123227bc7bf0d45 0x1394430448d89ca 0x13f643486a289f7))))) (q (q (q (q (w 0x1a8a280c6c70d45 0x219435143e587ca 0x143e272888c8a17 0x1a8a2d7c8e90d45) (w 0x1394498423b8476 0x95627282548b7b 0x1a8a219c4e50865 0xc5c35145c39232)) (q (w 0xc7e18f86a2862f 0x1a8a2e7c8850d45 0x23b435143d787ae 0x7a60f486a28bdb) (w 0x1a8a0d5c4e50355 0x139427c445b88b6 0x25604a86a289f3 0x1afa23ac4e508e9))) (q (q (w 0xb5c35145ef89ca 0x17e637486a285af 0x1a8a2fdc9910d45 0xcc4351462b92ea) (w 0x12f627284bc8663 0x95a0d3c1a70d45 0x13940aa425789ca 0x79e0f386a282ab)) (q (w 0x1a8a32fc4e51199 0xfd4351467d944e 0x16d627285b487eb 0x1a8a349c4e50dfd) (w 0x1284351437186e2 0x126e24d86a28943 0x1a8a145c28b0d45 0xf4c351409d813a)))) (q (q (q (w 0x125e24b86a287a7 0x1a8a35fc7df0d45 0x1394099430f861e 0x176240805c8267) (w 0x23fa00ac0ff0029 0x2662272c06103aa 0x1382351c4d50902 0x92c10146c78dba)) (q (w 0x269c2a082250532 0x92e25488dc844b 0x1a0214cc0430f3d 0x1a5e34b8695140a) (w 0x1a7c3508a050d05 0x1b8611484768dbb 0x111a374c2291049 0x13409d460b8c16))) (q (q (w 0x3a607480968de3 0x71a2e8c5d11059 0x33403a46ff8a56 0xb6c1f180d08e03) (w 0xf8e10f844681a3 0x1a1a387c043085d 0x42c34e4713808a 0x1c762ec83ec8217)) (q (w 0x19d238fc38d0855 0x1c960bd818310fa 0x1712393c40f0db5 0xc841ff4731859a) (w 0x1ea190c0750ffa 0x162403dc64f115e 0x1844c947458e8e 0x19820bac1750326))))))) (q (q (q (q (q (q (w 0x12e408a419382a6 0x7ec270836d0996 0x13443a785ff0b76 0x1acc00989a7126a) (w 0x15c320838b0cfe 0x1da4030802d0056 0x140c1f141158086 0xf8e46285248717)) (q (w 0x3a0fbc30903ed 0xc260e3859f074e 0x129225cc0f30f35 0x70a033c67900ce) (w 0x84c38941c383be 0x198602d895c894b 0xd940d385ef077d 0x19e637a88d2877f))) (q (q (w 0x24c2c480130e1d 0x10ba387c66d0166 0x1c3c1bd4713808a 0x40e07781028e1f) (w 0x257400987130c81 0x125a3aac0930cda 0x20022dac5b50fee 0x1dfc24c41038206)) (q (w 0x17844ae86a68ecb 0xcfc019803113aa 0x24c38787550cfe 0x1a74081868e8bc3) (w 0x123c0d580548d4f 0x16c1bc86f50766 0x178638783410bc2 0x1a6c23e87410e31)))) (q (q (q (w 0x1c3e1cf80930026 0x25741ba839510bd 0xcfc12480fb0cc2 0xe43ed811886eb) (w 0x9240a7866112ba 0x9c01881188e33 0xee41ec87188eab 0x1a9a164c3750592)) (q (w 0xb241cf8093064a 0xdd62f083bf0cda 0x1a9e33f87f30bb9 0x1c66454801311f6) (w 0x1c623b4c0e30ad5 0xb2404983bf06ea 0x19fa1bac66d0bc2 0x1c2c00988fb046a))) (q (q (w 0x3ec4a14235867e 0x24c1da82350e33 0x17841df866d0592 0x1c5a11ac375067e) (w 0xdd411a83bb07aa 0x80426842358bc2 0xb260b4874c8403 0x1a6c1bac0130401)) (q (w 0xff404982df073e 0x2f411ac235077f 0xecc1fe86788bc3 0x18d42ae47178bc2) (w 0x10c00986610272 0x60c25485868abb 0x4c2ae86690cea 0xdf426586b30086))))) (q (q (q (q (w 0xac1b984c70cfe 0x127a2aec34100ca 0x1572144c28908de 0xff414487170126) (w 0xff446782350bc2 0xe743c442898bc2 0xff414484fb093f 0x19b2144c5e107f2)) (q (w 0x284c14440098012 0x1b1a144c5e107fa 0x1bec30181390f1a 0x24341f685e50bbe) (w 0x131c21e84cb08a6 0xa4015867f0872 0x10c19e801304f6 0x1bd43f1837d0b36))) (q (q (w 0x24c14483b10fc6 0x19d2144c5e107fa 0x19222aec63b0f66 0x11f42f884a50496) (w 0x56438944a58306 0x129434141598c8e 0x24d42ff855d02b2 0x1c2c47d867f125a)) (q (w 0xff411a80930026 0x17841db848f0762 0x82a0acc33f0512 0x40c34044a58b72) (w 0x16e447f41038d12 0x95449681988abb 0x66412487688333 0x16c1bd80310592)))) (q (q (q (w 0x4c05b8789073a 0x123c33682350126 0x13ec1ea83d90512 0x5642f083f907fa) (w 0x53c3aa82488333 0x129603284a48b37 0x5062ee82c90281 0xb243aa80210521)) (q (w 0xb343e840218232 0x38c0c9813b075a 0x5040a786830042 0xa43ed40218026) (w 0x157c2e9802101c7 0x2dc252867f09a2 0x19b41cf80930026 0xff427d83d507b2))) (q (q (w 0x17840cc815907f2 0xcc05f4021846a 0xdec009856b01ba 0x16ac009842f0086) (w 0x13ec1ec83d50042 0xff41fc82350126 0x8633685e102b2 0x11402585430d09)) (q (w 0x4c197867f0fce 0x15ac21785950526 0xac20a0c013134e 0xc7445281938966) (w 0x22ac1bd84970066 0xac0c9892c8333 0x504071819900ca 0x19b41fc80930cf2)))))) (q (q (q (q (q (w 0x17841fe80210766 0x263c21740e3846a 0x19fa0a0c0930026 0x157c02185dd0aba) (w 0x64e00984d1085e 0x1a3c350829704a1 0x15ac4d3859504da 0x5ec08188a508fe)) (q (w 0xf742da8325063a 0xe7c009806511f6 0x1a9c1d986f50326 0x4c07181410dea) (w 0xa240ac83f90126 0xff401083b30cda 0x2572071c2350bc2 0x178401083b30dea))) (q (q (w 0x5ac16e410381c6 0x16c3858335004e 0xecc081895d004f 0x2dc2f083fd0042) (w 0x8611a80e3029e 0x1a6a013c6f5004d 0xee2071c021016a 0x1d2407141039292)) (q (w 0x22bc3a3837d0026 0x40a0a0c021015e 0x5041ce83b90202 0x840318021016a) (w 0xde416f82008207 0x4c071839f0126 0x38e010810300c6 0x40e049871104d5)))) (q (q (q (w 0x1a0c08181830d3d 0x19fa081c47d0b22 0x38c009810311fe 0xa9a081c02100c6) (w 0x8408188ad06fa 0x127a081c70f0066 0xe7c009820105be 0x56610f83de8283)) (q (w 0x24c0a481670281 0xc403183b90d36 0xcfc01081030162 0x40c1df867a8207) (w 0xff446141038042 0x40c0a780e30176 0x53c46140e38042 0x50416f83748283))) (q (q (w 0x2c434d839f0126 0x86081802101c6 0x38e1fd841d0dd9 0xf601e8a110239) (w 0x194c29582b51355 0x604374822901ca 0x27c2bf410382fa 0x5ae150836e8283)) (q (w 0x1a409b810f006d 0x151c26885510abe 0x138426784cd0b52 0xde10982fd0792) (w 0x3404085450009 0x7f409c813700d6 0x1d3c37d85530182 0x115c1f680370c12))))) (q (q (q (q (w 0x16168863f0426 0x8445940378086 0x19340bc40699092 0x11bc0e985cf03b2) (w 0x1a435c873680d7 0x4c3e482508103 0x81c0cb40c1896a 0x23d40bc410f8dfa)) (q (w 0x64e0e98207052a 0xb7c17b85a70d35 0xb741458940832f 0xd6c019850a8333) (w 0x11bc27e819909a6 0x13e027852a8333 0x7661b0837d1389 0x1034076800b10a1))) (q (q (w 0x1744217856b0402 0xafc1564201874e 0xf6c2e685a0846b 0xe9c209840b0fea) (w 0xa4600985228513 0x10c41c1899f038d 0x64a14bc0130c5e 0x11ac2ce804301ba)) (q (w 0xa8649e886c8327 0x162a153c6f51181 0x18ba15fc78f0b76 0xb46009838506ce) (w 0x35646f80d50fc5 0x5160b3805f0289 0x4c26885bb02d5 0xc76009843085fb)))) (q (q (q (w 0x7f204bc013012d 0x4c0fd41fd8026 0x7e600981f883f7 0x4d20ffc01303fd) (w 0x4c09c41358026 0x4de00981368273 0x9aa09dc0130275 0x4c133426b8026)) (q (w 0x9b6009826c84cf 0x11da19ac013085d 0x4c23c435b8026 0xd9e00986ca86c3) (w 0x11ea1bac0131269 0x4c31443838026 0xee6009847c875b 0x15aa1dfc01309a9))) (q (q (w 0x4c31943c98026 0xf76009890687b7 0xbe21efc0130c5d 0x4c29f42f98026) (w 0xfee009852c87db 0x198a205c0130c61 0x4c36b440d8026 0x10c60098636885f)) (q (w 0x1cb222bc0130db5 0x4c32544778026 0x11ee00986f288f3 0x117a23ec0130e5d) (w 0x4c2c3445f8026 0x127e00987dc892f 0x94222ec01308b9 0x4c1e842518026)))))))) (q (q (q (q (q (q (q (w 0x1296009854c87a3 0x80a1c2c0130709 0x4c08342038026 0x12ce0098622820f) (w 0x1482268c0130b6d 0x4c12d44d58026 0x57e009815e84b7 0x4b227ec0130a91)) (q (w 0x4c2aa412d8026 0x31600980c48a43 0x6ca0c5c0130315 0x4c0d841b38026) (w 0xfae00983ea8363 0x8b2291c0130e91 0x4c393422d8026 0x14fe00986e08a5b))) (q (q (w 0x1bc210ac0130429 0x4c07445438026 0x151600986a281d3 0x1eaa2a3c0130c15) (w 0x4c26045498026 0x89600982248983 0x17420a0c0130281 0x4c100454d8026)) (q (w 0xe0c1c5835a8027 0xdc60eb83708403 0x10ea0aec15d0619 0xcfc08086a90042) (w 0x19b40228004861b 0x9c41be86410d42 0xbc19f85ed06ee 0xed407d82490052)))) (q (q (q (w 0xedc249867f061a 0x176a002c3b70c22 0x19b4347865b00ee 0xcfc4a140458492) (w 0x69c02180448717 0xc341c5894906ca 0x11401488d6808b 0xcfc02280050eae)) (q (w 0x11601085bc800b 0xe2e002833f0876 0x41421c808100a9 0x124e002833f0bde) (w 0x1a4c21c80810715 0x2062498005067e 0xbc41bc831b07fd 0x10d21c5c4330dde))) (q (q (w 0xcfc30e838b008a 0x2040148493000a 0xdf41248522808b 0x11434d80fb061a) (w 0x11604088090102 0x12340bd83c309f1 0xb7c017878b0416 0x11403288fb122e)) (q (w 0x246c002c33f000a 0x116032833f0c3a 0x20634786170d05 0x19419f8045122d) (w 0x26c207847c808b 0xd64147866d060a 0x1aec37a890d003a 0x37434d837705be))))) (q (q (q (q (w 0x1408080bd01f6 0x23ec017897b0f6a 0x7619f8065008a 0x34c360840f0709) (w 0x1c4037869b0eae 0xb7c35d801d073a 0x1408080bd06ee 0x19402288fb12f6)) (q (w 0xcfc0328917067e 0x116139863c803b 0x1964a480630cc1 0x10f41b9837d07d9) (w 0x35c032833f0872 0x1be19f843b0762 0x18f43468391006d 0x1b0420786a4806f))) (q (q (w 0x242c4a783190122 0x1405e869b00ca 0xf54037894900c6 0x10e422986ef0876) (w 0x60c26a4071867e 0x246334863b0cea 0xdc02180ab0669 0x5b403883310122)) (q (w 0x10c00e867f08a6 0x1944a4806300b6 0x1bc34980050d36 0xde19f8439087a) (w 0x1c72038c0910cfd 0x354235837d0aae 0xe4410988b08123 0x19fc048863d008a)))) (q (q (q (w 0x17b403884cb0d36 0x10f401b802b098e 0x1a4c21d839f0872 0x16c031806500de) (w 0x1400e89490086 0x112c2fc4037867e 0x131c37b848d0c0e 0xa4017833f0786)) (q (w 0x8ec3084045806e 0xdc08280450916 0x13341964065800a 0x14dc4b682510b62) (w 0x1a2c34689830d02 0x12642fb80ab0146 0x1c6002868280df 0x14dc25582ed05f1))) (q (q (w 0x1ba434a86970306 0x1bc03880a10d42 0x157c2f88137000e 0x1942c583b90792) (w 0x19fc06e842506ca 0xdc0828045003a 0x1c1d74065800a 0x14c411085bf05d6)) (q (w 0x7842e482110d36 0x103411d8243044e 0x14a432b858b053a 0x19ac0de81830dd2) (w 0x109433486770cea 0x3ec124406f8916 0x114037806500e3 0xdc06e81050202)))))) (q (q (q (q (q (w 0x116002801d0cfe 0x9b2032c1530cb1 0xb34032406f8456 0x3ec08280dd0b8a) (w 0x1a0c055801d0cfe 0xcfc022861d0d36 0x19600280370052 0xf840688721088d)) (q (w 0x54413883b50ff2 0x2f408280fb121a 0x40400280290c3a 0x11401b833f029e) (w 0x11fc49787568123 0xee433b860f0786 0x19433586e90452 0x7433f86830122))) (q (q (w 0x1aec080810501ba 0x1401b8029067e 0xddc34d837d0a46 0xdc01480450c3a) (w 0xedc21b4005867e 0x115c4398792803b 0x162c275830a806f 0xa1404f810706b6)) (q (w 0x196375869a808b 0x1b2048c46f0b85 0x1b612487390586 0x151204dc3870259) (w 0x11c404b409f8316 0x3460948127105a 0x162a069c0bd01b1 0x25e203fc2e700fe)))) (q (q (q (w 0x356372851d03aa 0x71a06bc24f124d 0xd2c1f64107871e 0x162c2dd837f06da) (w 0x1a74077868e824f 0x2c18186fe82a3 0x3b421486b506da 0xa5c20b856c82a7)) (q (w 0x264236418b933e 0x93e04682dc844f 0x94639886910b89 0x60c01b809304d5) (w 0x1bac0718068806f 0xb3617a82dc81c7 0x82410581ad1405 0xbb638c82488413))) (q (q (w 0x14411487250981 0x24c059840b0d06 0x6b433f80d9037a 0x1cc1be820d0e72) (w 0xb740bc801b00ea 0xfc350848f0d92 0x74045808d0d32 0x3ec1a1802d0672)) (q (w 0x114c01c859b000a 0x25741248589029e 0xfe17683250d1e 0xbb60a780b10c01) (w 0xbb40a78a250d79 0x1adc31c42ed807e 0xfc0a782ed0e8e 0x18e201fc03f0202))))) (q (q (q (q (w 0xbb60a787470692 0x7a17cc40700d1 0x7e03a8079035e 0xbb419180b10e89) (w 0xc2e3f282dc860b 0x1af4058814f0ea5 0xe5a176c2ed060a 0xb0c0bc42db85b6)) (q (w 0x23416442c5858a 0xc161c486a08593 0x1222186c1b10d41 0xacc01185250116) (w 0x53c32f84230102 0x19b401f81510492 0xcb61768589083e 0x11ec2f183050d3d))) (q (q (w 0x83439c867f12c2 0x334014802f0b66 0x53c01186cd0116 0x1a6434e868f0b12) (w 0x3364ae82490072 0xc162d78765050d 0x157c0ed85430441 0x1b6412d81a304c6)) (q (w 0x115c341858b1352 0x76e34f80550952 0x19fc021806d0b65 0x32c06486570b8a) (w 0x108c20286830126 0x16bc18286a1073e 0xcb406682b303b6 0xfc0a8868f06fa)))) (q (q (q (w 0x92401c86990cda 0x1ae420f840712ba 0xbb42c486c906be 0x326285830c80db) (w 0x1a8433f81d50b09 0x1b416f81b1057e 0x1a742c4837d0d92 0xbb43368699007e)) (q (w 0x11440cf826c80db 0x1d8c0d882470b2a 0x944276853f03ba 0x2cc34180810452) (w 0x5441de84010126 0x324176866d007e 0xbec16e835706be 0x16241be82df0626))) (q (q (w 0xfc34c869d0d1e 0x118a064c06d05da 0x10b433f846f03aa 0x17142e98961050e) (w 0xfc0a8869d0b16 0x162443586830cda 0xe7c201809305da 0x32e064806d07fe)) (q (w 0xda4264847f0699 0x10b433f81d5064a 0x174c2f88961050e 0x32c2c583b90b8a) (w 0x100c1ff8093073e 0x19b401f81510d3a 0x32443586830d32 0x13ec176858900da))))))) (q (q (q (q (q (q (w 0x1b601f806d0192 0x1b603682d905b5 0x162437a83e50491 0x32603682ed12ba) (w 0x20415988590045 0x19b40a880c900aa 0x2341ca803f029e 0x1b2403482490dea)) (q (w 0x1b42c4895d0726 0x841ff406d85da 0xc9433083768043 0x2062c585d30342) (w 0xbb4064c8590491 0x185430b88668197 0x78c29285390566 0x140c14082830996))) (q (q (w 0x12a4367845709ba 0x11cc21f84710262 0xdd404085ff0c32 0x19b40a880550d06) (w 0xfc34e868f00da 0x20606582ed0d3e 0x206a065c0dd09d9 0x53c12480810036)) (q (w 0x1624176806d12ba 0xbb42c4408185da 0x141429c85a8819b 0x8a40bf84ef0a0e) (w 0xb7c171886b0d06 0x120426684cf1022 0xcac25d83b90be2 0x132c368417f8902)))) (q (q (q (w 0x12a40bf86a1108e 0xdd42ff869d091a 0x1a7c24c860d0bee 0x204066868f0d32) (w 0x1ce403c417f807e 0x279c1b182c3005a 0x12ec0de84cb0cfe 0x1a84240832b00ba)) (q (w 0x1a6434e868f029e 0x176124895d0082 0x216402e84d3108d 0x17dc0bf841f0d92) (w 0x1234124869f0932 0x20403682ed007e 0xcec410405d819a 0x1a84188866c82ff))) (q (q (w 0x162c2e986c902fe 0x17020bfc95d0072 0x1d439d81ad0052 0xbec18c80d900fa) (w 0x24841cf817f0806 0x1a3c16b806d029e 0xe434c803f0d3a 0x1741248081019a)) (q (w 0x19fa0bfc2ed12ba 0x83439c80430d0e 0x22c063807d00ea 0x6416241b18072) (w 0x48401481d580ea 0x1a0c0d881db8232 0x1a7c01c817f0166 0x924036814f12ba))))) (q (q (q (q (w 0x17401f82d705da 0x8a02ec081019a 0x143c42c4081858a 0x1a401f824905ae) (w 0x202066c2ed00ba 0x227420083bd011a 0x92401f814f0166 0x20606682ed12ba)) (q (w 0xa41b1851f0239 0x10040638075005a 0x53c04683bd05ba 0x2574124803900da) (w 0xfc28780cd05da 0xacc30b417f80ba 0x5fc08c802301ba 0xfc0a780810d06))) (q (q (w 0x257412480390d1e 0x76a011c0cd05da 0x92401c806d029e 0x20606682ed12ba) (w 0x17b435083870bc5 0x10c016802b0cfe 0x1f403a820d0e72 0x1a3c036814f018e)) (q (w 0x1a434c803f0d3a 0x8c4ae803900ba 0xbb412480810116 0x1f40d680d88047) (w 0x53c01182c50032 0x9244ae803900da 0x7bc4f3402385da 0x6400d817905ba)))) (q (q (q (w 0x1b34014807500f2 0x204045808d0046 0x9244ae8039019a 0x8e03682ed029e) (w 0x1b3409080290e01 0x21644ae8249029e 0x92401c841f00da 0x176176802312ba)) (q (w 0x132c26985f30d41 0x12642fb80c906c6 0x257412480390d1e 0xb402c86990cfe) (w 0xfc34e806d0cc2 0x257420e841f05ba 0x1740ea82ed0046 0x53c124895d0072))) (q (q (w 0xbb42c4806d05da 0xc7c01689ee8047 0x7427b844d0036 0x9242c4814f01fa) (w 0x47200dc02312ba 0x3e4153803905ae 0x6c1608023029e 0xf94011824912ba)) (q (w 0x1b3201fc2490b12 0x17616b80598582 0x3e400d80350cc2 0x924011895d0072) (w 0x22c15c8116806b 0x23437a805c80db 0x1e6403a81ad0fd2 0x72c01581790032)))))) (q (q (q (q (q (w 0x257401c806d0036 0x8c2c4824901f2 0x2343f4405d829e 0x1cc1a281ad0dea) (w 0xb72039c01900ea 0xb5c046802705e2 0xaf408e8117007a 0xd4016807302f2)) (q (w 0xe401f806d00ba 0x8c0a7801b01f2 0x6e4ae82490b12 0x9e12487610045) (w 0x227201ac2ad0045 0xb0401a403d8166 0xd6011824901f2 0x60c34f84f10a1d))) (q (q (w 0xc6c01e8683081a 0x9242c48023029e 0x16200dc01b12ba 0x23400d82dd06ba) (w 0x1d410681ad0fd2 0xcc01587990cfe 0x6401a81b703a2 0x53c07c806d02f2)) (q (w 0x257412485890046 0x9244ae8039004e 0x2c429381468033 0x8c00c814f0e8e) (w 0x6c2cb807a8037 0x14c200cc0230032 0x21cc1b7401b809e 0x6434c85ad08f2)))) (q (q (q (w 0x7a011c58b0b76 0x1ae4047401f8642 0x5941fc801f02ca 0xc8c058803900ae) (w 0x100c1fb8404803f 0x31429d83b8804f 0x15ec4bf81c0806b 0xadc4cf85350a62)) (q (w 0x284276861704b2 0x8a44d180e1014e 0x15843cb818a807b 0xf2201fc3750bb2) (w 0x9141ad40598316 0x1762d286130a12 0x1b60d1819f03f1 0x19fa039c2950cfd))) (q (q (w 0x25c34e4075840e 0xb4419a407982a2 0x1f61be836680f7 0x7da040c1930cfd) (w 0x22e2a7853712a2 0xc22035c06b0cfd 0xf7c2e484670602 0x15da047c58b063a)) (q (w 0x9b414181870a6a 0x1d8c2ca822904d2 0x2ce3a08574812f 0xd5405180a90a6d) (w 0x4e0478013085e 0xf7a062c5a50ccd 0x167418a40c7871e 0x33620784308193))))) (q (q (q (q (w 0xf4208bc209124d 0x2ac1e44119870e 0x64406b8116823b 0xf2409b80930086) (w 0x62a06bc58b0abe 0xbe434d4117902e 0x8bc4dc858c8243 0x126c0f48178828f)) (q (w 0xb2a0b2c46f0682 0x35c33f417f853e 0x106414b40d78366 0x4c34d403f807e) (w 0x158404980430dd6 0x3bc1b2849109a2 0x103c034869a8027 0xfc34140ef880e))) (q (q (w 0x1a7434c856101ae 0x1a7201fc68f02a2 0x4e01f868f0026 0xe1c068843f02d5) (w 0x8b4068c0190d36 0x1a6c2e987630df6 0x162c2dd85c90032 0x6434d869900f2)) (q (w 0xdea03cc0130d3a 0x103c23382df0cc2 0x39c19280190d36 0x5442c585c90ba6) (w 0x4c00c869b0246 0xa009c0790d3a 0x2ac03240798142 0x13442b080430126)))) (q (q (q (w 0xde4049807c80cb 0x1a840bf80430dd6 0xbdc45a840708de 0x11c12f849100d2) (w 0x148c08383e880fb 0x158402580a30a56 0x11c03e869b09a2 0x1a3c0a8869d0026)) (q (w 0x194341407d807e 0x1a74347803f00fa 0x21f412780da807f 0x196145846f0c56) (w 0xfca03ec3930075 0x10fc17e81290c4a 0xe1c20781e50856 0x174c11683750bb2))) (q (q (w 0x1d8c37d858b0b92 0x1a7434c80190d36 0x63c0b240a3807e 0x640a7807d00ca) (w 0x1f64ae85890492 0x65c02187050dcd 0x1a0c05580db8b8a 0x11bc4ae840f00fa)) (q (w 0x1a6c0a880130246 0x1f6051803f0032 0x90c1f883a9028d 0x9441286570252) (w 0x1a6c248825f008e 0x1d8c2a0874f0032 0x1d52012c58b0b92 0x1bd4215808d087a))))))))) (q (q (q (q (q (q (q (q (w 0x10c1bc837b06fa 0x1a0c05585c5032e 0x16244ae840f004a 0x1a8434e8249029e) (w 0x1a6c09183750bb2 0x1a3c051807d0032 0x4e009803f02a2 0x19fa012c0fb086d)) (q (w 0x164c18b403f896e 0x66410d82750c56 0xb7c15f407d88de 0x196a046c13310d6) (w 0x234341803d0b46 0x164434d85410c9e 0x101c20d843d0abe 0x162c1dc85230ec6))) (q (q (w 0x12d4009847907da 0xf634c85ad0d1e 0x1f4046c5230d35 0x1f601e85ad0026) (w 0x11bc03e823b0119 0x1400985ad007a 0x1454009403d8026 0xf601e81230492)) (q (w 0x360ce800d1299 0x1f61a9889b0b99 0x3ac38d800d0a91 0x4cc06b896108da) (w 0x1a64248812304be 0x1162006c7630e9e 0x28e224856d133e 0x11e41cc841700fa)))) (q (q (q (w 0x109440b800d0d06 0x1a84347848f0026 0xdd42ff85d90d32 0xf42c585bb0abe) (w 0x25c25886e8801b 0x169c1cf83ab05d2 0x172409180ab102a 0x1f600c869b0b16)) (q (w 0xe8c0c482250ae5 0x83c19482e105d2 0x22642a482bf0422 0x4cc4b085ad0e36) (w 0x1a6c207807d0d06 0x16ec3a7800d0032 0x1a8434c858b0ec6 0x4c24881230d1e))) (q (q (w 0xf04224400d807a 0x14006407d84e2 0x37400e400d8026 0x25e18e83c9087a) (w 0x103c1e480dd0949 0xedc34d40d78156 0x342d68523025a 0x48c4b086990026)) (q (w 0xba44a640e7808e 0x3ae10a83f301d6 0x20940f082430001 0x67407581250cae) (w 0x17243a781fb03fe 0x103c2c587630abe 0x258407380190d36 0x3424881230d32))))) (q (q (q (q (w 0x1a3c02381bd04be 0x4c002803d0d42 0x105c43a80a28003 0x8ec23f84790732) (w 0x1a0c350868f084a 0x12642fb858b0abe 0xdd42ec8699102e 0x103c055807a81cf)) (q (w 0x1a6434180e70d36 0x39e21e87f880f7 0x103c40a839f075a 0x172403d80190d36) (w 0x4c00686990b16 0x1ee0008683007a 0x101c2028093012d 0x25e03482f7076e))) (q (q (w 0x3404b80d70d35 0x4c03d80010d06 0x139c26583e2812f 0x11fc13884bb07ea) (w 0x171406d83250086 0x118422980dd086a 0x17dc05586a10026 0x172440a839f0932)) (q (w 0x6434d840f0b16 0x25c124895d0d06 0xf4006800100f6 0xe7c0bb40018246) (w 0x17fc20b88d0801b 0x205c20b85d48027 0x1ee1c384790732 0x25e3a184cd09b9)))) (q (q (q (w 0x36e06e843902a1 0x1f8c02184d10d39 0xd4c4cd40eb86f2 0x148c1f683df09ba) (w 0xb7c00880eb06fa 0x1a7c254834d092a 0xee42f883750bfe 0xf0c0a840fb8d32)) (q (w 0x5441468528820f 0xc9419e81b70d3a 0x174c34784c3098a 0x221c09b41238b16) (w 0x3ac16f81070f26 0x132c1cd84dd06fa 0x1ec34c80fb0246 0x1a7c254868f091a))) (q (q (w 0x157c1ba85ff0bb2 0x41dc85f10b16 0x3406d40eb896a 0x38432d84530ab2) (w 0x183c34780dd02a2 0x3624c85f70772 0x62c06dc0550d05 0xdd42ec8699102e)) (q (w 0xc20c856681f7 0x6840de852b038e 0xdd42ec80c10a42 0xd94463858b0ba6) (w 0x1a8404b868f01f6 0xdd42ff84990bee 0x1f2424a801105be 0xee42f8869f0952)))))) (q (q (q (q (q (w 0x28c34140038086 0xe6440b8055082e 0x14347869908f2 0x25c2ec80030d3a) (w 0xdd42ff84990bee 0x17c434f84a9069a 0x3409b83c90772 0x162c2af87c90d42)) (q (w 0xe62001c00101d6 0xb72006c38702a6 0x1a0a008c6c90f7a 0x105c02a856d133e) (w 0xc21784310832 0x1a742b081510d3e 0xfb204bc0010d1e 0x4e1ba84790026))) (q (q (w 0xe7c34d840f0df1 0x196c2298559003a 0x1a7c34780dd01c2 0x10c200ec58b0b92) (w 0x1a6a051c6bf080e 0xf2404980a3019a 0xc04b869f003a 0x1434c40038002)) (q (w 0xe04b8003003b 0x8b409f80a90511 0x16ec2af83db05ce 0x25e2c585d30b92) (w 0x13422e84130c4d 0x1a6c216807f0252 0xcac2e6804d8032 0x6434d82e708ca)))) (q (q (q (w 0xb4c1a785d480ff 0x2a404584688147 0x16ec03f845d0252 0xee42f8858b0ba6) (w 0x13400c869b0752 0x103c04b81e50df2 0xdd42ec80190d36 0x1362c585d30b92)) (q (w 0x232203fc1d9093d 0xe8403f84410952 0x205402182df05ca 0x2ac05985c50b4e) (w 0x13434c80550d06 0xee430c85c90ba6 0x1a740a883750b16 0x1a6c20780010d3e))) (q (q (w 0x5ba026c0030032 0x162c22e85bb0252 0x1a6434d840f0d3e 0x1400180010032) (w 0xfac19a4003809a 0xe62026c58b0b76 0xb32045c3b701ce 0x25e20084030762)) (q (w 0x2a619a829907bd 0x22f423b40b3832e 0xe7c00740e182f6 0x25e3648096801f) (w 0x1f0a073c4210515 0xb8417488150696 0x162c2e485a7075a 0x3b444c82a50812))))) (q (q (q (q (w 0x2ac2c585c50b76 0x844107822081d7 0xcd4005879281f7 0xee42f880a7030a) (w 0xe3405183ec8017 0x31e20c80c68147 0x12c11582230f4d 0xee42c8833504da)) (q (w 0x9b4118826a820f 0x28a091c1830096 0x42051c3750bfe 0xb7417886c90042) (w 0x4d409181388023 0x152a010c6fb0b2a 0x1e00380530a5e 0x14e05687e113e9))) (q (q (w 0x1cac18e82a30241 0xa6c25f41218b16 0x10f421384290406 0x1d2a091c4990bee) (w 0x11e2017c729005e 0x164c3844125881e 0x32e0db80ca8253 0xadc072801b0a91)) (q (w 0x194c3748103056a 0x6e3b1874f0452 0x10c420b80a30ad9 0x10f432840a3818e) (w 0xedc33e80b10ff2 0x101c034865481cb 0x17c401b41038a1a 0xde3b183b90b2a)))) (q (q (q (w 0xfea022c4150089 0x74c33f412d8952 0x4d6102867e8267 0x19fa09cc20b0cfd) (w 0x64433f413f83a2 0x186030867e828f 0x19fa0a8c18d0cfd 0x85c33f41538432)) (q (w 0x5be302867e82cb 0x19fa0bbc7cf0cfd 0x7c444a417f8f6a 0x61e3b9867e830b) (w 0x24b20c4c2550cfd 0x241433f418b83e2 0x6464b2867e831b 0x19fa0c9c96b0cfd))) (q (q (w 0x245433f41978dfa 0x67e3ba867e833b 0x19fa0d0c9030cfd 0x1c8c33f41a38d8a) (w 0x6c64ca867e835b 0xb3a0e0c9d50cfd 0x71433f41cb83e2 0x7463b6867e838b)) (q (w 0x19fa0e4c1c90cfd 0x1b4c33f41d38ebe 0x766381867e83ab 0x19fa0edc5710cfd) (w 0x193433f41dd8b8e 0x7960f883d283c3 0x19fa0f4c74b0cfd 0x5cc33f41f1865e))))))) (q (q (q (q (q (q (w 0x7ae0f5867e82e7 0x19fa0fbc61b0cfd 0xf3c33f406780ce 0x81613d867e83ff) (w 0x19fa103c4e50cfd 0x247433f4015802a 0x43e087867e8413 0x19fa06ac0d50cfd)) (q (w 0x9bc33f402f805e 0x85600c869a8417 0x436089810d1351 0x19b2070c2df01c1) (w 0x85400941138006 0xb7c3c942178a5a 0x74c40781830433 0xdf41c8820d0c82))) (q (q (w 0x131426584dd09be 0x24c2fe41d38952 0x7740cf81630437 0xa74003826c8443) (w 0x42c11081830f66 0x6dc27680dd01e2 0x17fc2ca85f103a6 0x8a431687630772)) (q (w 0x97c347869f0d3a 0xd9424681130006 0x1cd42ad4007800a 0x1b4410a828103c6) (w 0x96c10b85ff0b92 0x18b42c584a90026 0x1a3c34f85ad0d32 0x26c2003c007096a)))) (q (q (q (w 0x12a41dc80a30be2 0x7e2051c4b50027 0xd43a781b9041e 0x8540c184a90ec6) (w 0x1a7c10381830146 0x44c00384b504be 0xc3c00840078d1e 0x99c28181588023)) (q (w 0x1864289893b006b 0x11fc3b1859506ea 0x17c42548183092a 0x76433640a38772) (w 0x56617b82048217 0x74e34e840f011d 0x1a6c1b280070922 0x5660038159000a))) (q (q (w 0x766003803d0cd9 0x106c32d81ff0c9d 0x1a6434e84790cba 0x76406a82058b5a) (w 0x1a6206ac1590d1e 0x5cc32d4125824a 0x7742d6849f021a 0x1a3c1148215029e)) (q (w 0x8a06ac0d503b2 0x106c4f1864f0162 0x566457832701de 0x11e40b9c00503a5) (w 0x1b920ecc40f024a 0x16b20eec2a10dde 0x1a740ca865d0242 0x5ec0ee42078cb6))))) (q (q (q (q (w 0x8a41ad893b0126 0x56410387630b2a 0x776003862d0bb2 0x113c19b80cb098d) (w 0x1c44058809709a6 0x1a6c0ac820703ba 0x97c31685d903b2 0xf406a866d0922)) (q (w 0x2262065c68f000e 0xe7c34c83f10286 0x114c21b8325067a 0x14a06ac0f7128a) (w 0x6434e8575014a 0xdf40e74053842a 0x18e4086849f08be 0x35410a840f0cb6))) (q (q (w 0x85425a840f00a6 0x162c2e485bb0452 0x1a3c0a783b90c1e 0x1c01e866d0922) (w 0x60413640538196 0x163c26f40cb815a 0x83426584a704d6 0x6c4423850102f6)) (q (w 0x24438883fd02ee 0x97c0cc80930162 0xf4029811f08de 0x59c05d4091800e) (w 0x164c094821d03a2 0x19c0a8817902ea 0x47c048846f0392 0x14c12f8007007a)))) (q (q (q (w 0x11bc0f2819880cf 0x167c007845a8123 0xe0c0e385c90a06 0x1a742c580c7063a) (w 0x11bc24883650786 0x24434d8125081e 0x97c003805300ce 0x262c0dc81f8801f)) (q (w 0x23242d4817b09b6 0x18643a7816300ca 0x81c18e843f0882 0x148c1ba8763018e) (w 0x11bc1e1880d0d3a 0x19c048869b081e 0x1c029803d023e 0xbca01ec25f0e22))) (q (q (w 0x19604983f305be 0x1a6c007803d0249 0x97c00380670122 0xd2007c68f00a6) (w 0xd63b183830b2a 0x11dc0bd84a70c55 0x61201ac46f006a 0x11bc0da862b0352)) (q (w 0x1c4403280d8807b 0x162c01a85c904fe 0xf410a814f081e 0x64073806708de) (w 0x14c12f8007001e 0x257c0588710800f 0x3740cf809304d2 0x18c0f481b709da)))))) (q (q (q (q (q (w 0x3e3b1859504be 0x10f41cf8101086d 0x16b43e483ed09e6 0x1aba01ac3b90c1e) (w 0x17fc2ec86ab00f6 0x3c01a403d86ea 0x1c089868f0452 0x1a3c089800f040a)) (q (w 0xd60a7820a801f 0x641dc860f04ad 0x3c34780350452 0x25b2007c0070226) (w 0x1f2436e875b09b2 0x1a3c12f869f0d42 0xee42f887630e9e 0x3c00384990bee))) (q (q (w 0x14e0e9869a801f 0x12441b2810b0356 0x40405881d080c7 0x9dc34d841b0c9e) (w 0x18c34c8125040a 0x433683750bb2 0x1c347800f091e 0x3a401a869c80c7)) (q (w 0x193c0ff865b021a 0x8a4000866d06c2 0x3c03182150d1e 0x3c000866c806b) (w 0x74c02f807c8003 0xc9c047834f0222 0x3bc090869b07be 0x176424883650356)))) (q (q (q (w 0x196a031c0c706ea 0x49400d869b02b2 0x123c4bf80630d32 0x16541ba85d9001e) (w 0x194c37480010ec6 0x1a3c11480070d42 0xf641dd4001806a 0x3e22985590236)) (q (w 0x14ac28283010ad9 0x1ac4233849f0e3e 0x3c34e812301e2 0x17241ba85d9081e) (w 0x8a41dc860f0b16 0x32c159865b01ba 0x6f437486530172 0x165434786a10452))) (q (q (w 0x53c00380350ec6 0x600082150032 0x196a00dc3e700d1 0x1a741cf81ff11d6) (w 0x106c11d85c30c9e 0x1a7c06684310d36 0x4347825f0cda 0xc2c585d30916)) (q (w 0xb7c4314035800e 0x1e4c38884070d36 0x60c0518431019a 0xee42f8825f0d3e) (w 0xd4336868f0002 0x24c2ad40358006 0x184017814b0d32 0xc12f869f0cda))))) (q (q (q (q (w 0x162c2e48215029e 0xbac3d2402f806a 0x12cc1418281041e 0x60c051875b0f26) (w 0x1d8c2ca874f0d3e 0xbc10a83b90be2 0x1c01a86a10d1e 0x81c00f8326805f)) (q (w 0x176408580ef00d2 0x394102401f86ea 0x4017868f003e 0x7e00183750bb2) (w 0xb7c0ff84110c9d 0xdf408581a1040e 0x7c34d8523024a 0xc347858b0b92))) (q (q (w 0x39200fc113005e 0x40ac8207000a 0x1cac089802f0d1e 0x232201ac01f0b16) (w 0x12fc17f84d7078a 0xddc1bc832505be 0xc9c1be838d00be 0x103c29181250546)) (q (w 0x6f406380350d36 0x44c34780010d42 0x18642c5872b0b92 0x7c24c85f706ea) (w 0x1fc22f401f800e 0xf5c221840f093a 0x3cc10f865b0d3a 0x8240bd891f04da)))) (q (q (q (w 0x52c0a4809301ba 0x4017866d00c2 0x165410a8019029e 0x7c2c585d30ec6) (w 0x12144da40358006 0x158c2b2856f0ad2 0x126109804880bf 0x17cc25f83290891)) (q (w 0x2940274061837a 0x136402e856d0e36 0x12bc1e68061099a 0x1d8c3a784770706) (w 0x582027c4990bee 0x1b4142828100be 0x1a641d68049009e 0x1d8c3a781090e1a))) (q (q (w 0x19b40de84990bee 0x85420784910d42 0x25b426c85108093 0x98423f8503081a) (w 0x18642a3824d088e 0x6f424c85f706ea 0x3ec206404f843e 0xe7c1f880ad04ca)) (q (w 0x12432d80b9009e 0x162c2e48215081e 0x1a3c01a86a1037a 0x7c000802f0006) (w 0x3842084001800e 0x1d8c2ca82850282 0x36a001c58b0b92 0x434140078002)))))))) (q (q (q (q (q (q (w 0xbe0038047003f 0x81a01ac5370c29 0x162c3958327115e 0x3bc00281130d1e) (w 0x2bc4724007800e 0x1d740a786390e8e 0x44c0038683029e 0xec48440078002)) (q (w 0x19ca01dc6f506f2 0x21ac35f82df1176 0x101c20d85190e66 0xe1c2c584790b76) (w 0x52c0b3864e808f 0x11e402189e30836 0x1c01786990046 0x7e00f8113016a))) (q (q (w 0x7c34d80070249 0x15c457815a800f 0x1c3418113029e 0x3cc119401f8002) (w 0x1c34186390d7a 0x600f81130002 0x123401f40078526 0x404e810e803f)) (q (w 0x200fc055003e 0x37c2224023827e 0xd3440b839906d2 0x1f2406086990cb6) (w 0xdd42ec86830cda 0xefc37187630df6 0x401984f0805f 0x4dc0ae8640807f)))) (q (q (q (w 0x4d4021805b041a 0x1a7c125817b0272 0x162c32d86a10cda 0x1bec12483bf0dc6) (w 0x15f40df40498ec6 0x4c426e844503c6 0x196c06384a90732 0x1a7c34c85ad005e)) (q (w 0x9241ba85ff0bb2 0x924024803d000e 0x400f80230ea2 0xbe11b8000803f) (w 0x201ec2bb0001 0x75c0004049839a 0x1760998000809f 0x202fc1050001))) (q (q (w 0x3fc000406181fa 0x19607c800080c7 0x2033c0f50001 0xab4000406d8552) (w 0x1f6157800080f7 0x203fc2ab0001 0xac400040918582 0x29611c80008147)) (q (w 0x2056c2bd0001 0x62400040b5830e 0x2ee0cb80008173 0x2039c0730001) (w 0x1e8400040c18ea2 0x3360ce80008197 0x206ac4ff0001 0x71400040d98346))))) (q (q (q (q (w 0x37e163800081b7 0x2070c5fb0001 0x1d9c00040e5942a 0x1d603a800081cf) (w 0x2074c4bd0001 0x1c1c00040ef834e 0x3ce0f3800081e3 0x14ca05fc0bf0001)) (q (w 0x75400040f5800e 0x3e639f800081ef 0x207dc3710001 0x30c00040fd83e2) (w 0x3fe0f580008187 0x2080c8f50001 0x149c00041058b32 0x42e0fb80008213))) (q (q (w 0x2086c0070385 0x1ac0004015802a 0x43e250800080d7 0x2088c2350001) (w 0x1c01040018102 0x860bf8178800f 0x20c042868b09e5 0x1cc01040818142)) (q (w 0x35c33640738202 0x1a62041c69b0d06 0x20c1ba85d90116 0x92200fc005003e) (w 0x92201fc01f007e 0x15400f803f0182 0xf7403c83c8803f 0x196c00580cf04e6)))) (q (q (q (w 0x1a74336869f032a 0x17643b186fb0d06 0xe62005c09106ea 0x1764048800b032a) (w 0x1e5c02c400b86ea 0x19b434f8431001a 0x176434186990d3a 0x31c2c585bb06ea)) (q (w 0x7c00580cc807f 0x1a7c08c869c80b3 0x16410a86a10d32 0x16602e80fd003e) (w 0x1e628f802d0169 0x7c04882490015 0x11d2005c05900f6 0x3241e4869b0126))) (q (q (w 0x162c2e987630df6 0x12342c980dd0cda 0x2e00f800b01fa 0x2c07e801f007d) (w 0x7e0ca86648017 0x15400580f712b9 0xfe02d80da8017 0x2a02cc1250d35)) (q (w 0x6a409a400b802a 0x14f41364083835e 0x22e01180a2810b 0x442046c6430119) (w 0x172c33640b58046 0x5440ed80430216 0x1ac039802d113e 0xbc05a817903c2)))))) (q (q (q (q (q (w 0x8c00580b90116 0x55c3eb80d2805b 0x20c0ed8153034a 0x5e40a8818d0326) (w 0x53c00c8249015a 0x2e4017807b005a 0xb6005808b0046 0x4743448759011d)) (q (w 0x1ae248866d0d36 0x1d2039c05f0059 0x24bc20240758052 0xf2424c80930c1a) (w 0x1a6c00086828107 0x162c2af866d0106 0x3e410f80bb0fde 0x11fc06e80f100da))) (q (q (w 0xb401180750b26 0x6ac1b2806a8003 0x3740008073091e 0x1a72035c00b005a) (w 0x162c2e986991006 0x19b435080650cb6 0x40358073005a 0x1b2000c02d01be)) (q (w 0x84017c02f007a 0xd9a01ec03f00b6 0x1e54129840f0d82 0xe7434d80bd01b2) (w 0x1874010828f06fa 0xc401481c11012 0xd640b6866d01ba 0x8c01e80650322)))) (q (q (q (w 0x86016800b0002 0xc601680230321 0x54c0b2802f02f1 0xbe00080230062) (w 0x2dc17a841f07fd 0x13d4273830b05ba 0x5c16b83630a4a 0x1b40f781ed011a)) (q (w 0x5440bc816f01aa 0xa401883590272 0x2c02f8021005e 0x37c0118001005a) (w 0x1e403d4001805a 0x6b424780bb00ba 0xa40058001028e 0x6b40a3848f0176))) (q (q (w 0x3fa00bc00b0002 0x400b80a50046 0x1fa000c0150016 0xc1c32d400b847a) (w 0x4048866d0d3a 0x142bc400b8016 0x2e000800b036e 0x2e005823d0145)) (q (w 0x1a7c341812f0d41 0xa44274825c802b 0x2ac0c184a904da 0xdd430c866d0d3e) (w 0x85400083b90b22 0x24400740178d06 0x3e00c814f0492 0x1e9c111850702a9))))) (q (q (q (q (w 0x27c0838081014e 0x1a8436e8183095a 0x1b8c336869f0d06 0x861dc860f077e) (w 0x2e005804f0201 0x8e0be82110819 0x2e000800b0041 0x861df873d03f5)) (q (w 0x2a014c0a100dd 0x864013400b802e 0xefc371869f0306 0xf24055869b0126) (w 0x162c2af81370086 0x258400580dd0002 0x42c5855f026e 0x1a0c336800b01ba))) (q (q (w 0x1a6c3758698802f 0x10c1e4859d0126 0x9e3b186fb00a2 0x41c03e819b01e1) (w 0x1654136821f036e 0x286c0fc402d8ec6 0x26e4120802d0046 0x1654014826d04d6)) (q (w 0x13f2011c7630e9e 0xa61ba85ff128e 0x1e94111828106b5 0x40be812b0096) (w 0xf2c18180c4805b 0x1c541ad83f10406 0x133401680870112 0x7cc0fa8029099e)))) (w 0x42c585c90046 0x6ac34d812b01ba 0x400b8027091e 0x47))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46),(1,1040379898273128473),(2,1794255),(3,1072090532207275337998464704534),(4,12215107736),(5,1035927980457803891),(6,871610736320553820279902822427),(7,986375190148440097),(8,7933032308978427805810),(9,513468638549032992),(10,13208922725544895602735),(11,1035927980457484320),(12,1761313),(13,1040449725651345567),(14,1794126),(15,1585386929427546144),(16,26391433527310),(17,38884117786154676291200363861941411855),(18,120960977617053),(26,25031753734),(27,968330548492034095),(29,1040448076047851662),(34,63227757518873),(35,532369531078645483970278719518),(36,15772000427),(38,391856600438267918),(39,1925291),(41,8043744249686386130976),(42,1884343),(44,14362984480),(48,14698127515),(49,1302683),(50,1286299),(51,10671595675),(52,127008090284239),(56,120407127711777),(59,287),(66,31435871780642546117820438),(72,1548445),(74,118211795632242),(75,8523382168583398432918),(77,8080619703639388446734),(78,129207314276466),(81,11946770586),(84,7637843807622633086998),(89,69823103431138356519755798),(95,100066967896179),(97,14429905055),(99,598048),(101,12416622746),(103,103909955985435),(104,6937411063155162737202890319061010),(112,12617965682),(113,1040449725315358862),(114,15772434634),(115,1540274),(116,1058445978661765235),(117,225331384238350694620005130254),(119,12281856078),(121,100615649935474),(122,4206091864026900660242),(125,15772475506),(129,113809654857817),(130,10738720925),(132,1269793),(134,163834548273195),(135,100616723734642),(138,1302671),(139,871537293634231813799214833687),(143,1058472916629209118),(146,13825138720),(147,43435876941838),(150,463918594066268185),(155,1288047087694594062),(157,1288046537603203086),(158,12765664863547799822362),(162,7637668203529170501777),(175,48383813427217),(181,826971452515142071626267508750),(184,222104838832168),(185,7637470016553834102816),(197,8523413693780991590447),(202,14631010397),(213,1040455773166624883),(217,355810211233259546),(229,927828387811295254),(236,63228764413984),(254,1360113478899384334),(256,7748145969697802084374),(266,704545),(269,100065759911986),(275,2914833287466285522969),(278,856757880895007686586643243027),(287,750222797004499309306321223686),(292,10604478497),(302,206715971493975),(309,1396146674501730326),(310,1396146124410372118),(337,193520221216800),(351,360331405596942367),(356,8117526745474831425681),(362,25995004526041467670028294),(375,1058472920455176334),(391,968391028141899890),(398,6174736416),(403,193523710885920),(409,129206509478058),(410,17594266599438),(437,26599578134329822517215302),(442,413),(448,224306009874511),(460,193520221151264),(461,202317388111920),(473,118211795902578),(475,120410953375858),(476,420),(503,193519885615136),(518,26391433527334),(536,62679075717152),(551,129207314784410),(565,10551929453568162258958),(566,355810211233259542),(567,129208120270962),(572,5906227232),(573,6912868400),(583,15705333875),(587,3837283081693209870350),(588,416),(604,118208171581593),(646,14362542169),(650,15772377245),(653,10551893420373096783894),(664,213308745809960),(667,27447672838),(678,517963990832963606),(683,3383583),(687,3514655),(705,3246982767184114343958),(708,10604445729),(709,428),(712,3449143),(723,396364600662482975),(726,1687633),(733,3514703),(740,3514711),(745,3514715),(747,11142297321521979711530),(755,126458200178759),(760,3449191),(775,3449203),(783,856711332602670283501880361034),(796,10470162465),(802,1040455773166624918),(808,1585380328733376544),(816,113810057846817),(823,113260301525022),(830,986406526565662834),(841,986405979695562867),(854,1245273),(857,9664077871),(862,10201727009),(864,963870386419859479),(865,3449209),(868,119311441690777),(870,8117414156033902870561),(874,3088695),(879,7896026206101379940494),(893,3547423),(904,12215058489),(908,14698496157),(917,3514721),(928,3449175),(931,10470228001),(935,3547439),(945,432),(959,3416411),(961,2941271),(969,196819494158374),(977,87971601793169),(989,120960977551519),(1027,1040449725517127830),(1034,12617969311018801094687),(1075,13873626945170107465812),(1081,118207567044679),(1100,183623744045070),(1111,10671595665),(1124,113643233369846693596069960),(1135,1058466322848104590),(1136,7018560508610361091499881717309471),(1144,1824007878944710662),(1175,1666447868322136114),(1198,10604380193),(1200,113260301246479),(1221,224853953536044),(1231,213858702843927),(1243,1000367381624130189909299658792),(1244,1823983689688825871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1a82013c0510d31 0x8e00080270046 0xc9421e84390d39 0x22641cc8479001a) (w 0x16ec1ba85d90d32 0x1bec09b80dd0b16 0x2ac34d81ab0ec6 0x5c011848f066a)) (q (w 0xfba006c6830cda 0x25a011c6710cde 0x88c2984029889e 0xb6108820f136e) (w 0x138427983a50701 0x840fe810d04ca 0x17a42bd8483005a 0x1a74478899f0a6e))) (q (q (w 0x183c06e864f0052 0x1d3c04980a1014e 0xee40d982270bfe 0x41ba8763066a) (w 0x1a6433684b50922 0xfba010c017001a 0x11ac2ab85d90b5a 0x9c33680210d36)) (q (w 0xcca010c0010cda 0x2407186c90056 0x8400b8069001a 0xd9424881728013) (w 0x2434d8021002e 0x24c43940098d06 0xe1c2368479057e 0x63c0248178801b)))) (q (q (q (w 0x9e413e80a30196 0x2584026869a802f 0x1a6400680218d32 0x24ba013c66d0002) (w 0x5c403847f043e 0x76434d40178c8a 0x4dc06e80170053 0xcd42af860f0126)) (q (w 0x24248858b0772 0xbbc0144017804e 0x9c24880170086 0x141b28052802f) (w 0x5c248848f0356 0xd040724017804e 0x2400b8054804f 0x1c400740098cda))) (q (q (w 0x1024470400f8012 0x8542d680d102d6 0x258434e822d0d32 0x17242dd855f0d32) (w 0x854000858b0ba6 0xb2200bc009001e 0x198401d806508aa 0x242c4824912ba)) (q (w 0x11c409e4017802e 0x1a0c005881501ba 0x5c2c585d30b92 0x1540048215074e) (w 0x19b4007869d002e 0x2e03187a28013 0x1e8c0b380570dbd 0x2c43958650801f))))) (q (q (q (q (w 0x1eec0a6858b087a 0x2fc019802b0d26 0x12e435640178012 0x7e34c801f08f2) (w 0x5c2c5872b0012 0x62c00a401780b2 0xee42f880e9091e 0x5600b80090002)) (q (w 0xc9a014c005002d 0x1cac3278093028a 0x1a742c580450a9a 0x5434d840f0052) (w 0x18c00b80090d06 0x12440ec40158012 0x2406180550d36 0x4540a44015802a))) (q (q (w 0x540048063029e 0x3ca00ac0fb0013 0x146c09b809301ba 0x14400480ef0002) (w 0x5e00480ef0002 0x200ac01500a9 0x1a0c336809908da 0xa62c4864f0d32)) (q (w 0x19b2015c0070ec5 0x16242c5855f002e 0x11e434c40298052 0xb6327841b0032) (w 0x1d1c35e8067001d 0xa4016869b024a 0x22bc3a38124805b 0x30c34d815f0c82)))) (q (q (q (w 0x193c34c80290836 0x11bc0134029805a 0x60c09640278012 0xb632786830d3e) (w 0x193c34180990151 0xbdc1b280ef0cda 0x240148069080e 0x106c3108516805f)) (q (w 0x1a7c04c80070952 0x4336864f0d06 0xa41b280ef0e22 0x1a0a003c02f0012) (w 0xd94077866d0166 0x3bc00386c10a1a 0xb4004802906ca 0x3bc003869b0002))) (q (q (w 0x1624004802906ca 0x201c10f821a800f 0x3bc00d83b3012a 0xa4004800706ca) (w 0x1c001869a800f 0x3bc34184910206 0x193c004802906ca 0xb401b869a8007)) (q (w 0xd9407786830e22 0xc34f80090052 0x14404d40038002 0xa60938116800f) (w 0xae004802b0001 0x160a016c00d0001 0xb434d80ab081e 0x2408f80010d32)))))) (q (q (q (q (q (w 0x4a016c0270d06 0x24341869f0306 0x540168001096a 0x4c28a82488027) (w 0x54075869c802b 0x9c34c85ad12c2 0x5600982150002 0x1a642d685e706d5)) (q (w 0x1c6446f839f064a 0x2740308453004a 0x92410a840f0032 0x9aa012c0130012) (w 0x4ea013c5170daa 0x17d407a86fb01da 0x17ac2438495010a 0xb614082831316))) (q (q (w 0x97446483c71029 0xe342c086c30e82 0x83c24b81fd071e 0x12a40138009005a) (w 0x2ac20780010306 0x12543c18814805b 0x17ac4dc84870752 0xa0c004898b02e2)) (q (w 0x40c180270502 0xdd42ff40278156 0xd4411f85d6805f 0xbc1cd84e303be) (w 0xb40258027041e 0x420780ab0952 0x5434f80250d3a 0x1a0c0098215096a)))) (q (q (q (w 0x13c08740158cda 0x4c12480150012 0x7400380008027 0x72003c009076e) (w 0x1a6c055840f0b06 0x187a003c001000e 0x10a402080cf02d2 0xc9c09b8195084e)) (q (w 0x101c3648043063a 0x3434c806901c6 0xdd42ec869d0006 0x36000858b0abe) (w 0x84055840f0165 0x12643bf800d0d36 0x3634180070002 0x258434c80290395))) (q (q (w 0x1a0a00ac3750bb2 0x105c16a4007800e 0xd1c21880c70f26 0x2ac053869b0022) (w 0xac1b285f10126 0x1a740c180150772 0x400180090d3e 0x19b43418007001a)) (q (w 0x1c03b8016800f 0x2402380ee801b 0xd941ba85d90046 0x3433b800901de) (w 0x1b32003c013000e 0x257404884530072 0x36003824900c2 0x128c253803510cd))))) (q (q (q (q (w 0x1864000817b0302 0x1032008c00906ea 0x9b407a820f0376 0xb7c2c886a10022) (w 0x1a741d083a90b4e 0x8041408283001a 0xee43a08815073e 0x4c0008009081e)) (q (w 0x1c34182150156 0x9b410f80e6801b 0x2ac006869f0306 0x1a0c00083b90b22) (w 0x1c1248091042a 0x244070400d8cda 0x240038249001a 0x24058867c800f))) (q (q (w 0x14092400d8006 0x16003800d0d36 0x2c400f830f0035 0x176400380030012) (w 0x22bc0ca400d86ea 0x1a6c20782a3064e 0x1c1ba85d9001a 0x4240074005800a)) (q (w 0x53c00c81050c72 0x2a002c007000a 0x2e003800302ce 0x1a7c320839108f5) (w 0x14000800b0d66 0x2bc03180f28003 0xc00480070002 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h32 h48 h55 h59 h61 h67 h69 h73 h95 h97 h112 h125 h126 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u56 := (R (R (R Z4075 u32 32) u96 96) u120 120)
  have u60 := (R (R (R Z4077 u32 32) u96 96) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1161,(R (R Z2219 u111 111) u123 123),Z3828⟩,⟨(R u1 Z417 1),(R u60 Z1398 60),Z2499,Z4034⟩,⟨(R u69 Z659 69),(R u34 Z1800 34),(R (R Z2964 u123 123) u125 125),(R u69 Z659 69)⟩,⟨Z934,(R u56 Z2014 56),Z3539,Z934⟩⟩,⟨⟨(R u69 (R u65 Z221 65) 69),Z1236,(R (R Z2270 u112 112) u124 124),Z3864⟩,⟨Z524,Z1479,(R (R Z2642 u119 119) u123 123),(R (R Z4074 u32 32) u96 96)⟩,⟨Z723,(R u98 Z1840 98),(R u128 (R u126 Z3219 126) 128),Z723⟩,⟨(R u18 Z973 18),Z2065,Z3632,(R u18 Z973 18)⟩⟩,⟨⟨Z288,(R u18 Z1290 18),(R u48 Z2331 48),(R (R Z3903 u32 32) u96 96)⟩,⟨Z574,(R u126 Z1536 126),(R (R Z2726 u55 55) u61 61),Z574⟩,⟨Z755,(R u69 Z1894 69),Z3339,Z755⟩,⟨(R (R Z1046 u5 5) u17 17),Z2117,Z3716,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨(R u69 Z340 69),Z1343,(R u63 (R u48 Z2392 48) 63),Z3951⟩,⟨Z621,Z1751,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z621⟩,⟨(R Z798 u32 32),(R u98 Z1948 98),Z3467,(R Z798 u32 32)⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),Z3762,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1180 u95 95) u119 119),(R u48 Z2224 48),Z3832⟩,⟨(R u1 Z424 1),Z1423,Z2525,Z4040⟩,⟨Z671,(R u34 Z1811 34),(R (R Z2990 u50 50) u62 62),Z671⟩,⟨(R Z941 u17 17),(R u48 Z2020 48),Z3553,(R Z941 u17 17)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1248,Z2285,Z3880⟩,⟨Z530,(R (R Z1495 u95 95) u125 125),(R u60 (R u56 Z2652 56) 60),Z4108⟩,⟨Z729,Z1855,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z729⟩,⟨(R u82 Z999 82),Z2077,Z3641,(R u82 Z999 82)⟩⟩,⟨⟨Z310,(R u18 Z1303 18),(R Z2354 u62 62),Z3913⟩,⟨Z595,(R u63 Z1568 63),(R (R Z2752 u119 119) u125 125),Z595⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1906 34),Z3382,(R (R Z774 u95 95) u111 111)⟩,⟨Z1053,(R u34 Z2128 34),Z3722,Z1053⟩⟩,⟨⟨Z377,(R Z1364 u59 59),(R u63 Z2399 63),Z3964⟩,⟨Z628,Z1764,Z2921,Z628⟩,⟨Z814,Z1971,Z3489,Z814⟩,⟨(R u82 Z1109 82),Z2174,Z3773,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u56 Z1189 56),(R u48 Z2230 48),Z3840⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1446 u96 96) u124 124),Z2594,Z4053⟩,⟨Z681,(R u34 Z1815 34),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z681⟩,⟨Z961,(R u56 (R u48 Z2031 48) 56),Z3575,Z961⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R Z1260 u17 17),(R Z2302 u61 61),Z3884⟩,⟨Z545,(R (R Z1499 u95 95) u125 125),(R u60 (R u56 Z2665 56) 60),Z545⟩,⟨Z741,Z1880,Z3321,Z741⟩,⟨(R u82 Z1009 82),Z2091,Z3670,(R u82 Z1009 82)⟩⟩,⟨⟨Z320,(R u82 Z1319 82),Z2364,Z3928⟩,⟨Z612,(R u63 Z1573 63),(R (R Z2778 u50 50) u62 62),Z612⟩,⟨Z778,(R u34 Z1917 34),Z3397,Z778⟩,⟨(R u69 Z1063 69),(R u34 Z2137 34),Z3737,(R u69 Z1063 69)⟩⟩,⟨⟨Z399,Z1370,(R u48 Z2448 48),Z3970⟩,⟨Z637,Z1777,(R (R Z2935 u59 59) u61 61),Z637⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1984 u55 55),Z3496,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1129,(R Z2193 u59 59),Z3787,Z1129⟩⟩⟩,⟨⟨⟨Z184,Z1214,(R u60 (R u48 Z2240 48) 60),Z3858⟩,⟨Z518,(R Z1469 u61 61),(R (R Z2620 u55 55) u59 59),(R (R Z4067 u32 32) u96 96)⟩,⟨Z719,(R u98 Z1829 98),(R u128 (R u126 Z3214 126) 128),Z719⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2061 u112 112) u120 120),Z3591,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z275 69),Z1274,(R (R Z2326 u111 111) u125 125),Z3896⟩,⟨(R (R Z560 u67 67) u73 73),Z1532,Z2710,(R (R Z560 u67 67) u73 73)⟩,⟨Z749,(R u69 Z1887 69),Z3328,Z749⟩,⟨Z1025,(R (R Z2112 u73 73) u97 97),Z3684,Z1025⟩⟩,⟨⟨(R u69 Z329 69),(R u82 Z1328 82),(R Z2377 u112 112),Z3945⟩,⟨Z616,(R u98 Z1736 98),(R u56 Z2872 56),Z616⟩,⟨(R u48 Z786 48),(R u98 Z1936 98),Z3462,(R u48 Z786 48)⟩,⟨Z1076,(R u98 Z2152 98),Z3758,Z1076⟩⟩,⟨⟨Z403,(R (R Z1390 u95 95) u123 123),(R (R u48 Z2458 48) u64 64),Z3978⟩,⟨(R u69 Z652 69),(R (R Z1794 u67 67) u97 97),(R (R Z2959 u123 123) u125 125),(R u69 Z652 69)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2009 u111 111) u119 119),Z3521,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1151 u55 55),Z2200,Z3806,(R Z1151 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R Z1176 u95 95),(R (R Z2221 u111 111) u123 123),Z3829⟩,⟨(R u1 Z420 1),(R u60 Z1403 60),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4035 u32 32) u96 96)⟩,⟨Z660,(R u34 Z1801 34),Z2965,Z660⟩,⟨Z935,(R u48 Z2016 48),Z3540,Z935⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),Z1239,(R (R Z2275 u112 112) u124 124),Z3866⟩,⟨Z525,Z1481,(R (R Z2645 u119 119) u123 123),(R (R Z4076 u32 32) u96 96)⟩,⟨Z724,(R u98 Z1841 98),(R u126 Z3222 126),Z724⟩,⟨(R u18 Z981 18),Z2067,Z3633,(R u18 Z981 18)⟩⟩,⟨⟨Z300,(R u18 Z1293 18),(R u48 Z2333 48),Z3906⟩,⟨Z588,(R u126 Z1545 126),(R (R Z2747 u119 119) u125 125),Z588⟩,⟨(R Z771 u95 95),(R u69 Z1898 69),Z3341,(R Z771 u95 95)⟩,⟨(R (R Z1048 u5 5) u17 17),(R u34 Z2119 34),Z3718,(R (R Z1048 u5 5) u17 17)⟩⟩,⟨⟨(R u69 Z341 69),Z1344,(R u63 Z2394 63),Z3955⟩,⟨Z622,Z1752,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z622⟩,⟨Z804,Z1955,Z3469,Z804⟩,⟨(R u18 Z1089 18),(R u98 Z2161 98),Z3763,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1181 u95 95) u119 119),(R u60 Z2226 60),Z3833⟩,⟨Z497,Z1428,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4044⟩,⟨Z674,(R u34 Z1812 34),(R u126 Z2997 126),Z674⟩,⟨Z948,(R u56 Z2021 56),Z3559,Z948⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1251,(R Z2297 u61 61),Z3881⟩,⟨Z531,(R (R Z1496 u95 95) u125 125),(R u56 Z2653 56),Z4109⟩,⟨Z735,Z1866,Z3317,Z735⟩,⟨(R u82 Z1000 82),Z2080,Z3642,(R u82 Z1000 82)⟩⟩,⟨⟨Z317,(R u18 Z1306 18),(R u126 Z2361 126),Z3919⟩,⟨Z600,(R u63 Z1569 63),Z2753,Z600⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1910 34),Z3384,(R (R Z775 u95 95) u111 111)⟩,⟨(R u69 Z1057 69),(R u34 Z2131 34),Z3724,(R u69 Z1057 69)⟩⟩,⟨⟨Z378,(R Z1366 u59 59),(R u63 Z2401 63),Z3965⟩,⟨Z630,Z1766,Z2922,Z630⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1979 u55 55),Z3491,(R (R Z826 u96 96) u112 112)⟩,⟨(R u82 Z1113 82),Z2179,Z3774,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨Z146,(R u56 Z1192 56),(R u60 Z2231 60),Z3848⟩,⟨Z512,Z1447,(R (R Z2615 u55 55) u59 59),Z4055⟩,⟨Z687,(R u98 Z1826 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z687⟩,⟨(R (R Z964 u67 67) u81 81),Z2041,Z3577,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1262,Z2309,Z3885⟩,⟨Z548,Z1500,(R (R (R Z2699 u114 114) u120 120) u124 124),Z548⟩,⟨Z746,Z1881,Z3324,Z746⟩,⟨(R u82 Z1011 82),Z2093,Z3680,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z322 u5 5),(R u82 Z1322 82),(R u126 Z2365 126),Z3929⟩,⟨Z613,(R u34 Z1719 34),(R u126 Z2787 126),Z613⟩,⟨(R u48 Z781 48),(R u34 Z1922 34),Z3399,(R u48 Z781 48)⟩,⟨Z1064,(R u98 Z2145 98),Z3739,Z1064⟩⟩,⟨⟨Z400,Z1375,(R u48 Z2450 48),Z3971⟩,⟨(R u69 Z646 69),Z1778,(R (R Z2938 u59 59) u61 61),(R u69 Z646 69)⟩,⟨(R u82 Z906 82),(R (R Z2005 u111 111) u119 119),Z3498,(R u82 Z906 82)⟩,⟨Z1135,(R Z2195 u59 59),Z3789,Z1135⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1230 u96 96) u120 120),(R u60 (R u48 Z2242 48) 60),Z3860⟩,⟨Z519,(R Z1470 u61 61),Z2623,(R (R Z4068 u32 32) u96 96)⟩,⟨Z720,(R u98 Z1836 98),(R u128 (R u126 Z3216 126) 128),Z720⟩,⟨Z970,(R (R Z2062 u112 112) u120 120),Z3596,Z970⟩⟩,⟨⟨(R u69 Z277 69),(R (R Z1282 u73 73) u81 81),(R (R Z2328 u111 111) u125 125),Z3897⟩,⟨(R (R Z562 u67 67) u73 73),(R u126 Z1533 126),(R (R Z2721 u55 55) u61 61),(R (R Z562 u67 67) u73 73)⟩,⟨Z750,(R u69 Z1888 69),Z3333,Z750⟩,⟨Z1027,(R (R Z2114 u73 73) u97 97),Z3686,Z1027⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1331 82),(R u63 (R u48 Z2385 48) 63),(R (R Z3946 u32 32) u96 96)⟩,⟨Z617,(R u98 Z1739 98),(R u56 Z2878 56),Z617⟩,⟨(R u48 Z790 48),(R u98 Z1937 98),Z3463,(R u48 Z790 48)⟩,⟨(R u18 Z1077 18),(R u98 Z2154 98),Z3759,(R u18 Z1077 18)⟩⟩,⟨⟨Z404,(R (R Z1392 u95 95) u123 123),(R (R u48 Z2459 48) u64 64),Z4017⟩,⟨(R u69 Z653 69),(R (R Z1795 u67 67) u97 97),(R (R Z2960 u123 123) u125 125),(R u69 Z653 69)⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),Z3524,Z917⟩,⟨(R Z1153 u55 55),Z2205,Z3809,(R Z1153 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z1177 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3830⟩,⟨(R u1 Z421 1),(R u60 Z1404 60),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4038⟩,⟨(R u69 Z664 69),(R u34 Z1802 34),(R u60 Z2968 60),(R u69 Z664 69)⟩,⟨Z937,(R u56 Z2017 56),Z3542,Z937⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),Z1242,Z2276,Z3868⟩,⟨Z528,Z1490,(R (R Z2646 u119 119) u123 123),Z4103⟩,⟨Z725,Z1852,(R u126 (R Z3228 u125 125) 126),Z725⟩,⟨(R u82 Z997 82),Z2070,Z3635,(R u82 Z997 82)⟩⟩,⟨⟨Z308,(R u18 Z1297 18),(R u48 Z2342 48),Z3908⟩,⟨Z590,(R u126 Z1546 126),(R (R Z2748 u119 119) u125 125),Z590⟩,⟨(R Z772 u111 111),(R Z1899 u97 97),Z3352,(R Z772 u111 111)⟩,⟨Z1051,(R u34 Z2122 34),Z3719,Z1051⟩⟩,⟨⟨(R u69 Z342 69),Z1355,(R u63 Z2396 63),Z3956⟩,⟨Z624,Z1754,Z2912,Z624⟩,⟨Z805,Z1958,Z3471,Z805⟩,⟨(R u82 Z1103 82),Z2166,Z3764,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,(R u48 Z2228 48),Z3835⟩,⟨Z498,(R Z1441 u96 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4045⟩,⟨Z675,(R u34 Z1813 34),(R u126 Z2998 126),Z675⟩,⟨Z950,(R u56 (R u48 Z2025 48) 56),Z3560,Z950⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R Z1256 u17 17),(R Z2299 u61 61),Z3882⟩,⟨Z532,(R (R Z1497 u95 95) u125 125),(R u60 Z2656 60),Z4114⟩,⟨Z736,(R (R Z1874 u5 5) u33 33),Z3318,Z736⟩,⟨(R u82 Z1007 82),Z2083,Z3644,(R u82 Z1007 82)⟩⟩,⟨⟨Z318,(R u18 Z1308 18),Z2362,Z3923⟩,⟨Z606,(R u63 Z1571 63),(R u56 Z2756 56),Z606⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1911 34),Z3385,(R (R Z776 u95 95) u111 111)⟩,⟨Z1058,(R u34 Z2134 34),Z3733,Z1058⟩⟩,⟨⟨Z395,(R Z1367 u59 59),(R u63 Z2402 63),(R (R Z3966 u32 32) u96 96)⟩,⟨Z631,(R Z1768 u33 33),Z2932,Z631⟩,⟨(R (R Z827 u96 96) u112 112),(R Z1982 u55 55),Z3493,(R (R Z827 u96 96) u112 112)⟩,⟨(R u82 Z1114 82),(R Z2191 u59 59),Z3784,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨Z159,(R u56 Z1201 56),(R u60 Z2233 60),Z3849⟩,⟨Z513,Z1458,(R (R Z2616 u55 55) u59 59),Z4059⟩,⟨Z716,(R u98 Z1827 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z716⟩,⟨(R (R Z966 u67 67) u81 81),Z2044,Z3579,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z244 69),Z1265,(R (R Z2323 u111 111) u125 125),Z3886⟩,⟨Z557,Z1506,Z2700,Z557⟩,⟨Z747,(R u69 Z1882 69),Z3325,Z747⟩,⟨(R u82 Z1012 82),Z2096,Z3682,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z323 u5 5),(R u82 Z1323 82),(R u126 Z2374 126),Z3934⟩,⟨Z614,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u126 Z2788 126),Z614⟩,⟨Z782,(R u34 Z1924 34),Z3439,Z782⟩,⟨(R u69 Z1065 69),(R u98 Z2148 98),Z3745,(R u69 Z1065 69)⟩⟩,⟨⟨Z401,Z1381,(R u48 Z2453 48),Z3975⟩,⟨Z647,Z1780,Z2948,Z647⟩,⟨(R u82 Z907 82),(R Z2006 u111 111),Z3500,(R u82 Z907 82)⟩,⟨Z1141,(R Z2196 u59 59),Z3792,Z1141⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1234 u96 96) u120 120),Z2253,Z3861⟩,⟨Z521,(R Z1471 u61 61),Z2636,(R (R Z4069 u32 32) u96 96)⟩,⟨Z721,(R u98 Z1837 98),(R u128 (R u126 Z3217 126) 128),Z721⟩,⟨(R u18 Z971 18),(R (R Z2063 u112 112) u120 120),Z3613,(R u18 Z971 18)⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1285 u73 73) u81 81),Z2329,Z3901⟩,⟨(R (R Z564 u67 67) u73 73),Z1534,(R (R Z2722 u55 55) u61 61),(R (R Z564 u67 67) u73 73)⟩,⟨Z751,Z1892,Z3335,Z751⟩,⟨Z1038,(R (R Z2115 u73 73) u97 97),Z3688,Z1038⟩⟩,⟨⟨Z334,(R u82 Z1332 82),(R u63 (R u48 Z2388 48) 63),Z3949⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z618⟩,⟨(R u48 Z792 48),(R u98 Z1942 98),Z3464,(R u48 Z792 48)⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),Z3760,(R u18 Z1081 18)⟩⟩,⟨⟨Z405,(R (R Z1393 u95 95) u123 123),(R (R u48 Z2460 48) u64 64),Z4018⟩,⟨Z654,(R (R Z1796 u67 67) u97 97),(R (R Z2961 u123 123) u125 125),Z654⟩,⟨Z922,Z2011,Z3525,Z922⟩,⟨(R Z1154 u55 55),Z2211,Z3813,(R Z1154 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1179 u95 95) u119 119),Z2223,Z3831⟩,⟨(R u1 Z423 1),(R Z1415 u32 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4039⟩,⟨(R Z667 u73 73),(R u34 Z1810 34),(R u60 Z2969 60),(R Z667 u73 73)⟩,⟨(R Z940 u17 17),(R u56 (R u48 Z2019 48) 56),Z3543,(R Z940 u17 17)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1247,Z2283,Z3875⟩,⟨Z529,(R Z1494 u95 95),Z2647,Z4104⟩,⟨Z726,Z1854,(R u63 Z3246 63),Z726⟩,⟨(R u82 Z998 82),Z2076,Z3639,(R u82 Z998 82)⟩⟩,⟨⟨Z309,(R u18 Z1299 18),(R u48 Z2344 48),Z3912⟩,⟨Z593,(R u63 Z1566 63),(R (R Z2750 u119 119) u125 125),Z593⟩,⟨(R (R Z773 u95 95) u111 111),Z1905,Z3380,(R (R Z773 u95 95) u111 111)⟩,⟨(R u69 Z1052 69),(R u34 Z2125 34),Z3721,(R u69 Z1052 69)⟩⟩,⟨⟨Z346,(R Z1363 u59 59),(R u63 Z2398 63),Z3963⟩,⟨Z625,Z1763,Z2920,Z625⟩,⟨Z808,Z1965,Z3488,Z808⟩,⟨(R u82 Z1107 82),Z2170,Z3765,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u56 Z1186 56),(R u60 (R u48 Z2229 48) 60),Z3837⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1442 u96 96) u124 124),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4050 u32 32) u96 96)⟩,⟨Z680,(R u34 Z1814 34),(R (R Z3015 u114 114) u124 124),Z680⟩,⟨Z952,(R u56 (R u48 Z2028 48) 56),Z3572,Z952⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R Z1259 u17 17),(R Z2300 u61 61),Z3883⟩,⟨Z544,(R Z1498 u125 125),(R u60 (R u56 Z2664 56) 60),Z4153⟩,⟨Z738,(R (R Z1877 u5 5) u33 33),Z3319,Z738⟩,⟨(R u82 Z1008 82),(R Z2089 u33 33),Z3651,(R u82 Z1008 82)⟩⟩,⟨⟨Z319,(R u82 Z1316 82),(R u126 Z2363 126),(R (R Z3925 u32 32) u96 96)⟩,⟨Z610,(R u63 Z1572 63),(R u56 Z2757 56),Z610⟩,⟨Z777,(R u34 Z1916 34),Z3392,Z777⟩,⟨(R u69 Z1059 69),(R u34 Z2135 34),Z3735,(R u69 Z1059 69)⟩⟩,⟨⟨Z398,Z1369,(R u48 Z2446 48),Z3969⟩,⟨Z634,(R Z1769 u33 33),(R (R Z2934 u59 59) u61 61),Z634⟩,⟨(R (R Z829 u96 96) u112 112),(R Z1983 u55 55),Z3495,(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1115 82),Z2192,Z3786,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1211,(R u60 (R u48 Z2235 48) 60),Z3854⟩,⟨Z516,Z1464,(R (R Z2619 u55 55) u59 59),Z4060⟩,⟨Z718,(R u98 Z1828 98),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z718⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2058 u112 112) u120 120),Z3582,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1268,(R (R Z2325 u111 111) u125 125),Z3895⟩,⟨(R (R Z559 u67 67) u73 73),Z1508,Z2706,(R (R Z559 u67 67) u73 73)⟩,⟨Z748,Z1886,Z3327,Z748⟩,⟨Z1023,Z2102,Z3683,Z1023⟩⟩,⟨⟨(R u69 Z328 69),(R u82 Z1325 82),(R u126 Z2375 126),Z3940⟩,⟨Z615,(R u98 Z1735 98),(R u56 Z2871 56),Z615⟩,⟨(R u48 Z784 48),(R u98 Z1932 98),Z3460,(R u48 Z784 48)⟩,⟨(R u69 Z1069 69),(R u98 Z2151 98),Z3756,(R u69 Z1069 69)⟩⟩,⟨⟨Z402,(R (R Z1389 u95 95) u123 123),(R (R u48 Z2456 48) u64 64),Z3976⟩,⟨Z648,Z1789,Z2958,Z648⟩,⟨(R u82 Z910 82),(R (R Z2008 u111 111) u119 119),Z3505,(R u82 Z910 82)⟩,⟨Z1146,Z2198,Z3803,Z1146⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1235,Z2258,Z3863⟩,⟨Z522,(R Z1473 u61 61),(R (R Z2641 u119 119) u123 123),(R (R Z4073 u32 32) u96 96)⟩,⟨Z722,(R u98 Z1839 98),(R u128 (R u126 Z3218 126) 128),Z722⟩,⟨(R u18 Z972 18),Z2064,Z3620,(R u18 Z972 18)⟩⟩,⟨⟨Z287,(R (R Z1286 u73 73) u81 81),(R u48 Z2330 48),Z3902⟩,⟨Z565,(R u126 Z1535 126),(R (R Z2724 u55 55) u61 61),Z565⟩,⟨Z752,(R u69 Z1893 69),Z3337,Z752⟩,⟨(R (R Z1044 u5 5) u17 17),(R (R Z2116 u73 73) u97 97),Z3697,(R (R Z1044 u5 5) u17 17)⟩⟩,⟨⟨Z335,Z1341,(R u63 (R u48 Z2390 48) 63),Z3950⟩,⟨Z619,Z1746,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z619⟩,⟨(R u48 Z795 48),(R u98 Z1943 98),Z3465,(R u48 Z795 48)⟩,⟨(R u18 Z1083 18),(R u98 Z2158 98),Z3761,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z411 1),Z1394,Z2488,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u69 Z658 69),Z1799,(R Z2962 u123 123),(R u69 Z658 69)⟩,⟨Z926,(R u48 Z2013 48),Z3536,Z926⟩,⟨(R Z1155 u55 55),(R (R Z2217 u111 111) u123 123),Z3826,(R Z1155 u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
