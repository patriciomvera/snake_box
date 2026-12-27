import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2078188 : Store4 := (node (node (node (node (node (lf 90119) (lf 102816082649227) (lf 14564368595) (lf 3359023)) (node (lf 3154255887) (lf 6863008549520194945170) (lf 105181121517887267174711324) (lf 3506539)) (node (lf 1253401) (lf 139101174472891) (lf 16175145129) (lf 10469810204)) (node (lf 53330676293661) (lf 15638012041) (lf 942167) (lf 131953878499386))) (node (node (lf 4764803079) (lf 1360113478899384334) (lf 14564384967) (lf 3375425)) (node (lf 114908697059469) (lf 3691405351) (lf 9298167940976811278492) (lf 3375485)) (node (lf 6107389979) (lf 1441187618913386528) (lf 68726792478797) (lf 14362632278)) (node (lf 1368227) (lf 14832771277) (lf 139104127525053) (lf 14630469699))) (node (node (lf 13745036271623) (lf 62125695688721) (lf 14564384969) (lf 3359055)) (node (lf 14161207443) (lf 12953395353) (lf 15101272225) (lf 117657408552976)) (node (lf 121508719730843) (lf 11953940565911115726914) (lf 1657386792259289136) (lf 13087653934)) (node (lf 1368103) (lf 6510223433) (lf 3514795) (lf 15369683030))) (node (node (lf 10403029131) (lf 864788446912512144) (lf 14832853203) (lf 3375457)) (node (lf 1677910023) (lf 103366643761306) (lf 2007269) (lf 119856968712216)) (node (lf 157232310435854) (lf 963880284776317062) (lf 134156727894226) (lf 123157516910646)) (node (lf 7046832169) (lf 1080978823225868432) (lf 3408159) (lf 138553498501216)))) (node (node (node (lf 1138823) (lf 837765199679471754) (lf 16443449557) (lf 3522863)) (node (lf 385039) (lf 4094074901) (lf 139103053766861) (lf 3375473)) (node (lf 10330573015638421454856) (lf 106115557138589) (lf 1630362445917470762) (lf 133051376877596)) (node (lf 88521223381137) (lf 7181393995) (lf 2007273) (lf 13087801408))) (node (node (lf 4765048839) (lf 96768768688294) (lf 972895731106496662) (lf 3506497)) (node (lf 6493974569610265067656) (lf 12282388647) (lf 15034171606) (lf 3506557)) (node (lf 981870491076804746) (lf 581699) (lf 139104396091627) (lf 1335397)) (node (lf 368675) (lf 14832738445) (lf 139104060407996) (lf 1597541))) (node (node (lf 84122371432583) (lf 62126769446953) (lf 14564368537) (lf 3539279)) (node (lf 7748434236364146507923) (lf 864791196094234776) (lf 1013430876934635680) (lf 128652524994576)) (node (lf 121508719730837) (lf 1679561) (lf 132506990543024) (lf 11677769774)) (node (lf 100617059377319) (lf 6510223377) (lf 3195149) (lf 138552827412566))) (node (node (lf 13624270987) (lf 32439284441139) (lf 14698569931) (lf 3514795)) (node (lf 5838659603) (lf 35738222026797) (lf 15571108006) (lf 131951596797976)) (node (lf 2214830097) (lf 7047028807) (lf 2007157) (lf 131953610063926)) (node (lf 15637749927) (lf 63228026200147) (lf 3522847) (lf 16241279077)))) (node (node (node (lf 1204363) (lf 4094009387) (lf 1761367) (lf 3424567)) (node (lf 95667109314694) (lf 12685058227) (lf 139103322218701) (lf 3506545)) (node (lf 1946378251) (lf 864795044787683484) (lf 130307900137643) (lf 12214255651)) (node (lf 123708011454621) (lf 1679437) (lf 2072701) (lf 12885729344))) (node (node (lf 10134610055) (lf 96218677297294) (lf 53332287348761) (lf 3195205)) (node (lf 7674638256168252833928) (lf 1499317) (lf 1585320401323098192) (lf 85771570872336)) (node (lf 1286173) (lf 1630403) (lf 1135039063399416036) (lf 16241279011)) (node (lf 434221) (lf 183623811153990) (lf 3195139) (lf 16107044931))) (node (node (lf 900812294652502150) (lf 132503030849705) (lf 14564270233) (lf 3277145)) (node (lf 10182981059645553156114) (lf 1414163272303001642) (lf 8929278099347788546210) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 1876173) (lf 7852679267) (lf 133052584837166)) (node (lf 12282355879) (lf 132506252353741) (lf 3326229) (lf 131956025983066))) (node (node (lf 9887797121271134789642) (lf 133602945179827) (lf 53332555817037) (lf 3342691)) (node (lf 118207768879251) (lf 68723570860077) (lf 1908841) (lf 95667980976156)) (node (lf 4362346521) (lf 7047028745) (lf 16443662517) (lf 12482797626)) (node (lf 1384585) (lf 133605092925651) (lf 3260709) (lf 138554169589866)))) (node (node (node (lf 1597587) (lf 1433647) (lf 5839151175) (lf 3506491)) (node (lf 82209907429036952849072140) (lf 2007221) (lf 139103053652125) (lf 3252619)) (node (lf 3959644179) (lf 35738221944865) (lf 1062978719843958954) (lf 12885426211)) (node (lf 319523) (lf 7315628109) (lf 1711436585662906428) (lf 133053792796736))) (node (node (lf 13355901063) (lf 35737416622121) (lf 14564384981) (lf 3342661)) (node (lf 5570256915) (lf 1499289) (lf 12986944727638820388896) (lf 102264245534736)) (node (lf 85837127663781805736280076) (lf 598083) (lf 1974385) (lf 100067235512366)) (node (lf 1482921) (lf 1712209) (lf 3326211) (lf 16912449603))) (node (node (lf 2885804043) (lf 106114751733905) (lf 1558296054712647754) (lf 3490139)) (node (lf 117108525703317) (lf 103916399648939) (lf 958565) (lf 102264782405656)) (node (lf 2214813711) (lf 5839052807) (lf 134706483716307) (lf 12214362166)) (node (lf 1384489) (lf 123709085524113) (lf 3244315) (lf 15369764960))) (node (node (lf 112160656171146) (lf 102816619585683) (lf 68725718605853) (lf 3342697)) (node (lf 819738705199775878) (lf 68723839311901) (lf 16175145129) (lf 13087506460)) (node (lf 6510092321) (lf 13490512009) (lf 16980549813) (lf 123157785346106)) (node (lf 58827831894059) (lf 5973385299) (lf 3211559) (lf 58827831894059))))) (node (node (node (node (lf 155655) (lf 129205167055019) (lf 14832804051) (lf 3408175)) (node (lf 122891) (lf 8929043885775664726162) (lf 139103322218715) (lf 3539307)) (node (lf 48929945346057) (lf 103916399665309) (lf 15638012073) (lf 15369207836)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 942135) (lf 133053390143546))) (node (node (lf 4764852231) (lf 1360112928808026126) (lf 14430134471) (lf 3408193)) (node (lf 114908697043081) (lf 3691405335) (lf 1843419) (lf 3391869)) (node (lf 85232590957988797898440714) (lf 175926222913568) (lf 68727060930605) (lf 14631067738)) (node (lf 1400995) (lf 15906513101) (lf 139104597410012) (lf 14631329882))) (node (node (lf 22541666164743) (lf 35737416605713) (lf 14564384921) (lf 3408207)) (node (lf 12013756563) (lf 1581225) (lf 15101206689) (lf 119856431841296)) (node (lf 103914654638229) (lf 1646787) (lf 132507057856689) (lf 117659421818926)) (node (lf 30239724216359) (lf 7583965257) (lf 3547567) (lf 128657222615126))) (node (node (lf 11476770955) (lf 1080969475564880040) (lf 14832853147) (lf 3408225)) (node (lf 3691192343) (lf 102816283967642) (lf 15638225095) (lf 123155503644696)) (node (lf 157231907782670) (lf 1646665) (lf 134156727894194) (lf 12214640694)) (node (lf 11879653543) (lf 1080987069898653840) (lf 3440927) (lf 15705350250)))) (node (node (node (lf 1204359) (lf 1053937981793255562) (lf 16443482325) (lf 3326257)) (node (lf 96216999387275) (lf 7852236853) (lf 139103053766813) (lf 3408241)) (node (lf 7969714099905612644488) (lf 139101174472885) (lf 1630362445917274154) (lf 138548935098396)) (node (lf 123705863938201) (lf 6107521035) (lf 2007257) (lf 117660629778496))) (node (node (lf 9597689991) (lf 792729753094504590) (lf 1777753) (lf 3522881)) (node (lf 7674566190327676371080) (lf 12282388631) (lf 1843297) (lf 3539325)) (node (lf 981886983818403986) (lf 614467) (lf 132507057873101) (lf 15704809578)) (node (lf 434211) (lf 15906480269) (lf 1139544861982818492) (lf 1876163))) (node (node (lf 92919001391241) (lf 62126769446929) (lf 15101272265) (lf 3162451)) (node (lf 1220629) (lf 1531963) (lf 1859683) (lf 131951059927056)) (node (lf 121508719730829) (lf 1745097) (lf 132506722107568) (lf 15369355310)) (node (lf 11745435815) (lf 7583965201) (lf 3326221) (lf 123159932829786))) (node (node (lf 11476885643) (lf 63225878470707) (lf 14698569883) (lf 3539297)) (node (lf 3691175943) (lf 35738222026781) (lf 127558517047462) (lf 133051108442136)) (node (lf 4362346525) (lf 5973352521) (lf 13724904574675183108148) (lf 133053121708086)) (node (lf 1450153) (lf 63228026216531) (lf 3178789) (lf 16242221170)))) (node (node (node (lf 1335435) (lf 4094042157) (lf 5973401683) (lf 3359035)) (node (lf 1187857) (lf 16443154611) (lf 123709890863261) (lf 3539313)) (node (lf 3959660571) (lf 1135012671898730676) (lf 129758144512202) (lf 12215148598)) (node (lf 123705863905425) (lf 5436448843) (lf 68726792364093) (lf 15369502784))) (node (node (lf 11208351879) (lf 1450033) (lf 53332287332377) (lf 3227973)) (node (lf 1812111379) (lf 1581239) (lf 1585320401323098144) (lf 10939924496)) (node (lf 33537051025429) (lf 1663171) (lf 1080994218402152652) (lf 16241680498)) (node (lf 10773348927599370633250) (lf 183623811153934) (lf 3227907) (lf 16107724912))) (node (node (lf 1138699) (lf 106114751783057) (lf 8265118743802991411352) (lf 3359067)) (node (lf 86321931657363) (lf 1414163272303001626) (lf 827491) (lf 10939990040)) (node (lf 8117414157133615939724) (lf 1876181) (lf 7852679251) (lf 138550143057966)) (node (lf 11745419399) (lf 123709085556881) (lf 3375385) (lf 133055537627226))) (node (node (lf 86321394720907) (lf 102816485367955) (lf 68725987057755) (lf 3178857)) (node (lf 118207768879239) (lf 68723570860061) (lf 1621353596925313064) (lf 100066027552796)) (node (lf 6509830169) (lf 14027399367) (lf 139104664576213) (lf 13087752250)) (node (lf 1908905) (lf 133605361377491) (lf 3309861) (lf 133057014022256)))) (node (node (node (lf 873787397950750854) (lf 26941189349415) (lf 5839151127) (lf 3522875)) (node (lf 82209907429036952849072136) (lf 16443220149) (lf 9298167940976811344076) (lf 3449251)) (node (lf 6107127827) (lf 1441187618913386528) (lf 129207784521898) (lf 12886237248)) (node (lf 352291) (lf 7315496973) (lf 1711436585126035516) (lf 138551351017536))) (node (node (lf 13356032135) (lf 62125695688745) (lf 123709622509769) (lf 3162439)) (node (lf 10403094675) (lf 12953493657) (lf 15101305049) (lf 105562780467216)) (node (lf 121506840682651) (lf 630851) (lf 1657386792527921232) (lf 102266258800686)) (node (lf 1876137) (lf 6510223437) (lf 3350935) (lf 119861129461846))) (node (node (lf 5033287691) (lf 132504104607913) (lf 1558296054712647706) (lf 3539291)) (node (lf 954862087250813074) (lf 103916399583387) (lf 1876195) (lf 105563317338136)) (node (lf 1812127759) (lf 12027664485213765386246) (lf 134706483716275) (lf 13087719478)) (node (lf 3288670247) (lf 132505178546321) (lf 3375389) (lf 128657893703776))) (node (node (lf 1171471) (lf 133603213631667) (lf 68725987057749) (lf 3359083)) (node (lf 963853893275631750) (lf 95509714816837451367415836) (lf 1908937) (lf 117658213859356)) (node (lf 53328528777241) (lf 14564335817) (lf 16443416757) (lf 12483076154)) (node (lf 90067113590792198824411146) (lf 6241853525) (lf 3162411) (lf 90067113590792198824411146))))) (node (node (node (node (lf 548871) (lf 129204361715851) (lf 16443416787) (lf 3457327)) (node (lf 3154239495) (lf 1482805) (lf 123709890977949) (lf 3244397)) (node (lf 10330320810210796666888) (lf 139100906021045) (lf 59930564976683) (lf 128653330300956)) (node (lf 53330676293657) (lf 1663051) (lf 712759) (lf 138550948364346))) (node (node (lf 2617434119) (lf 97318524510375) (lf 14430134423) (lf 3440961)) (node (lf 97317584773261) (lf 3691307031) (lf 1843415) (lf 3416479)) (node (lf 102814874558611) (lf 12953559201) (lf 110016382146554406048989228) (lf 15033172003)) (node (lf 1466531) (lf 14027432077) (lf 139104597409980) (lf 15033172035))) (node (node (lf 40134926082057) (lf 62126769446957) (lf 15101272277) (lf 3457359)) (node (lf 14161240211) (lf 1581209) (lf 123709890961569) (lf 123154966773776)) (node (lf 121508719763613) (lf 1679555) (lf 132506990739664) (lf 119858445107246)) (node (lf 30239724199943) (lf 5436416017) (lf 3383707) (lf 131955757547606))) (node (node (lf 10403045515) (lf 1080969475564830864) (lf 121510733439179) (lf 3473761)) (node (lf 5838675991) (lf 1548349) (lf 15638225063) (lf 15369175064)) (node (lf 1318945) (lf 5436416071) (lf 134156727763122) (lf 15369420854)) (node (lf 1384615) (lf 1080987069898621072) (lf 3473695) (lf 16107044965)))) (node (node (node (lf 1335431) (lf 1053944578863022218) (lf 14832803989) (lf 3162419)) (node (lf 96216999387271) (lf 7852171285) (lf 139103322218709) (lf 3457393)) (node (lf 1269787) (lf 139101174472861) (lf 1630361895557480490) (lf 11677319203)) (node (lf 106113677893777) (lf 981896882577490058) (lf 1908953) (lf 119859653066816))) (node (node (lf 11208302727) (lf 96768768688270) (lf 53332287348821) (lf 3547567)) (node (lf 7674638256168252850316) (lf 100617260679318) (lf 53332555800657) (lf 3383707)) (node (lf 981886983818403978) (lf 680003) (lf 139104127639757) (lf 16107044899)) (node (lf 368681) (lf 8707854109071898132620) (lf 3162371) (lf 15704342595))) (node (node (lf 110511187435657) (lf 91882494582086001678942224) (lf 123709622395033) (lf 3277139)) (node (lf 29138736029715) (lf 33539064487963) (lf 13060808269526108487714) (lf 133050571571216)) (node (lf 6936696433977169445004) (lf 1876169) (lf 1085497268139327664) (lf 128654538260526)) (node (lf 12282306727) (lf 62128917192777) (lf 3457297) (lf 15369715802))) (node (node (lf 13624369291) (lf 92487031301390908245950482) (lf 1810525) (lf 3162467)) (node (lf 5838659591) (lf 68723839311931) (lf 15570878630) (lf 138548666662936)) (node (lf 6509830173) (lf 5436416009) (lf 16980549875) (lf 138550679928886)) (node (lf 11879653513) (lf 63228026183699) (lf 3195173) (lf 16913309820)))) (node (node (node (lf 1597579) (lf 7315267629) (lf 5973401671) (lf 3391803)) (node (lf 44533509398541) (lf 1548469) (lf 139103322218653) (lf 3277173)) (node (lf 6107144219) (lf 1135012671898681500) (lf 129758144512170) (lf 12482723875)) (node (lf 1008911880453062808) (lf 6241755211) (lf 1711436585663037532) (lf 128655746220096))) (node (node (lf 13355835527) (lf 35737416622125) (lf 53332287234073) (lf 3260741)) (node (lf 1812127763) (lf 12282306713) (lf 1585320401323032608) (lf 95667175669776)) (node (lf 85835946946058649289785356) (lf 1728707) (lf 1135037413930598604) (lf 16912449571)) (node (lf 1384611) (lf 183623811121166) (lf 3260675) (lf 16241279043))) (node (node (lf 5033271307) (lf 132504104607919) (lf 1794139) (lf 3391835)) (node (lf 99516339626131) (lf 1414163272302936090) (lf 860261) (lf 95667712540696)) (node (lf 8117414155484147122316) (lf 1026937276964864194) (lf 7852679219) (lf 102266795671606)) (node (lf 12282290311) (lf 132505178579089) (lf 3424537) (lf 138553095848026))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 53332555816989) (lf 3211625)) (node (lf 118209782145171) (lf 68723839311925) (lf 1974505) (lf 102265050841116)) (node (lf 4362346513) (lf 14564270279) (lf 139104664576181) (lf 117660227125306)) (node (lf 15637749897) (lf 133605092909203) (lf 3326245) (lf 138554572243056)))) (node (node (node (lf 1006706695) (lf 1360113478899417126) (lf 5839052823) (lf 3326269)) (node (lf 79724190736521) (lf 16443154581) (lf 8265136760400524181660) (lf 3187075)) (node (lf 3959644171) (lf 175926223011888) (lf 1941613) (lf 1597603)) (node (lf 417827) (lf 14832738507) (lf 139104664527069) (lf 14362001475))) (node (node (lf 7305658333200028598407) (lf 35737416622097) (lf 15101272279) (lf 3211591)) (node (lf 10403111059) (lf 1581237) (lf 15101305041) (lf 9664225296)) (node (lf 121506572230805) (lf 696387) (lf 1657386792527921200) (lf 105564793733166)) (node (lf 1876149) (lf 7583965261) (lf 3449251) (lf 123159664394326))) (node (node (lf 2885902347) (lf 132503030800529) (lf 1558296054712582170) (lf 3244381)) (node (lf 1237015) (lf 103366643826858) (lf 1908965) (lf 13087473688)) (node (lf 157232310468630) (lf 14430052551) (lf 134706483585203) (lf 117659958689846)) (node (lf 7046766631) (lf 132506252353681) (lf 3391773) (lf 131956428636256))) (node (node (lf 3154255887) (lf 133602945163411) (lf 68725987057741) (lf 3391851)) (node (lf 963870386017198226) (lf 106115557187765) (lf 1908905) (lf 119857237147676)) (node (lf 35736342732817) (lf 15638077641) (lf 139104664330421) (lf 15369453626)) (node (lf 90068884478223274941366282) (lf 7852466261) (lf 3309867) (lf 90068884478223274941366282))))) (node (node (node (node (lf 9518817198302440800262) (lf 129205167022219) (lf 14832836821) (lf 3506479)) (node (lf 122887) (lf 4094074931) (lf 139103053766869) (lf 3285391)) (node (lf 10330573015638421454868) (lf 139100906021021) (lf 1630362445917470794) (lf 131951865233436)) (node (lf 53330676293649) (lf 6107537483) (lf 16443580633) (lf 12885450816))) (node (node (lf 4764917767) (lf 97318524477583) (lf 14430036119) (lf 3473729)) (node (lf 114910844559501) (lf 1396146124410372118) (lf 1794263) (lf 3473789)) (node (lf 102814874558603) (lf 106115489988768) (lf 110016824868412175078228012) (lf 15033720928)) (node (lf 1859747) (lf 15906611405) (lf 139104597278908) (lf 15033983072))) (node (node (lf 9740205152083120300038) (lf 35737416572945) (lf 123709622493337) (lf 3490127)) (node (lf 14161436819) (lf 1384601) (lf 123709890896033) (lf 15369109520)) (node (lf 121506572181645) (lf 1745091) (lf 132506990739632) (lf 123156980039726)) (node (lf 10846928731713944436742) (lf 7584096337) (lf 3326217) (lf 133055269191766))) (node (node (lf 11476787339) (lf 1466419) (lf 121510733439131) (lf 3490145)) (node (lf 3691175955) (lf 35738222026805) (lf 15571108038) (lf 128653061865496)) (node (lf 2214830105) (lf 5973286983) (lf 133605831098546) (lf 128655075131446)) (node (lf 11342766217) (lf 1728595) (lf 3490079) (lf 16108003440)))) (node (node (node (lf 1597575) (lf 8633913991695749628042) (lf 9003002018649834406036) (lf 3359031)) (node (lf 79174434898054) (lf 1482931) (lf 123709890928797) (lf 3482023)) (node (lf 1946378259) (lf 139100905971869) (lf 130307900334251) (lf 11678277678)) (node (lf 123705863938193) (lf 1053962173196812426) (lf 16376463576) (lf 123158187999296))) (node (node (lf 13355786375) (lf 96768768655502) (lf 53332287348809) (lf 3178821)) (node (lf 7674638256168252850312) (lf 12282405017) (lf 53332287299617) (lf 83572547584016)) (node (lf 981886983751221386) (lf 811075) (lf 139104396091597) (lf 16107462768)) (node (lf 434217) (lf 5033746447) (lf 3187075) (lf 15705071722))) (node (node (lf 110512261177481) (lf 97318524493969) (lf 15101272217) (lf 3293523)) (node (lf 46731190542357) (lf 33539064422427) (lf 16309379299) (lf 138548129792016)) (node (lf 8117288054694580748428) (lf 1745101) (lf 1990771) (lf 131953073193006)) (node (lf 100617059360903) (lf 62128917192721) (lf 3522833) (lf 128657491050586))) (node (node (lf 13624500363) (lf 102816619602099) (lf 53332555817045) (lf 3309923)) (node (lf 5838921751) (lf 68723570860085) (lf 15168225446) (lf 10469269532)) (node (lf 2214797329) (lf 7047159881) (lf 16443662549) (lf 105565599039546)) (node (lf 15637815465) (lf 102158438002440724053245970) (lf 3227941) (lf 131957099724906)))) (node (node (node (lf 1335443) (lf 7315234829) (lf 5973401623) (lf 3473723)) (node (lf 82209907356971112272592904) (lf 1482901) (lf 139103053717661) (lf 3309941)) (node (lf 50031738724379) (lf 1581121) (lf 129758144315562) (lf 12483584058)) (node (lf 1008911880453030032) (lf 7315497035) (lf 1711436585663037500) (lf 131954281152576))) (node (node (lf 11208417415) (lf 62125695688749) (lf 12691760790363645214744) (lf 3293509)) (node (lf 3422740499) (lf 1499305) (lf 1585320401054597152) (lf 100065222246416)) (node (lf 85837127663781805736280084) (lf 1859779) (lf 1135039063399366860) (lf 16912769148)) (node (lf 1482915) (lf 183623408467982) (lf 3293443) (lf 16241942642))) (node (node (lf 1812062219) (lf 132503030849681) (lf 51133398212635) (lf 3473755)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 893029) (lf 100065759117336)) (node (lf 8117414157133615890572) (lf 1630279) (lf 7718199347) (lf 105565330604086)) (node (lf 6715398561535624495238) (lf 132506252353737) (lf 3522841) (lf 15033213024))) (node (node (lf 112159850864778) (lf 133602810945683) (lf 68725718605909) (lf 3309929)) (node (lf 118209782145159) (lf 68723839311917) (lf 16175145161) (lf 105563585773596)) (node (lf 6509830161) (lf 15638012103) (lf 16980549845) (lf 119859250413626)) (node (lf 1400875) (lf 8043744303020015894674) (lf 3162407) (lf 138554706460786)))) (node (node (node (lf 2617319431) (lf 1360113478899417102) (lf 14564384979) (lf 3350935)) (node (lf 97316511015053) (lf 1499191) (lf 9298167940976811344028) (lf 3219847)) (node (lf 6107127819) (lf 175926223011872) (lf 68727060930667) (lf 14362001443)) (node (lf 811043) (lf 15906480331) (lf 139104664527037) (lf 14362894422))) (node (node (lf 1122313) (lf 62126769446959) (lf 123709622509721) (lf 3342663)) (node (lf 12013723795) (lf 1482905) (lf 15101272273) (lf 13087408144)) (node (lf 121506572230797) (lf 696393) (lf 1657386792527724592) (lf 11677491246)) (node (lf 125356406538402) (lf 5436448785) (lf 3482023) (lf 14362124374))) (node (node (lf 5033517067) (lf 132504104607889) (lf 1558295504352788506) (lf 3318163)) (node (lf 1677910035) (lf 103366643826842) (lf 1941733) (lf 117657945423896)) (node (lf 157232310468622) (lf 14430036103) (lf 133605898215603) (lf 119858981978166)) (node (lf 3288670217) (lf 1008921229187940496) (lf 3359007) (lf 133055940280416))) (node (node (lf 139279) (lf 133603213598867) (lf 68725987057693) (lf 3457387)) (node (lf 963870386017198214) (lf 106115557187741) (lf 16175145161) (lf 123155772080156)) (node (lf 53328528777233) (lf 15638143177) (lf 9298262528114529304756) (lf 128655343566906)) (node (lf 90068884532266470469812234) (lf 7852433429) (lf 3326251) (lf 90068884532266470469812234))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe636282410e8d 0x1fee120824b0e79 0x1fec35a823f0d75 0x1ff61e383b08ff7) (w 0x177a3ffc37b06a9 0x200e31088018d5a 0x1ab4310480582ba 0x2026090815c900f)) (q (w 0xc8c315c5c30c55 0xc8c2e086289017 0x43416f480d8bce 0x204626784e6901f) (w 0x12da409c6ad0c01 0x2004330481582f2 0x184a40cc161102f 0x61c25b46138d5a))) (q (q (w 0x207640386009037 0x17a240fc6ad0d11 0x1a6434245e98b86 0x149e1a085270c66) (w 0xb82410c2030461 0x87c086882383ee 0x17142ef860102be 0x180640986888b8b)) (q (w 0x1792412c23f0645 0x57a413c6050d1e 0x20ae0bc88298242 0x1b12416c1f9043d) (w 0x6a417c17902ea 0x1832418c1a504fe 0x6cc13685eb0d3a 0x1836176831c84db)))) (q (q (q (w 0x582419c02d00a1 0xa0241ac17301c6 0x184c3104837851e 0x20ee29485449073) (w 0x13d441ec1d109d1 0x20fe3cb873d0eae 0x582420c56d0ac9 0x1e12421c3211006)) (q (w 0x6fa422c79b05fe 0xc1c3b748478576 0x198a422c845061a 0x12d4424c6a30d4a) (w 0x213627f858e9097 0x213e3cf87210035 0x18a4428c6690ccd 0x191242ac4b510a7))) (q (q (w 0x19a432346458d1e 0x184242bc6070c8f 0x205c25a45bd8b7a 0x1a8c35286228c23) (w 0x194e356865290b3 0x170430c485b8cc2 0x217e352861490bb 0x217432c48618bc2)) (q (w 0x1e8c391801a90bb 0x1e8e32986a08e47 0x1c6e3c4871b0035 0x1c9e39387a70035) (w 0x1c5e3b987170035 0x17d41a085bb0c71 0x124424683548ee7 0x211e160884690c7))))) (q (q (q (q (w 0xc82432c1d10451 0x16fc302486790a6 0x21a631382210c0b 0x4ae09680110255) (w 0xb4a096c6ad0c1d 0x13842d1460f84ce 0x207c2ef486b89be 0x1e2c2c287568bbf)) (q (w 0x1d6c389801a90db 0x18262e186088e27 0xab2437c5850ed9 0x12241aa487183a2) (w 0x21d635286a290e7 0x211a2e0c5c10bcd 0x6fa2f3c7ed0e6e 0xd02390c7c10e42))) (q (q (w 0x13842d248478c5e 0x1cdc0df487789be 0x16ec2fa47378fda 0x13842b145bb8366) (w 0xb7243cc4db0beb 0x145a43dc2df00d6 0x16043cc487d8406 0x16143b0487f8f16)) (q (w 0x220e2b685629103 0x8ba442c4cf0a29 0x1ab4320488783a2 0xed4445c6611113) (w 0x223e3528654911b 0x1fd2448c4cf0acd 0x15b42c7489389ea 0x225e32285e4912b)))) (q (q (q (w 0x13d43e24899876a 0x72c27c84ec9137 0x227e0e884ec913b 0x1c2a450c1d10461) (w 0x13ba451c2ed05d6 0x582452c331066e 0x1d0400d48a7901a 0x13842b048a98e1e)) (q (w 0xdfc2a548ab89b6 0x16fc34648ad86f6 0x1f8423c87ca915f 0x1ab433d48b18dfe) (w 0x22ce11e83228d5b 0x2a245ac6010a79 0x14d245bc06300ce 0x7cc2a585470746))) (q (q (w 0x201c33d48b98376 0x9860f582608cf7 0x1a82403c859063d 0x137c29a48bb8d5a) (w 0xa3c14a82de917b 0x2306310831e917f 0x16b2461c83905a5 0x1c2f588c58d3a)) (q (w 0x207419048c78366 0x16b400348c9843e 0x21d434545ad8b5e 0x1a2e2b485968b5f) (w 0x1854465c6a50c05 0x20e641c82d48c2b 0x146a2e1c5c30c35 0x190230dc06700d2)))))) (q (q (q (q (q (w 0x16fc3134641903e 0x207e0fb82308b7f 0x168a2dfc5bf0d19 0x121c439468d8a52) (w 0x21ce45a821e890f 0x185c45ac68f0cfd 0x233e0fc850a919b 0x233628588cd05a9)) (q (w 0x16a2468c6a50cf9 0x87a469c2e50a3a 0x232c33e46018c02 0x18bc34e864a8cfb) (w 0x1d3c11e86ca8c97 0x166a465c219047e 0x147c29f48d58a3e 0x236617986f691af))) (q (q (w 0x15fa46dc44b06a9 0xc422bfc58f0532 0x15a42c748dd8522 0xa3c16448df89e2) (w 0x1b74369801a91c3 0x1b7614a83268da7 0xd0400388c50c5d 0x6d60da801a918b)) (q (w 0x15fa1ebc3d706a9 0x158a471c58f09c2 0x9ec15648e58996 0x23a613d82e291cf) (w 0xd823b9c7730365 0x219c25948eb86ea 0x127c1a784a091db 0x12861e784b6893f)))) (q (q (q (w 0x1582348c6690d21 0x11042c748ef8816 0x7cc2c745038a06 0x57440b84b291e3) (w 0x23d6072815c91e7 0x178247bc27b0acd 0xe2c46248f98d4a 0xdcc27648fb870e)) (q (w 0xbe418f48fd86fa 0x14d61d3853491ff 0x142480c51f0a0d 0x152a017c02f06f2) (w 0xbb43b6437989ea 0x195647c86549207 0x23e6090845d1012 0x111e226844706a9))) (q (q (w 0xf5a226c44511b5 0x45422e43d787a2 0x14d42a248db8712 0x19fc34786568a6b) (w 0xe2428684590cff 0x241e40b84b6920b 0x1fc1e4890982be 0x2436089815c9217)) (q (w 0x2c4056802b00a1 0x146239845c8057 0x116c487c85b0965 0x199e34886669223) (w 0x14fa348c27b0ac5 0xf1c25a4913878e 0x12dc44583b0922b 0x246617282e0922f))))) (q (q (q (q (w 0x14ea48dc90702b9 0x13e4274491d878e 0xf1c3a7491f839a 0x248e2b785609243) (w 0xd02492c3070de1 0xec27446398c72 0x216642c859a924f 0x23fa40bc81702b9)) (q (w 0x24a6259866b0c56 0x24ae29d86670961 0xb9417982dd0e75 0x24be320853a925b) (w 0x572498c85b0969 0x1a74317493381de 0x13a2317c3410cda 0x6fa336c4fd03ca))) (q (q (w 0x161439c49358ae2 0x13f40e684e8926f 0x158c14781be9273 0x1d2c387866d126a) (w 0xf1c258470f899e 0x18ce3198340926b 0x1a8c35286631269 0x13a401d83608d47)) (q (w 0x24ee278893589ce 0x168a49ec4f50b1d 0x48416b493f8ada 0x61e0c386b49283) (w 0x15924a1c18f0d69 0x53a4a2c57104e2 0x48422e494781b6 0xf2c4a184c89293)))) (q (q (q (w 0x18dc1a049438772 0x252e26585608c6f 0x12d24a6c3d50a91 0x5dc03f83b31116) (w 0xa3c2b2494f8792 0x454492873a92a3 0x192c1a049258242 0x223644684b68c97)) (q (w 0xe3232cc6690cb1 0x19a628a851300de 0x1d4a4a9c48d0b45 0x255623684730b46) (w 0x15124abc3b9096d 0x1fc0af495989ea 0x226644c815e92b7 0x79c419495d80fe))) (q (q (w 0x75e0d081d683cf 0x13421fbc33507ed 0xcc41b044d1834e 0xa0e0d2828286c3) (w 0x832104c1a30411 0x68c105420d8346 0xe36199838c8417 0x83a140c1a50501)) (q (w 0x137c299420f8346 0xe3e199838e8a67 0x14c229bc4df0a6d 0x69441b453189be) (w 0x20de19888ea9067 0xd6a0fec19b03f9 0x66c0ff435b8652 0x13ce26a84f283ff))))))) (q (q (q (q (q (q (w 0x14922b5c4d90ad5 0xcb41f7452589ae 0x66e0cd81fa87df 0x13320e3c199038d) (w 0x674136419f833e 0x9b619588fa83f7 0x1a266c5b7000d 0x16c400345b78b72)) (q (w 0x16ce2d980068b63 0x6ca003c5b5000d 0x17b40d945b58bd6 0x17ae2f781b28b73) (w 0x6ca2f6c5f10365 0x18c41a041b38be6 0xd0631a83408bdf 0x17522eec6a50bb9))) (q (q (w 0x1a3c2e645d58d36 0x173e31685ce8b9b 0x18ea2ebc62d0bad 0x1a742fb45f18d3a) (w 0x17de34e85fa8be7 0x16c22e4c69f0b91 0x1a7c2dc45b18d3e 0x17be34f85ee8b73)) (q (w 0x17aa2d9c6990b65 0x1a6431945eb8d32 0x1e34380068bf7 0xd022f6c6870bd9) (w 0x197c32743418d0e 0x133632f84cc8c5b 0x171a318c65f0c6d 0x187c2e545c78c3e)))) (q (q (q (w 0x174630f85d08b97 0x182a2ffc61f0bfd 0x187c30e460b8c3e 0x16de30f85b68c3b) (w 0x6a0d0c1a10035 0x69c00d41b7836e 0x68e0d1801a834f 0x6a0d2c1a50035)) (q (w 0x1ccc00d461f8e52 0x18d6397801a8c67 0x6a31bc72b0035 0x340df401b8d66) (w 0x4e00981be801b 0x6fa00bc017037d 0xcbc0cf41bf8e3a 0x136c268419f89a6))) (q (q (w 0x69e19b81a689a3 0x6fa30fc7a90c3d 0x1edc31941bf8f56 0x18d63d986348c67) (w 0x6a31bc7af0c6d 0x5dc485401b8d7e 0x193e42f82d28c77 0x692155c2ab1065)) (q (w 0x117a32fc013001a 0xbac18f46878712 0x1a661c488f88d1f 0xb8a34dc06b0415) (w 0xb3c285469d8416 0x236c32a88f4859f 0x57a34fc6d5022a 0x193c2f046a58caa))))) (q (q (q (q (w 0x1ace20188ee8c9f 0x10162b184050acd 0x11b424988db0de1 0x57a38ec4a30e8a) (w 0x1cae1db8729912e 0x254a397c65508bd 0x3a42db47338a66 0x16ea074c16101da)) (q (w 0x1e8c22e40ed85ee 0xbcc23c81170b36 0x1eae2b7893c8f53 0x132c46d867f1201) (w 0x11b424786b30de2 0xaa427748eb8712 0xd5c2658739080a 0x1ab41d889010b0a))) (q (q (w 0x13c429d86891112 0x147c3a1856f0b1e 0x1a7a477c74d0e9e 0x1bc40b2819308f2) (w 0xf2c4a184c90d6a 0x1d3c47588ef0772 0x1d0c3a0874b06aa 0x128c3a28389094a)) (q (w 0xd543d5870f0e9a 0x252a34fc7410e96 0x23ae22f850707ce 0x1d4c2b987ab0e65) (w 0x1d043a583550d3e 0x1d2c3a0844d0e1e 0x1ab426585068d3f 0x216642c83208e67)))) (q (q (q (w 0x7dc39c827b1259 0x1cec28585850b36 0x194c3d488b50d42 0x1c7437887a98cae) (w 0x12943a1846d0926 0x1ea446d471d8712 0x24ea3d4c38908f2 0x1a24480853b0996)) (q (w 0x147c321888911a2 0xf4c0c784c891df 0x23bc1d9807f0d6a 0x1c743d486f11286) (w 0x1d0c34f87410a3e 0x1c3c3a68389094a 0x23be27a85348e3b 0x256247dc3d10e96))) (q (q (w 0x242e3a187a90a3a 0x6440c7826106f1 0x23ec264890b0de2 0x129438e874f07a2) (w 0x1644387874d0d3e 0x1c7606383f684c3 0x54a33fc67f08bd 0x24da47dc2e5021a)) (q (w 0x24b625287430566 0x2b449bc2330641 0xb7c35a82e500ea 0x584086807b00fe) (w 0x39431585e911ea 0x161c2b1493b82e2 0x1a0c48084cb126a 0x1d0c3a0827b1276)))))) (q (q (q (q (q (w 0x230640088c08b0f 0x161c39d82ed1012 0x1cf40b885850e72 0x113c36a80e5125a) (w 0x1d0c1c487a90de2 0x147c25284bf0982 0x1c3c3a6869f0e9e 0x34454458784c2)) (q (w 0x15923d4c013002e 0x24b613388a987ce 0x1a0c49dc5e902c1 0x394283816f00fe) (w 0x1b5428e84cb0d6a 0x113c2a2893504be 0x1d0c3a084f506f2 0x1a7c1e882610712))) (q (q (w 0x1c3c3a68587094a 0xc8447d88f49287 0x141c341862b0bd2 0x14741d584cb02e2) (w 0x151449a82330daa 0x1cf427a8379089e 0xe2448586f11286 0x129426084bb0e86)) (q (w 0x1d04130858707a2 0x986387874d0d3e 0x1fc1e587290765 0x194c35688ea87a3) (w 0xb942cf831f0c42 0x99c47245878a3a 0x217c46882d30a0e 0x1bc40b388f50bc2)))) (q (q (q (w 0xb94180830d0e76 0x1cf40b885868b3f 0x132422786d50b3e 0x1d341c484a50e86) (w 0x24941d1851d0e1e 0x124449f856d0b4e 0x167e13087530d3e 0x59419285870e79)) (q (w 0x24fc2d389250b3e 0x1d4c24883890ada 0x1a7c387874d04c2 0x1474119885884c3) (w 0xc9627a85450a96 0x1d122c3c3010b51 0x1eaa130c2610946 0xfb4136459f888a))) (q (q (w 0x1a7e315831e84db 0x1162394c65508b5 0x19041d848598712 0xc1c2d348e58a76) (w 0x23ee01981a091d7 0x14ea485c16f11e9 0x4340ae49258a3e 0x252e29985a29287)) (q (w 0x16fe19185bf0a81 0x254e08a847908b5 0x36a14dc29b0b51 0x2ee0ab81530176) (w 0x8cc1ea81870641 0x206a0c3c5470a8a 0xf5431486b510a2 0x1ea20c3c545030e))))) (q (q (q (q (w 0xee40c347a98e96 0x1cf43d484f90a8a 0x16a42ba82e5061a 0x1bc4236852f12aa) (w 0x604476418788ea 0x192e32583ee9037 0xd524aac02306b5 0xec24afc4970932)) (q (w 0xc7a4aac3b312aa 0x1a142924961830a 0xd7427b84e68a4b 0x258e1f3845a8d0b) (w 0xfba4b2c25f064d 0x18b433749678172 0x141c05c819f07de 0x194c356805108b2))) (q (q (w 0x1cf2316c5950d42 0x25a6119825f0646 0x259e028896708b1 0xf242a489690d69) (w 0x19144aa83b9095e 0x259c32d86570c56 0x17bc1a0863d0c9a 0x1cfc3a4862d0a42)) (q (w 0x8cc19144af8712 0x259e12f854a8e93 0x18f41f7833f12a9 0x2e400385b10c9a) (w 0x117422c80570046 0x222432983b10766 0x144a003c4b10cc2 0xfc42b040b9899e)))) (q (q (q (w 0x634193433f8ae6 0x15ce18787a887df 0x12062fd865d0901 0x12ca2fdc5bb0cf1) (w 0x19362cc863d9092 0x13a232ec3850765 0xb82424c4ef06ee 0xbac40d49698602)) (q (w 0x2e41ce86689037 0x18440ae4669899e 0xdec1bf883a92d7 0x20ee09382e086f7) (w 0x254a4b6c5370a25 0xeca4b7c5e1111e 0x1ca40ae4971912e 0x25ce34f866a8e53))) (q (q (w 0xc9619283b9096a 0x168a4bac03b03ad 0x25d427349778a5e 0x10e41aa497589d2) (w 0xdd449a49798882 0x11241aa497b89ce 0xe843ff444988a2 0x14ac2a24451880e)) (q (w 0x26c08181608fff 0x25f6176831e8207 0xc8233bc67709e5 0xc142d3497f85da) (w 0x30c14149818af2 0x139a141c2dd05c2 0xee41bc498389e2 0x165446f853a930b)))))))) (q (q (q (q (q (q (q (w 0x198c43a8665115e 0x261e15b87a891bf 0x9bc16f49898562 0x262439c498b8606) (w 0x1d463a885831313 0x14a428081eb0a8d 0x261e4c38738931b 0x9b24c7c80b0c91)) (q (w 0x15cc2d3426d87d2 0xfa623684750de2 0x1ffa2b9c85b08b9 0x162c2b147ff87ae) (w 0x1c3e38787509323 0x25d2403c8070b31 0x121c49f49938cda 0xdd41bf8810932b))) (q (q (w 0x266627d858e932f 0x1cfc00384f51241 0x147c49549218e1a 0x13d43a7492b878e) (w 0x1d34278892b1337 0x19aa495c4730856 0x614259899d9016 0x259c2a5873d0466)) (q (w 0xf1c1e4874f0d6a 0x1c3439f80070772 0x1b54003c7510a9e 0x1d341c484110886) (w 0x1ad649584730856 0x12a2386c2ed0649 0x1c3c3a986b508aa 0x13f41f446b58e8e)))) (q (q (q (w 0x214c25b43e99242 0xf1c39e8185063e 0x1bc43a782e5061a 0x11b423a81870b4e) (w 0x110c36a83e9000e 0x1d2c3a0841112f2 0x10ac3a683890a9e 0x11620c3c7510ada)) (q (w 0x222432987fd0832 0xfa61e384b10cc2 0x1bc63a185851311 0x1c3c3a386b5030e) (w 0xecc0ac845c830f 0x12d434488890ca6 0xf1c28f88df0a76 0x1d344cd84730712))) (q (q (w 0xfe422c415989e2 0x12c4350862d0ca6 0xf1c28f88df0b2a 0x1ad620884730712) (w 0x248636a82c70f51 0x11cc3a68389000e 0x147425740078ea6 0x153c21a84330c5a)) (q (w 0x248423983890ea2 0x1d3c2b88411000e 0x5642c785690d6a 0x1d442a7874d0ea6) (w 0xfa420a88e4800f 0x13d43a783c70a3e 0x566239838909e2 0x1cec22e827b101d))))) (q (q (q (q (w 0x198417282ed0ca6 0x10c40c284b3100e 0xae415986d50e7a 0x11cc3a8858f0ad2) (w 0x1d0c2c2873902b2 0x1d341c48753000e 0x56614a87a8800f 0xd5434487330d65)) (q (w 0x169428e83a70a76 0xf1c27d81590b4e 0x23c41c4874b0e82 0x1d442b6858f09e2) (w 0xfa6172869e82b3 0x163c3a681591335 0x61c3a880070ada 0x572003c70f0e8e))) (q (q (w 0x129c378415981c6 0x67a003c0070e8a 0x214434041878c5e 0x18b60c284b6895f) (w 0x2492317c27b05bd 0x9d42b2469f878e 0xc1c24e46b58ae2 0x1b562b6893f0b4a)) (q (w 0x1bc62b0871d0ac5 0x1d4400384fb04c1 0x1c760ad845a8e1f 0x163c2b88585130d) (w 0x112c38784a50e86 0x1e3a8800704c2 0x2662130c0e5114d 0x14bc224470f8ada)))) (q (q (q (w 0x1cee0ed87728e67 0x14fa3a0c2b91325 0x9242dd47478cce 0x3bc0b045bb848a) (w 0x18c434b856a8e97 0x1d3627884ec8d2f 0x1a5a3a7c5e91011 0x166c2ca828b07fa)) (q (w 0x1d460f5854a8517 0x1d0213bc2770ac9 0x203e267875389ea 0x15020ebc1e303ad) (w 0xf3c25088e58cce 0x249641882de9243 0x169a495c85d05a9 0x191c34049878aea))) (q (q (w 0xf3c3a384a09313 0x128647284b6879f 0x24523a3c1f70a11 0x74c11748e590a2) (w 0x1db418386f29337 0x12da4cfc47308ea 0x24a24d0c3b5082a 0x11fc476492988fe)) (q (w 0x22241da49a385f2 0x146a4d3c621134b 0xe2422e49a9899e 0x85610a859a9357) (w 0x26b608c811d0b6d 0x16d24d7c2f5063d 0x13324d8c2350472 0xd524d9c11b023e)))))) (q (q (q (q (q (w 0xc7a247c493091e 0x8e40d949b585ce 0xa4417149b7846a 0x4c38949b985c2) (w 0x75a4ddc765002e 0xb820ebc033044e 0x11d448842278606 0x26ee00689ba937b)) (q (w 0x15824c1c4cb1305 0x8ba204c4090802 0x95c1ef49bf811a 0x270e12b822c9383) (w 0x12c24e2c20305c1 0x10222b9c1210ae6 0x10041fb49c7899e 0x272e14885a69393))) (q (q (w 0x1ffe22287ff0899 0x13a24e6c257045d 0xe2428649cf8396 0x12cc42d84588a1b) (w 0x274e13a82dc93a3 0x146c28a839f0719 0x222e44583b293ab 0xb7a4ddc7651375)) (q (w 0x4940a849d784fe 0x2b40f6802e93b3 0xc244dd402f8156 0x35606a89d88613) (w 0x2c40fa83810055 0xe0629b80b883eb 0x276613a85710ac5 0xb724edc1cb0451)))) (q (q (q (w 0x57a061c2e10186 0xb9416a49dd822a 0x235c0fc860093bf 0x20e641c83208c03) (w 0xa020d2c0bf0349 0x27862b385610526 0x278e0d181a10461 0x5f6175817d0641)) (q (w 0x142a4f2c2090a35 0xdfc276467d8cfa 0x235c33384b886ff 0x16941d3849c8973) (w 0x10ac2c749e78b4e 0x207410e49e98ad2 0xcc01a84ee903b 0x27b6456835493d7))) (q (q (w 0x1f3a4f7c4f509d1 0x15b434849f18a2e 0x146416c828093e7 0x168c2d2839d0522) (w 0xb6428c49f58a5a 0x11962d185a508ca 0x146c16c84610b4d 0x25e4378883308d2)) (q (w 0x158406389f5066a 0xb66204856d0ac6 0x1bc436a843f0591 0xa042d284650602) (w 0xb640de81bb09be 0x158406389f50812 0x197a16cc56d0ac6 0x23c42c7828f09ba))))) (q (q (q (q (w 0xcd406382d908cb 0xb662b685630ac2 0xe7e28a839f0a35 0x11a635c83cb12b9) (w 0x150228cc23f10e5 0xf2c36246d58796 0xf1c44584b690e7 0x27d611f88a69117)) (q (w 0x27de3c781770d75 0x12ca4fcc5850f79 0x16344bd49fb88fe 0x27f62b08335083e) (w 0x22b24ffc0e3114d 0x16143dd4a0183d6 0x27f42324a038ebe 0x158c2b08335018e))) (q (q (w 0x27f61e383b288cb 0x14de1cf85370a29 0x1fac009800d0c65 0x4c0068716940b) (w 0x6841144a078efa 0x6fc009800d0346 0x8a403288fa9413 0x5c5034065845a)) (q (w 0x196061806491f7 0xb82503c0171411 0x5c38d406580ca 0x28263c9800d0026) (w 0x151c2a583a31179 0x283642483609417 0x13a2507c4cf09dd 0xa5416e4a11899e)))) (q (q (q (w 0x28560f589da9427 0x1c2a509c28f1425 0x12da50bc47308ea 0xd3c1ef4a19878e) (w 0x28761eb854a9437 0x287e3bc84750de9 0xec2510c8890765 0xe241d94a238712)) (q (w 0x73e0e782ac944b 0x289e15e82c30019 0x285c37e847f0fa9 0x28a62b685a4942f) (w 0x2a405783a500f1 0x28ae1d3853280f3 0x146a516c20313a9 0x15a44544a2f8406))) (q (q (w 0x22c650b88b09153 0x285e4eb80c50ac9 0x28ae2d28a2b0b4d 0xd52518c2031415) (w 0x8ba1e9c3d307b2 0x286a519c031006e 0xd241f24a1b8696 0x19c10643e387c6)) (q (w 0x79450a83e5845e 0x18841914a3583d6 0x14a414d868c946f 0x1a3627a85468537) (w 0x28e62bc83050b49 0x28ee2bc82950b4d 0x169a51ec3db06a9 0x7e42844a3f861e))))))) (q (q (q (q (q (q (w 0x290e27e84e89483 0x1fc2522c2a91091 0x19c1144a478712 0xeac03b4a49845e) (w 0x5440ab85a900c2 0x5660b381589497 0x289c00980170c6d 0x293616182bd0fc6)) (q (w 0x293e26d81cb140d 0xd4c26e84530b1d 0x692528c34d09c2 0x69616f82e10402) (w 0x17cc2f78005038d 0x77427986730cea 0x96c4dd400589aa 0x17ce12c89ba84b7))) (q (q (w 0xd52339c08902c1 0xd3c2294a538afa 0xcdc2684a558692 0x20be41789f689a3) (w 0x197a06ac30301a9 0x3dc0e7465f802e 0x192e196864a839f 0x268a26cc4d90d2d)) (q (w 0x2c07f46978302 0x1bc1c640fd81fa 0x197a07fc5130a2a 0x9fc50b465f837e) (w 0x23ee3be88fa84ff 0xd824d1c5290ed1 0x249e40884cf124e 0x1b3a4fbc8510965)))) (q (q (q (w 0xf243584a178792 0xf961f2822894af 0xd4452cc4df01fd 0x151a52ec4db14b7) (w 0x142252fc4dd09be 0x1bc1044a618a3e 0x1dca037c5150a26 0x17ec27940cf819e)) (q (w 0x1dce00b89e28bf7 0x25c24f1ca0d09dd 0xbf450349718712 0x2f605e82de941b) (w 0x69a34dc69b05bd 0x136c0068013002e 0x2996137865e94c7 0x4a2533c0170341))) (q (q (w 0x1b606182e100da 0x147428f887d0ecd 0x29ae101806494d3 0xcdc199834512d9) (w 0xfce1f9856092db 0x43e088810f0b6d 0x235a536c0e10b6d 0x8c22d7c8d50b5e)) (q (w 0x9ec16e4a6f811a 0x29ce1af84ec94e3 0x286253ac8af1239 0x186c4104a7790a2) (w 0x116c45485988c37 0xb0c15e8a629153 0xac415b8a6294f3 0x29f6434831c94f7))))) (q (q (q (q (w 0x1b9400980170da5 0x582369c6e5001a 0x3431b441d883a 0x18de3f180170026) (w 0x29fe00b800d0345 0x20a4540c1130df9 0x19f44164a8382be 0x13d44ba467d83f2)) (q (w 0x23360fc88cc950b 0x2a02543c3890f95 0x160c4dd4a818242 0x169618085a49513) (w 0x298c15982191509 0x281a545c2bd0586 0x2a2c3d4825514be 0x1d7212ac2c3057a))) (q (q (w 0x1b7a3d4c7c70b06 0x1c9a077c0ef01c6 0x2a2e0098017001a 0x5fe0bf817b0d5d) (w 0x55c0a8806100ed 0x2a3e08a86f4951b 0x2a4636c80e50ee9 0x3bc36b80e50eb9)) (q (w 0x2a4e512876681df 0x2a560b781730d89 0x2a5e10f88271051 0x2a2a00dc0130035) (w 0x5c5024a8b8fb2 0x87c42b83b2940b 0x2a6e03e8a969533 0x206648a80891031)))) (q (q (q (w 0x2a7600a8019025d 0x56254fc089076d 0x8fc1904aa18226 0x2a960b8831e9547) (w 0x68a0eec1dd09e5 0x229a078c0f101e6 0x1f1a079c23d00fa 0x163a553c5830b0a)) (q (w 0x1e5a554c4e109ba 0x98a3fdc8cb0ff6 0x147c52048cb83d6 0x124c3cf84469557) (w 0x10fe21f87c10df6 0x2b405581ed04c5 0x2abe1298326955b 0x2a6a495c92b08b9))) (q (q (w 0x18ac4b04a9b83f2 0x3b617a80ec9563 0x235a559c24f0e41 0x11ec31c4ab5878e) (w 0x9cc16f4ab788fa 0x15441e6818684e7 0x165c46b847d08f6 0x189c43a88af11aa)) (q (w 0x2ad20c3c3210c46 0x61a1e6c627115e 0xf3419041878a3e 0x11ee092884e879b) (w 0x2a9a2a8c42b1029 0xe642934ab5899e 0x2ae631f835a8a4f 0x11fc37d4abb8b6e)))))) (q (q (q (q (q (w 0x2afe08e85ac957b 0x133c521c1cb1485 0x2b0e2b887211583 0x1eea292c5eb0a49) (w 0x1c822f5c1210946 0x2b0c2324ac584a2 0x1ea43e1875d156a 0xf242a8893c9587)) (q (w 0x95c2cb86c10ad2 0x13d44ac854b0a3a 0x1474562868c8aa3 0x24f42b485710b2e) (w 0x15441dc88150856 0x13c44f488148aa3 0x147c34f83c70b2e 0x21444f4c5510f8a))) (q (q (w 0x189c3148875115e 0x1ef40bc831f0c46 0x58422780ee958f 0x5d403f8801127a) (w 0x1c8436086210ae2 0x8cc12882570c1a 0x1f0427a859f143a 0x19fc283460d8f3e)) (q (w 0x128c3dd81210712 0x158c2b284cb07ce 0xb1c390467f8a3e 0x18ac55286df1593) (w 0x15a42b885970d56 0x18343e2851f0cfe 0x2b0c3c582ed158e 0x18363ba875d154e)))) (q (q (q (w 0xfda33fc24b0da9 0x1362561c567080a 0x9a41c983f906d6 0x116c2cc84b50966) (w 0x21d433082d300a2 0x1784400885f111e 0xaf4390405188e6 0x21d444788a884d3)) (q (w 0x22a6160872086d7 0x22a2563c07b045d 0xb0c13442bb8576 0x2452306c60d04d3) (w 0xaec36f48a98cc2 0x218643081628577 0x2ad429b4acb85aa 0x27a42a88acd8f86))) (q (q (w 0x3ac2d645518b22 0x7040fb822a93d3 0x58415382d100f6 0x1884400812d0c26) (w 0x1d7436f80ef154a 0x1d72115c2ed025b 0x22bc31188750aa2 0x7dc31488510c4e)) (q (w 0xc84310861305a2 0x183413382ed0466 0x128c3de45518eea 0xb4c09087bb0aa2) (w 0x8cc19086210c26 0x1dd4176860d04ce 0x11243d583548aa3 0x2b3e1bc83d507b6))))) (q (q (q (q (w 0x2b46306828f1591 0x1b7c0b885510455 0x1834133877515a2 0x8ae3ae8aa70f16) (w 0x1c822a8c0c71065 0x8ac30682c3051e 0x183618787208457 0xc8a419c31f0f15)) (q (w 0x7ac3064ad190aa 0x15b42d34ad38f92 0x8ac56bc7c915ab 0x258e4b1856495b3) (w 0x258a56dc2c70c19 0x2b224b1c5e1111e 0xa541884add857e 0x2b8632a88da95bf))) (q (q (w 0xc84310880112b5 0x2b4c56a4ae38496 0x200440487bb0916 0x8cc3e483230c42) (w 0x1884400815895a7 0x1bec17581130636 0xc6e3ae823315a6 0x1ec569c1e5045d)) (q (w 0xc7c310880102c2 0x8ac3e482e50c1a 0x258c4044ae58f16 0x11b424587bb0242) (w 0x1dd4572856d0b4e 0xc6c077822b0f92 0x1e2c56e86df01de 0x2a924b1c7750456)))) (q (q (q (w 0x44c0ac88010c42 0x1b7c4b186fb05d6 0x1e2c3ae877515ba 0x2b9602680ae92c7) (w 0x1ea2573c5290d19 0x44c1694ae992c6 0x15b456d85a695d7 0x2b6e11587c90f52)) (q (w 0x1ea42b688dd0b4d 0x8ac57487c915b6 0x9ac4b187c691bb 0x9ae3ae877504ce) (w 0x1b7c077831b154d 0x2b5a096c12d0eba 0x23743c5812d05ca 0x2a9c3ba822b04d6))) (q (q (w 0xe4c462412d8eba 0x3ac02d831b87f2 0x116c25984b501ce 0x214440488291292) (w 0xb4c30c85c10cb2 0x1eec1b187bd0242 0x1e74245895f092a 0x1e7c38f87c10f7e)) (q (w 0x44c461465988da 0x230e27f8a1c8f8f 0x196437d87c71065 0x16418d46598eba) (w 0x12cc25a80e701d6 0x57c16b894908b6 0x184c329885102ba 0x48431086291002))))))))) (q (q (q (q (q (q (q (q (w 0xb5c42e89488637 0x3ac2d6805900b6 0x4840ae815f01ce 0x6241ed8ae480b3) (w 0x91c12486c10f8a 0x57c02c807b0b6a 0x48438f87bf0f3a 0xe240fe40598466)) (q (w 0xfe41c986310bfa 0x116c25984b500be 0x223c33082d71292 0x1642f0880110be) (w 0x1ef4090831b0646 0x257c24a87bb06c6 0xbac17386fb0916 0x1efc3ce865905d2))) (q (q (w 0x1d743cf871f0f82 0x166236878b0432 0x12cc17483f90e75 0xc8c1c9845b054e) (w 0x16f43308aa5136a 0x200418d896b111e 0x202447c85e10bc6 0x1eec1b187bd0242)) (q (w 0x1e74245895f092a 0x1e7c38f87c10f7e 0x193c550405b88da 0x16c37d82eb0226) (w 0x4b402c86df01de 0x1f243ae877504d6 0x183202cc78b0456 0x113c2b68ad911e2)))) (q (q (q (w 0x1bec24a81710dbe 0x1ef411587c902d6 0x2a9c3c5805902f2 0x2aaa02cc2690eba) (w 0x16e11f82ed030e 0x4244d6836d156d 0x5742158085102a 0x3bc49e8325106a)) (q (w 0xa6415f88cb0dbe 0x200438f87bf0f3a 0x214431285d50c42 0x5e4119897f0c52) (w 0x1d743a1878b05da 0xb4202fc1eb0e42 0x1f22042c21d0542 0x10ac49e405f80be))) (q (q (w 0xee42cb88150ad2 0x226c346854b0a3a 0x16244c940eb8f8a 0x16c3e18ab508ca) (w 0x1ab443a885101d6 0x1ea431086230c52 0x1d743df879d063e 0x1e2c0bc82ed0e86)) (q (w 0x16e3e487bd00be 0x2a143e184cb1481 0x15a42c781eb0ffe 0xf5c4ac851d0b2e) (w 0x1f043e2889b0b3e 0x17e17687430f3e 0x2140fb81f91599 0x1ab443a805f0a72))))) (q (q (q (q (w 0x188c55388130c26 0x1d0c3ae897f0c42 0x17e11987c905da 0xf7440785350991) (w 0x113c3e087c51136 0x147c1c488cc81d7 0x14e4131412d8f86 0x1b041638aa701d6)) (q (w 0x5940b881750dbe 0x16c3c5875d00be 0x287202fc0590eea 0x1f043e2889b0b3e) (w 0x147434541878f3e 0x1f0c55a888508ca 0x21d404281f703f2 0x188431188130c26))) (q (q (w 0x2a9c0c3823f12fe 0x13220c3c2ed0eba 0x13ec1e983550926 0x2ad423287410ade) (w 0x2a9c227879f0f82 0x2a9c075812d0eba 0x1bec25187bb0242 0x5d40b586df0d82)) (q (w 0x17c0c3816502e2 0x1f243c582ed0eba 0x1643ba805b0e86 0x17e11f87c480b7) (w 0x21640986130109 0x3ae2e088350575 0x3ac30c412d8c0e 0x4b411182a105a2)))) (q (q (q (w 0x1dd402c87430112 0x2afa075c75d00b6 0x218416b41878232 0xa840e185b5030e) (w 0x58a0c3c1c5054a 0x88a0c4c2cd0546 0x1efc3ce8187025a 0xbc43ae87430e3e)) (q (w 0x1d0c075808905de 0x16c3ba87c900b2 0xd5427d899280b7 0x2ad4232856f073e) (w 0x7dc0fc87c301d7 0x1dd43cf87c100b6 0x1ef402c87430eba 0x27a202dc75d154e))) (q (q (w 0x181411140e781ce 0xb545658617054a 0x17040c482d6825b 0x88c301860710be) (w 0x4b417882ef030e 0x1c7c3df879d0112 0x3aa096c5eb0eba 0x1f0c3ae879f0f82)) (q (w 0x1d0c09681f703f2 0x1dd402c805b0f92 0x11cc2cc405b8f52 0x8fc34687c481d7) (w 0x142410e851d0466 0x132c26787c303f2 0x214310831c825b 0x10042978354810b)))))) (q (q (q (q (q (w 0x1f1449e868d115a 0x7e40428233047e 0x220c2b28ab50f86 0x15b43cf87c104ce) (w 0x1d7455a82d8830f 0x226c4bd893c8313 0x874096823f0f8a 0xb4430b8605116a)) (q (w 0x61c0c487c303f2 0x4b62b6875d0f3e 0x24f434687330dbd 0x8fc31087c512c2) (w 0xb4404286130466 0x61c0c487c303f2 0x1dd43cf87c10ada 0x16c02c87430eba))) (q (q (w 0x2163ae8aa70f7a 0x1e2a0c3c4cf05b1 0x27dc3404085810a 0x1f0c36f8a41030a) (w 0x132c267842b0892 0x122c27d86f10b1e 0x11b424b895f0932 0x15b45148ad50a3a)) (q (w 0x2a9c3de879f0f82 0x21417586fb05ca 0x1d0c3ae87750f16 0x882042c05b00b2) (w 0x29e444141898466 0x29e42a885608387 0x2140e1805b0ada 0x2163ae8aa700b6)))) (q (q (q (w 0x29f2063c0c70501 0x1bea0e1c23d00fa 0xb941758ad5092a 0x1d74150812c838b) (w 0x2b7436f412d838a 0xb4c3098621154a 0x1e2c2f581c5025a 0x1d0c3ae8775154e)) (q (w 0x9a4042805b00b2 0x16e413821e80b3 0x183c239812106d5 0xe244a440858242) (w 0xac415b8720825b 0xf32115c059038b 0x28f2131c2ed047e 0x7e4168426b87aa))) (q (q (w 0xa8e12e87208543 0xaee27b83db0a95 0x145a166c80b0d25 0x22441442d18cba) (w 0xba61c488ce85b3 0x7e4416861505a9 0xd8e15c80588637 0x1bea1b6c44f0991)) (q (w 0xc0c4dd439382d6 0xf5e100883a879b 0xab21edc35709d9 0x5c00680130342) (w 0xb7a24bca65037e 0x17640914315862a 0x209c11141238b66 0x200c0af44f782c2))))) (q (q (q (q (w 0x26ec28087688a6b 0x12cc20d88168b2f 0x105c39445b39222 0x210a2d9c5b30826) (w 0x133c1cf407d80fa 0x20c04381228b6b 0x17661018a6e8247 0x17ae2ae855f08c9)) (q (w 0x13b203ec23d00f9 0x13d43b446039126 0xf241e386ca8c1b 0x185e08a88f28c2b) (w 0x26ea30cc4fd09d9 0x161436b464f8b0a 0x140412e854a8cb3 0xf6e0e083da8cbb))) (q (q (w 0x8ba345c0e50ce5 0x8ba38fc24f0392 0x29fa394c1c903d6 0x1bc2399c1bf0026) (w 0x23c4531473b8ada 0x4a23a0c56d1106 0x2a2a3a1c0170026 0x78c4ba4775860a)) (q (w 0x185e23a86168f53 0xb723ddc8ab0fd5 0x1fac502469b8d36 0x1ffe11f89128f8f) (w 0xd441a9849d10d5 0x205e3338914901f 0x199c48e48278ffe 0x11cc3614667922a)))) (q (q (q (w 0x17a40af48338d9e 0xf2442a88b29077 0x204c152822090ab 0xbe43fa485d8c42) (w 0x4543e848618e0e 0x214c41248b58e0e 0x1ccc1714853922a 0x18ac45948c58cbe)) (q (w 0x1b342b6893c919b 0x160c3f448cf8b06 0xd9c21b86510682 0x12dc195839507f6) (w 0x192433583b3076a 0x268a1a0c3c9119a 0x19243498a930ffe 0x171431043678a3a))) (q (q (w 0x10de57089dc87f7 0x1716399874305c5 0x27c21fdc3fb0645 0xe1422b851d0a0a) (w 0x57c4fe87ff122a 0x200444488af10a2 0x1884313862903ee 0x22411f83211192)) (q (w 0x19462f489dc8a0b 0xc8a2d9c1210b65 0xae43aa47438c52 0x1f415281c28fff) (w 0x1f63af87d505da 0xb6440086211165 0x197c3a0407d80fa 0x1d062b688f10387))))))) (q (q (q (q (q (q (w 0xd0655488550682 0x7dc322836705a1 0x2a5c2f285e90ece 0xd043af82d91536) (w 0x8f41e4807d057e 0xbb4028407d8202 0x1fec41686c880a3 0x14436788cf030e)) (q (w 0x179430285830d9a 0x1b0c35e812105b2 0x129c208807d0d6e 0x1c15c84430112) (w 0x217c176808480a3 0xb461c486c880fb 0x61c1a0c5830fbd 0x27721b3c7db0ec2))) (q (q (w 0x5e437987430b82 0x197c39982dc8e87 0xcc4273485590ee 0xafc42a48b3866e) (w 0x49c23d48cd858e 0x24005812888f7 0x171632f85c4919f 0x215246ec0ed156d)) (q (w 0x5c00d48559302 0xc14462401b801a 0xafc163864e91e7 0xa4c32f464f95ba) (w 0x193e15c864e91f3 0x53a488ca631509 0x134058491380ea 0x35c187815092c3)))) (q (q (q (w 0x264e23985b292c7 0xc8c42ec85d114d 0x26b604481791347 0x2240bc82e507f5) (w 0x27c6192876893d3 0x1d7c23989e90a0a 0x27a60038179135a 0x1db43a1830707f5)) (q (w 0x129c0bc89ad0ebe 0x1c25389e90112 0x1d4c19b8ace8e87 0x2aa42c187d30ea7) (w 0x1d7c3e886c30fa7 0x27a63278443094e 0xa2c1fc88590a49 0x12d41dd83c10c72))) (q (q (w 0x223c43a86610966 0xa2e23985e11002 0x5840af811f01cd 0x1ec407689b10516) (w 0x2240bc87e50e5a 0xbd411c8235047e 0xa2e4c284b481cf 0xa2a292c8010cc2)) (q (w 0x7dc111860710a2 0x57c152810d05c2 0x160c073852502c2 0x224239823302f2) (w 0x11cc29240e785ca 0x165c2a5428b8ed2 0x181c32383b50772 0x9401381f70446))))) (q (q (q (q (w 0x4344d982e1057e 0x26dc145816102be 0x1d8c38887590ed2 0x5e417282f501ce) (w 0x9e044823f0466 0x23c415f865f05c5 0x15a4409822303ee 0x43418f88070c42)) (q (w 0x23040b0815f054a 0x27c40448aa902f2 0x110c0bc8473004e 0x23cc39b4027847e) (w 0xa2e46687f481cf 0xafc2cbc2c71221 0x434073428b8516 0xc7c310880102be))) (q (q (w 0xa2c17282bf058e 0x2aa40bc89e9004e 0x8fc11980890886 0x1c3278743047a) (w 0x1f4c3e840278572 0x1444d68233047e 0x129c3bb8179000e 0xae4253875f0886)) (q (w 0x5e402886b881cf 0x1e0c3a9878080a3 0x1d4c3fb428b9552 0x14414582ed0fea) (w 0x160c119823f047a 0x110c5548007135a 0x1d0c48187548e87 0xba40c387ee8e87)))) (q (q (q (w 0x28a4236851d0a4a 0x14962f088d115aa 0xb6429285970fe5 0x8fc11e80510516) (w 0x1c4d685830466 0x1d0c15f82e502f2 0xb1c4dd40518886 0x1442cbc2bf0a4b)) (q (w 0x146327802701ce 0xb62145c28b0d71 0x8f414587439182 0x1c4d685830466) (w 0x1d0c3aa428b82f2 0x1414221828a8e87 0x1d0c0bc8007094e 0x9c073817900a2))) (q (q (w 0x9e15c80070c9e 0x146194832b0e55 0x1614073c2b90ec1 0x9c3de80270517) (w 0x193e1818a8a8a0b 0x1d0e09381250e4d 0x8f43ee8acf0d89 0x1e9c3ec8233047e)) (q (w 0xb941528a7c8ea7 0xfee04483fb114e 0x88408682a502c5 0x7dc30485e905c2) (w 0x146629e85190d26 0x1d0c078835f0851 0x156416f887b05ba 0x1e9c2c789750ab6)))))) (q (q (q (q (q (w 0x2a2a078c443058e 0x147c3ed84cf13b2 0x13c427a87dd0a32 0x1f7c003808901e2) (w 0x193c3b082c70b06 0xfec0b586ff058e 0x1f843b080070a0a 0x1d4c3ef40f1804e)) (q (w 0x1c07885198b06 0x257a078c0270ec2 0x21542c7864f89f6 0xb1c2b686ff0eea) (w 0xfec3ef816b0886 0x1de43d387d90b06 0x1d8407885190ec2 0x9c3bc80070a0a))) (q (q (w 0xa6454540f18572 0x1f7c2678465058e 0xc6c3ed87610b06 0x48404487e105da) (w 0x141425387cb01e2 0xfee15c8027000e 0xfec073c51901cd 0x19f21fdc027000e)) (q (w 0x28a43ed851d150e 0x129c0448341030e 0xc6c1b343418ec2 0x484044834105ca) (w 0x1c15c84a70f96 0xfec013850501e2 0x3c4073800681e3 0x21bc3e44027804e)))) (q (q (q (w 0x1174136845a81cf 0x9b6295894c81e3 0x18d218dc30f11f5 0xd06009800d002e) (w 0xd9e3f884730f9d 0xfee2b085510ac5 0x9c16382bf1411 0x14160b686f6804f)) (q (w 0x1bda28cc1f91281 0x14bc4ac455188ea 0x1d0e23a88da8cfb 0x18ca3a9c7a30b29) (w 0x3400980170b06 0xb1401346339376 0x1dd6089815e804f 0x1d0c0b686510cb5))) (q (q (w 0xe2408a83d08ca3 0x197c00b8ac287a3 0x201e1858a628fa7 0x184623a861113b9) (w 0x21560b681770d61 0x2b0a42cc30b1455 0xa442b1486f8cbe 0x20a43c242918ae2)) (q (w 0x17142538720919b 0x240e0fb89de91e7 0x298c4ea8a5b0e65 0x25062c287209223) (w 0x28aa4a6c1690dfd 0x21ec09449858aea 0x6143cb412985be 0x5cc36d49ad8dd2))))) (q (q (q (q (w 0x298c43749b182f2 0x34391486f802e 0x1b4a391c0170026 0x5b436849b382e6) (w 0x1f9c1a049df82e6 0x1c8e3e687228683 0x40e2f485cf0205 0xadc4f4c2b11411)) (q (w 0x1d342a049f18566 0x6e363801a8e9b 0x5fc36881830d61 0x129c55e87c882ff) (w 0xd020c1c4ab1162 0x2244ee46c784be 0x5dc0b986ae93ef 0x2816267877e82ef))) (q (q (w 0x28f60af86551355 0x5340a9840d01b5 0x103632f888282a7 0x239a441c52900dd) (w 0x23343ea4a5b8062 0x1e1409087d4919b 0x29be1e486cc94cb 0x29f63c281f90fe1)) (q (w 0x288633083c91441 0x4c0df800d14cd 0x287e50f877694cf 0x1dda53fc12105a5) (w 0x248254bc6f5022a 0x202437e49218482 0x11fc52b4a9b921a 0x23543e84a17942e)))) (q (q (q (w 0x1bf417487049543 0x1fee10c87fa85d3 0xc6a12cc2590d8d 0x2fc05e431b860e) (w 0x135626a85fa817b 0x149a2fdc34b1185 0x5d4079452789ae 0x5a60b483d081e7)) (q (w 0x17ea081c16f0205 0x5b430b43438686 0x17ee0c0892887a3 0x1c82308c16d0c21) (w 0xf241d946178b02 0x1b0c23a86b08d8f 0x24a608b89bc9187 0x1bc21c1c3570705))) (q (q (w 0x39448649bd8906 0x2aae19a8560921b 0x278a55bc1670e0d 0x3400980170342) (w 0x2af653181a1837e 0x13841a989bd10d5 0x80c4b68064937b 0x1ba4486870692db)) (q (w 0x21544a686c4957f 0x1f1455f878090ab 0x2afe23984b2929b 0x1bfa55bcab70dd1) (w 0x1fc3674acd82ce 0x2b5e23c836a959f 0x71a56cc2f315d5 0x16e40fd85f90006)))))))) (q (q (q (q (q (q (q (w 0x135c5204003833a 0xa1c0ed800309a6 0x146416a82230426 0x234430281f9105a) (w 0x4842f085e510be 0x245442d89aa833b 0xb620edc11708ea 0x88a0cec089033a)) (q (w 0x61436c41fb8112 0x29dc31442d58ede 0x11cc31e80ea89a7 0x7dc17288c881d7) (w 0x68a26bc2e305be 0x9e617082df04f2 0x1e3228cc81d0641 0x5e428245518aa2))) (q (q (w 0x16e60bc871a8a0b 0x126a149c2931395 0x5e43c9463d8d66 0x2326314831e903b) (w 0x8bc11881eb0e65 0x272e21e8aa88463 0x1512520c5310759 0x21a253bc4dd09be)) (q (w 0x158a434c825047e 0xb22470c8f111c2 0x22e256dc1bd0376 0x2a1427a84e903c6) (w 0x19b42bd82c8950b 0x644f04add927a 0x1f52570c337066a 0x1f3a572c7f11356)))) (q (q (q (w 0x1fc3584aa19542 0x2bb6090845a95d3 0x1b8a32ac8090caa 0x1a620bbc177152a) (w 0x5e43ca469981c6 0x5e43c64a958fb6 0x25243d188d495df 0x1f2c3ed8a8705da)) (q (w 0x26aa578c78f0fba 0x59c36d4af38ca6 0x5c43684af58dee 0x45c179892a95ef) (w 0x1e540c286e69257 0x235428f82ce95f3 0x26ac1c4897d0f2e 0x1ab4329866b0c56))) (q (q (w 0x12cc33188750cc2 0x1e341768aa095f7 0x1a8e3e886a315fb 0x18ac57d897d0f29) (w 0x15ca57fc4b30cd6 0xe240bc8797078e 0x12ac3518aff152a 0x15ce0408a988957)) (q (w 0x26aa096c12d0fa1 0x1ab43298389059e 0x1d7c03f8834859f 0x17a40c682b30d86) (w 0x38c40246a38cd6 0x136c52c4805954a 0xdae307836a94b3 0xf240408a210969))))) (q (q (q (q (w 0x28862b8893c8c1f 0x126a53bca7711dd 0x1eae53b83a10f56 0xe9c31e4a77894a) (w 0xdaa31ec669099e 0xdae31086230c26 0x188e252863d14ed 0x288a53bc089000d)) (q (w 0xfd41404a9586ae 0x2bfe252863c8503 0x192a1b7c36f09a9 0x116425a84d58782) (w 0x1884314865310a2 0xe2457d83fd12fa 0xff62cd85990a42 0x12d41fc83bb09a9))) (q (q (w 0x1aa4329885108b2 0xe2457d83fd0d42 0x1a7c0f0836e87f3 0x198434488d70962) (w 0x1e3c28f82cf078e 0xbc438c87970f2a 0xb4a0f0c2ed05de 0x20241fc85c3016e)) (q (w 0x1f40bc865b0bc2 0x153c3f2812d0242 0xdac18f407d8f2e 0x2de3ca812102f2) (w 0x141c34f83571305 0x222435688af1446 0x147c1e386a10d4e 0x1f4096c38911aa)))) (q (q (q (w 0x18f40f08af1016e 0x188c2368411094a 0x2de05f82aa80fb 0x2fe28f87531355) (w 0x78646a87a31355 0x2162f0885f0109 0xaae2c784e30ac1 0xb3e0b980e31031)) (q (w 0xacc15e8a6307f5 0xd02177c2c30596 0x15c40908637017e 0x129431e82ef0ad2) (w 0x1f4311846d0586 0x158c15e828080fb 0x2452140c2b30ac2 0x2bf4354885115de))) (q (q (w 0x11b425287cb0c7a 0xbbe03e86230fa2 0x245415e82c51365 0x18f43e7851f11be) (w 0xf1c177846d0586 0x1f43e884a50f96 0x24c44a4407d8c46 0xf1c3f8838902f2)) (q (w 0x11b425287e10c7a 0x1f43fa879b0faa 0x179c37642ef8c46 0x194c330891502e6) (w 0x1f84090863d15ca 0x1f543fa82ef094a 0x1f6236862300fa 0x1f2177c16b15ed)))))) (q (q (q (q (q (w 0x12ac57842f1887a 0xdbe1a888ee86d7 0x1f421fcc5c90ce9 0x22ac47743fd878e) (w 0x15941478a628957 0x15a426ac2c30ac2 0x1f6c3ee8121017e 0x14861c48900817f)) (q (w 0x1fbc3b481730d31 0x26ac52645c98dd2 0x12c433086530242 0xacc05f85c9078e) (w 0xc9c1728aa0817f 0x198c351823310ea 0x5cc1e384b30972 0x1b843e587cf0fa2))) (q (q (w 0xdac24f80bf08da 0x107c45584510956 0x12ec221846d0856 0xb643e540bf80fa) (w 0x12ec31e80be86d7 0x5cc48740bf80fa 0x1fc41c4846d1292 0x110c376842b0faa)) (q (w 0x2fc17887e10c7a 0x2be43ed407d80fa 0x1e3c0b586fe817f 0x7444e642f18a0a) (w 0x12e612b82ba8957 0x1374455842309cd 0xcfc24e450589b6 0xcfe33484cf074e)))) (q (q (q (w 0x163c55484fb10c5 0x2dc42045c98ada 0x2b7c4f340b7884a 0xfec27184290806) (w 0xaac21443fb894a 0x100c18889e68557 0x163c1fd82b10556 0x129416580b70ada)) (q (w 0x15b42c78aa90c9e 0x129419f45e780fa 0x18de0c68aae8c47 0xd5420180b70851) (w 0x28a41d384fb09c6 0x163c4788281100e 0xb2c2f3856d1552 0x10ec431428180fa))) (q (q (w 0x99c20f85648877 0x26ac32d85c305a6 0x10f43ed86ff022e 0xf1c4d645e78ada) (w 0x116a258c4b30962 0x170c0908a7f125a 0x18f633086530cd6 0x10ac31e89590961)) (q (w 0x12741d383a10886 0x101c4f382e50bce 0x1f4140843d0ada 0x107c26a44b188da) (w 0xa0403e856d0962 0x12cc558866a8963 0xb94215846d0f1a 0x1f42b6840713ce))))) (q (q (q (q (w 0x110c37086fd02f6 0xa0421e84b10f96 0x2164161872289ab 0x15b425884d504aa) (w 0x2ac432d44b180fa 0xb9418684590f26 0x1b9443b83e70712 0x1f643e688ab0fc6)) (q (w 0x1f423684b112be 0xa042208443087a 0x1f421e833e8963 0x257a19fc4b10502) (w 0x12c419f849914b2 0x1f603e82810882 0xd141a384a50935 0xcdc19a85610ada))) (q (q (w 0x2bd203ec07d0503 0x38c4fa42ef85de 0x129424f433f8112 0x11061c4860e868f) (w 0xdbe203836f0935 0x2492258c2750cbd 0x12c416f44d587ae 0x179e0e989be8963)) (q (w 0x11063ca84410d75 0x239a307c8310d39 0x68a31ec1d501ee 0x29c4317806b024a) (w 0x126c1d0836e8c97 0xdbe25287ab080e 0x1354327c125034d 0xf1c3f7469987ae)))) (q (q (q (w 0x245418c88d68d47 0x1a0435688510d12 0x2bcc3444319878e 0x16ec0cd88d700ba) (w 0x142c0cf86710bfe 0xbdc17a83191202 0xe24096851f078e 0x1e143b787810ef2)) (q (w 0x86438a877f0ef6 0x148445d88d480bb 0x66e3f087db0fba 0x74c27684fd14c5) (w 0x3240d342f586be 0x156c50a84270402 0x72c27e88f109da 0x1a640a0814914c6))) (q (q (w 0x2452064c6b505ea 0x24143ed87ef017e 0x298c32982bf0cc2 0xb7408681f708b6) (w 0x298a05fc4cb05be 0x156447880bf0606 0x11b406483e70abe 0x72c30c40bf894a)) (q (w 0x108435a8a630193 0x129402e80bf083e 0x13ba05fc46d0a9e 0xb72100c35f03a6) (w 0xbd641881250346 0x231217bc3d709aa 0x80417b81411486 0x1acc4ec849b06a2))))))) (q (q (q (q (q (q (w 0x153c236805d017e 0xd1c252836f00fa 0xf1c18c85ae80bb 0x1de40038521047e) (w 0x1dfc3c2876f0f02 0x148433d8824817f 0x1f6c3c787dd0633 0x20943f744d58fc2)) (q (w 0x1ab4285c50d0f2a 0x12cc33586610c56 0x54c0fb816509aa 0x132c0d3812705c2) (w 0x49c32745598856 0xed41c486a28c9f 0xb3c3734671876e 0x20ea34cc7670fde))) (q (q (w 0x2ac32d882f0112 0x11b4086813b08b6 0x18c2ac82aa8d47 0x3e413a855f0ab6) (w 0x275c16f82e1034e 0xb222acc64b0c9e 0x10a401b84ed09fa 0x2fc31e835f0d6a)) (q (w 0x11b4013807d0996 0x1a9c2af869a8d4f 0x11b403e84cb017e 0x1b8c0b884d48d4f) (w 0x26ac34c44d58f1e 0xb840fb850a8d33 0x194c3568699021a 0x12cc33586610c56)))) (q (q (q (w 0x1a9c21584d51362 0x9c00385590c7a 0x129402e84cb017e 0x11b403e836f068e) (w 0x22426b844089ab 0xb8c45b89b10ff6 0x232c0f8819b0d3a 0x1c01388f10ab6)) (q (w 0x11b403e84cb017e 0x1e6c55187f48337 0x142e0f284ec89af 0x504172819b0842) (w 0xc0c53184fd028a 0x129426580bf09aa 0x11b403e836f068e 0x9c16a40bf80ba))) (q (q (w 0x1de4003851f104e 0x1dfc3c2876f0f02 0x66e31e864a828b 0x1b141c488730ae5) (w 0xbd216ac7db0fba 0x219c22042f5824e 0xbd43074441896a 0x1574351869c89ab)) (q (w 0xdc016842907ce 0x18f44f584ef11c2 0x1c236814506be 0x183c0a084d4805b) (w 0x9c3368013005a 0x27641d483a106a2 0xb623684a5028a 0x1d843ee833f0dc5))))) (q (q (q (q (w 0x38c33941418f1e 0x1e5219fc7690dd2 0x70442984eb152a 0x222419f83c703f6) (w 0x19ac33086090bd2 0x1ccc27e81410966 0xb840a981f702ca 0x276426a82f50022)) (q (w 0x110c325842b000e 0x1b8c0b8814089d7 0x216c34c41418f1e 0x4340a089b10966) (w 0xa9454945598856 0xf1c04488190abb 0x15cc41181fa8ae7 0x18242f48889067e))) (q (q (w 0x504259866b0cc2 0x1c2ac815302ca 0x11b4275800b0c7a 0x27641d48351094a) (w 0x1e520fdc4430856 0x135c19f8aa311aa 0x198c31585e910ea 0x5044d884b30cd6)) (q (w 0x506221842b000e 0xb940a0827b1321 0x126c0a2802d03f6 0x129402e80bf0d66) (w 0xdbc1a3807d08da 0x24745778816805b 0xd7c0e984ed09e2 0x132c3a3405d85ee)))) (q (q (q (w 0x72c52186ad0452 0x16bc39186a10466 0x17417283031542 0x1f441e387cf0a3e) (w 0x1d14577882680bb 0x147c25287cb00ba 0x1ddc3c687cf0fa2 0x1f4236802d0faa)) (q (w 0x1ae2016c36f068e 0x4b41728637129e 0xb1436c405d8712 0x1c1598755059e) (w 0x1e143c0877900ba 0x1414513405d8efe 0xb5205fc2ff05ee 0x19ca0a0c7dd0ff2))) (q (q (w 0x17a444482230aba 0x12d433586610c12 0x50430a81458112 0x9d40a98165031a) (w 0x275c16f81f700c6 0xbfc17a84d505c2 0x289a031c007058a 0x7dc0a241418fb2)) (q (w 0x4ec0c682e10c2a 0x4ee17f846d02ca 0x516044817702bd 0xf1c52688d70e6d) (w 0x17a4457814504b2 0x8cc34c865b0cae 0xb820a2c2bd03d6 0xc9c0a2810d0416)))))) (q (q (q (q (q (w 0x18c00481410276 0x1c16282ff08da 0x17417f80bf0336 0x1d7a02ec4a508da) (w 0x66c3708745059e 0x1f2c17f82c5017e 0x129402e87770fa2 0xd1c03e846d005a)) (q (w 0xe7443e402d86de 0x2bfc016405d874e 0x1ad447882c8805b 0x1722031c4030816) (w 0x1f4016877d0876 0x4ee0448650817f 0x1b6433582e51561 0x101c22184b313ce))) (q (q (w 0x1bd40c0846d0856 0x2dc1fd41418ef2 0x15b43b781410b1e 0x5064bc8998816f) (w 0x2dc0a2c49912be 0x2fc3be802d0ada 0x5b449840b780fa 0x1ddc23686f50e86)) (q (w 0x9543c083c70efe 0x2dc2b6814500fa 0x2fc3bc877d005a 0x2de016818700fa) (w 0x2fe37b84370f29 0x51603f824b114d 0x1b120a9c6230059 0x1bfc3ed87dd02d2)))) (q (q (q (w 0x101c031416d8f96 0x23b4220878c80c7 0x5b43fd817f0c2a 0x10ac46581f10162) (w 0x654003856d11e2 0x5de531840c82db 0x23c421080c902d9 0xe841d488f312b2)) (q (w 0x127417285a1060a 0x11b4208806313ce 0x18e252880f0ada 0x110c15f88f10b89) (w 0x2dc252880f00c6 0x18e0a9802d0ada 0x100c15588cf01f1 0x25a406184a513ce))) (q (q (w 0x23c415e82c50e66 0x169443b83a712f2 0x15b405b80630602 0x21dc0a04063805a) (w 0x257c24c856d060e 0x2dc031830710ee 0x1ac5384063805a 0xac4399406b8c5e)) (q (w 0x24543c089c3016f 0x194c03d86610e3e 0x4ec46d8651000e 0xe244a786b90efa) (w 0x140c15881c28187 0x1bd424c895f12f2 0x12943bc81790186 0x15b4031846d0efe))))) (q (q (q (q (w 0x1dbc3bb877d005a 0xac447d40c380fa 0x15b44af850301f3 0x1f406186230efa) (w 0x27ca03ec02d00c6 0xacc03e40c394f6 0xa0401680630186 0x73c07a81a2805b)) (q (w 0x284c24b4063855a 0x30e118800680fb 0x2aaa09dc22d000d 0x14bc1aa8141866e) (w 0x54e435893f0ada 0x1f4a0b6c4791255 0x21ba0bfc6f10ae2 0x163c2b881c383d6))) (q (q (w 0x7ee554834309fe 0x7ea116c56f11e1 0x1bc426d8863089a 0x50424684910906) (w 0x13fc43141fb8ada 0x7ec21e8aa90b1e 0x1bd20fdc56d0282 0x9663bb877f086e)) (q (w 0xa060ae8809151d 0x146a155c07f02c1 0x2092036c20300da 0xb3e044823f10ba) (w 0xb1c3f582bf0c65 0xfa433542d5853e 0xc162528aa685eb 0x15dc21a88dd0fed)))) (q (q (w 0xd5425a8815127a 0x2a941d183b912f2 0x198415d868d0a96 0x13d411982390c42) (w 0x1fcc45386cd1002 0xb3c04480f30ce6 0x1ed43f487b70fd6 0x5c40718aa70e62)) (q (w 0xc143ef82d50dd6 0xb242878a1481e7 0x24f456e857b09a2 0x152c1d1897906aa) (w 0x13d425c82570d1a 0xc5c55387b70fd6 0xa7c079800705aa 0x473)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,282280554095039643588122443815),(2,3874194599633979097127),(3,1425454),(6,125356406538375),(9,125356406538379),(11,125356406538387),(13,98967321968656),(19,15033811097),(21,515043509127709532471063355532),(22,133605495619799),(23,62871485144761566481203340),(40,36835787227150),(44,117660227911766),(45,1292559484488859662),(46,1058467422225785007),(47,8855400972984204533807),(49,532372856547274895651708911754),(50,7158183480145401471146),(53,1094478076094898315),(54,71032730812568866141888668),(55,1062978719843827886),(60,53198639723788536736989320),(62,8412557571358597644438),(66,86749393237972751969910843),(91,125356607889576),(92,133606502392010),(93,544757697290793403921059741836),(94,103366643605651),(95,579413972580698003048348516366),(97,1026919682228207662),(99,950361788171845811),(100,13288988841),(103,136125575894832257351907518491613175422997),(106,8117409665079062012051),(115,138552827887740),(116,1012721393541574235948188811274),(117,37783211944481459865616416),(118,123617277192009961460531234),(119,117659959230487),(120,7017998479299053705291418459914246),(121,1089933786348970031),(124,102266863681594),(126,117659959230615),(127,1062978719844090060),(129,130869503854043088608698382),(135,15089733908563463725062),(145,222849156487367541195838472207),(148,8043627195683594010770),(149,119859250954395),(150,37783101309056312685584444),(157,96768432914478),(160,16376553667),(162,508942494168432657),(169,9335147008512400982216),(172,1288059731944095769),(180,508965587872096273),(182,4612095886679368613917),(187,1139544311689805992),(190,11806208973588706598929),(191,73450656274819710835130536),(193,1134992874514653270),(195,139104530292918),(196,1360184397399375886),(205,73450176515342111824339101),(206,34458333872108710631170080),(207,23757471843),(208,1026944974217183400),(209,873792345753075846),(210,58639839069350577686372486),(211,124804368777350),(217,14905419600110310195234),(218,873791246241448070),(219,873797843311214726),(223,13087703208),(225,8966144560399012757681),(226,14362796118),(227,1324087979945549830),(231,968374537145409671),(235,100067437764751),(237,34156102444244243623182365),(238,197919140020263),(240,37783101309053563839152154),(243,109962371203209),(250,70427603630808318149271692),(253,1139544312562589917),(254,10994736874783114616842),(255,10994736881380184383498),(256,124259243778183),(260,102266259726474),(261,128654538793098),(262,128655344099466),(263,1053944579064422538),(266,14020088496554242351149),(275,842272647530389658),(277,14362820694),(278,133605160034473),(280,1026919682832384142),(284,8929309578907863228471),(298,1974465),(300,579421831705618373486062075918),(301,8892199938323725557814),(304,3210026229191667818510),(305,309519165923789298674753200160),(308,14362878038),(309,8892357580805304238225),(310,1085496716571312273),(313,846779546430816403),(315,1099011913835520147),(316,58639839069354975732777094),(319,1099011912359174291),(320,10552375365460568571926),(321,8929070911221921120426),(325,123155570753623),(328,133605830926517),(329,139102986346675),(333,1139543212648267957),(336,11585037196439035723823),(337,8892294512816187121750),(341,157232310435857),(358,202864257794080),(359,508942495712141344),(360,1053921483749416976),(362,133051175551031),(364,1288079525166833696),(372,896339318646545811890508259356),(375,105563586494497),(376,123158188490785),(378,194076486410272),(379,73449401725068867697614982),(386,16242188343),(388,7121294492848293650486),(394,76169411027718040785748122),(396,309519165923793816568434384928),(397,1139514620849135674),(402,72842392754699580916334624),(415,86447051359340069157986336),(416,131953476305008),(417,1085492869622997168),(429,1468220762355195910),(432,117661167575174),(433,117660227674198),(435,9298212975316300472413),(437,86446461225628507155324960),(438,1013430876397371545),(444,16174940336),(445,1139543212648243401),(447,119310502117542),(448,9298253519816232632522),(449,8560262142083443261511),(454,119860459298954),(455,128657491845258),(457,963856087936147489),(463,129207784546474),(486,6973711533059362496566),(487,34156139337730741036646417),(488,436899197539819542),(489,8412728724089973784721),(491,846779546028187787),(493,15569838119),(497,131956429430928),(498,1053944579198673062),(503,869298093987963025),(505,1099011914909573335),(507,981902380739747986),(508,2957581),(510,1080983763846643793),(514,133605831123122),(516,133605831155925),(526,1288077326948761614),(543,8302030247994227081244),(547,8412728726838417309849),(548,1026940025743884441),(550,1026944424662892738),(552,1026942225639678146),(562,16376553698),(564,56220363783318729667117082),(573,7896048723000072126550),(576,2515266406971510306941989988876316),(579,9335079443522806939842),(583,8412728729037172129949),(587,8412557571359268733078),(591,1135030266232520860),(592,34155991763778153507848224),(597,1085468127255470222),(599,2974049),(600,8966144543904526303386),(614,14942159955973048975366),(616,16242262243),(617,1445717609303179296),(620,35365286459720864111280180),(633,197919140020264),(635,1734183115005916004366),(642,16309330135),(645,15570878633),(646,1630361895557619754),(652,19647258394225192691089440),(656,13356005721448725102683),(658,100067638976566),(659,307042076882487431396084695084),(664,138554573168874),(665,131957302051020),(666,176473763954702),(667,1135039063265132714),(680,8043645193034236928064),(693,1675403390463148084),(703,9298249011818089087188),(707,1139540462862344379),(715,12215066678),(719,133606837854421),(726,14351864145614343323654),(728,14499438098204019736582),(729,3579082731498989117472),(730,133606435037354),(731,15089733908562725388294),(732,7084207325725359611937),(733,123616834470152191827386402),(734,3449143),(735,4169432579004432777248),(736,3514655),(737,3547451),(738,8412697185146740474012),(739,3350793),(741,3350797),(742,3481873),(743,3547409),(744,3350805),(746,3449113),(747,3547417),(748,8670811983992216232071),(750,3416349),(751,3023135),(755,96768768483463),(756,3547423),(757,16309182643),(758,14794739135668052885538),(759,14499591248083033849922),(760,3187015),(761,7121262966551994310710),(762,133606032556210),(763,3186987),(765,563003285641371677),(767,3350827),(768,309519165923712734181814820878),(769,1135015968889602160),(770,3481903),(772,3547439),(773,3350833),(774,128105319366710),(775,601709588411321238805166506118),(776,436899197002948622),(777,3383611),(778,131951059804241),(779,117659825143923),(780,13288939686),(781,8670987630975357599883),(782,3350845),(783,80273610948709),(789,3547457),(790,12986944725439260139545),(791,1094478076094898330),(792,14942313105852063088706),(793,1089996466364514472),(794,1080944184179867760),(796,15052993570294320398402),(797,53332219740177),(800,3023183),(802,3481935),(803,3514703),(806,37783211944482009621430304),(807,1022419930287661190),(809,3383643),(810,3394610782212584636438),(812,100065759387672),(814,132505111175313),(815,125356406628520),(819,4169450606599229636640),(820,8966180598542350631106),(822,1851561),(824,100954161428872561898864654),(825,157233317150742),(827,222108395831336),(829,2974017),(830,139104395854029),(831,1657386792259166225),(834,132506319511753),(835,1558304301049856026),(837,1288077325338148889),(838,16175169712),(839,1441187618846146589),(840,1099011914909311159),(843,4612122915974116933661),(845,1053945679448522926),(847,13577366650333239771233),(850,190767415115790),(854,3383659),(857,133605831188693),(858,133604757168309),(867,1504255606821888014),(873,98967322034200),(874,1657386792259026961),(878,106115020226720),(888,9003105606939157643476),(902,72842392754699580916326432),(903,139104530137289),(905,819735405792378934),(907,837749804301860922),(909,864771402066083904),(910,12765561280206009982991),(911,824254950418817166),(912,117659825143894),(913,119858848399450),(915,1008886590141939808),(916,100617059377294),(917,333304857480085518),(919,1292583126337929242),(921,125356406562984),(923,138550546071676),(925,9335147000265929572564),(928,1139544311690100916),(929,1558304301452582941),(932,175933739245600),(933,1288077325875019790),(934,13577695442243498410032),(935,1950108670390173718),(936,132506722107561),(953,564559297458000803707709636742),(954,1288061931168702478),(980,8560307163784455504039),(989,15369650290),(995,133052987932786),(1001,73450656274819710834868392),(1021,1080969473349263407),(1022,1504264404458881094),(1023,102264849514550),(1024,3383583),(1025,2629919),(1026,2398346975798601400345),(1028,1288079525166710806),(1029,238048629882912),(1030,157784281055264),(1032,133606435258566),(1033,3383599),(1034,1585320401054597185),(1037,29319845722916825340444701),(1038,125906967076897),(1039,96218408665131),(1040,1058448728514674830),(1042,1441214007527989280),(1044,1288079525166710798),(1045,10551974509357860085774),(1046,11142315338119512449038),(1049,9298140877039728304144),(1050,1288082823433101326),(1051,119311374540934),(1052,19647258443765338347929626),(1054,127558516924591),(1055,8338793074022119030830),(1057,2398346971950310670350),(1058,851266649557827642),(1059,14315123807345938333762),(1060,15168250022),(1061,1715924790516776992),(1062,134156593594569),(1063,963850593868234838),(1064,3514721),(1065,4169401060404110942240),(1066,123155772473377),(1067,2744623),(1071,3416379),(1072,9298239962829606625341),(1073,9335079445721964413122),(1074,100617126535338),(1076,4169256920475211399182),(1077,16980418780),(1078,117660630564928),(1079,8966144560399012757672),(1080,100617260753046),(1081,1008885488952279121),(1082,3416445),(1083,16980418748),(1084,16309330098),(1085,103366643826827),(1087,133055269830720),(1088,123157516910679),(1089,9335137998015013798062),(1090,133606502391978),(1091,100617126535310),(1092,3383631),(1093,4169401058205691543566),(1094,3579064711052024610830),(1095,3416411),(1096,133606435078322),(1097,138554102481008),(1098,139104530268376),(1099,2744607),(1100,360326455244308494),(1101,128107466850390),(1102,132504440135849),(1103,127556637876399),(1104,100617059385486),(1105,1134992872366907451),(1106,1597606),(1107,292760366205812750),(1108,1855545175393927200),(1110,132505715417264),(1111,3481969),(1112,1135030266030686301),(1113,1900739),(1114,1080983767806246939),(1116,1135039612953428137),(1118,138554371817676),(1119,12550840474),(1120,157784281153568),(1121,8043483056850581823504),(1123,2028404384168011861222355525255174),(1124,235299850911776),(1125,131954281685166),(1126,86447494243346117275418638),(1127,119857237680263),(1128,3416427),(1129,139102985756733),(1131,13577366650333239574576),(1132,7084252354570109820987),(1133,1558304301117038621),(1137,1135040162575352020),(1138,1932106369059225632),(1139,1094477526070509718),(1140,1094477526070542490),(1141,1139544860908806301),(1142,29319845722916825407553568),(1144,16376332457),(1145,8412557569709195886678),(1146,1288077324331466777),(1147,1094498968359362743),(1148,134705476690088),(1149,102266662355002),(1150,14027399334),(1151,1441220604597633053),(1152,13356005721448725102666),(1153,1414234198319259674),(1154,3948044635120968810538),(1155,1292586425275514912),(1156,3579064711049474424846),(1157,1288077323928805393),(1158,10551929455767185498137),(1160,1058465771280466058),(1161,66498483964537087903039633),(1162,1585329197751697440),(1163,3579064711052293357600),(1164,102815746965565),(1165,3579064711049474424854),(1166,1657386792527921249),(1167,132506319249577),(1168,34155991763778151293124625),(1169,133605831123154),(1171,1094503917638303944),(1172,29319808829438023770046493),(1175,1508768004824694864),(1177,1288077325875019802),(1178,1044959372726829250),(1179,1441249191900184608),(1180,15168102569),(1181,238046415077390),(1182,16376537304),(1183,139104530301148),(1184,117659825143863),(1185,157240564908054),(1186,133604757135541),(1187,4462655053787590042416666524139660),(1189,9335151511563212128460),(1190,708174245916458613843268861984),(1191,53332488568849),(1192,134156727763125),(1193,1558314196654506013),(1194,12323893262000872570952),(1195,1585381974309797920),(1196,16175169744),(1197,157232310468625),(1198,360326455244308497),(1199,9335079443521531822237),(1200,62871559003799853940744332),(1201,76472675473257231524511897),(1202,1085473625686147217),(1203,1085495067505336465),(1204,1139516821147566234),(1205,3579082725447983906838),(1206,76171182131326297667141807),(1207,1292601818639646749),(1208,1292591923034980366),(1209,194068164870176),(1210,1044959370579132584),(1211,1139544862318362829),(1212,1026940026482163906),(1213,1044959372928270530),(1214,1441220604597854240),(1215,11806479192865622065184),(1216,139102986395829),(1218,9335147007963584495797),(1219,1139544311153000629),(1220,2974031),(1221,842273747780214938),(1222,139104396075177),(1223,184172560121888),(1225,4612122917624860860448),(1226,76473524271219989225734338),(1227,133606435135689),(1229,96768768458887),(1230,194068164771872),(1231,57128644878783260614418486),(1232,106397794988025603334340622),(1233,2398324453953180532750),(1234,227054520418318),(1235,176476985540622),(1236,133606435012778),(1237,1558304301117038618),(1239,1441220604597805088),(1240,105563317608481),(1242,1441187618846318624),(1243,122105197422654854925770786),(1244,102816485294234),(1245,100067639099446),(1246,9335147001915733975254),(1248,72846045714490915384860847),(1249,1085463728873414798),(1250,1058449279075868826),(1251,133606435135701),(1252,981904030141407378),(1253,15369773271),(1254,1085463728604979342),(1255,127558516859049),(1256,29319845736440270149992480),(1257,1094478076094881962),(1258,1058470171877130378),(1260,133605830910133),(1261,96768768688297),(1262,1288079523354746894),(1263,85772108308513),(1264,8966135548799832473746),(1265,124259176595590),(1266,8670987639222433071242),(1268,105565398564928),(1269,15167774855),(1270,72846193324476700395323568),(1271,16175087782),(1272,1499200),(1275,1288079524361404445),(1276,123159664394295),(1277,12987070831177165439005),(1278,1504264404458881038),(1279,2398324453952173842446),(1280,132505715417257),(1281,119861130215514),(1282,1094499516503900218),(1283,1026919682899566760),(1284,105565197238336),(1285,1135039612953886896),(1286,68915893012529460567990440),(1287,133606434980006),(1288,133606435258534),(1290,11745444009),(1291,9297861653862831333457),(1292,1585329197751664672),(1293,123159598211216),(1294,72846340947976033335263408),(1295,8265123232005697019962),(1296,133606837780661),(1297,1504261105521393734),(1298,1504261105521393678),(1301,1139544862251368636),(1302,8670987648018593210506),(1303,1058470170803527855),(1304,76171219011303095710113963),(1305,96768768532615),(1306,128655344132265),(1307,226503757791264),(1308,139104060137653),(1309,16980345013),(1310,3948017612969488891918),(1311,1139544860908757149),(1312,623994323983075669076700905612),(1313,15168037033),(1314,124258304319667),(1315,1135035757280059467),(1316,96768768655499),(1317,76472675504782428916056208),(1319,1022416083272196263),(1320,125909115519128),(1321,76473598022154291630325941),(1322,1008925627905581208),(1323,702640713217220636),(1325,8965959893569615552647),(1326,15772459226),(1327,16175112368),(1328,13356005721448725102634),(1329,15235186856),(1330,1135026965348057115),(1331,125356406538407),(1332,500184299868763656465291255862),(1333,8670843516337842946223),(1334,123615100178949695544115210),(1335,1089950282312065105),(1336,1094478076094898346),(1337,127557778587783),(1338,1914091971288039521),(1339,1425423),(1340,1859777),(1341,1859767),(1342,9298212957725321977899),(1344,119857236893723),(1345,10552519480646496944142),(1346,9298244509317838848174),(1347,1008926170479853643),(1348,100067639099507),(1349,123157383282784),(1350,66498447197151379519078544),(1352,963872585039691799),(1353,100953939833753197487767566),(1355,981886983817609243),(1356,2951812344557387202574),(1357,10552519480646496944150),(1358,119859855179931),(1359,183623408468015),(1361,11806425149670160719904),(1362,175926223011865),(1363,16242098231),(1364,1876184),(1366,594274090083935931278956806284),(1367,869298093920878737),(1369,7896017208799139078230),(1370,129207851728951),(1371,1080949682677350433),(1372,1837515931799576582),(1373,212947450041573385342862573574),(1374,125358688338088),(1375,12987070831177367224352),(1376,133606434791593),(1377,8966135553199758000274),(1378,8892294512816187367510),(1379,96768768655375),(1380,117659825021014),(1381,2213875024314650247182),(1382,1008892084880678937),(1383,138548129792015),(1384,3579082725450198679584),(1385,96768768680078),(1386,139104530170044),(1387,1032515441575152628214060523546),(1388,1414199006430904349),(1389,125906967773336),(1391,105565801365660),(1392,133603750527158),(1393,4169256927621634277393),(1395,139104396075184),(1396,85771570872335),(1397,1414163272303001629),(1398,1558296054712647739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2078188,get4 s2078188 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2078188 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c09981550e11 0x175c552810705ca 0xe94086866b0c56 0x25e4228891b096e) (w 0x2a9c3db87eb0856 0xb54375817101c6 0x11c06681048197 0x18e42e385bb0b6e)) (q (w 0x20c0438433086a 0x17544288835102a 0x188431286291002 0x9241e3817101c6) (w 0x10cc21a8638819b 0xa2405988c68267 0x20d40838083010e 0x12dc33585e90bae))) (q (q (w 0x19b215dc0e31236 0xa0c319820309a2 0xb9e14282e70f06 0xb9415d81330b76) (w 0x91412480cd154a 0x1cc43da87e90fd6 0x1c16a86eb02e2 0x1f7c1e3829f01e6)) (q (w 0x12021a3c391060a 0x43c2db85910236 0x10cc21a81330afe 0x57448a88150856) (w 0x18a4278880110a2 0x16fc04180870c42 0xe441a388a70646 0x1ed43f487eb069e)))) (q (q (q (w 0x1bac0b880e30e62 0xc143ef83c705aa 0x18c40ec8676821f 0xe6421984350592) (w 0x14fc48a88150532 0x13c445788510b1e 0xc8c2df86270c52 0xd1e1e38171062e)) (q (w 0x2a942dd82e505cd 0x1c39880cd0266 0x43c4bc834701e6 0x1f7c55387b70fd6) (w 0xa7c16a86eb060a 0x1e0a066c7e90f6a 0x15dc3fb896d12fa 0x23c4268835d06aa))) (q (q (w 0x1fac4bc866d0192 0x2472173caa70f6e 0x22244578955072e 0xdbe1e386610cca) (w 0xe541cc892f12a9 0x19e4279836f122a 0x18ca1b7c3c70c7e 0x1c55282e505ce)) (q (w 0x16ec142823301e6 0x16140b8824906de 0x1fac4bc83470e62 0x1f7c3f98aa70f6e) (w 0xa7c16a86eb060a 0x412142c7e90f6a 0x21c2db80470166 0x175441a815d0106))))) (q (q (q (q (w 0xa1431086251002 0x10d4066836f0b8e 0x5c407185850e62 0x43c4bc83470492) (w 0x1f7c55387b70fd6 0xa7c16a86eb060a 0x11e3f987e90f6a 0xaec335862b1549)) (q (w 0x9141248047096e 0xf1c0878979068e 0x1fac04982390fe6 0x1cc43da87e90f6e) (w 0xb543758171154e 0x11e14f83050fbe 0x324066c2990591 0xed40658357127a))) (q (q (w 0x8cc27a86450a96 0xaac45387f30bca 0x1b34537807f028a 0x1f7c0798007008e) (w 0x38c18b8171060a 0x11e16a86eb053e 0x1fac16182bd0c65 0x11e0238799053e)) (q (w 0x222411083db0769 0x3ce15b87c68197 0x982087c80312f9 0x1daa11cc23f0112) (w 0x1daa130c0470562 0x11e130804701e6 0x12d2079c0890769 0x28aa130c3bb08e2)))) (q (q (q (w 0x225c4fe42858af2 0xb5606f85b68577 0x57202dc05b02c1 0x2ce06f81070166) (w 0x1322173c3c71119 0x202a0c9c193088e 0x11cc22c4305847e 0xdbe447845e868f)) (q (w 0x14821cac1d109dd 0x1b21cbc915095e 0x1b62518a2d07ae 0x30e03d80890185) (w 0x23c21ccc5010ea1 0x1c821cec399097e 0x1dca1d0c22b1302 0x1cca1d4c013001a))) (q (q (w 0x22ca1edc2c7057e 0x5c434543e989ea 0x102e459893487f7 0x2254336898d09a1) (w 0x1cbc414440d8a02 0x1a3c37f44378242 0x1dda21dc78f0ef2 0x2012140ca9b0502)) (q (w 0x1674378444182e2 0x12942518669091a 0x72c0094481899e 0x2754036861b0522) (w 0x1b610184a3099e 0x572241c17111e9 0x394155441b8836 0x4540ac44918da2)))))) (q (q (q (q (q (w 0x126e0e985d882b3 0x2be0468049015d 0x2bc427847b04e5 0x1cca057c25707ae) (w 0x1e7c03280af03e6 0x59412b854b0f82 0x594557878b0726 0x2be1608a0c80cb)) (q (w 0x8a41d582031179 0x1c8402581e90162 0x5ac37d8303060e 0x1f0403280af0f16) (w 0x95c2a5854902ca 0x95c057896480cb 0x2bc0bc878a815f 0xd8c03283dd0f7a))) (q (q (w 0x28c2032c1650f82 0x28341808a1503e6 0x1f040b8878b12ca 0x19436f825702ca) (w 0x59c36f40658456 0xbfc39086fb0582 0x59412f89650dba 0x5c43c540af8456)) (q (w 0x4fc0c94273815e 0x1a6c024826d0162 0x22fc14a828f08f6 0xf742a581f30e42) (w 0x5943e0879f004e 0x9cc36f822b00ca 0x196057878b0726 0x2bc136c16b0f15)))) (q (q (q (w 0x19c113872084e7 0x1cc05880ad0096 0x55c25d810a8097 0x27e024809f0062) (w 0x1d40c9813f117d 0x12404f80ab044f 0x53204fc0d70606 0x35c04f847b044e)) (q (w 0x1f043cf81710dbe 0xc0c057878b02ca 0xf7411580650546 0x27e0bc87bc80cb) (w 0x196057878b00ca 0x19603282730df5 0x42a057c26904d9 0x2760d2814d013a))) (q (q (w 0x1e7c04e83031591 0x2bc37d822b02ca 0x12ec4898446813b 0x34c04e8090844f) (w 0x1bec0b886df109e 0x246134878b015e 0x258204ec4931225 0xc0c24784bd1566)) (q (w 0x1f043cf814d029e 0x1340d2810a829b 0x2b4a0d2c48f0296 0x69406a87211566) (w 0x89c048822b029a 0x213c069879f0f82 0x9a43c581710dbe 0x6960b280af0df6))))) (q (q (q (q (w 0xf641b081f30a15 0x1e7c06a81930e42 0x276069809d0f82 0x52c02680bd0215) (w 0x89c115809d091e 0x5c436f884f01a6 0x1f040b280af0df6 0x136134878b0f3e)) (q (w 0x1340a784bd1559 0x34c1138091034a 0x5943e0879f109e 0x1b7c03280af0df6) (w 0x136134878b02e2 0x53425e88cb0095 0x1b7c0328165029e 0x2bc37d807302e2))) (q (q (w 0x246134878b0456 0x19c170814906d9 0x1c8402581ed0156 0x24406c80d707a6) (w 0x1f043cf804d00e6 0x2bc37d822b02ca 0x9a43c581710dbe 0x1361e9836c8097)) (q (w 0x2ac058808d1195 0x124032816500cf 0x1b7c06c83d30096 0x1bec134878b02e2) (w 0x2363e0879f015e 0x23403a81470325 0x1f043cf80d907a6 0x5c436f80af0df6)))) (q (q (q (w 0x1c82046c2690f16 0x22fc01b80390c32 0x12404682270216 0x1e7c0b886df0096) (w 0x1e2c11581650f82 0x12e05786fb04d2 0x58c2f288af0e99 0x55a046c23f0112)) (q (w 0x28cc11880a70606 0xe4018808d000e 0x12fc08580dd006e 0x1f140b287c10772) (w 0x1b7c0248065021a 0x12c23d878b02e2 0x9a411580af0df6 0x64c03a8066806f))) (q (q (w 0x5943e0879f006e 0x5c436f804900ca 0x1bec025847b0f16 0xde134822b015e) (w 0x4fc08580310155 0x59401b843f097a 0x1e2c0b886df0092 0x2bc37d804b08f6)) (q (w 0x132018c2690456 0x1b7c01880d9027a 0x1f043cf804b02e2 0x1bec134878b02ca) (w 0x9a43c5809f015e 0x5d4162878a8063 0x1b7a01bc0310d82 0xc4360803702de))))))) (q (q (q (q (q (q (w 0x11cc1c4894e8063 0x12627c854a806f 0x1d9a025ca1f04b1 0x6da026c7c30b0a) (w 0x1c82032c6b5018a 0x2244d1406791e2 0x1c82046c75d0062 0x2462678ac113b2)) (q (w 0x267448a409d8f86 0xde204fc7bd0062 0x10ac1dc8a21158a 0x267401884b3096a) (w 0x2a9c018809f0f8a 0x1ef404680070eba 0x1b041ed89c2813f 0x5744ad807b01de))) (q (q (w 0x29e3e0803102be 0x22541cc842b12ad 0x12c2057c0310742 0x1f0456282510606) (w 0x24405781831416 0x188440080a7021a 0x13d4405866b0646 0x1ef404f846d0062)) (q (w 0x2a9c02c808d000e 0x235c04e40918eba 0x14fc28e893f01ce 0x2a9c02c83c708da) (w 0x2443e282cd0eba 0x1c01887bd013e 0x28e43904091811a 0x27628e851f0f92)))) (q (q (q (w 0x226c40586930a7a 0x27e01884f109fa 0x15a407384770b29 0x19bc03388950c62) (w 0x132c0cf89d912f6 0x14fc28383c3077a 0x1e743cf87bf013a 0x128c50183890b06)) (q (w 0x1f04036804d013e 0x2340038aa70122 0x1aac34180590eba 0x27613f89c880cf) (w 0x1ad42b88a21052a 0x1e7c2cf8a1d158a 0x30c1db40a78f82 0x6e40e580c906ae))) (q (q (w 0x280c1c4864900ce 0x13404f80a70f8a 0x24425187c100da 0x1d74553808d000e) (w 0x189c31588af00b2 0xd82033c0310646 0xb0c3c5408d806a 0x1e2c15e872100ce)) (q (w 0x9c229406780ce 0x2a9c267866c8123 0x22e402f409f8eba 0x8cc16188950f16) (w 0xb3c3c5405f89fa 0x1e7c50e82c30f8a 0x29e27e87c10062 0x29c04883750a15))))) (q (q (q (q (w 0x27c02f84fd0466 0x1d745538067000e 0x2b5417a80ae8123 0x1e2c11f87c51172) (w 0x102420387bd14f2 0xc402f8091088a 0x19c119875d154e 0x17e04f800709fa)) (q (w 0x142434180ef1275 0x39c45c87c50a3e 0xd441b8895058e 0x132c0fb822f00f6) (w 0x276c52780c9009a 0x13f402f8ac11486 0x1d7455380310372 0x163a02fc0670466))) (q (q (w 0x21ec0db4091819a 0x15c413a829504fe 0x92c36085e70e42 0x1e2c03382330f3e) (w 0x1d74553805f04d2 0x10044f6409f80b2 0xe8c39086b51442 0x1f043cf868d06f2)) (q (w 0x29c04f87c4814f 0x1643ae8aa700be 0x1c82033c0670466 0xa5434d405f80be) (w 0x17c4ec8ab504ea 0x1d7402c8aa700ce 0x31423583f680b3 0xa4416f8567080a)))) (q (q (q (w 0x11d422e405f84ea 0x119c06283f680cf 0x10bc31c409f8806 0x10c425b40a7885a) (w 0x19e08b8066815f 0x741098289118d 0xc8c059810703be 0x229a00ec1610212)) (q (w 0x5ac34740bd81de 0x34e4f588a0819b 0xc7a06ac2b70681 0xac406a401d803a) (w 0x3d407b863481ab 0x1f44090878081b3 0x42e4d8878e820f 0x56209ec23f0439))) (q (q (w 0x141c3d6413f92de 0x24520a3c32b065e 0x7dc54c41498cd6 0x1b8c0b8810a829b) (w 0x10c4357410b9362 0x59611f88d682b3 0x1f620c1c581008d 0x21cc3ee419f903a)) (q (w 0x137427441a58c2a 0xaa40dbc65f09b6 0xae452841b9856e 0x7b6101851483bf) (w 0x1bc210ec4a70059 0x89e359856108c2 0x9a63c287750e15 0x9b62f088d10a19)))))) (q (q (q (q (q (w 0x200408a841b12a5 0xa4631082738ca6 0xe14348816d0edd 0x221405c84cf03ee) (w 0x39402281088173 0x24f415c842b0db6 0x2e43ca851f0f2e 0x15ac26c86950bda)) (q (w 0xffc146851d0ad2 0x166c2cc82170736 0x1c6423c8139026e 0x11608a87910f0e) (w 0x233c03282b70e65 0x1dbc538862f00d6 0x1a8402282e505e6 0x1e2413985d30bb6))) (q (q (w 0xa4447f87570f26 0x16040c185850262 0xac4437404588aa 0x10443ab8793056e) (w 0x19622a81830b0a 0xed2035c4730291 0x290c3e940b98796 0x10741db410993b2)) (q (w 0x1a0c34085e90c8e 0x1b43b383890a42 0x1b62c287650306 0x58420e841705cd) (w 0x1b43b0806b0bd2 0x274510406b8b0a 0x26ec1e685710d6a 0x1da43068a0b04a2)))) (q (q (q (w 0x42426584cf00d6 0x10442c884550306 0x2f2035c5850eca 0x282c11981c3057e) (w 0x1d942c8845509ea 0x16142088183099e 0x1b418c876880db 0x60c26584cf0ece)) (q (w 0x19b4437406d8b0a 0x1ac003806d13b2 0x1d94208818308aa 0x1fc35b406b8b0a) (w 0x72c117824f00db 0x27653b858500f6 0x1da4191867b14c1 0x7dc4cd8a210466))) (q (q (w 0xbdc13f82dd1392 0x132c267876714ee 0x15c413a89d90d6a 0x1ec04e89bb079a) (w 0x1044379875b00d6 0x1ae0c184550b0a 0x101427082b702fd 0x29ec04ec27b0d22)) (q (w 0x1cca05ec4110306 0x1aa084c1e5117e 0x1940228455017a 0x161453d875480d7) (w 0x247c07c40bd80d6 0x8e415c86d881f3 0x1e0441e80070eaa 0x3e62c2875501f2))))) (q (q (q (q (w 0xac407c84fd11f5 0x16140358755017a 0xfa43d9406580ca 0xd941b4853a80d7) (w 0x281c0e483e4817b 0xce0198a5a81f3 0x23a40848a630be9 0x42614a81e504f6)) (q (w 0x1e6c0af8ad70bc1 0x14d418f86f70f1a 0x69c19a88f6826f 0x42431741398346) (w 0x1cca084c27b055a 0x874113414989be 0x70e1a6834282db 0x26f20b3c1671219))) (q (q (w 0x5c44ff41c989b6 0x89e55b894c842f 0x5120dfc1bf0751 0x11cc096414582ea) (w 0x92c01a8602825b 0x74c2f386cf045e 0x134c41241d38466 0x9ce15d81608473)) (q (w 0x168a13dc233158d 0x138426f87eb005a 0x1cac20c836e84ff 0xc2c4c3428d8bc2) (w 0x197c07d82ac8523 0x3ee00b8a67001a 0xa8e4888a5d0025 0x16c2154c4f10d3d)))) (q (q (q (w 0x71c2fc83b70656 0x2d44348199004a 0x2224339815f020e 0x230454140259002) (w 0xbc445882591146 0xacc4f884a7094a 0x66646489f0816b 0xbac2d4851d05d1)) (q (w 0x1704468819905ca 0x129c0258a830bc2 0x27c425282f1043a 0x12e00380b50566) (w 0x1b8a05ac551017d 0x197a05fc9df159a 0x1a9422d41998526 0xbb4042882a84b3))) (q (q (w 0x1b84071875e810b 0x4ac03081568527 0x2240254061825e 0x6743c2404b800e) (w 0x197a095c7f10faa 0x276a097c5050cda 0x139a15dc9cf03de 0x159c2b184230b12)) (q (w 0x484343412f825e 0x1e0404287968583 0x57a166c7f50fa2 0x65a174ca83152e) (w 0x5440aa871700e6 0x57c466810d12fe 0x181c40985c10c42 0xb343ee42f58442)))))))) (q (q (q (q (q (q (q (w 0x1fc41c48436859b 0x1e52185c7d50f0a 0x2163e7877f010a 0x23a034c069071d) (w 0x36c005c00b0022 0xd0e52387d48633 0x14bc135837307bd 0xd8e19885470a96)) (q (w 0x1f421b2c4cf025d 0x7e413642a98552 0x1f2c3bc87db06d6 0xb662f482d884db) (w 0x5821b5c2170dc5 0x11cc1cb410f821e 0x1a0a1b6c7770efe 0x1bb428680e30e9e))) (q (q (w 0x1f543b687850fe2 0xdb21b9ca7d06df 0xb3411f83c70c02 0x4ba042c089010a) (w 0x10e411642cd94c6 0xdb64be8776845b 0x1f7411f836b0ec1 0x434084436b8f1e)) (q (w 0x214095410981ba 0x92095c26d0a9e 0xb9418f86210112 0x2692012c12b0b4e) (w 0xc7c054862100f6 0xb9418880730286 0x169c1dc8a1b081e 0x9445c854b06c6)))) (q (q (q (w 0x10841af81b500a6 0x7c44f884ed06ae 0x9f407c800703e6 0xab4473855b0abe) (w 0xcdc10e84a703d6 0xa7c0ec84db0996 0x42c0978365039a 0x9625282cd056a)) (q (w 0x73401284270c31 0x6743aa4025859a 0xdca029c75f0ece 0x13b42108895010a) (w 0x9b401282cd09fa 0x4bc265810b06ca 0xb340f284a7094a 0x38c1c48272810b))) (q (q (w 0x224054c7970db6 0x14c042878d0f2a 0x132c253854f04da 0x42c012812f06ca) (w 0x28d40034053894a 0x14e1b282cd00a6 0x12940298a35004d 0x1e32029c365059a)) (q (w 0x22a44304085816a 0x4340af81371002 0x129c4588315010a 0xb1c08584fd112a) (w 0x72c118807b094a 0x23c42ad805309b6 0xb341b280c90842 0x4b44224085825e))))) (q (q (q (q (w 0xc7c3c687950f2e 0xb941d683b9134e 0x87404282f700ea 0xd741aa83570596) (w 0xb1c085822d066e 0x129c034807b094a 0x32421088950a62 0x8c40f58a49011e)) (q (w 0x13f4539805309b6 0x4bc1b282cd0396 0x14344c483b6810b 0x2143e587db150e) (w 0x285411881f700f6 0x129c0e580c906ae 0xb3426d84cb094a 0x1e52042c12f06ca))) (q (q (w 0x2a63ab878d0152 0xb3c3af898f1525 0xdac05483c7047e 0x2d625384a50216) (w 0xb9415382670d35 0x18842868aa50436 0x178c40088d10b7a 0xcfc07182170bc2)) (q (w 0x1f443f786e90ed2 0x132c25380a9016a 0x42c029812f06ca 0x214013800706d6) (w 0x1c04484a5004a 0x7ac45c4025810a 0x10345008152804f 0xb34012821d045a)))) (q (q (q (w 0xb341b28025004e 0x9416182cc804b 0xa642128564804b 0x9e012827110e2) (w 0x14e012821d1475 0x1d42f4894302a9 0x51429086c50d06 0x13ec3ed87dd06aa)) (q (w 0x4fc37f84cf1442 0x1d84371810b01c6 0x1e3c14a8297057e 0xfc415e858f0562) (w 0x159426583e7083e 0x15c43d381bd0ac6 0x14c3f0821d004a 0xa3c25284a70f96))) (q (q (w 0xaf40124085804a 0x941fa82768153 0x3e615f8024816b 0xa04174871d0525) (w 0x4a431088010ca6 0x15941f38295063e 0x2d407c80a905e2 0x14c45880250ae2)) (q (w 0x9414784a5094e 0x1bd417c8784825b 0x9d4094412f9146 0x129c09682e5025e) (w 0x942b880b500a6 0x4fc1f38950816b 0x1e3436d86f70f36 0x14c05a85710eae)))))) (q (q (q (q (q (w 0x2a401284a701f2 0x2d62ba8a3e80a7 0x92030c06102a1 0x8cc405412d851e) (w 0x1c101899b0f2a 0x241403d80890cb6 0x132c0fb825908b6 0x25ac51083fc826f)) (q (w 0xf9c4ec81370526 0x74c2df41378d6a 0x133c449869b078e 0x1f4209fc4f10f36) (w 0x28842f2859314ea 0xa4c370815d0882 0x4fc239875f0f1a 0xb7c08682dd026e))) (q (q (w 0x163c27882bf13b2 0x1ad4327841f0ae2 0x4b418182df13b2 0x2a4029821d016a) (w 0x4de2538025010a 0x2d43c6836d0fa9 0x940548053043a 0x281209fc137094e)) (q (w 0x50e57684590712 0x1ba20a2ca210f01 0x288430682bf01c6 0x24540a288090b1e) (w 0x196c32985e90cc2 0x15941f3841f0286 0x94042812d0ac6 0x38e0128571026e)))) (q (q (q (w 0x1c3431488e50fa1 0x1e343ea8777027e 0x2a404284a701c6 0x8740128053016a) (w 0x288415440e3826e 0x133c20f83670b1e 0x189c2b18565115e 0x4b43ea813f0ae2)) (q (w 0x9402980b501c6 0x4fe2538085043a 0x1394003881f06dd 0x163c03d8089057e) (w 0x133c1f3841f0616 0x15c42b185650996 0x4dc071813f08e6 0x14c05a8085094e))) (q (q (w 0x14e096821d004a 0x2a402980f90215 0xcd40cd4053894a 0x2160128053052a) (w 0x152c119808905e9 0x1c4f8812b04d6 0x9c26781d509ca 0x42c14f81bd094e)) (q (w 0xcd425282b3055e 0x70414b83f107ea 0x87414a85a7055a 0x109414c85630996) (w 0x214012805304e2 0x129c0428061032e 0xfd415782b3094a 0x940298295052e))))) (q (q (q (q (w 0x133c0254061843a 0x4a414c8563004e 0x14c138829500c2 0x251425383f5004a) (w 0x146a012c02500a6 0x1e2013c5130292 0x15c4232404b832a 0x1d9a030c02700a7)) (q (w 0x1da437986b702d2 0x2160c1805880f3 0x2e4278803f0705 0x1734322867f0136) (w 0xfe12583cb115e 0x2a625281830455 0x125438186f910c5 0x3e65408a9681c7))) (q (q (w 0x2a40c187c111e5 0x162094c495094a 0x1294095c183056e 0x1cea094c129025b) (w 0x12ec3874137866e 0x128c246813710c6 0x4a625281290392 0x21209bc56d11e1)) (q (w 0x4fe09484a50562 0xa5409481fb1309 0x15d40a084810252 0x5da094c13f0252) (w 0xadc56a813f852a 0x4ea0a2c86d0287 0x64a09dc07b0112 0x2b7c56a416987a6)))) (q (q (q (w 0x4da0c9c0a90252 0x656094886b089a 0x129425182c310dd 0x4a40c9829110d6) (w 0x64e252822b0306 0xc3c2d3829d02a1 0x1ec0c7871f0e46 0xaac0b080070d86)) (q (w 0xacc3c6817107f6 0x128c08681210ebe 0x64c252822b0252 0x1aec38f80068337) (w 0xc3403d87570112 0x2d443585a710de 0x120c0b1890b0ada 0x8ac25180e50336))) (q (q (w 0x4a40c980a9094a 0x4a41868ad48337 0x2b54172831e8393 0x66c0b888010c42) (w 0x2a40c981c9028a 0x516252812910d6 0x51436b82b702ed 0x2a409480b510d6)) (q (w 0x14b40ca41458326 0x5120bbc129127e 0x516252822b0b0a 0x16143aa81430305) (w 0x1294115812910d6 0x1d40b44143828a 0x4a443581571496 0x5160c981430316))))))) (q (q (q (q (q (q (w 0x7bc0f1808d09d9 0xe8c1d580ab0162 0x5d4571408d8692 0x1d5c0ba86b682d3) (w 0x2a742be814482eb 0xc3c4b180d70b4e 0x50c0c581290946 0x1d0405440d78326)) (q (w 0x21ac0a180d7089e 0xc6c16e40a98252 0x21ac2e281990e66 0x1d0409640d78596) (w 0x2a44c080d710d6 0x280a096c4a30252 0x5dc046858500f2 0x1640c18141032a))) (q (q (w 0x7c42d1839d11d6 0x128c252858b056e 0x4b426080a90252 0x4a4251898101ae) (w 0xe8c1bc40798152 0x2aa409f408d8d1a 0x29a054cad5026e 0xbf44e940a781d2)) (q (w 0xfac1f68aba81af 0x26ac22c802300ae 0x22243298a250762 0x265c1aa40238712) (w 0x940234057938e 0x15040ee822081d3 0x298c4f741298482 0x190436a412d94ce)))) (q (q (q (w 0x4fe1018536826f 0x4ca0a1c28f10e1 0x28544f4414585aa 0x224443f41778566) (w 0x1e2406081d100c6 0x21c40bb82050e36 0x283c43f40c18566 0x21c40608039039e)) (q (w 0x197a01cc1d10566 0x197a060c793051e 0x1e4c01c828f056e 0xaaa01cc2b30e7a) (w 0x24e405b416f82de 0xacc01c84d10f26 0x74407a89e282ef 0x1aec09b80b881eb))) (q (q (w 0x20fc07a871b0116 0xd5c41e84f1053e 0xe426880d3072a 0x8a411988a100f6) (w 0xacc39e81d102ee 0x22c06088708117 0x1cf426881770576 0x4b2045c2b30072)) (q (w 0xacc3c982b1056e 0x34e0f582648183 0x832060c2b30182 0x8a4524871b0066) (w 0x22c00580390182 0x2e159873d03a2 0x74400580d3045d 0x27a2019c2b30e7a))))) (q (q (q (q (w 0x2c117803304a2 0x2e159873d03a2 0xacc39e824f13d1 0x29ec4f140338016) (w 0x22c38d827d00c6 0x7443c482291492 0x1cf400580330bce 0x8ec001400b8566)) (q (w 0xb5c4168223050e 0x17842f2885f0c0a 0xe0fc81631596 0x17e408e81190b61) (w 0x8ec11b81c70006 0xe0fc805b09ee 0x211a019ca0f008d 0x1b8a01cc46f08e2))) (q (q (w 0xaf4369408b82f2 0xccc51740c18586 0xacc04240d3866e 0x1340fc875481eb) (w 0x23e208cc0590b0a 0x159c023413789c2 0x5de3d484e882c7 0x144c28a83850299)) (q (w 0x64e15c86f2829b 0x5ac25280310b0a 0x4b20b5c2f105de 0xae443641959442) (w 0xbc4177816b094a 0x6664f8886c82d7 0x12ac360419b804a 0x22403f87c5000e)))) (q (q (q (w 0x1f0c51e81e100f6 0x11417c847900b2 0x2dc45041c7822a 0x1ec0448007056e) (w 0x2dc14689dc816f 0x1fb407383430f92 0x128c0128115038e 0x4240b041c780f2)) (q (w 0x1884400815f05d2 0x280c3ea80b711fe 0x1e40cd81c70f9a 0x4260b580250946) (w 0x2dc21b84190e55 0x1941c486f31502 0x1bf438587050b0a 0x5ac08487030df6))) (q (q (w 0x42603c84a3004a 0x5ac46080b702bd 0x1e40cd812f14ba 0x424267809d01f2) (w 0x21ba084c4a3004a 0x133c012805f09f2 0x280c02286f280bf 0x42402c858501ce)) (q (w 0x940b584a300f2 0x1160b980c0804b 0x212060c24f037d 0xc8a042c4a50572) (w 0x18ac2c2886d02ea 0x2243fd83b50c92 0xd5c01a822f000e 0x426252805909da)))))) (q (q (q (q (q (w 0x2aa4251886f0109 0xb1c15f84a5097e 0x15bc478886e810b 0x12fc55484a50946) (w 0x5042c488b282d7 0x12fc554816b07a6 0x5ac26786f082e7 0x36a0b5c4a50946)) (q (w 0xe9454680770022 0x79450840778176 0x128c0b5858910de 0x36e25f8aa9094a) (w 0xb6c1178319029d 0x12f426180770416 0x6d4092860e829f 0xee40a78a150212))) (q (q (w 0x7cc505802503ca 0xe941a2807903d6 0x4409389468213 0x130c25e83a50212) (w 0x23f41f04109804a 0xadc505856f0212 0x7cc0f281eb11e2 0x2aa4252886f0586)) (q (w 0x36c0b98085097e 0x25c206dc0790946 0x1da084c16f00fe 0x23c401283130ade) (w 0x5cc06d886f0586 0x12f425280790946 0x21425f8aa90986 0x36e2528abc80ef)))) (q (q (q (w 0x3ee25280fb0591 0x3d2092c58100b1 0x3ea07ac077094a 0x129403b80f50256) (w 0x1de04284bf1552 0x28c062803d034d 0x139427180730142 0x158c2b2815702a2)) (q (w 0x60c26184bd004a 0xa5414b828f057a 0x129415880fd00b2 0x1dc14c858f010a) (w 0x940c1403d897e 0x12f41f083a502ae 0xa5414b82bd0986 0xdf425282b100b2))) (q (q (w 0x12fc03b82990b1e 0x1dc14c893d007a 0x133c029403d897e 0x1ce13a804680a7) (w 0x11a03bc571008d 0x133c02340858aca 0x28e2a784d08143 0x238a062c56d008d)) (q (w 0x167c02340f58a9e 0x3f6408804681f7 0x11a093c405008d 0x1194023412b8de2) (w 0x55e1c08046829f 0x11a0b5c927008d 0x1a44023417387e6 0x60e35a804682eb))))) (q (q (q (q (w 0x11a0cdc9e1008d 0x2b0c02341b5932a 0x61e0c38046837f 0x11a0e3c9a9008d) (w 0x153c31941c99582 0xb601680468397 0x11a0e9c2f7008d 0x17ac02341d995c2)) (q (w 0x786437804683bb 0x11a0f7c54f0505 0x504023417f82fe 0x7ee44a80468283) (w 0x11a0a9c153008d 0x16d4023420b9422 0x5b60b68046841b 0x11a09cc139008d))) (q (q (w 0x248c023421790f2 0x2d605a80468437 0x11a030c061008d 0x15c02340d781ae) (w 0x2a6054804680af 0x11a04ec09d008d 0x17c0234195832a 0x96012804680bf)) (q (w 0x1322023c053008d 0xda45114053807a 0x198433388890046 0x1d9c3b684b50a3e) (w 0x1c443b0875f0ed2 0x294a011c5830eb2 0x6f42d485a70a5e 0x22e0c2808a843b)))) (q (q (q (w 0x127a116c3c7122d 0x1d9a118c43d094e 0x12cc330865311b6 0xb0c3ab42378856) (w 0x17400381cb10a6 0x1d7c4ac8769046e 0x5ec11884891472 0x10f436b83a70ec2)) (q (w 0x1144236844312f2 0x17637987650eb6 0x260421080c91375 0x8c6253875e8397) (w 0x19842a9865312a6 0xbe423f89fb0c9a 0x1bcc21581cb0eda 0x1d8422180bf00ba))) (q (q (w 0x5240f740bf887a 0xc042c389810586 0x7be15e89ba8293 0x9463ab823b8586) (w 0x2343b440bf817e 0x1d5c4768aa30466 0x19ac31582e50602 0x14b411b42658966)) (q (w 0x1d7c23a82650b52 0x1c02e842b094e 0x1d943ad8979017e 0x1b5c21e876102f6) (w 0x1a02ec6f30886 0x19ac2f4823113ee 0x5ec02e876d13f6 0x110c21e86d70ec2))))))))) (q (q (q (q (q (q (q (q (w 0x17605f86f30856 0x8c205fc43d0ec1 0x12ca11bc6f308ea 0x10ac0c0823712e6) (w 0x1743aa86f305d6 0x76c3af40bf817e 0x1d9c12a8769094e 0x1d840bd805d0eaa)) (q (w 0x2fc3ab86f3087a 0x7dc1c28516817f 0x170c32982d700ce 0x155c259866b0cc2) (w 0x8c408b892908ea 0x1743aa842b0a5a 0x1bcc21e876102f6 0x2fc3b2875b12f2))) (q (q (w 0x170c2aa8ad880cf 0x27ec23f866b0c9a 0x5ec033876d05e6 0x1743aa86f30856) (w 0x1b5a02ec43d0ec2 0x176092805d0886 0x492033c43d0249 0xeac05d40bf8886)) (q (w 0x10e424c85a91302 0x1a05dc30712f2 0x1da41c28aa314d2 0x1d5c2a9832513a2) (w 0xb9417f80eb0b36 0x21d4335862b08e6 0x241a075cabf0cc6 0x26ea08bc68b0862)))) (q (q (q (w 0x1b5c0b887570586 0xaf43ab417b8b2e 0x165c36b817b02e2 0x28d40a581d282f7) (w 0x26ec02781c90162 0x63c264848f0bce 0x1dc3b2875b007a 0x132424784fb0b1e)) (q (w 0x1d943ad803d031e 0xafc27d8090809f 0x13c129824f1376 0x1d6c3b284c9091e) (w 0x192027c03d031e 0x1484341862b12fe 0x1da402384cb0ece 0x95c3ab89bb02fe))) (q (q (w 0x1d941198253049e 0x52e3af805902f6 0xac2f388370191 0x113422280750296) (w 0x1d94027844f0896 0x129401e818f0eb6 0x13e03c876d0946 0x1240b580691481)) (q (w 0x1d401581f5015a 0x113c225844d0976 0x128c01e8079031e 0xc9c3ab402b894a) (w 0x18842cc882505ca 0x1a2c2f0880110ea 0x15a403b85250dae 0x129402c84fb0b1e))))) (q (q (q (q (w 0x123c0e1876908da 0x13c39c802b0992 0x63c0bd80790eda 0xae3b2875b007a) (w 0x17cc3b3819d00c9 0x163c0bb80770142 0x1d94264848f09f6 0xac01e817b0eb6)) (q (w 0x1e43b6804f0e72 0x1640c784a30ebe 0x35c2f94049894a 0x1d9c08c819d00ca) (w 0x3bc02d81f7041a 0x8cc024844f089a 0x13c39c80890056 0x1640bd875b0eca))) (q (q (w 0x1db4251875f094a 0x129402c858100f2 0x160425280588057 0x484251875e8093) (w 0x1db2027c2ed02d2 0xac35b804f00f2 0x1ce40018766809f 0x1d8c27e80c902d6)) (q (w 0x7bc0bd87590e22 0x191405c835706b2 0x16407782ab0bca 0x14c227844b087a) (w 0x64435b804902f6 0xac036804f0eae 0x96420c895c8007 0x1d7c016812100b2)))) (q (q (q (w 0xf2c001846d090a 0x1240bd876900da 0xe01586b70eaa 0xbb40468621126d) (w 0x54c155876d1002 0x113422280ef091e 0x1d6c3b2844f0896 0x12401586b702f6)) (q (w 0x28740f58090809f 0x652034c0fb09ea 0x1d5c0278069058e 0x1243aa875b0eca) (w 0xaf412d404f8006 0x3ec27a8a1d00d3 0x1243ad8765009e 0x121401640038006))) (q (q (w 0xe2528002805b 0x162027c44f00a5 0x5ec162802d00ca 0x1db400182cb0092) (w 0x128c3af804f092a 0x2b609f8974809f 0x1d9c27d80a10586 0x164077810900ca)) (q (w 0x123c3b6802d0796 0x5ec3ad8765092a 0x1b5c35b80030596 0x182016c0490ed2) (w 0xe1407e80a109fa 0x1d9c05c83b306ae 0xf2c2f281090c8a 0x10f407782ab00fe)))))) (q (q (q (q (q (w 0x5ec3b4802d00a6 0x128c3af802b0d6e 0xb602786d70092 0x1db4032806906f1) (w 0xb2c0bd8079007a 0x128c3af84a500b2 0xb6016804f8006 0x12400180c511d5)) (q (w 0x124032876c8093 0xb2c0bd84a30ebe 0x129402c81910006 0x131c01f4003805a) (w 0xc2f2848f098a 0x1b425280ef0556 0x62c3ab804f0ed2 0xac35b802d0322))) (q (q (w 0xe0bd875b0eca 0x1e9a015c0e30b55 0x3e00780150b72 0x213200ac37506fd) (w 0x14a40da80c506f6 0x1da42c88a84805b 0x25e402c403f8146 0x1263b2875b0b02)) (q (w 0x1da2027c4a70249 0x1d84029c3c70cfa 0x1db41dc804900ce 0x12dc16c866a80c3) (w 0x1d54027875f00c2 0x19c3b0817b0856 0x162c47540618e72 0x1743b680610932)))) (q (q (q (w 0x182406540618092 0x1adc33586610102 0x25641dc83d5096e 0xfc046852b0466) (w 0x5ec21587690c1a 0x1ce402480670ec2 0x224110403f80c2 0x128427884ed0382)) (q (w 0x18241e387390466 0x1a60bd8a190cd6 0x1d5c161830907dd 0x13b40e08221047e) (w 0x182439c80690112 0x1a60bd8a190cd6 0x1634034835701e5 0x14e439c805d07c6))) (q (q (w 0x28643308889078e 0x5ec01f80670ec2 0x79c27640698856 0x2c2017c02f0156) (w 0xd5c27681d703ce 0xbe017807b05ce 0xbc0c683050ead 0x19ac1a480750b1a)) (q (w 0xbe215817b1432 0x15403883f90251 0x26c36383710a46 0x9041e780810132) (w 0x1a401786b71242 0x18242e78889115e 0x286433586610cca 0x4c40bd842b078e))))) (q (q (q (q (w 0xe44033876100ba 0x110c03087390092 0xbe01f858100b2 0x1d9a01fc4990291) (w 0xdc02ac10d138a 0x1db4253875f0c76 0x63417f86b7007e 0x126c327403f8ec2)) (q (w 0x1832030ca2d138a 0x28c27384f10d3e 0xf5c45780610ece 0x5ec55f80eb0cca) (w 0x12640e540618ebe 0x129c21080610eda 0x19c3b0805d0856 0x232030c02f0092))) (q (q (w 0x1840cb406984ae 0x1742158453007e 0x1241a7834900ce 0x15201fc0bf005e) (w 0x1adc31d803701d6 0x129c030876d0ebe 0x10ac09284430176 0x1743b2875b02f6)) (q (w 0xfc01780670ec2 0x2f446982d2806f 0x170c22f822d0aae 0x22bc33086530cd6) (w 0x145a01fca190cca 0x1d9c29685a91206 0x1db401f83850712 0x1d8c23684730072)))) (q (q (q (w 0x19ac2e187550eb2 0x7f201fc17b1432 0x155c16982d70422 0x17f401f8aed1356) (w 0x170c32985ad099a 0x246c335866101be 0x1a43b483c71432 0x1c4403680870106)) (q (w 0x1b5c090817b0eb2 0xdc3aa81250886 0x19c3b080490432 0x1db2017c02f0856) (w 0xee43308abf00a6 0xbc41489091002 0x1d840bd842b0242 0xdc3aa804900ce))) (q (q (w 0xbc027875e805f 0xde12b8378805f 0xfe1a684dd0815 0x19b44ed82030145) (w 0x136c01f404f83d6 0xfa40468354807f 0x1560ac86c480a7 0x1761dc83790349)) (q (w 0x22b41bc8a1b00a5 0x1861588a8a80a7 0xadc1588a7b0341 0x34c535403f807e) (w 0x4bc46c879a80cf 0x138430b817480d3 0xac3f6407589b6 0xd3417282ed05d6))))))) (q (q (q (q (q (q (w 0x6a015c4df09c2 0x8cc11e854d07ba 0x137c26e81bb037a 0x2aa2040c23f0fce) (w 0x2502046cadb089e 0x2660dd81bd1396 0x6ec0de89cb00e9 0x185a03ac0990eca)) (q (w 0x2ae0de81bb1396 0x5ac00382a10fc5 0x13741a684db107a 0xc84310861304ce) (w 0x1df401580990eca 0x272c05582171412 0xae0dd8075037a 0xac040883d000d))) (q (q (w 0x137426d80990eca 0xae0de81bb1412 0xac0b882b90dc9 0x2340de81bb1412) (w 0x1c044814c8057 0x1d626f84db03da 0x1d92040c48b0621 0x6f40ba81731282)) (q (w 0x23627081bb09b6 0x26601584a703bd 0x23404c85830ec9 0x160c41e8764811b) (w 0x2afa04cc4dd09b6 0x10ac0458233133a 0x1d9407a82b90d1a 0x137c26e83530b06)))) (q (q (q (w 0x1cdc01587d91412 0x2343e681bd0376 0x22c074812a8117 0xd4c27084db011a) (w 0x85c06387ba8117 0x270452f40ab837a 0xd441a680b18a8a 0x2ee01584df09ba)) (q (w 0xae4428862d0dc9 0xc742c180490c52 0xd4c1a880f50856 0xbb401587d909ba) (w 0x6f40dd87371412 0x18840cf897e8093 0x85c13382a10c26 0x6ec50482ed0056))) (q (q (w 0x1f8c0248007037a 0x297c1dc823300de 0x137c26e84db0a8a 0x6ec39b808b0efa) (w 0x1462024c0bb037a 0x13a437281c1030a 0x8cc2c187650572 0x220c3f181f914be)) (q (w 0x282426e84db000e 0xac3ec81bd0376 0xd3405882cb0092 0xac26f84dd06a2) (w 0x22c17288768117 0x9fc095408b8092 0x168c43b83110916 0x6f4165808b0163))))) (q (q (q (q (w 0x137c1a984e109b6 0x23424e408b8092 0x1df443b830710d6 0xac1a983510116) (w 0x6f405840498092 0x137c1a984e109b6 0x21dc040886a8117 0x110c56d4081837a)) (q (w 0x264045408d9552 0x4f442b8a228117 0x139c0e08357078e 0x137426d87cd09d2) (w 0x1f640de81bb1412 0x7e402487e70056 0x1bc3f18081000e 0x1df426f84db0116))) (q (q (w 0x137c26d806e8103 0x26441e80aa80df 0x1be26e84db00de 0x1d942c2808d0f81) (w 0x137426d883d0117 0x1c0cf8262811b 0x1cdc03787e3011a 0x6ec504877d0102)) (q (w 0x1f9c01587d9037a 0xac0cf406f8092 0xb9443b87ec8103 0x18ac4578aa302ca) (w 0x10ac50c866b0cca 0x1d43f180811552 0x1bc01587d9078e 0x6f40dd8a09047e)))) (q (q (q (w 0xae00380490fce 0xac04c81750115 0xae03784e109b6 0x138426d8583029d) (w 0xae01582b30eca 0x12640481210e5d 0x1a6034812f0edd 0x1263af80490ea9)) (q (w 0x121a037c02b06a9 0xac00b40758056 0x4e0158012802f 0x1122006c02b0019) (w 0xac4af40818056 0x2360158a1c8117 0x125a04cc02b0369 0xac39940ab8056))) (q (q (w 0x2ee01580c28163 0x78203ec02b00f9 0xac53340bf8056 0x15e01580568187) (w 0x17a063c02b0259 0xac06d405f8056 0x30601580c08193 0x65205bc02b016d)) (q (w 0xac01640cb8056 0xae0158052805b 0xca43038647153d 0x26e40dc40538656) (w 0x34e152875905c6 0x1e1c06989191085 0x43402840d392d2 0x20b43b8822101a6)))))) (q (q (q (q (q (w 0x146029821f03ee 0x58429e82a50009 0x1a0c35685e90d12 0x1443dc851f1202) (w 0xcbc19580530442 0x1619e83390676 0x160c07485850f39 0xcb4195834680a3)) (q (w 0x34e15b80c680a7 0x1443ac80e9007d 0x34e15880d281af 0x2baa06dc5810f39) (w 0x129c3ce40e385d6 0x1ee2075c0d70b02 0x8fc02987b115ce 0x190c405888f0466))) (q (q (w 0xcac1948a9f0c92 0x1e94159878702f2 0x3ac3d080510eb2 0x5e411f800480a7) (w 0x1443ac82b30f0e 0x62434640058f4a 0x51c4f7851d0382 0x1430488d10f62)) (q (w 0x2a7c04486490c86 0xca402987ad0146 0x582002c0d70656 0x18ac2f4832304f6) (w 0x1ec44e686bc80a7 0xedc3fe807f00f6 0x1e9419583290c92 0x1cfc028875903a2)))) (q (q (q (w 0x1d2411740eb800a 0x1e1c0bc807b01df 0x1cfc0e880eb0c56 0x1d6415987a5000a) (w 0xa3c0dc40f380a2 0x3cc0b080dd10e2 0x1e94159878702f2 0x1439f80510eb2)) (q (w 0x36a002c0eb0bd2 0x1600280d7094a 0x3f40f480470545 0x291403740338066) (w 0x2b2023c0a1073e 0x66c03c866d0196 0x440df83f7008e 0x1bc1bb835d071a))) (q (q (w 0x2841cf8057038e 0x86a023c0330662 0x284023812703ba 0x4ac2c4816a808f) (w 0xd24028c0a1094a 0x3fa02bc0a101fe 0x15e0508057069e 0x150c02f822f13c9)) (q (w 0x5ac00489eb0076 0xd2c01980e906c2 0x144403c834f02ae 0xee050804700ae) (w 0x44104405180a2 0x4dc4ba81bf013a 0x23409581e3044a 0x21241bb835d02ae))))) (q (q (q (q (w 0xcc19880a10692 0x11c02b851100f2 0x8ea008c0510076 0x3a40cc40338b0a) (w 0x27c43ab403b8b06 0x47c0af403b8076 0x37c53640478106 0x26e40604051800a)) (q (w 0x12a202bc07b0276 0x20340af405f81d2 0x8a403d8233011b 0x86400582031042) (w 0x13f4105409d83a2 0x2b62c2817a8143 0xadc02c85850005 0x35e16180e9004a))) (q (q (w 0xa2c11540db80be 0x2a2075c4a3094e 0x11fc57440f38b02 0x10541da80f5959e) (w 0x12d4215846d01e6 0x128c42a81a5096e 0x19244d040fb8c92 0x3fe07a8a1701fb)) (q (w 0x2a40a089770101 0x11b407f8581018a 0x3ac07d84a310aa 0x6a040c4a70456) (w 0x6e1e482c7057e 0x128c42a8081096a 0xae4036408181d6 0x1b608987751266)))) (q (q (q (w 0x3ee52b83c90d72 0x57c08e80a7096d 0x11f438086f50dde 0x12d407a826908fe) (w 0x2154253822b01f6 0x2042f480eb0946 0x11b40794081800a 0x8ac25b84b50856)) (q (w 0x3ac2518855094e 0x6e075801b0102 0x1b635c806d0d61 0x1fc3a587750ffd) (w 0x6c33585e900da 0x129c11584a310aa 0x1fc3a581928103 0x19ac2f4806d0102))) (q (q (w 0x2154253822b0036 0x1dd4548401b8946 0x8ac248807f0556 0x128c00d8855094e) (w 0x206159888080db 0x29e11580af0876 0x90c12380cf0269 0xbac0be89b5012a)) (q (w 0x200431085e10bba 0x2043c74095800a 0x1f5c3bc8113012a 0xf241e283bf0e4a) (w 0x1984310822b014e 0xf2407e40819002 0x17a403f80810dc6 0x6c03688010cc2)))))))) (q (q (q (q (q (q (w 0x128c253822b10aa 0x295c05786d08103 0x200433080810dfe 0x2154253822b00da) (w 0x172036c01b0946 0x95435d82eb126e 0x246c40081a50c42 0x1ac408980e502ce)) (q (w 0x1b1402a86af0d72 0x128c42a801b00da 0x31a00dc4a70456 0xde412e80559476) (w 0x1e6a036c46d00bb 0x259c11980690642 0x1b6036889306f2 0x1b43b480cd13e1))) (q (q (w 0x18841e383b90036 0x200433089fb0966 0x1b6253822b0b0a 0x1b43c0805d0f09) (w 0x198425989fb08da 0xf1c1dc801b1002 0x1a2c01b800680bb 0x129c02e82270456)) (q (w 0xde1e383b90036 0x1604382802d00d1 0x22402d81f91086 0x97c12b86f7000e) (w 0x1c1c07283790466 0x8ac01b86f50df2 0xf1c1dc801b094e 0x11b414d86e6805b)))) (q (q (q (w 0x206c41c81f90dda 0x1c36982eb0d2e 0x97c12b825d0db6 0x1ba408983790466) (w 0xf1c01686d90da2 0x7200dc01b0772 0x246c08b800b023a 0x1bd437786f301ca)) (q (w 0x18ac253822b0e02 0x12dc33585d70bd2 0x1a3c4f8400b800a 0x27c4088801c805b) (w 0x1c5454887551236 0x18ac00581670ef6 0x129c11585850bae 0x1425b866b0bd2))) (q (q (w 0x1b4401686d68017 0x18ac2c2800b0db2 0x8ac00d84b70cd6 0x1c7c058400b894e) (w 0x1ec044800700ae 0x1da415b807c8037 0xadc1588016805b 0x1da401682070c6a)) (q (w 0xde2c180e8805b 0xb607485830059 0xadc15881b70559 0x160c3b481d501ee) (w 0xac4009405781d2 0x1da401680d9056e 0x1fba016c057006e 0xb9413c4037944a))))) (q (q (q (q (w 0x574023805080af 0x17600284cc80b7 0x18c2034c0050b6d 0x14423406d800a) (w 0x20600285ee80fb 0x149a04ac0050b59 0x1409140a7800a 0x33e0028132819b)) (q (w 0xe200ec0050039 0x140a24039800a 0x12d423880ce800b 0xac406340d9902a) (w 0x17a42eb801c81d3 0x246c335811d0c56 0xfc25380e6803b 0x299439540eb894e))) (q (q (w 0xac406440f38686 0x32207ac0db0193 0x20c04a40c9856e 0x298c01340f78072) (w 0x3ee0ec81a2804f 0x1d6c1ca89e5041d 0xccc19881a70b06 0xe5410440fd8346)) (q (w 0xcc40d380fd01f6 0x8e439340fb8346 0x10a421e842b00d6 0xcc419a84f701ba) (w 0x1ac252800e80d7 0x213c04488a50382 0x1c159871b0b02 0x7dc0d38331072a)))) (q (q (q (w 0x3e0d180fb0272 0x22cc27781e90185 0x1cc0b1406b8662 0x3ec2c1833500d6) (w 0x3c38981a70346 0xa3c03181cf0032 0x3e43281d1040a 0x87200cc84b0b29)) (q (w 0x252031c30f0116 0x28c342406b8236 0x129c02f829b00c6 0x19740744063894a) (w 0xadc51d834080e7 0x18c063408b8fea 0x1afc4618833056e 0x2afc236808b00e6))) (q (q (w 0x3c2031c4a70966 0x57404380df01ee 0x21c078407382be 0x14455c408b82be) (w 0xb40b0867101c2 0x434083898b0036 0x129c39680470822 0x1ce1e08072812b)) (q (w 0x1cc04ac0951169 0x194c069872d0d96 0x19ac33085e91112 0x17c1dc83c100c6) (w 0xda031c4a5094e 0x41c4c5801b005a 0x8ba00dc4a7021a 0x1c0e881430182)))))) (q (w 0x57403d808901ba 0x12dc33585e91212 0xb400d88b4805b 0x198444484a70d96) (w 0x6e03180d3096e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123707273224246),(2,2028481147634191950828891317288966),(3,1425454),(5,66195551515341478532153376),(6,12080971911),(7,8670938089180836004015),(8,129207717544050),(9,12080971915),(10,14564270246),(11,12080971923),(12,37783211994024354570174496),(13,35726714345005877864471170645194121232),(14,480495319409924055040737236086413435543574),(17,41875550224953372672428192123352383520),(18,123707944304754),(19,129206173728936),(21,1085490670062665872),(22,55313706240048208248307738),(23,119309226369078),(24,14362001441),(25,12953501783),(28,14315123814493904920648),(29,1572928),(30,1843409),(31,1753271),(34,106113073422369),(35,157236269940747),(36,539798078894022058797917536278),(37,4543735173391551892811294102864008),(38,128657223237738),(39,102816082632819),(40,1841990940970115082),(41,15975668589031088979990),(42,139104395952296),(43,58639802157836485811814461),(44,14362787926),(45,123623217003052254913314841),(46,1823976541990764550),(47,15034171506),(48,123157584609376),(50,7084112724291507142688),(51,1058449279075877039),(52,1841990940500246534),(53,14351976735605631565830),(54,1824012830304206920),(55,116561924391106),(58,1139532216458084546),(59,16443154546),(60,2072801),(62,1747451636638908488),(64,1769969634775760968),(66,134154512908402),(69,57494911871600691456569509940507705370),(70,292760366205845518),(72,8560262133286075433112),(74,249954599014836521900182888777504420324885824668917785),(76,9335115471219039158386),(78,8670811988390865797146),(79,121510397894811),(80,129203959021682),(81,15705333875),(83,37480722275694266527842348),(84,139102986633330),(85,842273747713196182),(86,12214525985),(87,12986944724889504055321),(88,12080996520),(89,10552798666438186573843),(90,1139531664151781490),(91,1499151),(92,1504264402646474766),(93,12080955407),(94,1657386792527667271),(95,981902378591912050),(97,12080971943),(98,16980549746),(100,1843383),(101,132505648038002),(102,27202970916779489044348943),(103,15052993577442018426905),(105,1974455),(106,16107626608),(107,15100878962),(108,8276094658304263009271587446980633),(109,14631116914),(113,1414166021082071069),(115,138552827887740),(117,16913227900),(118,123617277192009961460531234),(119,11806704428377897967648),(121,623992510003897268198353141774),(122,123709689356402),(124,119859250954267),(129,130869503854043088608698382),(133,123158188458017),(135,4611978784840907669518),(146,14362787955),(161,100617462079638),(182,134155587002482),(183,157231840673809),(189,12214255649),(193,115461271756914),(195,139103992987762),(217,14905419600110310195234),(226,14362796118),(253,139103791939698),(255,10994736881380184383498),(256,124259243778183),(266,14020088496554242351149),(296,12214337590),(304,1585320401255899168),(322,1139542662825083061),(337,129207247470760),(352,1558304301049856059),(360,1053921483749416976),(371,4169401058205423108110),(429,1468220762355195910),(444,16174940336),(458,124258102993071),(460,16174940329),(488,436899197539819542),(518,139104395919529),(564,56220363783318729667117082),(633,197919140020264),(665,131957302051020),(715,12215066678),(729,3579082731498989117472),(737,3547451),(741,3350797),(742,3481873),(744,3350805),(746,3449113),(747,3547417),(751,3023135),(756,3547423),(760,3187015),(763,3186987),(765,563003285641371677),(767,3350827),(770,3481903),(773,3350833),(774,128105319366710),(776,436899197002948622),(780,13288939686),(782,3350845),(783,80273610948709),(789,3547457),(802,3481935),(809,3383643),(810,3394610782212584636438),(812,100065759387672),(822,1851561),(838,16175169712),(867,1504255606821888014),(873,98967322034200),(913,119858848399450),(916,100617059377294),(929,1558304301452582941),(1024,3383583),(1028,1288079525166710806),(1029,238048629882912),(1042,1441214007527989280),(1044,1288079525166710798),(1051,119311374540934),(1057,2398346971950310670350),(1064,3514721),(1078,117660630564928),(1082,3416445),(1091,100617126535310),(1092,3383631),(1093,4169401058205691543566),(1095,3416411),(1100,360326455244308494),(1102,132504440135849),(1103,127556637876399),(1104,100617059385486),(1111,3481969),(1116,1135039612953428137),(1119,12550840474),(1141,1139544860908806301),(1144,16376332457),(1156,3579064711049474424846),(1165,3579064711049474424854),(1166,1657386792527921249),(1182,16376537304),(1189,9335151511563212128460),(1197,157232310468625),(1214,1441220604597854240),(1216,139102986395829),(1221,842273747780214938),(1225,4612122917624860860448),(1231,57128644878783260614418486),(1237,1558304301117038618),(1239,1441220604597805088),(1242,1441187618846318624),(1243,122105197422654854925770786),(1245,100067639099446),(1262,1288079523354746894),(1265,124259176595590),(1276,123159664394295),(1281,119861130215514),(1292,1585329197751664672),(1297,1504261105521393734),(1298,1504261105521393678),(1307,226503757791264),(1309,16980345013),(1316,96768768655499),(1322,1008925627905581208),(1329,15235186856),(1333,8670843516337842946223),(1341,1859767),(1348,100067639099507),(1384,3579082725450198679584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2078188 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1c04e80e308d1 0x2243648557075e 0x1d0c016845b08ba 0xf1c23a811513ba) (w 0x194c33585c30bd2 0x2c201bca190cc2 0xb841378063856e 0xb9408680f905be)) (q (w 0xf1c358831f005a 0x1ce50c866b0c56 0x262c00981d500ad 0x1dfc15b84ef063e) (w 0x186202bc0a30f5e 0x2764c580ab039a 0x2f428e8a7b0a25 0x1c54028863f06b6))) (q (q (w 0xe141ab8057013a 0xed451280dd01c2 0x17c20881611116 0x1294159803b094e) (w 0x1984444862b078e 0x17a40238665115e 0x4840868a190cd6 0x1c0e8805280af)) (q (w 0xb402b808902b6 0x19ac1e382b30076 0x18c170402d9432 0x43409086b91316) (w 0x1cc016831f05ca 0xec253805f006e 0x19ac31584a50566 0x2c4450402d9432)))) (q (q (q (w 0x37400381430e52 0x24240ae807b0112 0x19ac2f483c7005a 0x227a00dc01b1432) (w 0x92c00380d509ea 0xed41ab8323047a 0x19ac330862b1112 0x6c1e4807f096e)) (q (w 0x298a00dc2b30076 0x23c1af8201113a 0x7440a1822f1492 0x8f406e800701aa) (w 0x17a4081816f0466 0x1fc04982b30076 0x25c1218070805b 0x179402085cd0136))) (q (q (w 0x172c2f8895b06b6 0x3641c5807d08ae 0x1b1c1da8261096a 0x1fc30886490cd6) (w 0x92c01640378792 0xf2403f80370206 0x10cc159803b0822 0xbea016c01b086a)) (q (w 0x33c002861d0356 0xde070847308e2 0xd6c1c385f100f9 0x198444483b50766) (w 0xc7c1228037096a 0x20a40b080e10646 0x10cc31585e9008e 0xde1e38611086a))))) (q (q (q (q (w 0x91427980a71239 0x57c4008a370492 0x20423984570cea 0xecc5128261096a) (w 0xdc324866b0d26 0xde1e384350866 0x1a4c51180a70a7d 0x572020c80b0c92)) (q (w 0x13cc08d85410bbe 0x6a40d6805100d2 0x17c433a835b0082 0x11c401c80cf0102) (w 0xf1c21a843308e6 0x2b4401b80870106 0x8cc4434041878e 0x1ec04480070082))) (q (q (w 0x7440774037806e 0x140ae88010c42 0x1ec0448083000e 0x1aa002c89908e2) (w 0x17c41ad8005023e 0x9a002c4350072 0xe540f980a3001e 0x1294253805f113e)) (q (w 0x26dc4da81fe801f 0x3c00382350446 0xe1422b808d0466 0xecc51283570052) (w 0x18143228621076a 0x3840b085e51002 0xec0028001010e 0x17dc03684110566)))) (q (q (q (w 0x10cc21a84710072 0xadc02a40018036 0x11cc00087350e5a 0xec00d803708da) (w 0x1b2a000c4110566 0x19ac2f484a7012a 0x22c06986611112 0x6c01b802d086a)) (q (w 0x129c02f82b30076 0x19ac2f48411094a 0x425a86610ca6 0x16069872c8003) (w 0xec00d80370002 0xa8a000c4110566 0x34c3f782b70562 0x16c2f0888f1356))) (q (q (w 0x425683bb019e 0x1044159803b006e 0x932007c4a70036 0x6bc0ff83230446) (w 0x85442140278362 0x18844d780ed0366 0x5842f088751002 0xa402181048053)) (q (w 0x17542e889af01a2 0x58440086210bc6 0xedc1c480268053 0xa240828021003e) (w 0xc8c18f821305f6 0x181432286210052 0x178c2f288010baa 0x144034808702c2)))))) (q (q (q (q (q (w 0x48408f811b022a 0xec01b802d001e 0x1b425684110566 0x182c2ff84350866) (w 0x41dd80cf0c3a 0x6c01b80050036 0x620882b30076 0x1db428e84730031)) (q (w 0xe64206868d0772 0x24f4048856903d6 0x1d52002c7690c1a 0x16444be802300ce) (w 0xb9419182330b06 0xa14544400f863e 0x160c3ad8a6b009e 0x21c06f805c8033))) (q (q (w 0x26d441488090366 0x3c3b680190eaa 0x8cc124824505ca 0x2094191831f000e) (w 0x11c29c85830e22 0x12d4335862b0bd2 0x16c06c4007878e 0x18a4090880110a2)) (q (w 0x267c18f87550c42 0x1bc29685a905ca 0x28c2bb84ed06ba 0x13f433688f103ca) (w 0x1c442368a3b0592 0xc5c00283c70eb6 0x17c2c18001005e 0x1db408084a5094e)))) (q (q (q (w 0xc5c002800708e6 0x17c2c18001005e 0x94408084a5094e 0x129c02f85830002) (w 0xadc3914001894a 0x43af84a70562 0x1294253805f0b06 0x4c006861e8003)) (q (w 0x1d8a002c2b7002e 0x17c2c180010562 0x1d8c00284a5094e 0x129c02f80010b06) (w 0xadc3694001894a 0x415c80058562 0x3e2c186d6800f 0x400785830b2d))) (q (q (w 0x1c25384a500be 0x1e1bc87688003 0x160c3b082b700c1 0x4007c4a700be) (w 0x160c0bd4001894a 0x3e252800e8027 0x129c02f82b90025 0x42a009c001094a)) (q (w 0x3c00084a5008a 0xa3c04240018026 0xb441db400f8532 0x27c0c140138172) (w 0x5b40008a63117e 0x60c23588be802f 0x1b7c00286588033 0x71402c40058002))))) (q (q (q (q (w 0x400284310037 0x7ec27d8074803f 0x7c03040218152 0x9e00089f88047) (w 0x9c3b082b70045 0x40e2401f803e 0x8e00081250b02 0x9e00080c900b1)) (q (w 0x104c079865500c9 0x1e405b8011082a 0x11b415984a3004e 0x1fba014c01f0046) (w 0x191403282c10026 0x17842f280f3111e 0x440b084150826 0x1e421580b70196))) (q (q (w 0xacc25180d7004e 0x10ac01484c9031e 0x7c1598025007a 0x9c07280138046) (w 0x2dc0874029803e 0xa43ea87770f1a 0x9c07280790566 0x122014c01f0946)) (q (w 0x1614209804d0712 0x128c01380010022 0x407280291406 0x7c01184a3004e) (w 0xa625180f48023 0x39c03282bd017d 0x35c01380790002 0x9e01482cb0946)))) (q (q (q (w 0xa425180011406 0x46011801f0022 0x161420b80130dad 0x128c37080010dbe) (w 0x1b84013801f0022 0x8c00f84a30022 0x8c01480ac8023 0x7c00880010062)) (q (w 0x4e00e80ae8023 0x764c08463117d 0xfa00dc0010035 0x1c54066401f8002) (w 0x175c4be81610166 0x246c335862b0bd2 0x9e2fd80e5015e 0x11b400b85b30ea9))) (q (q (w 0x1dc06d875f016a 0xa64c98064802f 0xa407380170591 0x43b083d10de6) (w 0x36c2c2875f0022 0xe0018024802f 0x26ec1cc83b90025 0x2c24580b51296)) (q (w 0x1c4407280110eaa 0x4e0c380c50ec6 0x14cc475804b0055 0xd404c80750012) (w 0x7ac2768015106e 0x26ec27e81e503e2 0x1d844368013003a 0x8452a8187018a))))))) (q (q (q (w 0x43ad80e5002e 0x6c2c2801f0006 0x29400340098046 0x5441dc83c7032e) (w 0x9c235846102aa 0x2c0078295052e 0x11543b0886d0022 0xc00b800901d6)) (q (w 0x8c00d80e50b0a 0x5c00c801f0002 0x39400f85850006 0x1da2003c0230036) (w 0x13b445c835705ce 0x7940f580a10176 0x16143b0801109fa 0xc00480070592))) (q (w 0x6c0118585003e 0xc400f80ac8007 0x162001c0030002 0xc15980010066) (w 0x30c4f14003800a 0xa000c001001a 0x298c0004005857e 0x182c7000a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h39 h59 h79 h86 h92 h95 h115 h119 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2078188 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1063,(R u98 Z2145 98),Z3536⟩,⟨(R u39 Z310 39),Z1282,Z2354,Z3808⟩,⟨Z565,Z1530,(R u124 Z2691 124),Z3953⟩,⟨Z793,(R u98 Z1841 98),(R u63 (R u59 Z3030 59) 63),Z4061⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1154 u31 31) u55 55),(R u111 Z2201 111),Z3614⟩,⟨Z383,(R u59 Z1356 59),Z2379,Z3873⟩,⟨(R u15 Z634 15),(R (R Z1630 u31 31) u64 64),Z2761,Z3996⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),Z3223,Z4083⟩⟩,⟨⟨Z146,Z1192,(R u124 Z2257 124),Z3680⟩,⟨(R u65 Z447 65),(R u92 Z1437 92),(R u111 Z2468 111),Z3907⟩,⟨Z707,(R u34 (R Z1729 u2 2) 34),(R (R Z2884 u55 55) u64 64),Z4021⟩,⟨Z917,(R u39 Z2016 39),Z3337,Z4117⟩⟩,⟨⟨(R u65 Z225 65),(R Z1229 u86 86),(R u111 Z2303 111),Z3758⟩,⟨(R u15 Z517 15),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3930⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R Z1794 u103 103),(R (R Z2959 u123 123) u125 125),Z4041⟩,⟨(R u18 Z983 18),(R Z2060 u103 103),Z3462,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1070 u86 86),(R u98 Z2157 98),Z3543⟩,⟨(R u39 (R u15 Z320 15) 39),(R u18 Z1305 18),Z2363,Z3826⟩,⟨(R Z590 u28 28),Z1538,(R (R Z2722 u55 55) u61 61),Z3958⟩,⟨Z814,(R u39 Z1866 39),(R u124 (R u92 Z3112 92) 124),Z4066⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1177 u95 95) u119 119),(R Z2220 u123 123),Z3618⟩,⟨Z400,(R u92 Z1369 92),(R u111 (R (R Z2430 u79 79) u103 103) 111),Z3878⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1663 1) 34),Z2781,Z4003⟩,⟨(R u18 Z886 18),(R u98 Z1949 98),(R (R Z3227 u125 125) u128 128),Z4089⟩⟩,⟨⟨Z172,Z1200,(R u124 Z2265 124),Z3688⟩,⟨Z455,(R u92 Z1441 92),(R Z2487 u128 128),Z3913⟩,⟨Z716,(R u98 Z1735 98),(R (R Z2909 u119 119) u128 128),Z4026⟩,⟨Z948,(R u39 Z2020 39),Z3373,Z4123⟩⟩,⟨⟨(R u65 Z233 65),Z1236,(R u111 Z2313 111),Z3763⟩,⟨(R u15 Z525 15),Z1502,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3936⟩,⟨(R u15 Z779 15),(R u34 Z1802 34),Z2965,Z4046⟩,⟨(R u82 Z1000 82),Z2070,Z3467,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1081 18),Z2170,Z3575⟩,⟨(R (R Z352 u79 79) u103 103),(R u82 Z1319 82),Z2369,Z3831⟩,⟨(R u15 Z620 15),(R Z1547 u86 86),Z2736,Z3983⟩,⟨Z819,Z1905,Z3177,Z4071⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1181 u95 95) u119 119),Z2230,Z3633⟩,⟨Z405,(R u124 (R u92 Z1424 92) 124),(R (R Z2456 u47 47) u64 64),Z3896⟩,⟨Z671,(R u98 (R u65 Z1689 65) 98),(R Z2801 u86 86),Z4011⟩,⟨(R u18 Z894 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3319,Z4095⟩⟩,⟨⟨(R Z191 u66 66),Z1215,(R u124 Z2269 124),Z3729⟩,⟨(R Z484 u2 2),(R (R Z1469 u31 31) u61 61),Z2539,Z3918⟩,⟨Z720,(R u98 Z1740 98),(R u59 Z2914 59),Z4031⟩,⟨(R u115 Z961 115),Z2051,Z3420,Z4129⟩⟩,⟨⟨(R Z272 u2 2),Z1265,Z2331,Z3774⟩,⟨Z542,Z1509,Z2647,Z3943⟩,⟨(R u15 Z783 15),(R u34 Z1815 34),(R u124 Z2995 124),Z4051⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2093,Z3493,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1129,(R u59 Z2184 59),Z3595⟩,⟨Z377,(R u92 (R u82 Z1329 82) 92),Z2375,Z3854⟩,⟨(R u15 Z630 15),Z1620,(R Z2751 u125 125),Z3987⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R (R Z3200 u61 61) u64 64),Z4076⟩⟩,⟨⟨(R u65 Z129 65),Z1187,(R u124 Z2252 124),Z3641⟩,⟨(R u1 Z424 1),(R u124 (R u92 Z1430 92) 124),(R Z2461 u64 64),Z3902⟩,⟨Z695,(R u34 Z1714 34),Z2859,Z4017⟩,⟨(R u82 Z907 82),Z2011,Z3327,Z4101⟩⟩,⟨⟨(R u1 Z206 1),Z1225,(R (R Z2297 u47 47) u61 61),Z3739⟩,⟨Z498,Z1478,(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨(R u15 Z726 15),(R u39 Z1764 39),Z2946,Z4036⟩,⟨Z970,Z2055,Z3445,Z4134⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1273,Z2339,Z3800⟩,⟨(R Z559 u79 79),Z1516,(R u115 Z2680 115),Z3948⟩,⟨(R u15 Z787 15),(R u98 Z1829 98),(R u124 Z3004 124),Z4056⟩,⟨Z1038,(R u34 Z2119 34),Z3500,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1064,(R u98 Z2148 98),Z3538⟩,⟨(R u39 (R u15 Z315 15) 39),Z1285,Z2358,Z3809⟩,⟨Z574,Z1532,(R u124 Z2693 124),Z3954⟩,⟨Z795,Z1850,(R u63 (R u59 Z3031 59) 63),Z4062⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1155 u31 31) u55 55),(R u111 Z2207 111),Z3615⟩,⟨Z392,(R u59 Z1357 59),(R u127 (R u111 Z2411 111) 127),Z3874⟩,⟨Z643,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2768,Z3998⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),(R (R Z3224 u125 125) u128 128),Z4084⟩⟩,⟨⟨Z149,Z1196,(R u124 Z2259 124),Z3682⟩,⟨(R u65 Z449 65),(R u124 (R u92 Z1438 92) 124),(R u111 Z2470 111),Z3908⟩,⟨Z709,(R u98 Z1730 98),Z2898,Z4023⟩,⟨Z922,(R u39 Z2017 39),Z3339,Z4119⟩⟩,⟨⟨(R u65 Z226 65),(R Z1230 u86 86),(R u111 Z2306 111),Z3759⟩,⟨(R u15 Z518 15),(R (R Z1499 u95 95) u125 125),(R u115 Z2623 115),Z3931⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1799,(R (R Z2960 u123 123) u125 125),Z4042⟩,⟨(R u82 Z997 82),(R Z2061 u103 103),Z3463,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1072 u86 86),(R u98 Z2160 98),Z3551⟩,⟨Z329,(R u18 Z1306 18),Z2365,Z3827⟩,⟨Z613,Z1539,(R (R Z2724 u55 55) u61 61),Z3960⟩,⟨Z816,(R u39 Z1867 39),(R u124 (R u92 Z3113 92) 124),Z4068⟩⟩,⟨⟨(R u65 Z115 65),(R Z1178 u119 119),Z2223,Z3619⟩,⟨Z401,(R u92 Z1370 92),Z2435,Z3879⟩,⟨(R Z667 u79 79),(R u34 (R u1 Z1666 1) 34),Z2782,Z4008⟩,⟨(R u18 Z887 18),(R u98 Z1950 98),(R Z3229 u128 128),Z4090⟩⟩,⟨⟨Z184,Z1202,(R u124 Z2266 124),Z3697⟩,⟨Z459,Z1447,Z2488,Z3914⟩,⟨Z717,(R u98 Z1736 98),(R (R Z2910 u119 119) u128 128),Z4027⟩,⟨(R u115 Z950 115),(R u39 Z2021 39),Z3380,Z4124⟩⟩,⟨⟨(R u65 Z237 65),Z1248,(R u111 Z2315 111),Z3764⟩,⟨(R u15 Z529 15),Z1503,(R (R u115 Z2644 115) u123 123),Z3937⟩,⟨(R u15 Z780 15),(R u34 Z1810 34),(R Z2989 u60 60),Z4047⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2076,Z3488,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1087 18),(R u59 Z2173 59),Z3589⟩,⟨Z353,(R u82 Z1323 82),Z2370,Z3832⟩,⟨(R u15 Z621 15),(R Z1548 u86 86),(R (R Z2747 u119 119) u125 125),Z3984⟩,⟨Z821,(R u34 Z1906 34),Z3197,Z4072⟩⟩,⟨⟨(R u65 Z126 65),Z1182,Z2236,Z3635⟩,⟨(R u1 Z411 1),(R u124 (R u92 Z1427 92) 124),(R (R Z2458 u47 47) u64 64),Z3899⟩,⟨Z677,(R u98 (R u65 Z1692 65) 98),(R Z2802 u86 86),Z4012⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3321,Z4096⟩⟩,⟨⟨Z194,Z1216,Z2271,Z3733⟩,⟨Z486,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨Z721,(R u98 Z1742 98),(R u59 Z2915 59),Z4033⟩,⟨(R u115 Z962 115),Z2052,Z3432,Z4130⟩⟩,⟨⟨Z275,Z1267,Z2332,Z3793⟩,⟨Z547,Z1510,(R (R Z2671 u51 51) u60 60),Z3944⟩,⟨(R u15 Z784 15),(R u98 Z1826 98),Z2997,Z4052⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2102,Z3495,Z4162⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1130,(R u59 Z2186 59),Z3596⟩,⟨Z378,(R u82 Z1332 82),Z2376,Z3861⟩,⟨(R u15 Z631 15),(R (R Z1627 u28 28) u31 31),(R (R Z2752 u119 119) u125 125),Z3988⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),(R (R Z3201 u61 61) u64 64),Z4078⟩⟩,⟨⟨(R u65 Z130 65),Z1189,Z2254,Z3642⟩,⟨(R u65 Z437 65),(R u92 Z1432 92),(R u111 Z2462 111),Z3903⟩,⟨Z701,(R u34 Z1715 34),(R (R Z2880 u55 55) u64 64),Z4018⟩,⟨(R u82 Z909 82),(R u39 Z2013 39),Z3328,Z4114⟩⟩,⟨⟨(R u1 Z207 1),Z1226,(R (R Z2299 u47 47) u61 61),Z3741⟩,⟨(R Z509 u66 66),Z1481,(R u98 (R u82 Z2577 82) 98),Z3925⟩,⟨(R u15 Z735 15),(R Z1770 u51 51),Z2947,Z4037⟩,⟨(R u18 Z971 18),Z2056,Z3451,Z4136⟩⟩,⟨⟨Z300,Z1274,Z2341,Z3801⟩,⟨(R Z560 u79 79),Z1525,(R u124 (R u115 Z2681 115) 124),Z3950⟩,⟨Z790,(R u98 Z1836 98),(R u124 Z3007 124),Z4057⟩,⟨Z1044,(R u34 Z2128 34),Z3517,Z1044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1065,(R u98 Z2151 98),Z3540⟩,⟨(R u15 Z317 15),Z1288,Z2359,Z3813⟩,⟨(R Z586 u28 28),Z1533,Z2710,Z3956⟩,⟨Z796,Z1852,(R u63 (R u59 Z3037 59) 63),Z4064⟩⟩,⟨⟨(R u1 Z102 1),Z1156,(R u111 Z2209 111),Z3616⟩,⟨Z393,(R u59 Z1361 59),(R u127 (R u111 Z2414 111) 127),Z3875⟩,⟨Z650,(R u92 Z1644 92),Z2776,Z3999⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),(R (R Z3225 u125 125) u128 128),Z4085⟩⟩,⟨⟨Z161,Z1197,(R u124 Z2261 124),Z3684⟩,⟨(R u65 Z450 65),(R u124 (R u92 Z1439 92) 124),Z2474,Z3909⟩,⟨Z713,(R u98 Z1731 98),(R (R Z2906 u119 119) u128 128),Z4024⟩,⟨Z934,(R u39 Z2018 39),Z3341,Z4120⟩⟩,⟨⟨(R u65 Z231 65),(R Z1234 u86 86),Z2307,Z3761⟩,⟨(R u15 Z519 15),Z1500,(R u115 Z2624 115),Z3933⟩,⟨Z777,(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),Z4043⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z2062 u103 103),Z3464,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1074 u86 86),(R u98 Z2161 98),Z3553⟩,⟨Z332,(R u18 Z1308 18),Z2367,Z3829⟩,⟨Z618,Z1542,(R (R Z2726 u55 55) u61 61),Z3981⟩,⟨Z817,(R Z1900 u103 103),(R u124 (R u92 Z3117 92) 124),Z4069⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1179 u95 95) u119 119),Z2224,Z3620⟩,⟨Z403,(R (R Z1393 u95 95) u123 123),Z2446,Z3881⟩,⟨(R Z668 u79 79),(R u34 (R u1 Z1668 1) 34),Z2787,Z4009⟩,⟨(R u18 Z890 18),Z1955,Z3317,Z4093⟩⟩,⟨⟨Z185,Z1205,Z2267,Z3703⟩,⟨Z462,Z1453,(R Z2512 u51 51),Z3915⟩,⟨Z718,(R u98 Z1737 98),(R Z2911 u128 128),Z4029⟩,⟨(R u115 Z952 115),Z2028,Z3395,Z4126⟩⟩,⟨⟨(R u65 Z238 65),Z1259,Z2329,Z3765⟩,⟨(R u15 Z530 15),Z1504,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3939⟩,⟨(R u15 Z781 15),(R u34 Z1812 34),(R u124 Z2992 124),Z4049⟩,⟨(R u82 Z1008 82),Z2083,Z3489,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1089 18),(R u59 Z2178 59),Z3591⟩,⟨Z369,(R u92 (R u82 Z1325 82) 92),Z2371,Z3847⟩,⟨(R u15 Z622 15),(R Z1552 u86 86),(R (R Z2748 u119 119) u125 125),Z3985⟩,⟨(R Z826 u79 79),(R u34 Z1910 34),(R (R Z3198 u61 61) u64 64),Z4074⟩⟩,⟨⟨(R u65 Z127 65),Z1184,Z2241,Z3637⟩,⟨(R u1 Z417 1),(R u92 Z1428 92),(R (R Z2459 u47 47) u64 64),Z3900⟩,⟨Z692,(R u98 (R u65 Z1694 65) 98),(R Z2804 u86 86),Z4015⟩,⟨(R u82 Z901 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3323,Z4097⟩⟩,⟨⟨(R u1 Z201 1),Z1217,Z2276,Z3735⟩,⟨Z491,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨Z722,(R u98 (R Z1745 u66 66) 98),(R u59 Z2916 59),Z4034⟩,⟨(R u115 Z963 115),Z2053,Z3434,Z4132⟩⟩,⟨⟨Z288,Z1268,Z2333,Z3794⟩,⟨Z554,Z1513,(R u124 (R u115 Z2678 115) 124),Z3945⟩,⟨(R u15 Z785 15),(R u98 Z1827 98),Z2998,Z4054⟩,⟨(R u82 Z1012 82),Z2106,Z3496,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1151 u31 31) u55 55),(R u59 Z2190 59),Z3604⟩,⟨Z380,(R u82 Z1334 82),Z2377,Z3866⟩,⟨(R u15 Z632 15),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2753,Z3992⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),Z3220,Z4081⟩⟩,⟨⟨Z139,Z1190,(R u124 Z2255 124),Z3644⟩,⟨(R u65 Z443 65),(R u124 (R u92 Z1433 92) 124),(R u111 Z2463 111),Z3904⟩,⟨Z704,(R u34 Z1716 34),(R (R Z2881 u55 55) u64 64),Z4019⟩,⟨(R u82 Z914 82),(R u39 Z2014 39),Z3333,Z4115⟩⟩,⟨⟨(R u1 Z211 1),Z1227,(R (R Z2300 u47 47) u61 61),Z3745⟩,⟨Z512,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3927⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u115 Z1780 115),Z2948,Z4039⟩,⟨(R u18 Z974 18),Z2057,Z3452,Z4137⟩⟩,⟨⟨(R u15 Z308 15),Z1277,Z2343,Z3803⟩,⟨(R Z561 u79 79),Z1527,(R u124 (R u115 Z2682 115) 124),Z3951⟩,⟨Z791,(R u98 Z1837 98),Z3010,Z4058⟩,⟨Z1046,(R u34 Z2131 34),Z3524,Z1046⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1069,(R u98 Z2154 98),Z3542⟩,⟨(R u39 (R u15 Z318 15) 39),(R u18 Z1293 18),Z2361,Z3823⟩,⟨(R Z588 u28 28),Z1536,(R (R Z2721 u55 55) u61 61),Z3957⟩,⟨Z797,(R u39 Z1854 39),(R u124 Z3111 124),Z4065⟩⟩,⟨⟨(R u1 Z103 1),Z1161,(R u111 Z2214 111),Z3617⟩,⟨Z395,(R (R Z1362 u28 28) u31 31),(R u127 (R u111 Z2420 111) 127),Z3877⟩,⟨Z652,(R (R Z1656 u95 95) u128 128),Z2778,Z4000⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R (R Z3226 u125 125) u128 128),Z4086⟩⟩,⟨⟨(R Z164 u2 2),Z1199,Z2262,Z3686⟩,⟨(R u65 Z452 65),(R u124 (R u92 Z1440 92) 124),Z2476,Z3911⟩,⟨Z715,(R u98 Z1732 98),(R (R Z2907 u119 119) u128 128),Z4025⟩,⟨(R Z941 u51 51),(R u39 Z2019 39),Z3359,Z4121⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2309,Z3762⟩,⟨(R u15 Z524 15),Z1501,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3935⟩,⟨(R u15 Z778 15),(R u34 Z1801 34),(R (R Z2964 u123 123) u125 125),Z4045⟩,⟨(R u82 Z999 82),Z2064,Z3465,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1075,Z2166,Z3572⟩,⟨(R (R Z348 u79 79) u103 103),(R u92 (R u82 Z1316 82) 92),Z2368,Z3830⟩,⟨(R u15 Z619 15),Z1545,Z2733,Z3982⟩,⟨Z818,(R Z1904 u103 103),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4070⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1180 u95 95) u119 119),Z2228,Z3632⟩,⟨Z404,(R u92 Z1423 92),Z2453,Z3895⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1669 1) 34),Z2793,Z4010⟩,⟨(R u18 Z891 18),(R u39 Z1971 39),Z3318,Z4094⟩⟩,⟨⟨Z186,Z1214,(R u124 Z2268 124),Z3704⟩,⟨Z472,Z1455,(R u115 Z2525 115),Z3917⟩,⟨Z719,(R u98 Z1739 98),Z2912,Z4030⟩,⟨Z960,Z2031,Z3399,Z4128⟩⟩,⟨⟨(R u65 Z239 65),Z1262,Z2330,Z3773⟩,⟨(R u15 Z531 15),Z1507,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3941⟩,⟨(R u15 Z782 15),(R u34 Z1813 34),(R u124 Z2994 124),Z4050⟩,⟨(R u82 Z1009 82),Z2088,Z3491,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1095 18),(R u59 Z2180 59),Z3594⟩,⟨Z375,(R u92 (R u82 Z1328 82) 92),Z2374,Z3848⟩,⟨Z628,Z1606,(R (R Z2750 u119 119) u125 125),Z3986⟩,⟨(R Z828 u79 79),(R u34 Z1911 34),(R (R Z3199 u61 61) u64 64),Z4075⟩⟩,⟨⟨(R u65 Z128 65),Z1186,(R Z2247 u60 60),Z3639⟩,⟨(R u1 Z420 1),(R u124 (R u92 Z1429 92) 124),(R (R Z2460 u47 47) u64 64),Z3901⟩,⟨Z694,(R u98 (R u65 Z1695 65) 98),(R Z2805 u86 86),Z4016⟩,⟨(R u82 Z903 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3325,Z4098⟩⟩,⟨⟨(R u1 Z205 1),Z1218,Z2285,Z3738⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z723,Z1746,(R u59 Z2928 59),Z4035⟩,⟨Z964,Z2054,Z3439,Z4133⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1271,Z2335,Z3799⟩,⟨Z558,Z1515,(R u115 Z2679 115),Z3946⟩,⟨(R u15 Z786 15),(R u98 Z1828 98),(R u124 Z3003 124),Z4055⟩,⟨Z1023,Z2112,Z3498,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1153 u31 31) u55 55),(R u111 Z2197 111),Z3613⟩,⟨Z382,Z1341,Z2378,Z3868⟩,⟨(R u15 Z633 15),(R (R (R Z1629 u28 28) u31 31) u64 64),Z2755,Z3995⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),Z3221,Z4082⟩⟩,⟨⟨Z141,Z1191,Z2256,Z3651⟩,⟨(R u65 Z446 65),(R u124 (R u92 Z1436 92) 124),(R u111 Z2466 111),Z3905⟩,⟨Z706,(R u34 Z1720 34),(R (R Z2883 u55 55) u64 64),Z4020⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u39 Z2015 39),Z3335,Z4116⟩⟩,⟨⟨(R u1 Z213 1),Z1228,(R (R Z2302 u47 47) u61 61),Z3756⟩,⟨(R u15 Z513 15),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3929⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u115 Z1792 115),Z2958,Z4040⟩,⟨(R u18 Z982 18),(R Z2059 u103 103),Z3460,Z4138⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1280,Z2345,Z3806⟩,⟨(R Z563 u79 79),Z1529,(R u124 Z2690 124),Z3952⟩,⟨Z792,(R u98 Z1839 98),Z3016,Z4060⟩,⟨Z1048,(R u34 Z2137 34),Z3525,Z1048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
