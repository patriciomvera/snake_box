import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1964386 : Store4 := (node (node (node (node (node (lf 286727) (lf 101717107957927) (lf 13724904574675183108148) (lf 737347)) (node (lf 12013756563) (lf 139101174472885) (lf 3162419) (lf 12013756563)) (node (lf 1417385) (lf 14832738445) (lf 3187075) (lf 1417385)) (node (lf 96768768688270) (lf 1908965) (lf 12483584058) (lf 96768768688270))) (node (node (lf 11208351879) (lf 101717107875993) (lf 2072701) (lf 16107044942)) (node (lf 1253513) (lf 12953526449) (lf 3178821) (lf 1253513)) (node (lf 3825541159) (lf 132505178546321) (lf 9664315408) (lf 3825541159)) (node (lf 132503030849709) (lf 1630362445917470794) (lf 102266258800686) (lf 132503030849709))) (node (node (lf 13624500363) (lf 1414162721943142426) (lf 3293443) (lf 16912449637)) (node (lf 1286173) (lf 1876181) (lf 3277139) (lf 1286173)) (node (lf 129204361732267) (lf 51133398212635) (lf 95667980976156) (lf 129204361732267)) (node (lf 8855301943827497287824) (lf 132507057873101) (lf 12214640694) (lf 8855301943827497287824))) (node (node (lf 96216999387275) (lf 35738221977629) (lf 3408159) (lf 96216999387275)) (node (lf 10470228112) (lf 99739700883462732043010058) (lf 3359083) (lf 10470228112)) (node (lf 12684992683) (lf 138553297895628) (lf 12482723870) (lf 12684992683)) (node (lf 3557187605) (lf 132507057856721) (lf 131953878499386) (lf 3557187605)))) (node (node (node (lf 1335431) (lf 101167352135846) (lf 16980549845) (lf 1597542)) (node (lf 810733705035423890) (lf 139100905971869) (lf 3391803) (lf 810733705035423890)) (node (lf 1876141) (lf 1504246261309030414) (lf 3416479) (lf 1876141)) (node (lf 35737416622125) (lf 6913024071) (lf 737315) (lf 35737416622125))) (node (node (lf 110512261177481) (lf 12953526453) (lf 1711436585662906428) (lf 1876058)) (node (lf 50029859676187) (lf 680003) (lf 3293509) (lf 50029859676187)) (node (lf 12416524455) (lf 63228026183699) (lf 131951059927056) (lf 12416524455)) (node (lf 106114751783057) (lf 129758144512202) (lf 11677679662) (lf 106114751783057))) (node (node (lf 95118293082253) (lf 103366643826858) (lf 3514795) (lf 16241279078)) (node (lf 14832345243) (lf 5973286983) (lf 3391835) (lf 14832345243)) (node (lf 102816082649227) (lf 1558295504352788506) (lf 13087506460) (lf 102816082649227)) (node (lf 92487031301390908245950482) (lf 130307900154029) (lf 131953610063926) (lf 92487031301390908245950482))) (node (node (lf 1187857) (lf 68723839311901) (lf 3522847) (lf 1187857)) (node (lf 352291) (lf 1679437) (lf 3309933) (lf 352291)) (node (lf 15906250925) (lf 6241853521) (lf 737310) (lf 15906250925)) (node (lf 4094074901) (lf 132506990543024) (lf 13087801408) (lf 4094074901)))) (node (node (node (lf 1597579) (lf 35737953558553) (lf 942183) (lf 16241279043)) (node (lf 1499289) (lf 9298023808193998979228) (lf 3326269) (lf 1499289)) (node (lf 56628540203047) (lf 5436465225) (lf 85771570872336) (lf 56628540203047)) (node (lf 62125695688721) (lf 62129454243881) (lf 15704342563) (lf 62125695688721))) (node (node (lf 10403029131) (lf 12953526425) (lf 139104597410012) (lf 16241279066)) (node (lf 32437673615371) (lf 1646787) (lf 3162443) (lf 32437673615371)) (node (lf 15637881001) (lf 6241853525) (lf 105563317338136) (lf 15637881001)) (node (lf 132504104607917) (lf 129207784521898) (lf 131953073193006) (lf 132504104607917))) (node (node (lf 1171471) (lf 102816283967642) (lf 3293449) (lf 138554169589866)) (node (lf 157232243359758) (lf 15638077641) (lf 3375457) (lf 157232243359758)) (node (lf 6862972516324592599178) (lf 8389369947) (lf 128653330300956) (lf 6862972516324592599178)) (node (lf 102816619585683) (lf 8855504637150434525356) (lf 12482797626) (lf 102816619585683))) (node (node (lf 7674638247921714299016) (lf 106115557187741) (lf 3260709) (lf 7674638247921714299016)) (node (lf 1466531) (lf 7315628109) (lf 3457393) (lf 1466531)) (node (lf 1433647) (lf 193520221225040) (lf 15704342558) (lf 1433647)) (node (lf 16443154611) (lf 7718199347) (lf 15369502784) (lf 16443154611)))) (node (node (node (lf 1105927) (lf 106115288719541) (lf 1999080) (lf 827470)) (node (lf 1253401) (lf 175926223011888) (lf 3473729) (lf 1253401)) (node (lf 100617059360903) (lf 7583965261) (lf 100065222246416) (lf 100617059360903)) (node (lf 62126769446953) (lf 132506789159081) (lf 16241680498) (lf 62126769446953))) (node (node (lf 11476787339) (lf 33539064422427) (lf 3162371) (lf 16107044965)) (node (lf 102814874558611) (lf 1745097) (lf 3457359) (lf 102814874558611)) (node (lf 58827831894059) (lf 134155184283796) (lf 133051108442136) (lf 58827831894059)) (node (lf 132503030800529) (lf 68726792478765) (lf 105565330604086) (lf 132503030800529))) (node (node (lf 43433863553039) (lf 35738222026781) (lf 3522841) (lf 43433863553039)) (node (lf 10537345169) (lf 50033081294923) (lf 3514795) (lf 10537345169)) (node (lf 3288703019) (lf 8389369933) (lf 286750) (lf 3288703019)) (node (lf 6863008549520194945170) (lf 1657386792527921232) (lf 12483076154) (lf 6863008549520194945170))) (node (node (lf 10109185075051814354963) (lf 103916399599773) (lf 3359023) (lf 10109185075051814354963)) (node (lf 434221) (lf 13758980237) (lf 3309941) (lf 434221)) (node (lf 1360112928808026126) (lf 860261) (lf 11678277678) (lf 1360112928808026126)) (node (lf 16443154581) (lf 16376553650) (lf 133053792796736) (lf 16443154581))))) (node (node (node (node (lf 9518817198302440800262) (lf 12416639155) (lf 16980549875) (lf 1597530)) (node (lf 1220629) (lf 106115557073053) (lf 3277107) (lf 1220629)) (node (lf 1482921) (lf 15906480269) (lf 3219847) (lf 1482921)) (node (lf 96768768655502) (lf 1941733) (lf 12886237248) (lf 96768768655502))) (node (node (lf 1368199) (lf 12416639145) (lf 68726792364093) (lf 16241279054)) (node (lf 1515673) (lf 106115490054320) (lf 3195205) (lf 1515673)) (node (lf 3825606697) (lf 131955422757064) (lf 9664413712) (lf 3825606697)) (node (lf 106114751783081) (lf 1630362445917274154) (lf 105564793733166) (lf 106114751783081))) (node (node (lf 86321394720907) (lf 103916399648939) (lf 3326211) (lf 16913309820)) (node (lf 51131384569883) (lf 1026937276964864194) (lf 3211609) (lf 51131384569883)) (node (lf 102815948431499) (lf 1558296054712647754) (lf 100066027552796) (lf 102815948431499)) (node (lf 1466419) (lf 132507057873069) (lf 15369420854) (lf 1466419))) (node (node (lf 96216999387271) (lf 68723839311925) (lf 3440927) (lf 96216999387271)) (node (lf 12886179992) (lf 99740291233316286277107722) (lf 3391851) (lf 12886179992)) (node (lf 11611234445) (lf 121510263619740) (lf 12885426206) (lf 11611234445)) (node (lf 7852171315) (lf 132507057856689) (lf 133053390143546) (lf 7852171315)))) (node (node (node (lf 1597575) (lf 1515577) (lf 16980549813) (lf 15704342595)) (node (lf 954862087250813074) (lf 139100905906333) (lf 3506491) (lf 954862087250813074)) (node (lf 1876149) (lf 1504245711217672206) (lf 3506557) (lf 1876149)) (node (lf 35737416622121) (lf 6912794663) (lf 1335386) (lf 35737416622121))) (node (node (lf 900812294652502150) (lf 12416622745) (lf 1711436585126035516) (lf 835674)) (node (lf 50031738724379) (lf 1663171) (lf 3342661) (lf 50031738724379)) (node (lf 15637749927) (lf 12470512450370236071954) (lf 133050571571216) (lf 15637749927)) (node (lf 132504104607919) (lf 129758144512170) (lf 15369355310) (lf 132504104607919))) (node (node (lf 112710479126669) (lf 103366643826842) (lf 3547567) (lf 16912449638)) (node (lf 121508719730843) (lf 5973352521) (lf 3490139) (lf 121508719730843)) (node (lf 129205167055019) (lf 1810525) (lf 10469621788) (lf 129205167055019)) (node (lf 102816619602099) (lf 139104396091565) (lf 133053121708086) (lf 102816619602099))) (node (node (lf 10035389090457605750792) (lf 95509714816837451367415836) (lf 3178789) (lf 10035389090457605750792)) (node (lf 417827) (lf 6241755211) (lf 3285391) (lf 417827)) (node (lf 15906349229) (lf 23623073880) (lf 827422) (lf 15906349229)) (node (lf 7852236853) (lf 132506722107568) (lf 12885540928) (lf 7852236853)))) (node (node (node (lf 1335443) (lf 35737953542169) (lf 942135) (lf 16241942642)) (node (lf 1499283) (lf 1581121) (lf 3350935) (lf 1499283)) (node (lf 100617059377319) (lf 7583965263) (lf 9663922192) (lf 100617059377319)) (node (lf 35737416605713) (lf 13282128667113555558440) (lf 16107044899) (lf 35737416605713))) (node (node (lf 11476770955) (lf 12416524441) (lf 139104597409980) (lf 16912449626)) (node (lf 50029859659787) (lf 1679555) (lf 3342667) (lf 50029859659787)) (node (lf 15637749897) (lf 7852466261) (lf 10201186328) (lf 15637749897)) (node (lf 132503030833297) (lf 1941613) (lf 133052584837166) (lf 132503030833297))) (node (node (lf 43431850270727) (lf 1548349) (lf 3457297) (lf 133057014022256)) (node (lf 19193389082) (lf 15638012041) (lf 3408225) (lf 19193389082)) (node (lf 8633859947400709554314) (lf 6241869853) (lf 131951865233436) (lf 8633859947400709554314)) (node (lf 133603213631667) (lf 9298226494919463764140) (lf 13087752250) (lf 133603213631667))) (node (node (lf 1812111379) (lf 139101174472891) (lf 3309861) (lf 1812111379)) (node (lf 1859747) (lf 14027432139) (lf 3482023) (lf 1859747)) (node (lf 26941189349391) (lf 1859683) (lf 16107044894) (lf 26941189349391)) (node (lf 12685090997) (lf 134706483716275) (lf 12885737536) (lf 12685090997)))) (node (node (node (lf 4764803079) (lf 12416639157) (lf 16376463544) (lf 1876046)) (node (lf 48932092846089) (lf 175926222979120) (lf 3506497) (lf 48932092846089)) (node (lf 783718705347707014) (lf 7583965257) (lf 102264245534736) (lf 783718705347707014)) (node (lf 62126769446929) (lf 15638012073) (lf 16912449571) (lf 62126769446929))) (node (node (lf 13624270987) (lf 1414163272303001642) (lf 3187075) (lf 16108003440)) (node (lf 102814874558603) (lf 1876169) (lf 3490127) (lf 102814874558603)) (node (lf 90068884478223274941366282) (lf 5973385241) (lf 138548666662936) (lf 90068884478223274941366282)) (node (lf 132504104607889) (lf 110016382146554406048989228) (lf 13087719478) (lf 132504104607889))) (node (node (lf 43432789794827) (lf 68723839311931) (lf 3244315) (lf 43432789794827)) (node (lf 12953297049) (lf 58829174317131) (lf 3539297) (lf 12953297049)) (node (lf 4094009387) (lf 8389369885) (lf 1335326) (lf 4094009387)) (node (lf 8929043885775664726162) (lf 1657386792527921200) (lf 15369453626) (lf 8929043885775664726162))) (node (node (lf 12013707411) (lf 139100906021037) (lf 3457327) (lf 12013707411)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 3342709) (lf 10773348927599370633250)) (node (lf 97318524510375) (lf 893029) (lf 12214255651) (lf 97318524510375)) (node (lf 9002857885867424759956) (lf 134156727894194) (lf 138551351017536) (lf 9002857885867424759956))))) (node (node (node (node (lf 1138823) (lf 12416639143) (lf 16443662549) (lf 1876163)) (node (lf 29138736029715) (lf 139101174472877) (lf 3211577) (lf 29138736029715)) (node (lf 1876137) (lf 1504246261309063238) (lf 3375485) (lf 1876137)) (node (lf 96218677297294) (lf 2007269) (lf 1597603) (lf 96218677297294))) (node (node (lf 9740205152083120300038) (lf 12416639129) (lf 1711436585663037532) (lf 16912449614)) (node (lf 1269787) (lf 581699) (lf 3227973) (lf 1269787)) (node (lf 7046897705) (lf 114912656949392) (lf 9664512016) (lf 7046897705)) (node (lf 97318524493969) (lf 1630361895557480490) (lf 13087653934) (lf 97318524493969))) (node (node (lf 95117487743115) (lf 103916399648923) (lf 3350935) (lf 15704342630)) (node (lf 10478164998020038606868) (lf 56630151028807) (lf 3277145) (lf 10478164998020038606868)) (node (lf 129205167038635) (lf 1558296054712647706) (lf 102265050841116) (lf 129205167038635)) (node (lf 32439284441139) (lf 139104127639757) (lf 12214648886) (lf 32439284441139))) (node (node (lf 783705509597364358) (lf 35738221912093) (lf 3473695) (lf 783705509597364358)) (node (lf 12886179984) (lf 129206375243915) (lf 3506539) (lf 12886179984)) (node (lf 15906218155) (lf 138553297895580) (lf 1597470) (lf 15906218155)) (node (lf 4094107701) (lf 132506990739664) (lf 138550948364346) (lf 4094107701)))) (node (node (node (lf 1204363) (lf 35737953558581) (lf 16443416757) (lf 15705071722)) (node (lf 1253523) (lf 9298023808194401697964) (lf 3522875) (lf 1253523)) (node (lf 1026919682631073954) (lf 1712209) (lf 3539325) (lf 1026919682631073954)) (node (lf 35737416622097) (lf 1908841) (lf 835619) (lf 35737416622097))) (node (node (lf 1138699) (lf 106115288604825) (lf 139104664527069) (lf 15704342618)) (node (lf 32437673615379) (lf 1859779) (lf 3162439) (lf 32437673615379)) (node (lf 12416589993) (lf 5973385299) (lf 138548129792016) (lf 12416589993)) (node (lf 132503030849681) (lf 129758144315562) (lf 11677777966) (lf 132503030849681))) (node (node (lf 112711552966797) (lf 103366643761306) (lf 3383707) (lf 131957099724906)) (node (lf 14832607389) (lf 7047159881) (lf 3539291) (lf 14832607389)) (node (lf 129204361715851) (lf 6241869909) (lf 10469720092) (lf 129204361715851)) (node (lf 133602945179827) (lf 132507057627309) (lf 138550679928886) (lf 133602945179827))) (node (node (lf 14026940559) (lf 106115557187765) (lf 3195173) (lf 14026940559)) (node (lf 1368227) (lf 6241787981) (lf 3375473) (lf 1368227)) (node (lf 15906218125) (lf 23623073872) (lf 1875998) (lf 15906218125)) (node (lf 12416622771) (lf 1990771) (lf 12885639232) (lf 12416622771)))) (node (node (node (lf 1597587) (lf 35737953443865) (lf 843831) (lf 16913031292)) (node (lf 1499271) (lf 35738222010417) (lf 3375425) (lf 1499271)) (node (lf 96218610196615) (lf 5436465169) (lf 10939924496) (lf 96218610196615)) (node (lf 62126769446957) (lf 16175145161) (lf 16107462768) (lf 62126769446957))) (node (node (lf 13624254603) (lf 7084382990303170461848) (lf 139104597278908) (lf 835685)) (node (lf 50031738740763) (lf 1745091) (lf 3359055) (lf 50031738740763)) (node (lf 8560118009301034123400) (lf 16443482325) (lf 10201284632) (lf 8560118009301034123400)) (node (lf 106114751733905) (lf 68727060930667) (lf 138550143057966) (lf 106114751733905))) (node (node (lf 25840603766799) (lf 35738222026805) (lf 3424531) (lf 138554572243056)) (node (lf 157232243359758) (lf 127557309112456) (lf 3473761) (lf 157232243359758)) (node (lf 8633913990596238000266) (lf 68725718605853) (lf 133051376877596) (lf 8633913990596238000266)) (node (lf 133602945163411) (lf 9298240007367613317292) (lf 12482887738) (lf 133602945163411))) (node (node (lf 5570256915) (lf 103916399665309) (lf 3326245) (lf 5570256915)) (node (lf 368675) (lf 14832738507) (lf 3506545) (lf 368675)) (node (lf 1360113478899417102) (lf 1053967672365564066) (lf 16241279006) (lf 1360113478899417102)) (node (lf 16443187381) (lf 16376553698) (lf 128655746220096) (lf 16443187381)))) (node (node (node (lf 4764852231) (lf 106115288719529) (lf 1999032) (lf 835662)) (node (lf 1261056275853246472) (lf 106115557171377) (lf 3522881) (lf 1261056275853246472)) (node (lf 819747502366670982) (lf 7583965201) (lf 105562780467216) (lf 819747502366670982)) (node (lf 106114751783085) (lf 1080992018976014504) (lf 16912769148) (lf 106114751783085))) (node (node (lf 11476885643) (lf 1414163272303001626) (lf 3227907) (lf 16241279077)) (node (lf 85772310036618) (lf 1745101) (lf 3539279) (lf 85772310036618)) (node (lf 102816082665643) (lf 5973286937) (lf 10469228572) (lf 102816082665643)) (node (lf 8855234388183685070992) (lf 110016824868412175078228012) (lf 12214452278) (lf 8855234388183685070992))) (node (node (lf 43432789794823) (lf 68723570860085) (lf 3391773) (lf 43432789794823)) (node (lf 12953297041) (lf 58829979639883) (lf 3211625) (lf 12953297041)) (node (lf 7315365933) (lf 139103053717661) (lf 11677319198) (lf 7315365933)) (node (lf 8929061900174174208146) (lf 1657386792527724592) (lf 12483084346) (lf 8929061900174174208146))) (node (node (lf 1269907) (lf 139100906021021) (lf 3506479) (lf 1269907)) (node (lf 1384611) (lf 15906513101) (lf 3252619) (lf 1384611)) (node (lf 792729753094504590) (lf 958565) (lf 12215148598) (lf 792729753094504590)) (node (lf 3825655859) (lf 16309305522) (lf 639043) (lf 3825655859))))) (node (node (node (node (lf 1204359) (lf 12282388647) (lf 16443662517) (lf 835651)) (node (lf 86321931657363) (lf 139101174472861) (lf 3359035) (lf 86321931657363)) (node (lf 1482925) (lf 1504246261309063182) (lf 3391869) (lf 1482925)) (node (lf 1450033) (lf 7047274567) (lf 1335374) (lf 1450033))) (node (node (lf 9740205152083657170950) (lf 106115288703129) (lf 1711436585663037500) (lf 827482)) (node (lf 32437673631771) (lf 614467) (lf 3260741) (lf 32437673631771)) (node (lf 11879653543) (lf 63228026200147) (lf 128652524994576) (lf 11879653543)) (node (lf 132503030849705) (lf 130307900334251) (lf 11677581358) (lf 132503030849705))) (node (node (lf 95118293049483) (lf 102816351084699) (lf 3482023) (lf 16107044966)) (node (lf 12684861595) (lf 12027736542807803314182) (lf 3359067) (lf 12684861595)) (node (lf 129204227498123) (lf 1558296054712582170) (lf 105563585773596) (lf 129204227498123)) (node (lf 63225475784723) (lf 139104127639725) (lf 128655075131446) (lf 63225475784723))) (node (node (lf 79174434898054) (lf 68723839311917) (lf 3490079) (lf 79174434898054)) (node (lf 12886147216) (lf 112163810721930) (lf 3244397) (lf 12886147216)) (node (lf 12685025453) (lf 138553297830044) (lf 639006) (lf 12685025453)) (node (lf 7852204085) (lf 132506990739632) (lf 12885450816) (lf 7852204085)))) (node (node (node (lf 1335435) (lf 35737953558569) (lf 9298262528114529304756) (lf 16107724912)) (node (lf 1253511) (lf 9298010295745849426076) (lf 3277117) (lf 1253511)) (node (lf 1368103) (lf 5436465229) (lf 3383707) (lf 1368103)) (node (lf 62126769446959) (lf 62129454243913) (lf 1335398) (lf 62126769446959))) (node (node (lf 1812062219) (lf 12953526441) (lf 139104664527037) (lf 16107044954)) (node (lf 50029859659795) (lf 11953940565911115726914) (lf 3342663) (lf 50029859659795)) (node (lf 15637815465) (lf 7852433491) (lf 102264782405656) (lf 15637815465)) (node (lf 106114751766673) (lf 1062978719843958954) (lf 128654538260526) (lf 106114751766673))) (node (node (lf 918828891648401546) (lf 846779546229620890) (lf 3260681) (lf 133056611369066)) (node (lf 8117414155484147122316) (lf 5973286921) (lf 3318163) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 6241869901) (lf 10469818396) (lf 129205167022219)) (node (lf 133603213615283) (lf 139104127393965) (lf 105565599039546) (lf 133603213615283))) (node (node (lf 14026940557) (lf 106115557187757) (lf 3227941) (lf 14026940557)) (node (lf 1400995) (lf 7315529805) (lf 3408241) (lf 1400995)) (node (lf 8707709976289488486540) (lf 23623041104) (lf 835614) (lf 8707709976289488486540)) (node (lf 12685058227) (lf 7852679251) (lf 12885729344) (lf 12685058227)))) (node (node (node (lf 873787397950750854) (lf 11511025036863824265240) (lf 16443580601) (lf 737358)) (node (lf 100065759871110) (lf 175926223011896) (lf 3408193) (lf 100065759871110)) (node (lf 100616656707719) (lf 62127843434513) (lf 95667175669776) (lf 100616656707719)) (node (lf 35737416572945) (lf 16175145129) (lf 16241279011) (lf 35737416572945))) (node (node (lf 10403045515) (lf 1531963) (lf 139104060407996) (lf 1876070)) (node (lf 85231410240267290920763402) (lf 1679561) (lf 3408207) (lf 85231410240267290920763402)) (node (lf 1400875) (lf 16443416725) (lf 10201382936) (lf 1400875)) (node (lf 132504104607913) (lf 62129722712141) (lf 102266795671606) (lf 132504104607913))) (node (node (lf 43432789811215) (lf 35738222026797) (lf 3424537) (lf 138554706460786)) (node (lf 19193389070) (lf 1663051) (lf 3490145) (lf 19193389070)) (node (lf 1417261) (lf 8389369941) (lf 138548935098396) (lf 1417261)) (node (lf 133603213598867) (lf 1974385) (lf 12482986042) (lf 133603213598867))) (node (node (lf 5570453523) (lf 139100906021045) (lf 3244331) (lf 5570453523)) (node (lf 368681) (lf 15906480331) (lf 3539313) (lf 368681)) (node (lf 1360113478899384334) (lf 1089996469384528034) (lf 16912449566) (lf 1360113478899384334)) (node (lf 16443220149) (lf 134156727894194) (lf 131954281152576) (lf 16443220149)))) (node (node (node (lf 1171591) (lf 12953526455) (lf 1900728) (lf 15704342606)) (node (lf 1261056277933662228) (lf 12953559217) (lf 3547567) (lf 1261056277933662228)) (node (lf 1384489) (lf 132505178579089) (lf 13087408144) (lf 1384489)) (node (lf 97318524526737) (lf 1925227) (lf 100067235512366) (lf 97318524526737))) (node (node (lf 13624369291) (lf 1414163272302936090) (lf 3260675) (lf 16242221170)) (node (lf 102264984453258) (lf 1876173) (lf 3162451) (lf 102264984453258)) (node (lf 96218878664843) (lf 1549287205720621080) (lf 10940022812) (lf 96218878664843)) (node (lf 8855301943827497320592) (lf 139104396091627) (lf 12214550582) (lf 8855301943827497320592))) (node (node (lf 43433863667727) (lf 68723570860061) (lf 3359007) (lf 43433863667727)) (node (lf 12953264273) (lf 50033081278475) (lf 3342697) (lf 12953264273)) (node (lf 11879686315) (lf 139103053652125) (lf 12214255646) (lf 11879686315)) (node (lf 1482805) (lf 1657386792259289136) (lf 128655343566906) (lf 1482805))) (node (node (lf 1466515) (lf 106115557138589) (lf 3522863) (lf 1466515)) (node (lf 1417379) (lf 15906611405) (lf 3449251) (lf 1417379)) (node (lf 96768768688294) (lf 1876195) (lf 12482723875) (lf 96768768688294)) (node (lf 3825655847) (lf 2007157) (lf 1597518) (lf 3825655847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19660c8819b0b45 0x196428b818f0a39 0x196e18983048cb3 0x125432ec50f08bd) (w 0x1252330c0d30cbf 0x2d406946638a1e 0x199e03e824a8ccb 0x126a24ec44b0939)) (q (w 0x19a6233829b0892 0x11e2335c0a50495 0x1974268466d8a1e 0xdba338c0d70cdf) (w 0x143c24346738cde 0x191c18e8524890f 0x12a426784728ceb 0x34a33bc2af01f6))) (q (q (w 0x198c23c46798ce6 0xaac15683a888f3 0x19ee28784ec8cc7 0x35433ec44b08d1) (w 0x129427e84e68cff 0x6121dec2af077a 0x63c14d44a58296 0x18bc1a9855289cf)) (q (w 0x11ec27984648d03 0x1a1605a80d48d07 0x15742b0813902e9 0x11ac28084808d0f) (w 0xeb2235c0fb0392 0x6841e181810076 0x1a0c06a44818282 0x1a2e0f681d88d13)))) (q (q (q (w 0x5da346c4870929 0x35c232844708f6 0x1a4620183f88d1f 0x35a349c3bf0751) (w 0x1a5e14c86958cbe 0x134a34cc67106d9 0xdb434dc5070a12 0x1a7e26c84d68d3b)) (q (w 0x1a8e1b686a18936 0x12ea25cc4f30971 0x19bc1b646a589b2 0x125a068c0d10cdf) (w 0xdb2353c5070a12 0xa62354c44909ae 0x1aae26b84490936 0x1344263c50f098d))) (q (q (w 0x1abe224848a8d5b 0x132a244c5090911 0x162c00b46af8d5e 0x2e405d858b8c06) (w 0x131c28246b18bae 0x167430a80168d67 0x17a42c180168d6b 0x174c2c080168b07)) (q (w 0x1ade18485668b03 0x8f235cc44708f5 0xe1421846bb8386 0x19ec22f46bd8706) (w 0x16ec2be801688bf 0x11fe225847e8afb 0x119a2ddc5090a0d 0x4ac08644678892))))) (q (q (q (q (w 0x1214281846c8cf7 0x1284157446d81f6 0xe0c1c28432890b 0x190c2ce810c8d7f) (w 0x3ec22284748b3b 0x11d601b8184888b 0x922360c4030839 0x1b0e13782a302be)) (q (w 0x107c1c284070cf5 0x92233dc0ed083a 0x1342362c24b007a 0x12d418446c78cda) (w 0x52c1d6444d889a 0x113622684d08d93 0xdc2365c1ab0545 0x100c1fb46cd8d36))) (q (q (w 0x12d628784b48d9f 0x142426446d189a2 0x1b5625c84648da7 0x35c35b46d78612) (w 0x111c22484650976 0x155a224c47b08fa 0x35a23dc25b04b2 0x11b410b44bb8cd2)) (q (w 0x52423a824c842f 0x15e42d2801688db 0x17fc2c3801688eb 0xdfc1c283f48b0f) (w 0x46e076811a8cd3 0x1ade08981a30305 0x17742b780a70a9d 0x9b40e582488db3)))) (q (q (q (w 0xe041c2841a8db7 0x111e22384f08dbb 0x13c60b0816b0759 0x1b7e1c182fd07a9) (w 0xa6a270c50f09c1 0x1a9c14b450f831a 0x16fc088862a8dc3 0x1b961c183d28dc7)) (q (w 0xfa2373c5010871 0x11e414c46e9830e 0x10e400146eb82ea 0x16ec27744398876) (w 0x1bb60af81548877 0x1232377c68d047d 0xecc215444b8896 0x3cc1bf8376891b))) (q (q (w 0xf401f83b086ef 0xfa416883248de3 0xec1d846f387ce 0x59c0c0403b8072) (w 0x4e41d146f582c2 0x138e28484e28def 0x12fa37cc3b3086d 0x12c225fc4a10a02)) (q (w 0xabc17084a10a02 0x12c6139843485c3 0x63c2d8818d0a51 0xed421546fb82e2) (w 0x1bfe1da83dc8dfb 0x103a374c3b30dd1 0x1c0620c841f03ea 0x6fe0e08101037d)))))) (q (q (q (q (q (w 0x7061c683ff0831 0x8d2381c38d083d 0x4c41ce470583da 0x1282383c419083a) (w 0x128615780030dce 0x94207ec0fd002d 0x9bc12646e783a6 0xdd61bf83748e13)) (q (w 0xa608280290585 0xd9a355c6ab06d5 0x13d21b2c365057a 0xcd41fa436789b2) (w 0x1c2e1cd841889eb 0x4c620c81310839 0xc0617d830100e1 0x1c360498095002d))) (q (q (w 0x1182387c1d307f9 0xb7c25047118a12 0x9a414b42df85b2 0xf4e17f83d28943) (w 0x1322389c3b50741 0x2a41a344c98e22 0x5a41e9471185ba 0x9221e9c3eb07ca)) (q (w 0x35238ac1f103ee 0x19ce02b83150ce6 0xd1a38bc0a701a5 0xd9c26b471986a2) (w 0x7b41e1810c86cf 0x135e20e81310e0e 0x1c6e2cf84150b59 0x135e20284d707f1)))) (q (q (q (w 0x1b9a38ec31307b1 0x16ac26b471f829e 0x12ac15744d78af2 0x1c86186836c8957) (w 0x8f20f6c1ed0839 0x1c0c1ec472384be 0xdb2392c5a70626 0x1ca62d387278626)) (q (w 0x1c92395c31307b9 0x88c283850909de 0x16d41fa83ff084a 0x13be2d58579021a) (w 0x73427783f30e0d 0x16c41e483b30e36 0xf142da83510782 0x16ac2d284d70586))) (q (q (w 0x1424269872889df 0xfe41ff84250a0e 0x16c41d9835109de 0xb0c1e285b50782) (w 0x135e2d585a509ae 0x13be10480230235 0xdb226bc4d70b51 0x2d42d045078d5a)) (q (w 0x10c620184308e4b 0x1ca609b82d70759 0x88c396c67b0411 0x51c20383f3021a) (w 0xea41d6870d0e0e 0x135c2d285ab0af2 0x1cbe2d684150b3e 0x15e439782e50e19))))) (q (q (q (q (w 0x16b420a859f0b4a 0xb962d585a50586 0xfe2397c12b0739 0xd1a0e6c407039a) (w 0x12a41574731816a 0x1cce18f83e88953 0x13c41f283970219 0x10cc17a82fb03de)) (q (w 0x1cd6201843107f2 0x11a624f846901ad 0x15c18386d106d9 0x145c16b8737862a) (w 0x4340af81b3075a 0x15e41f283e9072e 0x53c39247398b56 0x145c02b870d01a2))) (q (q (w 0xc34179831f075a 0x10542cf81cd0e72 0xb9439a85b506a2 0x16ac26b85a50586) (w 0x15742d685a70af2 0x7b60f683f885cb 0x16a225fc4bf055d 0x136426542e585ca)) (q (w 0x13661a5836c8997 0x107420a82030b3d 0x16b4172840507f2 0x15e602b80d485cb) (w 0x352386c0230411 0x1c9602b86d78dae 0xdda39ac21f0839 0x3cc1ba4377855a)))) (q (q (q (w 0x77607881dc86eb 0x76a207c385081d 0x3bc0a841db81e2 0x556077815482a3) (w 0xb9a0a9c0ef02a5 0x3b408e42e78556 0x76607881d8823b 0xe721e8c38307a1)) (q (w 0xe0c1ea439d8702 0x1a2e078868a87ab 0x4ea376c0ef0dd9 0xa94163413b81d2) (w 0xb8e15382e2858f 0x10021c9c3790725 0x3ac0e4440186fa 0xeee1bd83ba8393))) (q (q (w 0x11aa195c2a90655 0xa9c16f40eb81d6 0x1106220800285bf 0xa221c4430005) (w 0x10fc001443d887a 0x1e622a80788007 0x3ea21fc46f01f5 0x11cc07d445588e2)) (q (w 0x11ae25182ae81f7 0x1172157c4a7055d 0x13fc22b445d8a12 0x1e627f807888af) (w 0x1162229c4f308a5 0x14042564459893e 0x11ae281846a88df 0x10fa21ec4fd0879))))))) (q (q (q (q (q (q (w 0x13ac227443f89fa 0xe2758002889f 0xaba22ac4eb08a9 0x133c22842af89d6) (w 0x1106267844088a3 0x1242238c4cf0951 0x124c22144738926 0x3b607680168887)) (q (w 0x5a079c0f3002d 0x3c400b40ef81de 0x3fe07f801681e3 0x5a248c55b002d) (w 0x166400b44938b1e 0x128e2ca8016893f 0x5a253c53f002d 0x2408640178a2a))) (q (q (w 0x3e007810c8013 0x432009c0130219 0xab41ba410d8b0a 0x3ce15680f28953) (w 0x1242086c6050219 0x182424944918aca 0x127e309849e8927 0x129a251c60f0945)) (q (w 0x147c00b44a78a92 0x12b636984b6802f 0x1a2a25bc0ab0e45 0x2407844cf8406) (w 0xbfc1f444eb801e 0x13f601e815289e7 0x35211cc2390745 0x1b5406a44ff8992)))) (q (q (q (w 0x1b92185c30b0a03 0x140e1f283eb02d2 0xd1a133c2670889 0xd54055842b0d66) (w 0xd54388450984be 0xdce1b983fc86ab 0x11d2213c43b084d 0x10ee00780130012)) (q (w 0xc1a28ac1c307f1 0x15c18b85018a02 0xdce0e183728a3f 0x11d228fc0b50a3d) (w 0xb7a23ac093012a 0x10442d642df8652 0x197c14b453f8b66 0xecc1d4454981a6))) (q (q (w 0x161601080ec8ab7 0xeee1dd847109d1 0xffc20e44e982ba 0x10ea2cac20b0b1f) (w 0x12fc195443b8b56 0xd741af82c2897f 0x18160f8824a8b33 0x183e1f482d107cd)) (q (w 0x197e17682eb0609 0xe82391c31306dd 0x137a1d0c2f105d6 0xb5c18344df888a) (w 0x1cee139824c8e73 0x93239ec66f01a5 0xf5239fc14f0176 0x1d061d883a9028a))))) (q (q (q (q (w 0x9bc3a1c1450499 0x1d1e0e982088e8b 0xa5a27dc44509f5 0x11dc09d47498416) (w 0x87c151413b887e 0x11de1ca82c2887f 0xb0a3a5c40f0839 0x96c14b474d878a)) (q (w 0x1d4612d82988e9f 0x10da3a9c09101c5 0x10d23aac3c704f6 0x76a3abc40b04ee) (w 0x156a3acc24d0102 0x7041ec455b85ae 0x16ec26a8447084a 0x86c20e41c189a6))) (q (q (w 0x92a3aec40d0eb7 0x10da3afc2750396 0x107a3b0c3c70516 0x4b420f47638446) (w 0xefc1cb83e70ecb 0xe74081840e8ecf 0x1dae1cd843a8ed3 0xdb2354c30d0d51)) (q (w 0xc4c1da81c18382 0x1dbe1e784368edb 0x1aaa16fc32705bd 0x1d842a0432784b6) (w 0x1daa2a0c34b06a6 0x11d417281cd028e 0x168438f84748d57 0x141c1a380a5016a)))) (q (q (q (w 0xeb223ac3130aba 0x11d623a82d70d56 0xc541f481b30a2d 0xe541724517861a) (w 0x702172c4750b62 0x135c1ca85b10626 0x16d41a882e50766 0x14fc2d684150b3e)) (q (w 0x11d637084288383 0x16840e981450491 0x10ec23a825304b6 0x82c10f82230b46) (w 0x107c1ff84070e36 0x14fc1a881c10832 0xb920e0c5a90b6a 0x73421d83c70a82))) (q (q (w 0x167c20181310832 0x7042d485ad082a 0xfd429f41c18a7e 0x135e1a8876c85cb) (w 0x157405a85070e31 0x145c1a8870f0b42 0xf342d684150b3e 0x10ec17284050586)) (q (w 0xdd420a859f039a 0x16c41cb83950b5a 0x14fc2d585a509ae 0x1682172c5af05ba) (w 0x168c23a825b0e1e 0x10541ba859f043e 0x107c1ff820b0b5a 0xd4429f85a50832)))))) (q (q (q (q (q (w 0xfd2172c5b505ca 0xb9420185a506ea 0x92a0e0c1c10a7e 0x7042d442e583a6) (w 0x101c0e783f88383 0x10cc13e836286eb 0x10ca21dc4030862 0x9bc15144758796)) (q (w 0x141e0e984ee89af 0x111228bc16502a1 0x6cc1f4453f832e 0x7dc12545418786) (w 0xae41b1459f83e2 0x6540cc84448b43 0x169605280d48b47 0x13e623884f90801))) (q (q (w 0x13e2200c4fb0801 0xfd20f5c1eb0666 0x7ac21244fb880a 0x75c12841eb8856) (w 0x16b60e183f68b57 0x169a2d7c233083d 0xd9c1ef41c18382 0x16c6357823e8b4f)) (q (w 0xd522dac40b0839 0x8bc20f435589fe 0x1aae055834489ff 0xc9a357c38d07bd) (w 0x524126432786a2 0x172c20885c48dc3 0xd4435187508e37 0x11e623c81748d47)))) (q (q (q (w 0x1c7e05680b10885 0x98c14b81e70851 0x96c377875083cf 0x95410982968ddf) (w 0x6240c580fa8ec3 0x1dc612982988ed7 0x170c009800f0af9 0x12ac0c9853e8ee7)) (q (w 0x14fe00487728327 0x9323b9c0630305 0x6840c047758296 0x1de60f784348eef) (w 0x1bb60c186ed0309 0xec41d582f705cd 0x1df636883068ef7 0xfda29fc5c30a7d))) (q (q (w 0x9222e1c1cf080e 0x10a23bfc24d0102 0x2a406a469d8d3a 0x1c043b487068f03) (w 0x4dc23f81748e03 0x59c0f782908ed3 0x1e1603f80f08f07 0xff41fa81f103b1)) (q (w 0x3bc07681848f0f 0xec428b83a88f13 0x1bfc1b383708a2f 0x1e2e17f836286e3) (w 0xe341ff842707b5 0x135a213c41f083a 0x5ac1ea478d8362 0x1e4612986ea8f1f))))) (q (q (q (q (w 0xec23c9c40307e9 0x144a17bc3ab05ee 0x14823cac05900be 0x1e563ca856700aa) (w 0x1e5e2f984150b71 0x1e662de84150c39 0x191a3cdc31707bd 0xdba3cec5c9082a)) (q (w 0x1e7e189877d8efa 0x16f23d0c4150c6d 0xf0c1d547a3882a 0x1e9e20a856e8f4b) (w 0x10542e647a98abe 0xc4c18347ab8c96 0xc4c0c785ea8f5b 0x9323d7c3d907b6))) (q (q (w 0x1e3e17b83ab0f1e 0x1ec62f5805f0ac5 0x1ece29581a90bf1 0x18fc0078009093d) (w 0x1ede0d1819d0f6b 0x1ee60d1819d09d5 0x176c00780090b01 0xd1c25683068f77)) (q (w 0x3bc076817e8f7b 0x1efe086800f0012 0x6040bf80370b09 0x1eee00987ba8b0b) (w 0x1efa3e0c77f0b09 0x1f0412647bf8026 0x12423e1c13d0f83 0x4c2b68009001e)))) (q (q (q (w 0x4c2c147c58ada 0x160e2f88009001e 0xf9c1f582fd0dc9 0x9440b0824a8dcb) (w 0x4b4094817e8f8f 0xc5418e86208f93 0xd441a985568f97 0x1f3e1a985448f9b)) (q (w 0xc1a3e8c2dd0609 0xd6c31947d385ba 0x10ca3eac7cd0a9a 0x16ec24647d78806) (w 0x1f6617f83d0891b 0x1dea3edc1290305 0xffc1fc47dd8296 0x1f861da85708fbf))) (q (q (w 0x1f6621987d90869 0xc8a08ac1150ee5 0xbf617e82d107c2 0x1e1400f80230305) (w 0xbec1b143238412 0xeb21f0c3350b32 0x1cbc20f47738786 0x1cbe20e840f0572)) (q (w 0x92a3f1c2bd0649 0x7c40fb8715007a 0x60c01c81548fcb 0x6cc0dc87c48fcf) (w 0x1fae1f983768fd3 0x9a3f6c2730545 0xdbc18482cf0036 0x10da00dc31500d6)))))))) (q (q (q (q (q (q (q (w 0x15ba013c43307c2 0x104c2af42cf8822 0x107c20182230aea 0x15d21f0c3970262) (w 0x10542af47ef859e 0x102c20e856f0436 0xd1a1f0c3e10f8a 0xc8416147f185ba)) (q (w 0x5d4017823e8fe7 0x1fd609c866d090e 0x10da3fbc3510ad1 0xd6c34e47f98696) (w 0x1ff610f84d68ff7 0x8223ffc21f083d 0xb4c038480183e2 0x67414282a29007))) (q (q (w 0x201e01c817e900b 0x2026104807f03b9 0x1f1440287fb0aed 0x1fee1ff825303ee) (w 0x15c2403c8070305 0x1a1c0ba83070e52 0x144c2b38795062a 0x6c43e2455d8aba)) (q (w 0x8a43e24687836e 0x4ac0c14729845e 0xe5c372480b825e 0x9340a487848dcb) (w 0x1be41ee480d8496 0x6dc0d8853e8df3 0x70c1ff81fa901f 0x31411e84290106)))) (q (q (q (w 0x97c22e84890b76 0x7ee00984ea8107 0x12fa275c1410ee5 0xdf427c42a98552) (w 0x13e608086e4897f 0xea41d5804105cd 0x7ee08681fa8dcb 0x1eea3b9c16507a1)) (q (w 0xefc2e445db8bb6 0x20460ae86768f77 0x204e31283150a59 0x144628883150a95) (w 0x1b9240ac2f305cd 0xdfc40bc2bf0706 0x774003811a9033 0xe041c183e683bb))) (q (q (w 0xea402081509037 0x137c1c940418756 0xeac17b83d489bf 0x1f603e80bc903b) (w 0x1ff2015c2d30055 0x13f412547fd8362 0x207e1e5843689fb 0x1d1a410c1650491)) (q (w 0x922283c507024e 0x3ca100c17d0402 0xdfc004800f0026 0x20960e581fa9047) (w 0x123a413c19d09ad 0x68c151448f88aa 0x93401f80bc9053 0xacc3a0482b8efe))))) (q (q (q (q (w 0x1c9a3a0c2ad0556 0x6b40c0482d8d36 0x93413c8824905f 0xddc1d7483184a2) (w 0x6bc0da8824875f 0x20d60e982489067 0x1d1a41bc82509dd 0x168c25548398046)) (q (w 0x2c00884909077 0x20fe168841e907b 0x103e0e981cb081d 0xeaa420c167100d) (w 0x1ffa421c81d02d2 0x9bc13687c50256 0x1f7e3ef8428908b 0x1f1410e88450411))) (q (q (w 0x1ffa422c26f04da 0x74c3f74847872e 0x208a422c7a9108a 0x92a424c21b0446) (w 0x8d420e484b84ee 0x111c1c3879a846b 0x1a1405a84650e4a 0x3ba18bc057062e)) (q (w 0x161a426c0130012 0x186c009800f0012 0x21460db82a2909f 0xf8e21983e30835) (w 0x1a14429c0a70a99 0xf8c151485581aa 0x104c104880e87c7 0x1ed40d8810d01da)))) (q (q (q (w 0x7ec009800f0012 0xf8c1c284030816 0xf8e15181b110a2 0x7ec36784130f69) (w 0xa1436e80131046 0x14fa407c3e30502 0x24076880f0412 0x1b7400781fb0026)) (q (w 0xf8c1408285021a 0x203e1cb841e87c7 0x100c20d43e387c6 0x193c208864490a3) (w 0x214e05a885290af 0x127c10f84130a7d 0x1b3c00780130012 0xf2c411838303f6))) (q (q (w 0x21661f1822f0452 0x87c29f84150925 0x216e1f18229045e 0x87c42ec4150a7d) (w 0xf8c114822f10bf 0x8a442d80090c6e 0x3a42dc3e3045e 0x87c29f885b0f42)) (q (w 0x1e861f18229045e 0x1e84009885f0c6d 0x1e861f18229045e 0x216e20984150c91) (w 0xf8c10f871b8e36 0x21643d082850fae 0x1e8620a862a87c7 0x171620884130b89)))))) (q (q (q (q (q (w 0x2425383530b15 0x14f2253c00f0026 0x188a42cc0ab016a 0x151242fc5bd0826) (w 0x1f4c2de48618152 0x1a0c34248638b8e 0x1b1c0ba486582ea 0x4c00484928d8f)) (q (w 0x18de31b8867801e 0x1a3a3dac0130f69 0x17742b080550222 0x15443248698a36) (w 0x17c338486b8272 0x5405f486d8e4e 0x63c14c486f8022 0x21ce108829690e3))) (q (q (w 0x82243ac30307a9 0x23c0774877843e 0x199c0764879811a 0x82401181f70fca) (w 0x1a3a0fac1f103ea 0x17c06b466780be 0x63402a84ba8d1f 0x163e2c7842890f7)) (q (w 0xe161c283810831 0x196637d86590bed 0x1bee1158233109d 0xd1a43ec1d307f1) (w 0x98c13345b18b62 0xd641ab84aa84c7 0x16b61ff85ac84cf 0xc6c1ec82cd06dd)))) (q (q (q (w 0xd5c18982e08637 0x1bfc18d835106b2 0x16ec223869f0dfa 0xa6424b84990936) (w 0xbc41de42e1876a 0xef60a681808637 0xdb20eac1d507f9 0x12bc16343d986a2)) (q (w 0x156c3d644af8886 0x1ba414c455b8e3a 0x16ec3ef46e98856 0x197426887268dff) (w 0xc7618e83d88fbf 0x8f4245846701a5 0x1cf21ecc25f014e 0x1fe243fc0b506a2))) (q (q (w 0x1a7c1ee836d0766 0x1fe624c849b088e 0x21ca440c4c90e21 0x21ce069865d092a) (w 0x8f2355c3530d55 0x100c21a4883814e 0x1c8639083e8910b 0x10a2443c05f0dd5)) (q (w 0xefc1f4488986a2 0x223634181749117 0x2d435d83510dfd 0x125424b8487111f) (w 0x224e0d683e89123 0x130e23584c3067d 0x22560af81690759 0xed43fa82e10745))))) (q (q (q (q (w 0xa6424a84e10272 0x11da170c25b031e 0xf361f483eb079a 0xf3423bc31f0fe5) (w 0x1fd609c823a8fe7 0x12fc07c81e30776 0x10ac21482ef0666 0x125c16584870b76)) (q (w 0xa643518327092a 0xc1207cc35104b6 0x12ac17182c50622 0x201c19141e38966) (w 0x9e307802685c7 0x1f62191c31307bd 0x7cc10443bb8816 0x1ce41d644b383de))) (q (q (w 0x1ce602f86848c1f 0x202237bc2dd0ded 0x6ac27748978226 0x4641714899843e) (w 0x2ec418489b8016 0x9440b08290913b 0x1a0c0bc489f8496 0x594126468381ae)) (q (w 0x163a451c16b1143 0xfaa2c7c4610b76 0x65c14d48a5872e 0x123c1354197841e) (w 0x123e02a8696841f 0x14f21e4c3c90759 0x6cc3f948a786b6 0xf260a283c89153)))) (q (q (q (w 0x14a2247c18d091d 0x14a63e585210626 0x1f2e26b815f0e11 0x92a455c7e5001d) (w 0x103a456c0cd0192 0x6e41f548af866a 0x67c0c048b1872e 0x20fc40148b3827a)) (q (w 0x434007884c9007 0x1d5c44281da909b 0x1d5e13e80b90192 0x22d6205822b0839) (w 0x54c06783c5009d 0x76c0b2800d010e 0x76a027c885086e 0x22d411986c100fe))) (q (q (w 0x1f5a043c8b503f6 0x21a0a9c8850f16 0x4c44114087870a 0x1b3e20186cf0f17) (w 0x22de009800f0179 0x22e628781ff02ed 0x22ee0d981b903f5 0x92a410c27b1041)) (q (w 0x5943ac404f809e 0x13f41244759820e 0x1ed631f87b489fb 0x22823a1c27b0e85) (w 0x1b1c1b648a184f6 0x63402c86ea8d8f 0x102401383cc80b3 0x2284126847502be))))))) (q (q (q (q (q (q (w 0x9ec40f402784f6 0xc4c3fc84e6879b 0xe641f546eb831e 0x1cae0c7872a9143) (w 0x82245ec411093d 0x2400788bf81da 0xb041b186bc9183 0xc5406848c3857e)) (q (w 0x124400b858706a2 0x2e404786b50d62 0x8dc07287950176 0x63c2134017814a) (w 0x17ac2a5862104d2 0xd9c393408f8c4a 0xed404740d18e56 0x23e312861f0c42))) (q (q (w 0xd9e18985a70e4d 0x17c2fb82690d2d 0xd9c32a85730aa6 0xe740478803030e) (w 0x76c20288a9071a 0x42408081070382 0xb7438c408f883a 0x159c2b48571098e)) (q (w 0xdb439e84d10aee 0x1b140b38071061a 0x440228037011e 0x29404680a1017a) (w 0x34a050c41f01b2 0x17ac2a582690b1e 0xec2213c6250ace 0x1dfc41581db07e6)))) (q (q (q (w 0x23405e41db8492 0x76c278803f0b4f 0x28408380d9028a 0x5c06c87d5083a) (w 0xd4431740178382 0x13b41b683df0caa 0x5d423e866d0d3e 0x2860e085290cb2)) (q (w 0x1ac629683510a45 0xfa419282b310f1 0x4dc3ca80a1072a 0x59420f838d0382) (w 0x9e4126815f0286 0x109a35ac0e5002e 0x185c2b3854b0152 0x1c660c78366884f))) (q (q (w 0x19543bfc2690b1d 0x15cc2a9805f0f02 0x1a62401c7190c5e 0x1f7c3c04879861a) (w 0x17b43d885470bee 0x21e23efc8030ac6 0x234047883d00be 0x1bc036831f0dca)) (q (w 0x1f7c0d983e90fd6 0x107c1c681c1084e 0x3643ea80d9083a 0x1ad406c889f1146) (w 0x1b1a00bc107002e 0x1be0e085290cb2 0x1952046c7f70aed 0x18ba047c55304d2))))) (q (q (q (q (w 0x139a35ac5530152 0x5a350c7270d42 0x105429240178146 0xc543fbc5190d8f) (w 0x200e32e84d106da 0x35a302c2750c09 0x1e643ca87a91006 0x113c26248038382)) (q (w 0x134419f811f0036 0xb240fd84530972 0x924232865d0662 0x31c06a86730e4a) (w 0x123a00dc315014a 0x1c5400d824d04a6 0x181200dc18d0132 0x119c42680d5014a))) (q (q (w 0x5d4050847d072e 0x2340c6801b026e 0xe143ca88030d62 0x107c3cc838d083a) (w 0x94200dc7970382 0x7ec4268249018e 0xe1400d822b0466 0x109a00dc0e5002e)) (q (w 0x7ec44f40a18df6 0x22ac2d3859f018f 0x10741c687df072e 0x31a08fc385083e) (w 0x47c1158233116e 0x3643ea83850142 0x5e0e080170036 0x136c126867d0b49)))) (q (q (q (w 0x14a4037836d026e 0x1be18a86988037 0x48410740a18d8e 0x5d40bb81e502b6) (w 0x127423f850f0532 0xc540c6836d09b6 0x31e2e0857b0a32 0x5d4106815b041d)) (q (w 0x11fc28781970532 0x6341b684db093a 0x15642b58513062a 0x108411b80c70142) (w 0x160a050c1c10f2a 0xb7401385f50ece 0x12d406a8307014a 0xdb426d84d10cfa))) (q (q (w 0x14742f4801b062a 0xe1405085630bda 0x18f200dc1c10f2a 0xcfc26282af0826) (w 0xa9c17583310592 0x136c183830906de 0x9e18a8469097a 0x13e13e804f0499)) (q (w 0xb0c23380d51079 0x107c0ba839b08fa 0xefc1e282330cb2 0x92427e884d026e) (w 0x29405c87571042 0x10d421b8409009e 0x9f43cc801b0696 0xe1407287950182)))))) (q (q (q (q (q (w 0x6e00b81c1116a 0x13dc431872b0f75 0x2082027c3b3097a 0x11d438340a18eb2) (w 0x100c46181530572 0x217c36086fb04f6 0x76c21940c781b2 0x92a08fc3c7028a)) (q (w 0x21c36281538b4e 0xd2c0508436832f 0x107c360838d0e32 0x2202050c6eb0416) (w 0x193402f80d506a6 0x154c2b986b50c5e 0xfa418f836283b7 0x11d41e581b30812))) (q (q (w 0x22043c0420d879a 0x17d4115c353041f 0x151c2b187b10bda 0x47c10681db0142) (w 0x129a050c8b5032e 0xf7c1b6838d0b5e 0x126424d84470d3e 0x47e189818f0532)) (q (w 0x65e2e484130ca5 0x83642688b704a1 0x47c2dc84130bf1 0x8cc20f8397032e) (w 0x9ec04386cf041a 0x22d406380a104a6 0x5c00d80d91186 0x85a00bc0910382)))) (q (q (q (w 0x5dc13082650242 0x11f424d82990536 0x21e2c787168037 0x152a050c28b103d) (w 0x176a063c6170156 0x221445a81310516 0xd4401385e50806 0x175c04c806f0696)) (q (w 0x47c04885b6823f 0x3943ca851b0baa 0x1ae424a88b8823f 0x634232865d0243) (w 0x16f430b85210d0a 0x96c24741978f2a 0x4842e642178c66 0x1ce435184650cba))) (q (q (w 0x48618a818d042e 0xa2c09881fb0d9d 0xd2c01388850806 0x183a013c38500de) (w 0x171c09b84b9009e 0x21ac43284650cfa 0x22d401385bf0e72 0x2640c683150242)) (q (w 0x2443ca81970fee 0x96c44740278382 0x9c08f404f8912 0x9e07280170382) (w 0x1792037c4150bb9 0x8940c3877f1116 0x26403785b70036 0xc3423385d90afe))))) (q (q (q (q (w 0x1e0432e84d106da 0x1c4439385df0bc2 0x118432e86d309a2 0x151402f87cf0f02) (w 0x8fa00dc5d50bae 0x126c245829902e6 0x394233866481cb 0x185c063854b04b2)) (q (w 0x2442df40c780be 0x153a072c62b082a 0x3aa08fc543082a 0x7841f881fd0b82) (w 0x31403b81890316 0x1aac14c8297047a 0x117408f825906a6 0x125423086d30912))) (q (q (w 0x39405a80910cba 0x6c0e080c710aa 0x9c06c80170382 0x1e9c048855e8037) (w 0xd34261401b8036 0x17bc339836d0592 0xb6418a87250bce 0x26428e8315060e)) (q (w 0x9e2f685eb0ac6 0xdac188832d0985 0xd4c2f385ef06da 0xd4c355873105b2) (w 0x134401380d90a8e 0x119432e86d30972 0x17b434280b508c2 0x173c2b185eb0f62)))) (q (q (q (w 0x26400b81c10036 0x10a417784e8802f 0x1abc20f401b884a 0x26627b802786d2) (w 0x932062c1cf09f9 0x1c05e40c78286 0x1aa424d40bd800a 0x228c0a283aa81b3)) (q (w 0x3c412884a81cb 0x4860fd820c81d7 0x191a063c279018d 0x43c0888135072e) (w 0x1400380be826b 0xa2c1af876e82e7 0x1b040958808832f 0x7ec46041e1883e))) (q (q (w 0x83607888be83fb 0xc2a0ffc1ff0ccd 0x107210bc2a5054e 0x116c05b4261881e) (w 0xd1203ac075087a 0x203a05bc34705be 0x101c20e42658466 0xa9e1e08732854b)) (q (w 0xb2600880150925 0xb6630f83b50c41 0x3c00480130945 0x19441a8862c85bf) (w 0xc2e217841c85df 0xddc1d581610081 0xeaa020c6c10616 0xe6c161430b82d6))))))))) (q (q (q (q (q (q (q (q (w 0xfa40d9851c863f 0x106a198c30d062a 0xd4c2a343bf87e6 0x17dc1e58330879b) (w 0xd4c38843f18626 0x106e35984248827 0x4bc210c15f1099 0x10ce05380d4884f)) (q (w 0x1b0221ec05f0f01 0x17c219444f8462 0x177c30f85710aa2 0x15a402f885488b7) (w 0x1c6a22ec5d70c2e 0x1e02227c017089e 0x13f223ac3530cde 0x123e0db81b103f6))) (q (q (w 0xfda062c1b1018a 0xa3c25481ef03ee 0x14fc20a88668933 0xa8c20e8407036e) (w 0x8c436e80db0932 0x11743e9845a8933 0x136c268867d096a 0xc343cc87d506da)) (q (w 0x6c4151816b07d2 0x113c38d82310932 0x5c06f879501b6 0x1e0422e44998382) (w 0x179434285768937 0x11d442a8544894f 0x136c33e845d0f52 0x1e5429487d506da)))) (q (q (q (w 0x126406d80df0987 0x126622781c1002e 0xafc1c083250a05 0x9b406242bb8576) (w 0x9b411382a30216 0x13e426b8120818b 0xc9606d881b0462 0xc9414f82bb091d)) (q (w 0x1c6c00b80df018a 0x14b2062c499089e 0x76c21483670322 0xe3426987990b76) (w 0x107420f836d07fe 0x94c11885290faa 0x107a0edc2310546 0x8c40de82bb825e))) (q (q (w 0x136c33f87a8864b 0x1f2c05287d506da 0x1e5411881db064a 0x31406d80df0a52) (w 0x70400b844f0932 0x43400981fc818b 0x31604880c4821b 0x76e08181070379)) (q (w 0x15820fec4d9086d 0xdb2192c5d500be 0x12341f4444f8faa 0x204c12f858e891b) (w 0x1974268836d0a22 0xc5423a449990aa 0x126428d85450bae 0x1e543cc87d50f52))))) (q (q (q (q (w 0x36c06f83e30382 0x6443cd4475802e 0x126e24d85448933 0x10406244d990aa) (w 0x1a02020c0170546 0x13441b6834b0df2 0x1364232865d088e 0x7043ca80db0f52)) (q (w 0xa7c0c380df0a52 0x130c23a8041002e 0x70406f80db08ea 0x10600b8231002e) (w 0xa8c13682650241 0x8c440d84d701b6 0x7c43f28152853f 0x36c090841d04da))) (q (q (w 0xa7c0db81b10dba 0x208c40b812082a7 0x5c0a9804088eb 0x1dec40b884c82a7) (w 0x11d439f84c39046 0x6c40a98227053a 0x5c062829f036e 0x9bc23a41538082)) (q (w 0x20ac44a422784da 0xa8c06f81bd028a 0x5c06280db044e 0x5c11881530082) (w 0x1e542948698818b 0x36c0a987d501be 0x5c42282730382 0xaec15140418082)))) (q (q (q (w 0x5c062822d0082 0x1060f784ee802f 0x43200bc091002d 0x21a062c2850502) (w 0x154c2f080db84be 0x36c31940df8caa 0x160a06dc5d70a9a 0x10c421a816b0512)) (q (w 0x242c541538806 0x1f20f7c013001e 0x384419824b0d8a 0x18ec16f42278546) (w 0x4342058734845b 0xa8c07081af036a 0x188a118c21f1186 0x312144c61d0822))) (q (q (w 0x8c4139828103c2 0x5c400b88c3043e 0x78631481ee818b 0x3741e581b10de5) (w 0x32421b4197832e 0x1afc08681690f96 0x7f20f7c2870546 0xa1c0cb81690a52)) (q (w 0x7f60f884ee832f 0x65c0b883e30379 0xa1c15180dd09b6 0x3743ca84690576) (w 0x314143821f0546 0x11fc25a855c8463 0x5a40cb84db09a2 0x3742b6810d03de)))))) (q (q (q (q (q (w 0xaec14382a3030e 0x76a0cbc2870546 0xa8c06e819707c6 0x5c40628287043e) (w 0x1d0c2fa40c58462 0x17b434282dd0b9e 0x12d406a8307014a 0x65e26d84d10cfa)) (q (w 0x17e40edc4110be5 0xdb41a5815303df 0x86c2c183f1032e 0x158c3d885eb0446) (w 0x1b040f74153818a 0x16d20a9c0c502a6 0x54c07141978436 0x3160b88017018a))) (q (q (w 0x54e2b083250935 0x7be26d867d08b9 0x8c632885410ca9 0x1094139c3ff0e69) (w 0xd44234855d0766 0x61c0b88795094e 0x12d426d867d08fe 0xa1e26985bb09a2)) (q (w 0xdbc1b583511025 0x22640f8810c853f 0xb7e39a86dd0362 0x23432a84690131) (w 0xb7c294836d06a2 0x2660c38795053e 0x11a42b44287850e 0xfc626d8795053f)))) (q (q (q (w 0x117630b83150a45 0xdb401382df0c5d 0xa7c22e84f706de 0xfc4013c795030e) (w 0x87c15180dd050e 0x15cc4538726850f 0x36a14fc5770ace 0x7f408640db8faa)) (q (w 0x6bc0b883850e6a 0x87c151828701c2 0x1ffa0d7c171002e 0xa1e10e82a3025e) (w 0xe1411341af835e 0x5c400b802701ba 0x18ea013c2a3035e 0x1f34113861b0e4e))) (q (q (w 0x9c04c80dd0376 0xa8c0d78171002e 0x5c1134027843e 0x17c234409981ba) (w 0x5c404c856d0c36 0x89e3b486da8133 0x3c216fc4690d0d 0x74405d8565012a)) (q (w 0x6f436187cb08d2 0x1e54070822705be 0x61c0b880170132 0x9c26d821f0546) (w 0x1c82013c287035e 0x36c2bb829f114e 0x5ac0b3828303de 0x21c2a54099804e))))) (q (q (q (q (w 0x37c39386250baa 0xdb418683e9053e 0x13c422d40878f9a 0x8fc1a3813905ae) (w 0x112c263815310b2 0x21c26d84d10cfa 0x59c0b580990f9a 0x1b74020810d0506)) (q (w 0x106013825302e2 0x9b413786dd0219 0x10610f80270082 0x18ba043c1b71149) (w 0x111c30b85230932 0x119406b85688133 0x1ffc1c683970132 0x26602080dd0f2a))) (q (q (w 0x19f42dd8889094d 0xc5a06dc4db09a6 0x189432a864b0322 0xd4404686b10bca) (w 0x1ffc1cb852906da 0x26439a83ff01b6 0x10412980dd0f2a 0x18ba04cc02704e2)) (q (w 0x185c3ea880f10da 0x2641478845043a 0x9c02081010206 0x1894209865081b7) (w 0x11842c786d30aae 0x2a42a540df8f9a 0x37c06b80d300be 0x90c12287eb0f1e)))) (q (q (q (w 0x1ffc043812b0412 0x874129836d061a 0x404081828f108a 0x1cd404c87cd004e) (w 0x1892043c04101b6 0x16ec2148557087a 0x21c26d84d30cfa 0x36c3e6873507fe)) (q (w 0x264147884504a6 0x9c02081010206 0x96012809c804f 0x17b2020c4b31011) (w 0x7f420e408786a2 0x34a04cc21b02e2 0x29c041809d88c2 0x17dc2a0851c8107))) (q (q (w 0x1c9c2fa830d062a 0x1b4c26887f106da 0xd4439c84610cba 0x173c2f685eb016a) (w 0x160a053c5630bf6 0x31401380a70132 0x17a40fa875a8133 0x17ea053c0c5004e)) (q (w 0x13243f84087810e 0x29406fc0d501b7 0xcc42a088a30bea 0xc3418a85f70a3a) (w 0x1ec4338836d0e4e 0x160c04385ed0bd6 0x3140138563014e 0x21b42fb40878132))))))) (q (q (q (q (q (q (w 0x17ac1a88763072e 0x9c2fd85630bda 0xfe2013c087018a 0x129c31940878406) (w 0x179405a86328133 0x31617d8360814f 0x54e049809501e5 0x14aa0c8c293004d)) (q (w 0x19420d7c623062a 0x20da0dec5e50272 0x7be10f86dd0ffa 0x1ffc1ce82b90e95) (w 0x7d610f84ef0396 0x194c0fec4110c8d 0xc9405a8616844f 0x91606b80d300be))) (q (q (w 0x82427781270545 0xa7e3e785d6850f 0x1d1216fc2030491 0x216411e43178192) (w 0x151405485d68663 0x20221f8c0d510aa 0x14da0eec4ef03ba 0x19942a644138822)) (q (w 0x1a240ba443d8e2e 0x11760a7820c88b7 0x18ba23ac0c90e75 0x1bdc2a544998dfa) (w 0xaa24dc54d0aa2 0x5b443a402b8266 0x12ce0b88658894f 0x137a063c0bb018d)))) (q (q (q (w 0xdec18d437986f2 0xdee08487f28637 0xdea26cc6dd0e5d 0xc54183437b8366) (w 0x13a615c87e289bf 0x213222ec74108b9 0x4e422d44fd82ca 0x9bc13687b48a07)) (q (w 0x14460e880f08a1f 0x14fe0a587410f81 0x19da2a1c35106d5 0x6021c8c391071e) (w 0x40c44b45598282 0xa0c0ce82a28207 0x157e12f88828abb 0x35a2b5c7e702fd))) (q (q (w 0x1ab43f8456d80ae 0x2ae05583530e4e 0x2094104817b0491 0x15ee089880682f7) (w 0x20721dec0610779 0x10c071458381de 0x9ec075458b80e2 0x50c075459f849a)) (q (w 0x4dc3c840eb8b3e 0x3ba2cfc2510496 0x169e126824b03a2 0xe421e6c3cd0bd9) (w 0xa641ef825704aa 0x197424a8465088e 0x95e25687d084ab 0x20ba19bc337019d))))) (q (q (q (q (w 0x69c2bd439180c2 0x69c089817e895b 0x169e37085a68af7 0xb520f8c1f10ef1) (w 0x159a014c3990052 0xd8216ac5710fe2 0xe0c1f245af89ea 0x157c2ea43818702)) (q (w 0x160a2afc5670a96 0xfda07fc0f301fe 0xfde20e81310e0a 0x160e15680150f0d) (w 0x18ca12bc2570fe1 0x16d632886250fe2 0x18b2037c06f0b6d 0x16d41a284998932))) (q (q (w 0x11522e0c5bb0da6 0x5641be84c10246 0xcbc195875103ce 0x187a0acc2970852) (w 0x4e432e862d0e72 0xcae14c86ef092a 0x16fa03bc07702b1 0x13a406241598f42)) (q (w 0x185c4358520818b 0x191222ac5670c3e 0x185a260c5c7082a 0x2d412b45c790fe) (w 0xb7442c85b084af 0x17dc18983708c0b 0xee42004327864e 0x48c2c98639065e)))) (q (q (q (w 0x1d3c37e88890856 0x8e20f3c25b03ce 0x79c2fb86fd076a 0x1fc416e8343064e) (w 0x138426384db093a 0xdac26985bb09a2 0x17b412d849883cf 0x8e418986cc8473)) (q (w 0x19942b842398c5e 0xdac26d867d03ce 0x96c02c41e78472 0x18b42f685230272) (w 0xc9e09c86048473 0x16c402c80b50a25 0x16609c82dd04b6 0x158c34284c90e61))) (q (q (w 0xcaa02cc2dd00b2 0x149c05a825b031a 0x1e5402c85710bea 0x10542df40598472) (w 0xcae35d86fe8473 0xcbe15b82b906c1 0x4e43fa83730749 0xdc6270848705ba)) (q (w 0xdf41b8860b01f1 0x125424b85bb0852 0xdc612d83ed0ea2 0x17ac290818d08a9) (w 0x13c3d4405980b2 0x1e5c1b9c751092e 0xbfc1f4818702b2 0x31425484f506c2)))))) (q (q (q (q (q (w 0x1f14027849686fb 0x4bc0d081cd0ea2 0xd8417f83e9030e 0xe041e984a909ea) (w 0xd2c02c81c1018a 0x36c2bc405986fa 0x158c2fa851d016a 0x1661a580590bd6)) (q (w 0x134c24e85bb0dd1 0x96c18a836d09b6 0x36e30b85ed0a46 0x1661a580c500b2) (w 0xbfc1f4818706e5 0x12a427a836105f6 0x7041b8884e86e7 0x6e40d681b3039a))) (q (q (w 0xbec17f83e9030e 0xdcc25484f506c2 0xdc602c83d70696 0x6b40e08139110d) (w 0xbec17f83e9030e 0x185c25484f506c2 0x96c1b885690c5a 0xecc0f5437180b2)) (q (w 0xc3c18881ad07d2 0xdb41b581c1061a 0x19f426885050e72 0x2d43f884cd098e) (w 0x17ac2f385630bea 0xd2c1b885ef0bda 0x134a02cc05907da 0x1a8c1b68187091a)))) (q (q (q (w 0x96c2b38513062a 0x112c35d83f883d7 0x10ac1b0850d066a 0xdc61a583b305fe) (w 0x125424b84870655 0xfa40c387510657 0x3140f580b506e2 0x7ea0f5c25b0696)) (q (w 0xcd41fc813109d6 0xa9c1de836105ce 0x1f121b9c1cd035a 0xfac1f483970786) (w 0x1074105874e86fb 0xd8426d8335093a 0xdf418682fb06da 0xd2c3d481cd0fd2))) (q (q (w 0x197439c438183d6 0x6b43a881c1092a 0x17f407c43a5830e 0x6b41d281c10c32) (w 0x1d3a07cc3d7030e 0x70c105823d0d1a 0xd8419a83f9083a 0xdc407c83e905f6)) (q (w 0xfb40f58381016a 0x15e207cc25b00b2 0x7020f5c3150cde 0x10542dc8373004e) (w 0x17c41a581eb0a3a 0x2d402c85f30bd6 0x36a07cc0f90ac6 0x31607c834b018a))))) (q (q (q (q (w 0x36e0dc81b303c1 0x15020d9c2fb09e5 0x82c424874f01b2 0xd8419a84f5083a) (w 0x16fc0e680db0366 0x17b431580c5082a 0x16602c834b01f2 0x6c434387290549)) (q (w 0x3660c887a8818b 0x13d41b080c50365 0x70206dc0590952 0x61c0dd81ab08aa) (w 0x17c28140f98366 0x6ec0d585270382 0x3e40f581b3030e 0x13d41b080b50696))) (q (q (w 0x36e02c80db0952 0x8a41be80dd09d1 0x6cc1b08335083a 0x36c02c8365018a) (w 0xbd444a81b2818b 0xe5c2ae884e81b7 0x87c0e687ff0382 0x3e630e87a30322)) (q (w 0x64410f86cb0381 0x37429284150a32 0x2d41a581eb019a 0x1641b280c501f2) (w 0xa841528822818b 0x6cc1d481b70362 0xe5c0f040f985fe 0x7343ff81c10aba)))) (q (q (q (w 0x18ac11c8191043e 0x1661b28059018a 0x3160d984a90b5d 0x19f439c81c1035a) (w 0x7ac29685b5099a 0x18942bb8633016a 0xe5c3b141b78696 0xc34118859d0377)) (q (w 0x1ce432e84d106da 0x17340e683730382 0x6dc1cf864b082a 0xf5c1a581eb0a5a) (w 0x15dc05a86250c86 0x1a2a02cc0590c66 0xfe439a841d00fe 0x16b421441b7866a))) (q (q (w 0x7ac29241e1847a 0x1dc11e42a181ba 0x134c22585c1047e 0x1c9c34d872709b6) (w 0xc3c18882a880ef 0x118433242a5865a 0xcb62b982a9809e 0x15c405a832b00ed)) (q (w 0xfb42c8864d0bea 0xcae03f84ce80ef 0xdc61da841b0fe1 0xaa62f582a90acd) (w 0x1de03b876d0659 0x8fc05a87270ae5 0x112c34f83ad026e 0x143428582ff05ea)))))))) (q (q (q (q (q (q (q (w 0xffc19a842906c2 0xd2c02c82a900ee 0xcb61c2870680ef 0x1de02c832f00ee) (w 0xd2c1ff882d0851 0xcbc03b85f7065a 0x12fa03bc0590552 0xccc1b082c505d2)) (q (w 0x79c27a825706e2 0xfb41a584a90bea 0x17dc18985f30bce 0x54a0f3c563016a) (w 0xcce0e08257829a 0xbd401383ad0752 0xcb419a836105fe 0x17cc20a85b903ce))) (q (q (w 0xaa403b825b04ba 0x223a03bc059065e 0x97623081e78912 0x142c290869f0639) (w 0x188416c842501ba 0xdc63f085728553 0x2d40f587f10a4d 0x131c2dd842506e2)) (q (w 0x14a41b684d109a6 0xaa61ff82a901ba 0xcb21b9c05f0381 0x14a42e342a98552) (w 0x19ea1bec56701ba 0x87c43b82870aba 0xe0606687a9050f 0xa840f584150a31)))) (q (q (q (w 0x33414380dd016a 0xfcc1be83810696 0xbfc17a82a90752 0xcbc19681b70586) (w 0x16411b834b06ca 0x1a7203bc077070a 0xcbc189832d07fe 0x185c1a585ed04b6)) (q (w 0x6de02c80770c5e 0x148c26d805708d1 0xd2c06e836d0ad2 0x18bc30b831306ca) (w 0x1de0db805900ee 0x15dc18980b50e79 0x16432a86330696 0x1c4a02cc0770c4a))) (q (q (w 0x9642d8407785ba 0x1fe03f83fc836f 0xadc2d042878f0e 0x159c18985728543) (w 0x1b0419586908553 0x16602c82370657 0x136c22585150661 0xacc15a8360846f)) (q (w 0xace15683f50806 0x1ad41aa405980b2 0x1a0a15ac64d0ae6 0x4d62b985c9026a) (w 0x9340e7813d03f5 0xcc606480cd115a 0x1d21aac2dd0e6d 0xd0c3f8802f00a6))))) (q (q (q (q (w 0x134425a84c7060e 0x14e16e831506da 0x2ec05c80ef0b09 0xc1c152836a80eb) (w 0x1b4c25c84d10686 0xa9623084650cba 0xb9401e80b901dd 0x1cdc02942e5906a)) (q (w 0xd840d981ad0a36 0x17542ef85d105ba 0x30402c834b0afe 0x14e25484f506ca) (w 0x4c00780670f11 0x69c0d081ad0012 0x170c1b082bf0366 0x2625484f500a6))) (q (q (w 0x37c05782a50d1d 0x70416e8561064a 0xd2c2ea85df0bb2 0x4e004805907da) (w 0x2942cf88bb01cd 0x13043d4805f01be 0xfa43cb81870f32 0xafc2e1834b002e)) (q (w 0x4c1b082ff05f6 0x240e084a909ea 0x2625480130e1e 0x18ac20a870f0b7d) (w 0x16425480090bae 0x4e0d580c48013 0x14e0e0819100dd 0xd8415f848f0365)))) (q (q (q (w 0x13d402982710b86 0xd9402c80130952 0x2e407940098012 0xdc406840138176) (w 0x2e6063800e80a7 0x138432d838900ed 0xd2c39384d1096a 0x17842ea85df05ba)) (q (w 0x3ba03bc5dd0bca 0x20b421240c18292 0x31e097817e818b 0xfd2062c3b50189) (w 0x1e7406280d187fe 0xd2c3cc87ab0982 0x942152c0090952 0x25417280cb0182))) (q (q (w 0x74c45640c183a6 0xd940048077054a 0x754060407780b2 0x175c31583650472) (w 0x306254805900ee 0x3042d4886d0ad1 0x2403b86170c5e 0xbd436440098696)) (q (w 0x1c9c2e4407785fe 0xb041b040c18b7a 0xcd443e40cb857e 0xa9602c806e8473) (w 0x1e643ce886d0f51 0x4c419842bf8382 0x32c03b8361066a 0xdd409882348197)))))) (q (q (q (q (q (w 0x73c33542c1866a 0x17c411845b04ea 0xbec1f287a9072e 0xeb41e48187026e) (w 0xbfc17a81b30752 0x7043cc82c106c2 0x1bc1b280cb002e 0xcb2065c0590012)) (q (w 0x9d61978361066a 0xafe13a8077057d 0x1641a5806f0196 0xbd407c40cb8012) (w 0x13d41ba878a81f3 0xc5c07c8361066a 0xd2c06582a5057e 0x1072065c00906ca))) (q (q (w 0x36c1b08335010e 0x1640e681bb0bb6 0x5d2043c0cb0012 0x11fc199818f064a) (w 0xeb409b872709b6 0x9d417f82f50752 0x17542e780870bc2 0x32c00480590696)) (q (w 0xea4424850680b3 0xbd417f81b301b6 0x24c22e407780ee 0xeb41e488491072) (w 0xbfc17a80770752 0x2402c823906c2 0x33436540598196 0xea412b83ac80ef)))) (q (q (q (w 0x1dc13a82ff05ea 0x16410f81910382 0x2600483650196 0x1662a3820f0be9) (w 0x1de02b819b0975 0x1f02043c01701c5 0x9ec09e87d702d2 0x22d400b81310242)) (q (w 0x100c15288c301c6 0xa8419640cb8012 0x2420180cb07c6 0x12a405183f68197) (w 0x93a051c4030d82 0xe9c41181cf0192 0x1c2c0518793078e 0x9f435f85990806))) (q (q (w 0x8a427e84748147 0x1664360870b0146 0xd7413e843b0d7e 0xa9420180cb06be) (w 0xcac00440a38012 0x32c201887c8197 0x2615980090146 0x13fa051c84108d9)) (q (w 0xab41fa40cb872e 0x36e43485b6819b 0xce41fd807b0111 0x3e620281308113) (w 0x15a42b883270ac1 0x83c2a241218ace 0x73e2eb85d50bbe 0x2182010c0210239))))) (q (q (q (q (w 0x18c2107c0d30cca 0x9a4214422986a6 0x15c0cd86968473 0xcec19e84aa849f) (w 0x86c400841c84af 0xa8606780e284eb 0x172c0c8818f0bf1 0x24c24f42a590b6)) (q (w 0x816102817c8567 0x172c10d87b5027e 0x12407142bf90b6 0xbc41ee42c180e2) (w 0xc6426884ed06da 0x216c04885ca85cb 0xbd602f862285e3 0x1c0c1ed42ff8aea))) (q (q (w 0x84c10a80fb02ba 0x139c43884710416 0x18f424a84ed05ca 0x6442fc85970c22) (w 0x35a18bc85b0b96 0x14e418b865d05fe 0x1ed2178c57505e2 0x111432b840b02ae)) (q (w 0x84c10a8263083a 0x18f414d82990416 0x4dc41842ff8b2e 0x5d42aa85e3014a) (w 0x19b43c0868501aa 0x216c2e5863f0cba 0xc3c1a7836c862f 0x134417f84ab0633)))) (q (q (q (w 0x18c402f8317092a 0x6ec04885390c46 0x6442fc82f10ca6 0x216c2e586110c7a) (w 0xbfc19f42f18aea 0x18f415784ab098a 0x1d42d342af8c22 0x1d7408681a11136)) (q (w 0x1d4413485e30aaa 0xba416184090cae 0x107c20e8395055e 0xa6c14c820b04a6) (w 0x216c2e586130c7e 0xbc40e085750d2a 0x1b404880e080eb 0x1bd42ae816b07d2))) (q (q (w 0x1b2c0d581f70f6a 0x1d42fc821f0e6a 0xbc40e0885b0b96 0x1d6189862280db) (w 0x111c172881107b9 0x119432e8213042a 0xabe06b84bb0d2e 0x1194223807507bd)) (q (w 0x17e43ff838d01ae 0x1ed203ac85b0b96 0x70440287ed0206 0xb9642d85cb0322) (w 0x1edc17284d905c5 0x6440e086130126 0xb9642d85cb043e 0x1ecc03a80570c45))))))) (q (q (q (q (q (q (w 0xb940fb843f030e 0xf5c0c881c10aea 0x216c2e585f90e6a 0xb960fb873480eb) (w 0x10fc06581610f6a 0x70403a86530356 0x216c2e585f90322 0x3841c880ec85ff)) (q (w 0x46413f80910126 0x16ec139842884ff 0x8a4186836d09a6 0x15740b5855507d2) (w 0x10417f827f0f6a 0x10fc32b82530a1e 0x6ac10f83e30196 0x6440e080750ca6))) (q (q (w 0x216c2e586130bf2 0x3b41c880e68083 0x10414980910126 0x216c2e581190c26) (w 0xbac0c9806c80eb 0xdbc1b682c50676 0x12e426884df0612 0x35c29c84650cba)) (q (w 0x165c308863d0122 0x1924020885b0b96 0x8a4041406d8aea 0xb0c0d980cf0aaa) (w 0x102c0fc840d0cae 0x107c20e839503ee 0xcc01e85e30aea 0x18fc04980ed0292)))) (q (q (q (w 0x216c2e581190c26 0x24c076408380ea 0x1d404187b5027e 0x216c2e581130232) (w 0x7c15940758c26 0x172c03a8183100e 0x26c1b7407590b6 0x1dc22984d100d6)) (q (w 0x188c232865d0336 0x18406b852b035e 0xe82035c04100a2 0x95203bc65f0712) (w 0xdb403b82570b46 0x197427184b909a2 0xc4c19d846108ca 0xc141c3871c80ef))) (q (q (w 0x139427086a509da 0x12ac1db82db0746 0x35c069805d0e3e 0xcec19e831300ee) (w 0x165c308863d0c46 0x4dc32986490082 0xeec32b407783be 0x72411d825304b6)) (q (w 0x35c02e80030906 0x136c056867d0896 0x188c189836f0cf2 0x193c3da81df00ee) (w 0x5240a6813f0bc6 0x201c0898181026e 0x1ac01685970c22 0x10404a8093093e))))) (q (q (q (q (w 0x172c2ba80910a72 0xe03a865310b6 0xaca035c6d50f59 0x216c2e58075812a) (w 0x1144039802480ef 0x5741c780fb0882 0xf7c0f2821500ba 0xa6c06b856d07ba)) (q (w 0x19f422c84470532 0xdbc26d84d5093a 0x1072012c3130cf2 0x155402180cf03f2) (w 0x34c12980c3014a 0x127433e87b50532 0x14ac27b834b033e 0x4bc02b83df06ce))) (q (q (w 0xcf420f82af071a 0x18f418980250676 0xc0c385970c22 0xb431180410aea) (w 0x172c03b80910a72 0x1b2012c64910b6 0x6bc3da805703be 0x6b40d081a70a56)) (q (w 0xc31180250ca6 0x9ec16f40038aea 0x88c10d87b5027e 0x9642d85cb0006) (w 0xa4c036c06101cd 0x172c00182250082 0x6bc3fc407390b6 0x6840cf829b0ca6)))) (q (q (q (w 0x86c3da820b030e 0x216c2e580030446 0x1cc0c040838082 0x88c10d87b5027e) (w 0x20c42d85cb0006 0x10cc2ba407380ee 0x125432e820500a2 0x59c14582970aaa)) (q (w 0x942f1807304a6 0x1ed41058077027e 0x172c00182230436 0x6ba012c04110b6) (w 0x67c15f406980d2 0x86c3da80690a56 0x216c2e580030446 0xdb41a8863080d3))) (q (q (w 0x1a603480250cae 0x61c2f182530401 0x127414d874f052e 0x104105806909b6) (w 0x1ed409f80250cae 0x172c00182230436 0x894149806d10b6 0x10442d85cb0006)) (q (w 0x12ec2ba400380ee 0x223406b40258082 0x14ac2ba805500d3 0x61c09b80030b66) (w 0x172c13a87b480db 0x1122039c15f10b6 0x199c18981750716 0xc2d9862300be)))))) (q (q (q (w 0x61c09b86490aea 0x1b403981b90ca6 0x1ce184862280db 0x172c31f827509f9) (w 0xc34039407790b6 0xe2c0dd807707d2 0x5d415286530c92 0x1a0c23286b90972)) (q (w 0x16cc42d85cb01ae 0x1b603681370006 0x15d400182f50b65 0x1b62ba806d00e7) (w 0x43c2ba80730d05 0x4dc00185b300da 0xcf419d82f080db 0x1daa03bc0030b66))) (q (w 0x18c2041c09f03d2 0x1974268836b069a 0x26e2ba807301ae 0x3ec34b815b00d1) (w 0x27e10982150ed6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16241778802),(4,1990877),(7,1026919682631073931),(9,1022419930287661190),(11,1425561),(13,517249969260297448407461202620828797698114),(16,100066833784975),(18,1089933785744932878),(19,12281446447),(20,596751179678757247348733452433),(21,128103306305670),(29,129207784038539),(32,16241279040),(39,126039482375444899868139551),(41,4868357698597887701208413956857886),(44,4746559263381078040980319530901518),(52,216198623455862798),(53,1292595220764508174),(54,16241746034),(55,12483739706),(57,16241278991),(58,133053189013618),(59,1089933787959525401),(60,15532527832722422530067),(62,10470252682),(63,16309305491),(65,549942829952547886471741591923191592534041),(67,12886327452),(68,604188189753726393217944092824),(70,16912195614),(71,9298239962829606625341),(76,1288168044376326158),(77,133048558092373),(78,27917541402),(79,8194341087530279636579672586919950),(80,1139543211641249949),(81,842269349196906635),(83,1135009369000501275),(85,4169446095851568455709),(91,57491443542417847953778846112267059206),(92,8412557569709195894923),(94,10470252679),(96,1585399022444314678),(98,4612208498113751253071),(99,1049434931854647462),(101,16174817449),(102,16376553667),(104,16309305461),(108,12952395806),(109,6863008529720864538671),(111,32342160285471891861487630),(114,1058470169796780186),(117,76472970648196653763477643),(119,873792345753075846),(120,873796743799586950),(121,124804368777350),(124,16309199017),(126,873791246241448070),(127,76171182131329593450250374),(129,8929061902373466005673),(134,8412544060560386654376),(138,792729753027223687),(141,95668787273862),(142,100066833784966),(143,12215091228),(144,70729023338863350105104414),(152,1999017),(154,39880572287577921366025729888571703310),(157,2150183021712667094620374800023562),(168,837765199746654346),(169,15235211402),(170,1053944578930204810),(172,1491034),(185,12483518599),(189,4624854911611423452702424729747624),(200,12953509935),(203,16980041909),(215,133050571571281),(219,227808473021317092718367973402),(221,16174735529),(222,9298212957725321977899),(223,1080969475564880016),(224,1425454),(230,16308953269),(231,70729023338863349970755598),(234,133605830877331),(236,837769598330101906),(237,12885844032),(238,73146875104243433854058664),(240,7708093149182888012823166202634266),(241,555396320233986056471557229193251877568522),(243,126039482375444899532595231),(245,414374598507970577),(246,16376553653),(247,8892199941072705929384),(248,139102986346675),(250,623994928667224796539515158696),(253,1026919683100868776),(254,16107069552),(255,2914842299064660647967),(262,7158165463545855164550),(263,1288131758479073311),(267,355821206282387470),(275,16242311280),(277,3948013102772724670478),(278,1080962878159519856),(280,76170001260458759630487658),(282,9002875899166355423384),(283,106696706686559472394403899),(284,14020088509750529499165),(290,157242645405727),(295,4169319980767075622929),(299,15052993573043099418649),(302,86749393237969451354644511),(304,9298113879087303286963),(305,123617277192009961460531234),(306,16174620825),(307,15053106169082238533698),(323,133605830901942),(324,1982542),(335,102265051127866),(336,66498004475290311619412108),(338,1089933789570146351),(339,1085496716571312273),(340,16106790942),(346,4868357707967505615158149646622734),(349,12349481129),(352,515041091276092816812334497928),(355,1468229558448218118),(356,13087326310),(359,942110),(362,12766200791903456444442),(364,1080992561818869838),(368,309519165923802810023793877039),(369,7158165463547868733606),(370,106115557154997),(371,13691871370),(375,138554169442397),(379,129207784546474),(382,15906709713),(384,8154384215269987958920),(389,1058470169930997930),(396,193520154042445),(397,307042076882487431396084695084),(398,1585335795895197713),(399,8597209675625615868073),(401,1657386792259280944),(402,102258474082319),(406,16376529096),(411,74054823978158554413744268),(426,3948017612972643049489),(435,508963938672173104),(441,95662813470735),(443,1982691),(444,31738066224962816010682402),(445,1085484071449370769),(450,229),(457,1621353597059530792),(462,131957033337000),(471,1090000867967975594),(478,1058442681200550027),(479,1094502268035072179),(486,105563586011200),(488,1080994218401956012),(490,1135039063399170220),(492,562982392370028573),(496,139104395558942),(504,1288131758478581774),(519,9298262511619103187123),(521,10201489432),(528,1026919682966642856),(531,1049464069583937707),(536,139104530301148),(537,1288061931101593614),(540,14351864145614343323654),(542,157240632238111),(543,106115490046128),(545,15089733908562725388294),(546,15089887040847405711394),(547,3481969),(550,1589814654229069838),(551,193530959200336),(555,3449113),(559,3023135),(563,3514655),(564,29058392078),(565,14499591248083033849922),(567,3187015),(568,14942313105852063088706),(569,3350845),(571,8892357580805304238225),(572,1445681871819456526),(573,1134992872366907451),(575,3547439),(576,1085496714558021771),(578,14315123807345938333762),(580,3416379),(584,80273610948638),(585,80273610948710),(589,109416420453971355838570524),(590,3547457),(592,1441220604597829661),(593,1080944184179867760),(594,1058448728514674830),(595,138554573168781),(596,1917155),(598,1085468127255666827),(599,252561531298705554139634548742),(600,1139544860908855483),(601,1080969473349263407),(602,3383631),(603,11585118278274758623261),(604,3481935),(605,292764765326139406),(607,35365286459720864111280180),(608,15704965226),(609,1058444880022667402),(611,3383643),(613,3514715),(619,869297544769175725),(625,3416427),(627,1441214007528063023),(631,828762948696916136),(632,129206173802669),(636,1135039612953428137),(637,16309305557),(638,1067478468093370536),(640,2951834876848101343246),(644,4612172457219889520669),(648,7158178974346951868550),(651,8670987639222433071242),(655,34155512067359745776017425),(660,16107307089),(671,76171182131326297667141807),(672,1085496716772614289),(673,193522435842136),(676,292766964886265882),(684,1058442681200779406),(685,911224822890965294150505324558),(686,869295894897729693),(687,11585393033590585540658),(693,8633913992795529773222),(694,157235464626193),(700,1288072926217846801),(701,1085468127255675049),(702,819735405792378934),(704,837749804301860922),(705,133603750527158),(707,80273610948686),(709,515041091275998237371667669128),(711,1292634256514449468),(714,958521),(716,9335079443521531822237),(722,157240564899854),(723,58639839069354977142194310),(725,1094477525197996179),(730,12766281934764289785882),(733,3416445),(738,1491059),(795,98967590600806),(814,3383583),(816,21542199322),(817,15839617219),(818,157236270161951),(820,1990885),(822,3383599),(825,396360199998488593),(826,131951059845201),(830,3547423),(833,211692274780987406),(834,1288079525166702606),(839,157235464757279),(841,1139543212648317130),(843,292766964349394958),(848,4169378535259148582959),(849,4612095889978306289712),(851,3121473),(854,2892123),(859,869295345141883022),(860,3481903),(862,16980418780),(864,16980533432),(865,869297544769192109),(872,2892111),(873,3416411),(875,2951834874649078087694),(876,102265051201563),(878,1876152),(879,1135039063399211180),(881,100061598310439),(882,129758144512204),(883,1094477526070542490),(886,8633913992245169733770),(888,129207784136843),(890,103915594293390),(895,15385679030048141312060),(896,9298249016216135565512),(900,869297544030929050),(901,16376209577),(902,101167352135815),(903,133605830910135),(908,4169432585602442207279),(910,1657386792527921231),(913,193521630511183),(915,193521630543951),(918,1094475876803166380),(920,12765561280205473407007),(923,414374601393692689),(925,1139516821147566234),(926,50582903840794),(927,1058449279075721355),(928,1135039063264878779),(931,1094477526137757862),(932,175934276116540),(934,76473302905787504613982402),(935,1441220604597854264),(936,1441220604597854256),(937,12886401180),(938,1139539913106481325),(943,842273747780214938),(944,1441187618846318617),(945,15570755753),(946,15570706601),(949,122105197422654854925770786),(952,175934544551984),(953,1080994218401956011),(954,1058449279075868826),(955,1085463729074946190),(957,129207784259722),(958,396360752975921166),(960,1288079523287638030),(961,9298023808193931911324),(962,106664641511558),(966,1085473625619234989),(967,76171182131347188388020378),(969,16980533474),(970,9664061455),(971,12886392896),(972,1491022),(974,16107618416),(975,508955141706694670),(978,1085496717980573866),(980,1490974),(981,16912924796),(982,1504264403250921486),(983,13577668391508340703279),(986,1089970077414260850),(988,564559297937638673671957897362),(990,27808651518889292021841934),(991,8412526042313250930856),(993,7158183480145401471149),(994,98967590600734),(995,102816283992218),(996,101716571013289),(1000,12322906976431257542726),(1001,12322906976431257542670),(1002,16912711773),(1004,9335151511563211866284),(1005,833262699832221838),(1006,1058470169796796554),(1013,16443531443),(1014,1139516821147680944),(1015,1982494),(1016,12765628834750780792858),(1018,11585037196439035723823),(1019,12214992912),(1021,4969668254878357577485840382410781),(1023,15570837687),(1026,1139516820946280621),(1027,96768768655499),(1029,128104850071694),(1030,7158183480145334190214),(1033,138548129792081),(1034,14027415690),(1036,1925349),(1038,9298240006267967209642),(1041,124806650757288),(1043,869297544769167533),(1044,869298094524981417),(1045,914334090999971996),(1048,68915671624569631903293594),(1049,68915893003520062491336849),(1050,1094478076094898346),(1053,18777373889419200718953653516160606242),(1055,14027399352),(1057,9298240006267967250602),(1059,132504104657065),(1060,124806986391724),(1062,1026919682631098536),(1064,139104530268344),(1065,85765866643483),(1066,1288115259294605326),(1067,16242262122),(1068,85768014356507),(1069,1982519),(1070,819754099772031079),(1078,508957340729729055),(1079,13087752347),(1080,1441214007528095791),(1081,2398346975798534291481),(1083,106115154460838),(1085,292764765259030545),(1087,562999986569568287),(1090,139104530170044),(1092,1711436585662898236),(1096,97025262704693799339647007),(1097,1085497266528444561),(1098,129206173704365),(1101,828762948562706567),(1102,68915671624569631903293579),(1104,1085481872895901865),(1105,130304678666394),(1106,132505111232681),(1111,9298262516566905512115),(1112,132505111175313),(1113,842269349196734606),(1118,1089951383434608743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1964386,get4 s1964386 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1964386 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x27c0128083052d 0x16cc02085970c7a 0x172c04885390006 0x1254231845710b6) (w 0x15d403980d70cba 0x11c41888622804b 0xdac176809b004a 0x1344308863d06de)) (q (w 0x15d403980d70cba 0x195c1338428804b 0xffc17482c30812 0x10742228471072a) (w 0x84c04f8295083e 0x18f4309863f0416 0x11842dd85970c22 0xcec19e807301ae))) (q (q (w 0x194c02081890316 0x14e40128077054a 0x15d442d85cb0122 0x188a041c0030b66) (w 0xd3c318409b861e 0x1974268809b06da 0x26e2ba807301ae 0x1ed41e5804502dd)) (q (w 0x111413181df0cae 0xa5c129809b04ae 0x62432981bb0106 0x1dc0c382a50316) (w 0x35c32e8495004a 0x1d4048853900e6 0x172c2cb86110c7a 0xc2d9804110b6)))) (q (q (q (w 0xdba012c57500da 0x24429c8077035e 0x1040c6885b0b96 0x15406b865d09a2) (w 0xc2d980250a56 0x4941bc40038aea 0x10641583ae804b 0x10d2022c06301cd)) (q (w 0x156205841d03e6 0x1b621e820f0bad 0x1b92039c85d0c6d 0x1f0a03ac3a905e6) (w 0x44c17140778342 0x50418540838446 0x27e10e88288137 0x209c04f817b0545))) (q (q (w 0x44c4038066815b 0x9b405640c38d6e 0xa7c0e740ad8216 0x15a4055857081db) (w 0x14f42b385610ae6 0x17c0ff84ba8157 0x139c02f847881f7 0x840bf410b831e)) (q (w 0x4b421040218302 0x4b641a8226824b 0x8b20adc6e7044d 0x15220bac21b0446) (w 0x9442b98253014a 0x4f4101820b0492 0x5d610f85f702ea 0x24e04980950945))))) (q (q (q (q (w 0x5ee0ba8747044d 0x24c0a4803702b5 0x24c0a4818082b7 0x294330415b82b6) (w 0x56c0c382510532 0x15cc049814904a6 0x4b42fb817b040e 0x89a049c0930292)) (q (w 0x209c20e822d080e 0x5d40bd81130126 0x153439885448127 0x864056412d8a7a) (w 0x56e2088002815b 0x12920bac2110975 0x49e0a58181024e 0x7ec08980c7083d))) (q (q (w 0x93c29240c78dba 0x5ee0ad82890be6 0x31c0c0c1910381 0x40409782a30486) (w 0x31e3ff82030396 0x19401b873b03e9 0x209c3c6815f1066 0x74c06381fb09ae)) (q (w 0x80c36e801f0396 0x31e0bd87ee80cb 0x9820afc5a704a6 0x5ee20f839d0572) (w 0x15ec0bf81a103f5 0x22f416441898396 0x3c60e880f103a6 0x3c20c5c84703dd)))) (q (q (q (w 0x32407140f1812a 0x10840b4824d086e 0x1fb2064c27b0582 0x3260e580c91066) (w 0x18ba0c6c6df00e9 0x1a9c4444193856a 0x90c15141ad8532 0x6220d7c7b902fa)) (q (w 0x62c3a941898292 0xe5c0fd8143113a 0x1b740c481cb083e 0x62610380f10406) (w 0x62e4578337081d 0x59c0fd81a5018d 0x6240e9809304a6 0x80c00886dd035e))) (q (q (w 0x5240be81d10396 0x1fba063c20701e2 0xd2c14483130e7a 0x7ec0bd8169086e) (w 0x31c40680a50576 0x1410381cb02fa 0x24c10186dd0022 0x6240e980f10292)) (q (w 0x194030815e818f 0x4400280c7006e 0x74c0c4809301e2 0x5c04540618382) (w 0x107c1cd8599019e 0xcc3ec84090dba 0x2ec075824d0202 0x19636e80110e7e)))))) (q (q (q (q (q (w 0x18ac2b7822b0a9d 0x21a049c15b10ae 0xf3c0fd812f0fda 0x1840b886dd0396) (w 0x24a063c203083e 0x1c40a4c2890f2a 0x5b4169803702bf 0xf44161824d02d2)) (q (w 0x102400880c70ee6 0x19420f82fd083a 0x1b7403081710396 0x74c0e880f10312) (w 0xc7c0fd40c78406 0x10dc0638755078a 0x1074204841f0022 0x80c07886dd0396))) (q (q (w 0x1060a78040818f 0x107c097813302bd 0x193406f862e82bf 0x15ca0bec3670ae6) (w 0x5f60be805f06ce 0x72c0fd802b0191 0x64410181bf0122 0xbec0af81fb02de)) (q (w 0x93401b803106c6 0x10420f8409000a 0x31c36e841d085a 0x624030817100ca) (w 0x3c40e881cb0406 0xc040a440c983a6 0x4bc1cd81330586 0x32401c824701d6)))) (q (q (q (w 0x1024063842d0082 0x74c032841d083e 0x3c400881cb03a2 0x1840b882030dba) (w 0x62c20e40398312 0x104019824c8083 0x80c01c80f10176 0x5c409782a3010e)) (q (w 0xce101841f00c2 0x64423284470f5d 0x188431280d305b2 0xa8c07140658ace) (w 0x1f54032817d030e 0xe34048824d014a 0x102043c41f0286 0x7ec04380bb008e))) (q (q (w 0x62407881cb0066 0xe403082030dba 0xf5415e87008067 0xebc0bd81010736) (w 0xcc0a7824d007e 0x3c40e98039083e 0xce0c482030dba 0xf6c2fb808f0531)) (q (w 0x119432e8447092a 0x15bc02f80928073 0xddc1d5828902b6 0x6041484041885e) (w 0x1074020817b0202 0xcc12181cb02e2 0x6240e9820300c2 0x159c38c85628083))))) (q (q (q (q (w 0xa22023c08d0ae6 0x21c42f9408790da 0x1a3c32e815b092a 0x185c1a88086811f) (w 0x11c113808f0c4a 0x9c413e841f071a 0x18401982530082 0xce0e982030312)) (q (w 0x15dc2b4818f0359 0x9a4020c5730ac6 0x11e2b1853d0aee 0x158c2bb808d00a5) (w 0x1e3a029c5730ace 0x432030c14f0de2 0x1b7408d80ad0226 0x4ac3b14087843e))) (q (q (w 0x21dc361870d010e 0x552043c21f0066 0x201c0bf82e30cc6 0x23e0d18113043a) (w 0x24e3df829d0219 0x87408180cd05c5 0xa0404981a30226 0x24e1c18285085e)) (q (w 0xdb431283130ca9 0xffc3ea8429015b 0xc3422740bb883a 0x16ec05d816b07d2) (w 0x157432e84d108c2 0x10fc10f880504a6 0x10cc2bb40bb833a 0xaa2063c5e50aae)))) (q (q (q (w 0x15a2064c30d07d2 0xdb43fd815b046e 0x404219856f0192 0x5ac129855d033a) (w 0x3261ad86f500a2 0x3242b087810bad 0x157437a8051018e 0x215429e40c7900a)) (q (w 0x1bd402880c70a8a 0x21c10f843f0aba 0xd5205dc0bb033a 0x7340ad40c786a2) (w 0x15bc43f862a8193 0x3242ee864b0cea 0x21c0d581a9032e 0x32417282a28193))) (q (q (w 0x37406140c98432 0x23c049828f1136 0x1b74086809f0346 0x32405d8087043e) (w 0x17c0c940878302 0x188432a85530ae6 0x24e0cf81c0811f 0x27e3df81130ad5)) (q (w 0xd1c096825f0c65 0x118424486d3047a 0x1c3a05dc85310aa 0xcc10440c381e6) (w 0x33608b82230193 0x4ea075c38309f9 0xae401440e981d2 0x9dc41140298642))))))) (q (q (q (q (q (q (w 0x1ac06b40f184f6 0x3c6078843480d7 0x14402f85590381 0x130c40c800e81e7) (w 0x40e23484f6801f 0x14942a7835b03d5 0x43632586d90ade 0x119c2ff868f0ac9)) (q (w 0x174c30687f50916 0x46e0e084ef0386 0x4b6043801701cd 0x10143d2811b08ee) (w 0x58412981090fd6 0x7740b5816707d2 0x107408084ef020e 0xce08084ef0066))) (q (q (w 0x5600a847700cd 0x12a4083c20707f9 0x83415583ad0237 0x46420e8405002a) (w 0x54240811a802b 0x5843bb817f0212 0x59c0b5803307d2 0x4e417781e0802b)) (q (w 0x12242dd823f037a 0x1582019c0d508c2 0x12a40194109839e 0x42423d812110a6) (w 0xce0e080270faa 0x9c14b820b0d81 0x10dc1d9849a8233 0x125408c825304b2)))) (q (q (q (w 0x2154230865d09c6 0x466013800901da 0x4e416e8353036d 0x15c429e856110b2) (w 0xca08dc5670ad2 0x704013811b0232 0x46612988848067 0x8f40e184a907f9)) (q (w 0x16208cc0090232 0x1662f685eb079a 0x46e2da84a903c1 0x16408c87d508f6) (w 0x118424486d30b76 0x2ac076885310aa 0x16ec08d40ab810e 0x215423084890da6))) (q (q (w 0x3b6084847b10a6 0x97c0e284bf0851 0x16fc187833b07b2 0x180430b85350a9a) (w 0x37c2a541198596 0x4640f3825f0aa2 0x13442da836d06d6 0x118432e86d30b76)) (q (w 0xfb402c8855010e 0x3b408488530faa 0x224c28940598faa 0xc3418a83b30382) (w 0x97c3de85090242 0x14f42b0885905ba 0x159c2b485710aee 0xf8202cc7d500b2))))) (q (q (q (q (w 0x1c9c2b984310796 0x158c3a4885081bf 0x158438e84b1071a 0x94c1f082370ae6) (w 0x10c444283b302d6 0x111c26d849d0806 0xd4c2b380df09aa 0x8e206fc5690a7a)) (q (w 0x12742dd84a10b2a 0x222076c4db09a6 0x15041bd84a9080a 0xc540dd85130f8a) (w 0x1c9c1b68573061a 0x21c2b181cd01da 0x15dc1a985670aca 0x15a429e800901be))) (q (q (w 0xec09340898f52 0x3b60f881fa81bf 0x1f2206fc0df0fb9 0xeb2084c3e7074e) (w 0x12040d083e9102a 0x1d4208cc3c30282 0x1a1208dc25b1122 0x1f72090c25b04ba)) (q (w 0xf54372412780c2 0xfa421383e48273 0x1d617b83c100ea 0x29e2bb80a70b69) (w 0x2240e0805f0065 0x12413c80ce8277 0x58c2d2824c8293 0x1694067414f84f2)))) (q (q (q (w 0x7020a7c279029e 0x1a8c29141559166 0x56e28d851d0a5a 0x159c30b80b50ba9) (w 0x185c08d85d482bf 0x36c01c885482f7 0x33c2598795008e 0x1bc401d858b0116)) (q (w 0xa8c3bd800d00c2 0x5ac0b480eb02da 0x20fc16986e50766 0xe34080839d056e) (w 0xff201cc1c1002e 0x38c151828f0486 0x3c097881d002e 0x13ec1fa84170072))) (q (q (w 0x111c2ad403b8012 0x1c9c26884d5096a 0x36e09a8799008f 0x12e02584a70dc9) (w 0x3ae028879500e2 0x5e406a83410dc5 0x1c7427b847f0cfa 0x1ac16b83a90766)) (q (w 0x4d406d808d0f32 0x4cc097803b01d6 0x20740c6800f026e 0x13ec00481c10072) (w 0xe61fa8417071a 0xea41d981030e39 0x2343ce806b05ae 0xec023879c8077)))))) (q (q (q (q (q (w 0x504010403b8f32 0x109c4214047801e 0x178409085f680d7 0xea06dc6550c5e) (w 0x1ac023880b00a2 0xe640c838d0072 0x1ae18182f90751 0x11a075c1251085)) (q (w 0x40e40c80eb0fb6 0x107a092c051083e 0x1e72075c81901d6 0xe1c22641338626) (w 0x33c3ea810d06da 0x3fc04580bf00c6 0x4cc09c806b00fe 0x8bc01d828d0f32))) (q (q (w 0x53420f81030466 0x3ac0238101103a 0x240938583024a 0x42c046403b89f6) (w 0x1e643cb879d0d42 0x207409b820b045e 0xec0e0841f0202 0x1eb4368872680c7)) (q (w 0x17c3cc40eb8f32 0x1f5404480eb0207 0x3ae04580cf0f3a 0x13ec004800702e6) (w 0x3fa003c1c1002e 0x145c16b800700fe 0x5840a381630b06 0x3aa003c00f028a)))) (q (q (q (w 0x1bc416b803502d6 0x1dec1d883ab001a 0x704031800f000e 0x2401c803b002e) (w 0x334426400789f6 0x1d043bd80ef028a 0xa8201cc81900c2 0x544146806b0de2)) (q (w 0x22c04380090272 0x1c0ea8039002e 0x2fc150403b89f6 0xec0b0814702c6) (w 0x5c04580870012 0x13ec00381d50072 0xd40b582a08073 0x1dec1d883ab0de2))) (q (q (w 0x5c0458039103a 0x21c0ea84fb0012 0x10940564035800e 0x118432e85bb09a2) (w 0x53404a80ee8073 0xe41d983ab0cc6 0x1c0ea808900da 0x2fa01cc035024e)) (q (w 0x1f5401c403b8de2 0x18604d828c8073 0xe4073804b019d 0xec27d80090116) (w 0xd4093806103aa 0x1c0488007010e 0x334061400781a2 0xa4073403583aa))))) (q (q (q (q (w 0x5c00580cb0586 0x1b941e1800f09f6 0xa6003881900ea 0x1244088805f0d05) (w 0xe62be84930b0e 0xe201dc1d707f9 0x4dc01a803b0052 0xf0c007877b02a2)) (q (w 0x70440c80750dca 0xe643b14029800e 0x3c27d80110586 0x206403a86e50786) (w 0x3404b8029000e 0x1600b8029000a 0x32c452847701cd 0x69c27d858304ca))) (q (q (w 0xf0c007800501be 0x1c40c80750dca 0x3bc11080448023 0x12b42bd81d505c6) (w 0x440898183010e 0xf0c0078005034e 0x1c40c80750dca 0x185409085e88053)) (q (w 0xa42e986030aca 0x21c089818300a2 0x140d380df0022 0x1d437283c3001e) (w 0x192002c819000e 0x63c191400782be 0x111c003805f01b6 0xe34029824508ca)))) (q (q (q (w 0x27c0e08027083e 0x41408080870e8e 0x1882007c0050376 0x186430f862505c2) (w 0x4602f83250bfa 0x33c2c0804301cd 0x35404c80a50ea2 0x11f43368467092a)) (q (w 0xcc06d818f02ee 0x2414680530022 0x21c0e08027002e 0x44c00b808b0e1e) (w 0x4040ea810f022e 0x4627d80050376 0x80c20f812f001d 0x2fa007c01107fa))) (q (q (w 0x108c1ed4011806e 0x1a40be8447037a 0x9140c784650d2e 0x9c029805f01b6) (w 0x6141bd81c1000e 0x2fc01e801101ce 0x21c06780a510de 0x4602480e6800f)) (q (w 0x14434b818f01b5 0x1e142c580270082 0xac416881c1025a 0x59c0b0839d02fe) (w 0x440038253002a 0x1c3c04380050012 0x19a40fd81d50116 0xe341fa83ff001e)))))))) (q (q (q (q (q (q (q (w 0xff4101841f0056 0x1e04a809109f6 0x612008c0590155 0x4402886ed027e) (w 0x1b4c053855f0276 0x22403684610912 0x7ec0e180070faa 0x1c3c048866907fa)) (q (w 0x1e083800f000a 0x40400380230239 0x460038286801f 0x56045807b07f9) (w 0x8e073814901c5 0xdec047886d0f31 0x1f5404480e10016 0x50c0e080cf0072))) (q (q (w 0x9bc09b813d02c6 0x1400480230e12 0x54008803b000e 0xb740ac401589f6) (w 0x8e3cc85010982 0x1e540e0813d0309 0xb743de402980a2 0x8c2b48571011a)) (q (w 0x17c0aa40238f32 0x25a014c0510052 0x1e743fb837b0016 0x1e6401d83150626) (w 0x8c01487988017 0x5405287a90016 0x3c003800509f6 0x7c033400b8022)))) (q (q (q (w 0x4f40108185033e 0x4400580170146 0x2e0038101001e 0x3e31580c70c95) (w 0x10542df80c70b99 0x1e643fb87a9001e 0x5641a880c4801f 0x1e743d587990982)) (q (w 0x13e40dc800e8023 0xffc00884c100e6 0x14003800b07ea 0xb0c23b88a0800b) (w 0x1d8418c883a800f 0x111c24a84d107ba 0x2e18984650cba 0xcb2002c7930009))) (q (q (w 0x3e01f82e7056e 0x1f0c03b84a9112a 0x141f98823055a 0xc440a4011849a) (w 0xf0c0b783e9075a 0xbe417340158362 0x860b68031075a 0xc72007c00f0499)) (q (w 0x1eac0ac87f709a2 0x3640a7865d0f3a 0x7c05e80710f2a 0xbf415c808b012e) (w 0xeb420c832d05a6 0x54010800f112a 0x74c0eb8823046a 0x70400b824d01e2))))) (q (q (q (q (w 0x2400283f30022 0x12a2007c0050952 0x14411800f028a 0x462548004801f) (w 0x4402380170469 0x3c13782790f06 0x241f981d301e2 0x1f2007c0051046)) (q (w 0x92413c84f1007e 0x208c00787c7028a 0x3e00284a9000a 0x67400ac0470951) (w 0x7e04380051046 0x1fdc12f80dd023d 0x21c1a881eb0dfe 0x1a1423087ab016a))) (q (q (w 0x17c0ac808700de 0x1e6404387a9010e 0x21c007801f0382 0x8e39387988043) (w 0x4dc1d683c30f3a 0xb5c24484d10482 0xfc405d84610cba 0x1bc08188530faa)) (q (w 0x208c00f81c10952 0x3c01081c3000a 0x132c16a401f810e 0x12dc0ce80470916) (w 0x22429e8859002e 0x7c2b485770ac2 0x3c00288230faa 0x7e01081c3010e)))) (q (q (q (w 0x13417383ad0951 0xa0c067816302da 0x34040807b003e 0x208c004802103b2) (w 0x36043800f000a 0xa1421b83c70951 0x144118009001a 0x22140b58430801b)) (q (w 0x18940bd85ea803f 0x13c2f540218ace 0x36c2b940298baa 0x1bc28f87f68057) (w 0xae01587a902b2 0x1ea2018c52902b5 0x84015803100ae 0x59c44a843705ae))) (q (q (w 0x4640c3819f02d2 0x2400b8011008e 0x3400780051046 0x4400680e68023) (w 0x14cc12d88728043 0x16f40af85d50bd6 0x208c0cf80148057 0x1e5a00ac0050042)) (q (w 0x17c0ac806f0242 0x7043d487ab0056 0x34008800f002a 0x56004801e8023) (w 0x4600880051046 0x48408d818701e5 0x14c429a852f0a76 0x67c296401f8a66)))))) (q (q (q (q (q (w 0x8602f80570382 0xc3440983130461 0x2d408d80210a02 0x1cdc0184021830e) (w 0x7041a88119033e 0xb5c01080270bf6 0x861cf8187112a 0xd4408c872701b5)) (q (w 0x9e01385fb0382 0xcf419d831b0015 0x197426887230e4e 0x11c43b581768017) (w 0xc2419e833b0716 0xfa40e0830d06de 0x2c06d81190786 0x4842cd86410c96))) (q (q (w 0x85c1cf81570632 0x119425c86b9016a 0x197424a876109a2 0x3a2005c0f30d0a) (w 0x70c01684ef02e2 0xae105812302a6 0x1974268800b004d 0x7c01080f30d0a)) (q (w 0x272005c0150952 0x2d400586250052 0x150428d400b802a 0x1c9c18683150bc2) (w 0x19f4122402186da 0x3cc0cf851a804f 0x9c0e080d70ada 0xd4401084db0cfa)))) (q (q (q (w 0x12a400585d50bca 0x24c291400b802a 0x15e402f802181e6 0xac3a8402781aa) (w 0x8fc11e874f0ec2 0x118432e8489092a 0x12a41cf8157004e 0x9e12d86170c4e)) (q (w 0x11141ac835703c5 0x1d4410581230b1e 0x12e424a874f0ec2 0xa612d84650cba) (w 0x35c02f80570041 0x18ac01380b10052 0x185c31985d70bda 0x2c2c486010c4e))) (q (q (w 0x12a400f839f02ae 0x1654214400b802a 0x134c24e85bb0e9e 0x15dc12d836d09b6) (w 0x144a00fc5610ac6 0xc3415483150a82 0x2c2b3808d003e 0x4404880150952)) (q (w 0x14411800f001a 0x360a980048017 0x10c2007c1a50229 0x14004817f074e) (w 0x2142008c00b034a 0x2c008812b0252 0x197426880228023 0x1f54148853f07e2))))) (q (q (q (q (w 0x52c00985aa802b 0x1eac43f81588027 0x4c3cc813300de 0x3f40068101002a) (w 0xef400282ad001e 0x3e008800b034a 0x202c0c18129083d 0x2c0d2800f00a2)) (q (w 0x6941de800d0f3a 0x3e4003400f8016 0xab41bf800f054e 0x1ea400581a5000a) (w 0x2c0d283bd001a 0x3e4385874c800f 0xab400484030862 0x26005800506fe))) (q (q (w 0x29424e87710ee9 0x4840f584db00de 0x66c02b8351063a 0x1e640ac879d0fee) (w 0x1ea400487970f56 0x4bc1df4007800e 0xab442480830412 0x2c00381130202)) (q (w 0x42420f4007800a 0x2c0d38005072e 0xe5c3b24007800e 0x21ec3fb400d8016) (w 0x107c1f5820b08ee 0xab43d48797001a 0x1c0e0800506fe 0x6ec00580f9072e)))) (q (q (q (w 0x63c3ce400d8016 0x5d429d400f8f2e 0x136c06040118b9a 0x3ec2df835108d2) (w 0x1ea43cb800f0022 0x40c3d4400f8f32 0x5c0e08009001e 0x1cb2003c00d000e)) (q (w 0x14424813107e6 0x12a4003800b0202 0x32c0054007800a 0x24254400d800e) (w 0x21c3d44005800a 0xffc0984009800e 0x6d415182531112 0x1c9c26985bb045e))) (q (q (w 0x2c00687990f3a 0x2e1a88007010e 0x19f4005856d0fed 0x1e643ce872709b6) (w 0x1c043800d06a2 0x21c0ac40098012 0x2c00487aa8017 0x160028007010e)) (q (w 0x16002840703d9 0x740178329095d 0x1f4c18287f10686 0x1e16e84b5098e) (w 0xa004c6bd01d9 0xd3c2424003800a 0xfb41bb4005869a 0x361f682888017))))))) (q (q (q (q (q (w 0x2e2007c3851061 0xe142104011870a 0xc20886068027 0x760ed8002802b) (w 0x88c3b1812b0191 0x59400485c5003f 0x9f412684370496 0x18ac1a583510c96)) (q (w 0xc6400384d08013 0x95c19e8009061e 0x5431586350b1a 0xc341f48646800f) (w 0x110c003877d0f3e 0x5c00c82dd0a6e 0x39409e85110c8a 0x4400988a30f8e))) (q (q (w 0x16343048637001e 0x543af862b0016 0x1c09e8372800f 0x1d7c00f8637001e) (w 0x2cc05785dd0a9e 0x15bc31580b50152 0xa003c0a50b8a 0x54221400983fa)) (q (w 0x4600a8484801f 0x10e2009c01508d5 0x5418d4017802a 0x6e00a801a8033) (w 0x1200fc01504ad 0xb3c0014005802a 0x7941668024802b 0x134414c829b0e46)))) (q (q (q (w 0x340014021892a 0x8e0578016801b 0x28445880550c6d 0x192c00184110a9e) (w 0x2429280030822 0xdac2a1834b06a6 0x34a004c0030822 0x9e2088025800e)) (q (w 0xa606a805d016d 0x2426d867d004d 0x3400a8003061a 0x1044003800c8013) (w 0x19f400a80d30006 0x26004836f09b6 0x1c8c26d867d0049 0x104400680150012))) (q (q (w 0x1c33940098006 0x104400680150012 0x6438e40098006 0x960cc81950726) (w 0xf7c1ee815d0041 0x424a80250532 0x137406a82c70cba 0x4c1a8834108de)) (q (w 0x1f4c18c836d0022 0x136c27b8309060e 0xcf419d8469097a 0x641ee40018626) (w 0x4625e84f70fa2 0xa6c109866504d5 0x4424e867d0532 0xf7c22f80d28023))))) (q (q (q (q (w 0x3dc0078393015e 0x1374163801101ea 0x7c009846f08e6 0xd441a9834f000a) (w 0x16c189833d0676 0x107a007c00100ba 0xe3424e829b0416 0x3c1b6836709b6)) (q (w 0x1ab405b400f8626 0x1e4231401186da 0x34c19481c7010a 0x1400f8017088a) (w 0x16340038011069e 0x1740078199032a 0x1044189800100b6 0x1a4c3224001867a))) (q (q (w 0x2e00586470c96 0xd243e8800f85ae 0x118423286d30972 0x16c00b80d30652) (w 0x1b5c19e800506a2 0x4405980228023 0xcf4002846f058e 0xc1c3e9800e800b)) (q (w 0x17406b84650972 0x740008411000a 0xc00a800d010e 0x10442c6800906a2) (w 0x1c01440058006 0x134433e84c70b1a 0x54002836d09b6 0xcf40018411001a)))) (q (q (w 0x6c00540058012 0x1fc41a383ef05ae 0x118436985bb068a 0x4208800701a6) (w 0xc00a8087003a 0x1419e833b06d2 0xc2e28009001a 0x18d400184110c56)) (w 0x104a000c0030822 0x171400080030122 0x6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h48 h59 h75 h80 h95 h107 h112 h115 h119 h124 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have u79 := (R u111 (R u80 (R u75 Z757 75) 80) 111)
  have u108 := (R u111 (R u107 (R u75 Z2203 75) 107) 111)
  have u105 := (R u111 (R u107 (R u75 Z2209 75) 107) 111)
  have u99 := (R u111 (R u107 (R u75 Z2214 75) 107) 111)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have good : Claims4 f s1964386 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1369,(R Z2989 u60 60),(R Z4083 u109 109)⟩,⟨(R u65 Z449 65),Z1539,Z3553,(R u65 Z449 65)⟩,⟨(R u82 Z906 82),(R u98 Z1949 98),Z3866,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),Z3986,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z126 65),Z1428,Z3177,(R Z4110 u103 103)⟩,⟨(R u80 (R u75 Z596 75) 80),(R u80 Z1649 80),Z3632,(R u80 (R u75 Z596 75) 80)⟩,⟨(R u18 Z972 18),Z2056,(R Z3906 u103 103),(R u18 Z972 18)⟩,⟨Z1212,(R (R Z2721 u55 55) u61 61),Z4018,Z1212⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1473 u31 31) u61 61),Z3325,Z4151⟩,⟨Z671,(R u98 Z1742 98),Z3703,Z671⟩,⟨Z1053,Z2285,Z3943,Z1053⟩,⟨Z1233,Z2782,Z4042,Z1233⟩⟩,⟨⟨Z329,Z1512,Z3462,Z329⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z1874,Z3801,(R (R u80 (R Z825 u79 79) 80) u112 112)⟩,⟨(R u82 Z1107 82),(R (R Z2376 u109 109) u112 112),(R Z3965 u79 79),(R u82 Z1107 82)⟩,⟨(R u18 Z1296 18),Z2897,Z4061,(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1389 u95 95) u123 123),(R u124 Z3003 124),(R Z4092 u115 115)⟩,⟨(R Z506 u66 66),Z1545,Z3591,(R Z506 u66 66)⟩,⟨(R u82 Z912 82),(R (R Z1983 u47 47) u55 55),Z3875,(R u82 Z912 82)⟩,⟨Z1184,(R u59 Z2608 59),(R Z3997 u109 109),Z1184⟩⟩,⟨⟨Z186,(R u124 Z1433 124),(R (R Z3200 u61 61) u64 64),(R Z4126 u109 109)⟩,⟨Z622,(R u34 (R u1 Z1668 1) 34),Z3639,Z622⟩,⟨(R u82 Z998 82),Z2083,Z3914,(R u82 Z998 82)⟩,⟨Z1216,(R (R Z2747 u119 119) u125 125),(R Z4024 u109 109),Z1216⟩⟩,⟨⟨Z287,(R (R Z1495 u95 95) u125 125),Z3337,(R Z4155 u115 115)⟩,⟨(R u80 Z701 80),(R u34 Z1801 34),Z3735,(R u80 Z701 80)⟩,⟨Z1063,(R (R Z2302 u47 47) u61 61),Z3948,Z1063⟩,⟨Z1259,Z2789,Z4046,Z1259⟩⟩,⟨⟨Z353,Z1516,Z3467,Z353⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z3816,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),(R u48 Z2446 48),(R (R Z3971 u79 79) u109 109),(R u82 Z1115 82)⟩,⟨(R u18 Z1305 18),(R (R Z2909 u119 119) u128 128),Z4066,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1400,(R u63 (R u59 Z3029 59) 63),Z4097⟩,⟨(R u107 (R u75 Z548 75) 107),Z1552,Z3604,(R u107 (R u75 Z548 75) 107)⟩,⟨Z935,(R u48 Z2016 48),Z3896,Z935⟩,⟨Z1192,Z2654,Z4007,Z1192⟩⟩,⟨⟨(R u65 Z225 65),(R u124 Z1439 124),(R (R Z3224 u125 125) u128 128),(R Z4130 u109 109)⟩,⟨Z632,(R u98 Z1730 98),Z3661,Z632⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),Z3925,(R u82 Z1011 82)⟩,⟨Z1223,(R (R Z2752 u119 119) u125 125),Z4030,Z1223⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),Z3357,Z4161⟩,⟨(R (R (R Z746 u11 11) u16 16) u47 47),(R u98 Z1837 98),Z3758,(R (R (R Z746 u11 11) u16 16) u47 47)⟩,⟨Z1070,(R u48 Z2332 48),Z3956,Z1070⟩,⟨Z1273,Z2802,Z4051,Z1273⟩⟩,⟨⟨Z402,Z1529,Z3493,Z402⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),Z3829,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1129,(R (R u48 (R Z2461 u16 16) 48) u64 64),(R Z3976 u79 79),Z1129⟩,⟨(R u82 Z1323 82),(R u59 Z2928 59),Z4072,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨Z88,Z1421,(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),(R Z4106 u103 103)⟩,⟨Z565,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3617,Z565⟩,⟨Z960,(R u48 Z2025 48),Z3901,Z960⟩,⟨Z1200,Z2692,Z4012,Z1200⟩⟩,⟨⟨(R u65 Z232 65),Z1455,Z3317,Z4145⟩,⟨Z650,(R u98 Z1736 98),Z3684,Z650⟩,⟨Z1038,(R (R Z2166 u105 105) u108 108),Z3937,Z1038⟩,⟨Z1227,Z2762,Z4035,Z1227⟩⟩,⟨⟨Z310,Z1503,Z3439,Z310⟩,⟨(R u80 Z814 80),Z1854,Z3763,(R u80 Z814 80)⟩,⟨(R u18 Z1077 18),(R u48 Z2343 48),(R Z3961 u79 79),(R u18 Z1077 18)⟩,⟨Z1282,(R (R Z2880 u55 55) u64 64),Z4057,Z1282⟩⟩,⟨⟨(R Z429 u11 11),Z1534,Z3536,(R Z429 u11 11)⟩,⟨(R u18 Z894 18),(R u98 Z1938 98),Z3848,(R u18 Z894 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),Z3982,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u82 Z1334 82),(R (R (R Z2961 u105 105) u123 123) u125 125),Z4076,(R u82 Z1334 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u75 Z1370 75),(R u124 Z2992 124),(R Z4084 u109 109)⟩,⟨Z459,Z1540,Z3559,Z459⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),Z3868,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),Z3988,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u124 Z1429 124),Z3197,(R Z4111 u103 103)⟩,⟨(R u80 (R u75 Z597 75) 80),(R (R Z1654 u95 95) u128 128),Z3633,(R u80 (R u75 Z597 75) 80)⟩,⟨(R u18 Z981 18),(R (R Z2058 u103 103) u112 112),(R Z3908 u109 109),(R u18 Z981 18)⟩,⟨Z1213,(R (R Z2724 u55 55) u61 61),Z4019,Z1213⟩⟩,⟨⟨Z275,Z1478,Z3327,Z4152⟩,⟨Z681,(R u98 (R Z1745 u66 66) 98),Z3726,Z681⟩,⟨Z1057,(R (R Z2297 u47 47) u61 61),Z3944,Z1057⟩,⟨Z1235,Z2783,Z4043,Z1235⟩⟩,⟨⟨Z332,Z1513,Z3463,Z332⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),Z1877,Z3803,(R (R u80 (R Z826 u79 79) 80) u112 112)⟩,⟨(R u82 Z1108 82),(R (R Z2377 u109 109) u112 112),(R Z3966 u79 79),(R u82 Z1108 82)⟩,⟨(R u18 Z1297 18),Z2898,Z4062,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1394,(R u124 Z3004 124),Z4093⟩,⟨(R Z509 u66 66),Z1546,Z3595,(R Z509 u66 66)⟩,⟨(R u82 Z914 82),(R (R Z1984 u47 47) u55 55),Z3878,(R u82 Z914 82)⟩,⟨Z1187,(R u59 Z2614 59),(R Z3998 u109 109),Z1187⟩⟩,⟨⟨(R Z191 u66 66),(R u124 Z1436 124),(R (R Z3201 u61 61) u64 64),(R (R Z4127 u109 109) u115 115)⟩,⟨Z628,(R u98 (R u65 Z1692 65) 98),Z3641,Z628⟩,⟨(R u82 Z1000 82),(R Z2088 u43 43),Z3915,(R u82 Z1000 82)⟩,⟨Z1217,(R (R Z2748 u119 119) u125 125),Z4027,Z1217⟩⟩,⟨⟨Z288,(R (R Z1496 u95 95) u125 125),Z3339,(R Z4157 u115 115)⟩,⟨Z707,(R u34 Z1810 34),Z3739,Z707⟩,⟨Z1064,Z2329,(R Z3949 u103 103),Z1064⟩,⟨Z1262,Z2794,Z4047,Z1262⟩⟩,⟨⟨(R Z378 u16 16),Z1525,Z3488,(R Z378 u16 16)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z3823,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1120 82),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),(R Z3973 u79 79),(R u82 Z1120 82)⟩,⟨(R u18 Z1306 18),(R (R Z2910 u119 119) u128 128),(R Z4067 u103 103),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1406,(R u63 (R u59 Z3031 59) 63),Z4098⟩,⟨(R u107 (R u75 Z554 75) 107),Z1606,Z3613,(R u107 (R u75 Z554 75) 107)⟩,⟨Z948,(R u48 Z2019 48),(R Z3897 u79 79),Z948⟩,⟨Z1196,(R Z2671 u60 60),Z4009,Z1196⟩⟩,⟨⟨(R u65 Z226 65),(R u124 Z1440 124),(R (R Z3225 u125 125) u128 128),(R Z4132 u109 109)⟩,⟨Z633,(R u98 Z1731 98),Z3670,Z633⟩,⟨(R u82 Z1012 82),(R u34 Z2131 34),(R Z3928 u103 103),(R u82 Z1012 82)⟩,⟨Z1224,Z2753,Z4031,Z1224⟩⟩,⟨⟨Z307,Z1500,Z3395,Z4162⟩,⟨(R (R (R (R Z747 u11 11) u16 16) u31 31) u47 47),(R u98 Z1841 98),Z3759,(R (R (R (R Z747 u11 11) u16 16) u31 31) u47 47)⟩,⟨Z1072,(R u48 Z2333 48),Z3957,Z1072⟩,⟨Z1274,Z2804,Z4052,Z1274⟩⟩,⟨⟨(R u1 Z411 1),Z1530,Z3495,(R u1 Z411 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),Z3830,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1132,Z2488,(R Z3977 u79 79),Z1132⟩,⟨(R u82 Z1325 82),Z2947,(R Z4073 u115 115),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z1424 124),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R Z4107 u103 103)⟩,⟨Z585,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3618,Z585⟩,⟨(R Z966 u115 115),(R u48 Z2028 48),Z3902,(R Z966 u115 115)⟩,⟨Z1202,(R u124 Z2693 124),Z4015,Z1202⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1469 u31 31) u61 61),Z3318,Z4146⟩,⟨Z652,(R u98 Z1737 98),Z3686,Z652⟩,⟨Z1046,(R u48 Z2236 48),Z3939,Z1046⟩,⟨Z1228,Z2776,Z4037,Z1228⟩⟩,⟨⟨Z315,Z1504,Z3445,Z315⟩,⟨(R u80 Z815 80),Z1855,Z3764,(R u80 Z815 80)⟩,⟨(R u18 Z1081 18),(R u48 Z2345 48),(R Z3962 u79 79),(R u18 Z1081 18)⟩,⟨Z1285,(R (R Z2881 u55 55) u64 64),Z4058,Z1285⟩⟩,⟨⟨(R u65 Z440 65),Z1535,Z3540,(R u65 Z440 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),Z3849,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1156,(R u34 (R u18 Z2560 18) 34),Z3983,Z1156⟩,⟨Z1337,(R (R Z2962 u105 105) u123 123),Z4078,Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u75 Z1375 75),(R u124 Z2994 124),Z4090⟩,⟨Z462,Z1541,Z3582,Z462⟩,⟨(R u82 Z909 82),(R (R Z1979 u47 47) u55 55),Z3873,(R u82 Z909 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2587 82) 98),Z3992,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z164 u2 2),(R u124 Z1430 124),(R (R Z3198 u61 61) u64 64),(R Z4113 u103 103)⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),Z3635,Z618⟩,⟨(R u18 Z985 18),(R (R Z2059 u103 103) u112 112),(R Z3912 u115 115),(R u18 Z985 18)⟩,⟨Z1214,(R (R Z2726 u55 55) u61 61),Z4021,Z1214⟩⟩,⟨⟨Z276,Z1479,Z3328,(R Z4153 u115 115)⟩,⟨(R Z694 u16 16),Z1752,Z3729,(R Z694 u16 16)⟩,⟨Z1058,(R (R Z2299 u47 47) u61 61),Z3945,Z1058⟩,⟨Z1236,Z2787,(R Z4044 u115 115),Z1236⟩⟩,⟨⟨(R Z347 u79 79),Z1514,Z3464,(R Z347 u79 79)⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),Z1888,Z3808,(R (R u80 (R Z827 u79 79) 80) u112 112)⟩,⟨(R u82 Z1109 82),(R (R Z2378 u109 109) u112 112),(R Z3968 u79 79),(R u82 Z1109 82)⟩,⟨(R u18 Z1299 18),(R (R Z2906 u119 119) u128 128),Z4064,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1395,(R u124 Z3007 124),Z4094⟩,⟨(R u107 (R u75 Z542 75) 107),Z1548,Z3596,(R u107 (R u75 Z542 75) 107)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2011,Z3879,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1190,Z2647,(R Z4005 u115 115),Z1190⟩⟩,⟨⟨Z194,Z1437,Z3220,(R Z4128 u109 109)⟩,⟨Z630,(R u98 (R u65 Z1695 65) 98),Z3642,Z630⟩,⟨(R u82 Z1007 82),(R u34 Z2119 34),Z3917,(R u82 Z1007 82)⟩,⟨Z1218,(R (R Z2750 u119 119) u125 125),(R Z4028 u115 115),Z1218⟩⟩,⟨⟨Z293,(R (R Z1497 u95 95) u125 125),Z3341,Z4158⟩,⟨(R u80 Z713 80),(R u34 Z1813 34),Z3741,(R u80 Z713 80)⟩,⟨Z1065,(R u48 Z2330 48),(R Z3951 u109 109),Z1065⟩,⟨Z1265,Z2795,Z4049,Z1265⟩⟩,⟨⟨(R u80 Z388 80),Z1527,Z3489,(R u80 Z388 80)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),Z3826,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1121 82),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),(R Z3974 u79 79),(R u82 Z1121 82)⟩,⟨(R u82 Z1316 82),Z2912,(R Z4069 u109 109),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1411,(R u63 (R u59 Z3036 59) 63),Z4102⟩,⟨(R u107 (R u75 Z558 75) 107),Z1617,Z3614,(R u107 (R u75 Z558 75) 107)⟩,⟨Z949,(R u48 Z2020 48),Z3899,Z949⟩,⟨Z1197,(R u124 Z2690 124),Z4010,Z1197⟩⟩,⟨⟨(R u65 Z227 65),Z1441,(R (R Z3226 u125 125) u128 128),(R Z4141 u115 115)⟩,⟨Z634,(R u98 Z1732 98),Z3680,Z634⟩,⟨Z1021,(R u98 Z2160 98),(R Z3930 u109 109),Z1021⟩,⟨Z1225,Z2755,Z4033,Z1225⟩⟩,⟨⟨Z308,Z1501,Z3405,Z4164⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z1850 u99 99) u108 108),Z3761,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1074,Z2339,Z3958,Z1074⟩,⟨Z1277,Z2805,(R Z4053 u103 103),Z1277⟩⟩,⟨⟨(R u1 Z424 1),Z1532,Z3496,(R u1 Z424 1)⟩,⟨(R u18 Z886 18),(R u98 Z1936 98),Z3831,(R u18 Z886 18)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2537 u115 115),(R Z3978 u79 79),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u82 Z1329 82),(R (R (R Z2959 u105 105) u123 123) u125 125),Z4074,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1425,(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),(R (R Z4108 u103 103) u115 115)⟩,⟨(R (R Z587 u11 11) u16 16),Z1643,Z3619,(R (R Z587 u11 11) u16 16)⟩,⟨(R Z967 u115 115),(R u48 Z2031 48),Z3903,(R Z967 u115 115)⟩,⟨Z1210,(R Z2696 u115 115),Z4016,Z1210⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1470 u31 31) u61 61),Z3321,Z4147⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1739 98),Z3688,(R (R Z666 u79 79) u109 109)⟩,⟨Z1051,(R u48 Z2241 48),(R Z3940 u79 79),Z1051⟩,⟨Z1231,Z2778,(R Z4038 u103 103),Z1231⟩⟩,⟨⟨Z318,Z1507,Z3452,Z318⟩,⟨(R u80 Z817 80),Z1866,Z3794,(R u80 Z817 80)⟩,⟨(R u18 Z1094 18),Z2374,(R Z3963 u79 79),(R u18 Z1094 18)⟩,⟨Z1286,(R (R Z2883 u55 55) u64 64),(R Z4059 u115 115),Z1286⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z1536,Z3542,(R u75 (R u65 Z443 65) 75)⟩,⟨(R u82 Z901 82),(R u98 Z1943 98),Z3854,(R u82 Z901 82)⟩,⟨(R Z1176 u95 95),(R u34 (R u18 Z2561 18) 34),Z3984,(R Z1176 u95 95)⟩,⟨(R u59 Z1345 59),(R (R (R Z2964 u105 105) u123 123) u125 125),(R Z4079 u103 103),(R u59 Z1345 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u75 Z1381 75),(R u124 Z2995 124),(R Z4091 u115 115)⟩,⟨Z486,Z1542,Z3589,Z486⟩,⟨(R u82 Z910 82),(R (R Z1982 u47 47) u55 55),Z3874,(R u82 Z910 82)⟩,⟨Z1182,(R u59 Z2602 59),(R Z3994 u103 103),Z1182⟩⟩,⟨⟨(R Z165 u2 2),Z1432,(R (R Z3199 u61 61) u64 64),(R Z4125 u109 109)⟩,⟨Z621,(R u34 (R u1 Z1666 1) 34),Z3637,Z621⟩,⟨(R u82 Z997 82),Z2070,Z3913,(R u82 Z997 82)⟩,⟨Z1215,Z2733,(R Z4022 u103 103),Z1215⟩⟩,⟨⟨Z281,Z1490,Z3335,(R Z4154 u115 115)⟩,⟨(R u80 Z700 80),(R Z1770 u43 43),Z3733,(R u80 Z700 80)⟩,⟨Z1059,(R (R Z2300 u47 47) u61 61),Z3946,Z1059⟩,⟨Z1245,Z2788,Z4045,Z1245⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1515,Z3465,(R (R Z348 u79 79) u103 103)⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R (R Z1900 u103 103) u109 109),Z3813,(R (R u80 (R Z828 u79 79) 80) u112 112)⟩,⟨(R u82 Z1113 82),(R (R Z2379 u109 109) u112 112),(R (R Z3969 u79 79) u103 103),(R u82 Z1113 82)⟩,⟨(R u18 Z1303 18),(R (R Z2907 u119 119) u128 128),Z4065,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1399,Z3016,Z4096⟩,⟨(R u107 (R u75 Z547 75) 107),Z1551,Z3602,(R u107 (R u75 Z547 75) 107)⟩,⟨Z917,(R u48 Z2013 48),Z3881,Z917⟩,⟨Z1191,Z2653,(R Z4006 u115 115),Z1191⟩⟩,⟨⟨(R u1 Z205 1),(R u124 Z1438 124),Z3221,(R Z4129 u109 109)⟩,⟨Z631,(R u34 (R Z1729 u2 2) 34),Z3651,Z631⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3924,(R u82 Z1009 82)⟩,⟨Z1222,(R Z2751 u125 125),Z4029,Z1222⟩⟩,⟨⟨(R Z296 u66 66),(R Z1498 u125 125),Z3355,Z4159⟩,⟨Z722,(R u34 Z1814 34),Z3756,Z722⟩,⟨Z1069,(R u48 Z2331 48),(R Z3955 u115 115),Z1069⟩,⟨Z1268,Z2799,Z4050,Z1268⟩⟩,⟨⟨(R u80 Z394 80),Z1528,Z3491,(R u80 Z394 80)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),Z3827,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1126,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),(R (R Z3975 u79 79) u115 115),Z1126⟩,⟨(R u82 Z1319 82),(R u59 Z2915 59),Z4071,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1418 u60 60),(R u124 Z3112 124),(R (R Z4104 u103 103) u109 109)⟩,⟨(R (R u75 Z559 75) u79 79),(R (R (R Z1629 u16 16) u31 31) u64 64),Z3615,(R (R u75 Z559 75) u79 79)⟩,⟨Z951,Z2021,Z3900,Z951⟩,⟨Z1199,(R u124 Z2691 124),Z4011,Z1199⟩⟩,⟨⟨(R u65 Z231 65),Z1447,(R (R Z3227 u125 125) u128 128),(R Z4142 u115 115)⟩,⟨Z639,(R u98 Z1735 98),Z3682,Z639⟩,⟨Z1023,(R u98 Z2163 98),(R Z3934 u115 115),Z1023⟩,⟨Z1226,Z2756,Z4034,Z1226⟩⟩,⟨⟨Z309,Z1502,Z3434,Z4166⟩,⟨(R (R (R (R Z749 u11 11) u16 16) u31 31) u47 47),Z1852,Z3762,(R (R (R (R Z749 u11 11) u16 16) u31 31) u47 47)⟩,⟨Z1076,(R u48 Z2341 48),Z3960,Z1076⟩,⟨Z1280,Z2859,(R Z4055 u109 109),Z1280⟩⟩,⟨⟨(R u1 Z426 1),Z1533,Z3521,(R u1 Z426 1)⟩,⟨(R u18 Z890 18),(R u98 Z1937 98),Z3832,(R u18 Z890 18)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2538 u115 115),(R Z3980 u79 79),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u82 Z1332 82),(R (R Z2960 u123 123) u125 125),Z4075,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R u124 Z1427 124),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),(R Z4109 u103 103)⟩,⟨(R (R Z588 u11 11) u16 16),(R u80 Z1646 80),Z3620,(R (R Z588 u11 11) u16 16)⟩,⟨Z970,Z2053,Z3905,Z970⟩,⟨Z1211,Z2700,Z4017,Z1211⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1471 u31 31) u61 61),Z3323,Z4148⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1740 98),Z3697,(R (R Z670 u79 79) u109 109)⟩,⟨Z1052,(R (R Z2247 u43 43) u60 60),Z3942,Z1052⟩,⟨Z1232,Z2781,(R Z4040 u109 109),Z1232⟩⟩,⟨⟨Z320,Z1510,Z3460,Z320⟩,⟨(R u80 Z820 80),Z1867,Z3800,(R u80 Z820 80)⟩,⟨(R u82 Z1103 82),Z2375,(R Z3964 u79 79),(R u82 Z1103 82)⟩,⟨Z1288,(R (R Z2884 u55 55) u64 64),Z4060,Z1288⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z1538,Z3543,(R u75 (R u65 Z446 65) 75)⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),Z3861,(R u82 Z902 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),Z3985,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u59 Z1350 59),Z2965,(R Z4080 u103 103),(R u59 Z1350 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
