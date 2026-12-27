import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2522864 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 131951999451166) (lf 548871) (lf 548871)) (lf 102816082665643) (lf 14698520779) (lf 68727597867123)) (node (node (lf 5570224147) (lf 131953878499386) (lf 5570224147) (lf 5570224147)) (lf 132504104607889) (lf 7852433429) (lf 139104664395965)) (node (node (lf 87421711769747) (lf 138554706460786) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136281) (lf 990912328639266970) (lf 3440961)) (node (lf 88521357631633) (lf 139101174472885) (lf 127558517047462) (lf 3539325))) (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 14832738445) (lf 9298276040563618513076)) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (lf 133603213631667) (lf 1540279456911376406) (lf 3350935)) (node (lf 8043618171440365453450) (lf 1116998273120780468) (lf 105181121531399715324264476) (lf 3277139)) (node (lf 417827) (lf 11806208974138999439392) (lf 59930564976683) (lf 131951059927056))) (node (node (node (lf 5033517067) (lf 11677491246) (lf 5033517067) (lf 5033517067)) (lf 97318524510375) (lf 15101141137) (lf 1693419988130267192)) (node (node (lf 47830836371475) (lf 123159932829786) (lf 47830836371475) (lf 47830836371475)) (lf 7852236853) (lf 66526963769431) (lf 3522845)) (node (lf 8117414157133615890572) (lf 138001394393243) (lf 139103053652125) (lf 3440993)) (node (lf 1026919682631073954) (lf 11953940565911115726914) (lf 925803) (lf 868376))) (node (node (node (lf 918828892453732493) (lf 123157516910646) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446929) (lf 133604958691475) (lf 16980598971)) (node (node (lf 963870386419851398) (lf 16107044965) (lf 963870386419851398) (lf 963870386419851398)) (lf 1396146674501730326) (lf 1117015867454554312) (lf 3211569)) (node (lf 18144022437905) (lf 68723570860077) (lf 133056209641634) (lf 3309941)) (node (lf 7046766631) (lf 14430036103) (lf 1666395641519685682) (lf 10469851164)))) (node (node (node (node (lf 1335431) (lf 11677319203) (lf 1335431) (lf 1335431)) (lf 783720904639398026) (lf 6241755211) (lf 112434528969722038816768052)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (lf 8855301943827363070096) (lf 14295916693) (lf 1139548161054572732)) (node (lf 102814874558611) (lf 66524816023593) (lf 1126020317460381850) (lf 3178821)) (node (lf 123705863954577) (lf 139100905971869) (lf 13282160193960214593576) (lf 86871082516496))) (node (node (node (lf 13355901063) (lf 1335402) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 1974477) (lf 2040055)) (node (node (lf 117108525670547) (lf 16241279043) (lf 117108525670547) (lf 117108525670547)) (lf 8929061901273753084066) (lf 118211661586583) (lf 3211529)) (node (lf 85837127663781805736280084) (lf 1531963) (lf 123709890977949) (lf 3424599)) (node (lf 1466531) (lf 106115288670369) (lf 1941613) (lf 10469212184))) (node (node (node (lf 11476885643) (lf 11677769774) (lf 11476885643) (lf 11476885643)) (lf 11812593834) (lf 1728595) (lf 136905775456441)) (node (node (lf 47832446984199) (lf 133055537627226) (lf 47832446984199) (lf 47832446984199)) (lf 16443154611) (lf 66526426882073) (lf 3490079)) (node (lf 1288047087694561294) (lf 138001260044443) (lf 9298167940976408625308) (lf 3162467)) (node (lf 100617059377319) (lf 1745101) (lf 7584194665) (lf 16912449560))) (node (node (node (lf 25840603750407) (lf 131953610063926) (lf 25840603750407) (lf 25840603750407)) (lf 132503030849709) (lf 133605361344659) (lf 1135045111048782010)) (node (node (lf 84628054252200188107210760) (lf 16643981413) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107859607) (lf 1558296054712647706) (lf 3408183)) (node (lf 53328528793617) (lf 68723839311917) (lf 958565) (lf 3408249)) (node (lf 7046897705) (lf 7047028745) (lf 138005152948435) (lf 138548935098396)))) (node (node (node (node (lf 89070240874630) (lf 12482723875) (lf 89070240874630) (lf 89070240874630)) (lf 4094009387) (lf 12249124504285601153036) (lf 136905641320629)) (node (node (lf 12013723795) (lf 15369502784) (lf 12013723795) (lf 12013723795)) (lf 92487031301390908245950482) (lf 16443482325) (lf 2048246)) (node (lf 120409073885339) (lf 136901614297269) (lf 68725987057755) (lf 3293509)) (node (lf 123708011454621) (lf 9298010295745849426076) (lf 16712016073) (lf 102264245534736))) (node (node (node (lf 9740205152083120300038) (lf 16241680498) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 26941189349415) (lf 1646737) (lf 16577880279)) (node (node (lf 116560313360530) (lf 123159664394326) (lf 116560313360530) (lf 116560313360530)) (lf 3825639475) (lf 1108004270019068054) (lf 3178773)) (node (lf 121508719730843) (lf 1414163272303001642) (lf 121510733389981) (lf 3391835)) (node (lf 1417379) (lf 106115489988768) (lf 68726792233005) (lf 12214255640))) (node (node (node (lf 42333143965709) (lf 133052584837166) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622125) (lf 102157552558725185994768402) (lf 136904835801273)) (node (node (lf 100615985488007) (lf 15369764960) (lf 100615985488007) (lf 100615985488007)) (lf 12685058197) (lf 123709622509769) (lf 3227941)) (node (lf 10738720922) (lf 1126003273486385306) (lf 193520556802080) (lf 3309933)) (node (lf 100617059360903) (lf 1630279) (lf 132507057856689) (lf 100066027552796))) (node (node (node (lf 11879456909) (lf 105565599039546) (lf 11879456909) (lf 11879456909)) (lf 106114751783057) (lf 1089990970819895442) (lf 1711436585663037500)) (node (node (lf 50029725442067) (lf 16107044970) (lf 50029725442067) (lf 50029725442067)) (lf 1107986675685277846) (lf 138003542139091) (lf 3359035)) (node (lf 53328528777241) (lf 106115557187741) (lf 2007269) (lf 3539321)) (node (lf 12416589993) (lf 1777865) (lf 138005018599603) (lf 102265185058846)))) (node (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 1810637) (lf 139104933028053)) (node (node (lf 14161436819) (lf 136352327729216) (lf 14161436819) (lf 14161436819)) (lf 133602945179827) (lf 1761367) (lf 3260675)) (node (lf 120407194820747) (lf 136902151184565) (lf 68725718605853) (lf 3342663)) (node (lf 1008911880453079184) (lf 1441187618913452080) (lf 9150666052578913616040) (lf 119856431841296))) (node (node (node (lf 2885804043) (lf 16912769148) (lf 2885804043) (lf 2885804043)) (lf 3288719375) (lf 16175079629) (lf 16577650871)) (node (node (lf 30238650343447) (lf 131955757547606) (lf 30238650343447) (lf 30238650343447)) (lf 4094107701) (lf 1777753) (lf 3490073)) (node (lf 8117288054694580748428) (lf 103916399648939) (lf 139103322218701) (lf 3244381)) (node (lf 1876137) (lf 680003) (lf 132507057627309) (lf 14362001432))) (node (node (node (lf 95118293049483) (lf 105565330604086) (lf 95118293049483) (lf 95118293049483)) (lf 62125695688721) (lf 133605092925651) (lf 1121531562716496056)) (node (node (lf 819742003734659206) (lf 136354475212896) (lf 819742003734659206) (lf 819742003734659206)) (lf 1499191) (lf 136904298930377) (lf 3162407)) (node (lf 18144022470681) (lf 35738222026797) (lf 15101272225) (lf 3424627)) (node (lf 6715398561535624495238) (lf 14430052551) (lf 1990771) (lf 117658213859356))) (node (node (node (lf 1812111379) (lf 123157785346106) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 6241820755) (lf 139105067180253)) (node (node (lf 32437673615371) (lf 133057014022256) (lf 32437673615371) (lf 32437673615371)) (lf 35737953558581) (lf 138003407855819) (lf 3522875)) (node (lf 35736342700049) (lf 103916399599773) (lf 15235342503) (lf 3391869)) (node (lf 1400875) (lf 1663051) (lf 9224480056519836713138) (lf 119857371365406))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133051511095326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218878664843) (lf 13758980235) (lf 68727329415253)) (node (node (lf 3422773267) (lf 133053390143546) (lf 3422773267) (lf 3422773267)) (lf 8855234388183685070992) (lf 14564368595) (lf 139104127525053)) (node (node (lf 87421711769739) (lf 138555109113976) (lf 87421711769739) (lf 87421711769739)) (lf 35737953542169) (lf 1126020867820241050) (lf 3506497)) (node (lf 106113677910173) (lf 106115557073053) (lf 135255501095078) (lf 3383707))) (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 1663175) (lf 9150688575524852891828)) (node (node (lf 10182981059645284720658) (lf 1876035) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133602945163411) (lf 1540278906820018198) (lf 3449251)) (node (lf 1286173) (lf 1116994424628740264) (lf 123709890978005) (lf 3342675)) (node (lf 811043) (lf 106115557171377) (lf 7181459531) (lf 133050571571216))) (node (node (node (lf 10403029131) (lf 117659421818926) (lf 10403029131) (lf 10403029131)) (lf 96768768688294) (lf 16174882961) (lf 1693419988130136120)) (node (node (lf 30238650327047) (lf 15369715802) (lf 30238650327047) (lf 30238650327047)) (lf 12416622771) (lf 53332287348761) (lf 3359007)) (node (lf 1302559) (lf 102816351084699) (lf 8265136760400524181660) (lf 3490145)) (node (lf 1368103) (lf 1679561) (lf 925743) (lf 16107044888))) (node (node (node (lf 17043571204107) (lf 12214640694) (lf 17043571204107) (lf 17043571204107)) (lf 91882494582086001678942224) (lf 133605361377491) (lf 16846315739)) (node (node (lf 7896026205551422750854) (lf 16108003440) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146124410372118) (lf 1794139) (lf 3162419)) (node (lf 35736342749209) (lf 68723570860061) (lf 827491) (lf 3342709)) (node (lf 3825606697) (lf 1646665) (lf 1666395090623021106) (lf 131951865233436)))) (node (node (node (node (lf 1204363) (lf 11678277678) (lf 1204363) (lf 1204363)) (lf 837764100167843978) (lf 5167996941) (lf 112434676557187076642734132)) (node (node (lf 12013707411) (lf 117660629778496) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 14832836821) (lf 1139548160517701820)) (node (lf 120407060603027) (lf 66524816023577) (lf 1810525) (lf 3195205)) (node (lf 123708011454623) (lf 139100905906333) (lf 16712081641) (lf 10939924496))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 1679505) (lf 16712130775)) (node (node (lf 117110136283283) (lf 16643981379) (lf 117110136283283) (lf 117110136283283)) (lf 8929043885775664726162) (lf 135804116164759) (lf 3244301)) (node (lf 85837127663781805736280076) (lf 33539064487963) (lf 139103053766869) (lf 3490135)) (node (lf 1859747) (lf 869298094524989600) (lf 68727060930667) (lf 10603446296))) (node (node (node (lf 13624369291) (lf 15369355310) (lf 13624369291) (lf 13624369291)) (lf 11812593830) (lf 50033618231379) (lf 136905641238745)) (node (node (lf 100615985488019) (lf 136354072559706) (lf 100615985488019) (lf 100615985488019)) (lf 12685090997) (lf 66526963769369) (lf 3522847)) (node (lf 1288046537603203086) (lf 846779546229620890) (lf 1843297) (lf 3342691)) (node (lf 11745435815) (lf 1876173) (lf 7584194609) (lf 86871887822876))) (node (node (node (lf 9961448974183116652550) (lf 133053121708086) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 106114751783081) (lf 1089990970954121427) (lf 2072701)) (node (node (lf 1269787) (lf 16644874360) (lf 1269787) (lf 1269787)) (lf 135802102669463) (lf 1558296054712582170) (lf 3424567)) (node (lf 53330676293663) (lf 68723839311901) (lf 1876195) (lf 3424633)) (node (lf 11879653543) (lf 1646791) (lf 138005152948403) (lf 10940039198)))) (node (node (node (node (lf 1105927) (lf 12483584058) (lf 1105927) (lf 1105927)) (lf 3020251149) (lf 1679563) (lf 139104664576213)) (node (node (lf 14161207443) (lf 12885770304) (lf 14161207443) (lf 14161207443)) (lf 92487031319405306755432466) (lf 14832803989) (lf 3162371)) (node (lf 102815008776339) (lf 106115288719529) (lf 53332555816989) (lf 3342661)) (node (lf 123708011454609) (lf 9298023808193998979228) (lf 16712016041) (lf 105562780467216))) (node (node (node (lf 109962438189190) (lf 16643981347) (lf 109962438189190) (lf 109962438189190)) (lf 3288719403) (lf 1974497) (lf 16577880247)) (node (node (lf 1237015) (lf 14362124374) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 9076770979996205891734) (lf 3277077)) (node (lf 103914654638229) (lf 1414163272303001626) (lf 139103053766813) (lf 3440987)) (node (lf 1482915) (lf 106115221553312) (lf 110016382146554406048989228) (lf 12482723864))) (node (node (node (lf 9887797121270329483274) (lf 136351119769646) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 35737416622121) (lf 102158438002440724053245970) (lf 1121531563521933528)) (node (node (lf 118208171532423) (lf 15033253984) (lf 118208171532423) (lf 118208171532423)) (lf 16443220149) (lf 136904298930391) (lf 3260709)) (node (lf 10738720918) (lf 1126002723126591642) (lf 193520556769312) (lf 3285391)) (node (lf 12282355879) (lf 1468213065706651654) (lf 16175177905) (lf 102265050841116))) (node (node (node (lf 11879587985) (lf 12482797626) (lf 11879587985) (lf 11879587985)) (lf 132504104607919) (lf 1089990970954113170) (lf 1711436585662906428)) (node (node (lf 50031738724379) (lf 16241279082) (lf 50031738724379) (lf 50031738724379)) (lf 1107986675685179542) (lf 121510733439131) (lf 3391803)) (node (lf 35736342732817) (lf 139101174472891) (lf 15638225063) (lf 3187075)) (node (lf 15637815465) (lf 1908937) (lf 138005018468531) (lf 105563719991326)))) (node (node (node (node (lf 2617368583) (lf 14362632278) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 1941709) (lf 139104933028021)) (node (node (lf 7748434236364146507923) (lf 138551351017536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816485367955) (lf 1540279456911474758) (lf 3285391)) (node (lf 120409073901723) (lf 136902151184553) (lf 68725987057749) (lf 3342667)) (node (lf 1008911880453062800) (lf 1441187618913452064) (lf 7315742819) (lf 123154966773776))) (node (node (node (lf 5033287691) (lf 100067235512366) (lf 5033287691) (lf 5033287691)) (lf 3154468903) (lf 15101173905) (lf 2039929)) (node (node (lf 47830836387863) (lf 133055269191766) (lf 47830836387863) (lf 47830836387863)) (lf 3825639445) (lf 53332287348821) (lf 3522841)) (node (lf 8117414157133615939732) (lf 138001394393267) (lf 123709890863261) (lf 3318163)) (node (lf 1482925) (lf 811075) (lf 1135039063399366860) (lf 14630469656))) (node (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 118211795902611) (lf 1121530463204868280)) (node (node (lf 963857191810515078) (lf 138553498501216) (lf 963857191810515078) (lf 963857191810515078)) (lf 31339772796951) (lf 1008925627905638600) (lf 3309863)) (node (lf 18144022470673) (lf 35738222026781) (lf 123709823844512) (lf 3506547)) (node (lf 1384489) (lf 1761479) (lf 64329148424243) (lf 119857237147676))) (node (node (node (lf 3422724115) (lf 12483076154) (lf 3422724115) (lf 3422724115)) (lf 132503030833297) (lf 7852433491) (lf 139105067180221)) (node (node (lf 50029859659787) (lf 136355548954736) (lf 50029859659787) (lf 50029859659787)) (lf 35737953558569) (lf 120410684874907) (lf 3350935)) (node (lf 53328528744465) (lf 139100906021037) (lf 16577519783) (lf 3416479)) (node (lf 58827831877675) (lf 58829979623499) (lf 9076897096180008894642) (lf 123155906297886))))) (node (node (node (node (node (lf 1138823) (lf 136350046027806) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 14698504331) (lf 68727597867093)) (node (node (lf 5570256915) (lf 136351925076026) (lf 5570256915) (lf 5570256915)) (lf 8855301943827497320592) (lf 14832804051) (lf 1139548161054703836)) (node (lf 102815008792731) (lf 66524816023605) (lf 1126020867820175514) (lf 3522881)) (node (lf 123705863954589) (lf 139101174472877) (lf 135255098441894) (lf 9663873040))) (node (node (node (lf 10134560903) (lf 1876003) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 1654982) (lf 9298262528114529304756)) (node (node (lf 10182981059645553156114) (lf 868419) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133603213598867) (lf 119311441748119) (lf 3514795)) (node (lf 51129237069845) (lf 1116998273120780456) (lf 123709890977997) (lf 3359063)) (node (lf 1368227) (lf 106115557171361) (lf 7181459499) (lf 136349106503696))) (node (node (node (lf 11476770955) (lf 119858445107246) (lf 11476770955) (lf 11476770955)) (lf 96768768688294) (lf 16175079569) (lf 1693419987324829752)) (node (node (lf 47830836371463) (lf 14630600794) (lf 47830836371463) (lf 47830836371463)) (lf 12685058227) (lf 66526426882121) (lf 3408159)) (node (lf 1288047087694594070) (lf 138001260109995) (lf 9298167940976811344028) (lf 3514795)) (node (lf 30239724199943) (lf 1745097) (lf 876591) (lf 16241279000))) (node (node (node (lf 17043571204103) (lf 15369420854) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783085) (lf 120410953375891) (lf 16846315707)) (node (node (lf 48932092846101) (lf 16241279077) (lf 48932092846101) (lf 48932092846101)) (lf 101717107957927) (lf 51133398212635) (lf 3277107)) (node (lf 53328528793625) (lf 68723839311925) (lf 860261) (lf 3252619)) (node (lf 3288670217) (lf 7047028807) (lf 135806129692851) (lf 133051376877596)))) (node (node (node (node (lf 1335435) (lf 12214255651) (lf 1335435) (lf 1335435)) (lf 1417261) (lf 7315628109) (lf 139104933028083)) (node (node (lf 14161191059) (lf 119859653066816) (lf 14161191059) (lf 14161191059)) (lf 63225878470707) (lf 16443449557) (lf 1139544861982818492)) (node (lf 102814874558603) (lf 66524279021593) (lf 53332555817045) (lf 3227973)) (node (lf 106113677893777) (lf 7084401006900703232156) (lf 16175145161) (lf 95667175669776))) (node (node (node (lf 22541666230281) (lf 16107462768) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 1843401) (lf 16712130743)) (node (node (lf 117110136348821) (lf 16912449603) (lf 117110136348821) (lf 117110136348821)) (lf 8929061900174174208146) (lf 135804116066455) (lf 3244303)) (node (lf 103914386186381) (lf 33539064422427) (lf 121510733455517) (lf 3539287)) (node (lf 10773348927599370633250) (lf 106115490054320) (lf 68726792478797) (lf 1335320))) (node (node (node (lf 13624500363) (lf 11677810734) (lf 13624500363) (lf 13624500363)) (lf 11745444006) (lf 63228026216531) (lf 136905641238713)) (node (node (lf 118208171532435) (lf 138553095848026) (lf 118208171532435) (lf 118208171532435)) (lf 12416622741) (lf 123709622509781) (lf 3178789)) (node (lf 88521357615255) (lf 1126003273486450858) (lf 193520556802136) (lf 3178857)) (node (lf 100616656707719) (lf 1876181) (lf 7584161841) (lf 10940022812))) (node (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 981902380739747986) (lf 68727329235005)) (node (node (lf 32437673631771) (lf 16912449637) (lf 32437673631771) (lf 32437673631771)) (lf 100617327796375) (lf 1558295504352788506) (lf 3506487)) (node (lf 18143888220177) (lf 106115557187765) (lf 1908965) (lf 3449251)) (node (lf 12416524455) (lf 14564270279) (lf 134706483716307) (lf 95668115193886)))) (node (node (node (node (lf 1006706695) (lf 12886237248) (lf 1006706695) (lf 1006706695)) (lf 4094042157) (lf 14832738507) (lf 139104664576181)) (node (node (lf 12013756563) (lf 131954281152576) (lf 12013756563) (lf 12013756563)) (lf 102816619602099) (lf 16443416725) (lf 3187075)) (node (lf 120407194820755) (lf 136902151184567) (lf 68725718605909) (lf 3162439)) (node (lf 864779649745649808) (lf 1581121) (lf 136905372803273) (lf 9664225296))) (node (node (node (lf 2885787659) (lf 16644333688) (lf 2885787659) (lf 2885787659)) (lf 26941189316623) (lf 1843345) (lf 2023639)) (node (node (lf 17044108140563) (lf 15369683030) (lf 17044108140563) (lf 17044108140563)) (lf 3557187605) (lf 1108004270018969750) (lf 3375385)) (node (lf 121508719763613) (lf 1414163272302936090) (lf 139103322218709) (lf 3490139)) (node (lf 1417385) (lf 581699) (lf 139104396091597) (lf 12885426200))) (node (node (node (lf 86321394720907) (lf 138550143057966) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622097) (lf 102158438020455122562727954) (lf 1121531563521933496)) (node (node (lf 118209782210711) (lf 131956428636256) (lf 118209782210711) (lf 118209782210711)) (lf 16443154581) (lf 136903762043081) (lf 3309861)) (node (lf 10671571094) (lf 1548349) (lf 15101305049) (lf 3359091)) (node (lf 11745419399) (lf 14430052551) (lf 16175145137) (lf 105563585773596))) (node (node (node (lf 792721505079361672) (lf 117660227125306) (lf 792721505079361672) (lf 792721505079361672)) (lf 132503030849681) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 32437673615379) (lf 16643981418) (lf 32437673615379) (lf 32437673615379)) (lf 1107986125593821334) (lf 138003542139083) (lf 3440955)) (node (lf 53328528777233) (lf 103916399665309) (lf 16577798311) (lf 3219847)) (node (lf 12416524425) (lf 1646729) (lf 9224480056519836844242) (lf 10603749406)))) (node (node (node (node (lf 4764852231) (lf 14630469667) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 1679501) (lf 136905641074869)) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (lf 133603213615283) (lf 12617969311018801217558) (lf 3293443)) (node (lf 120409073868947) (lf 864792845495992488) (lf 68725987057741) (lf 3375437)) (node (lf 319523) (lf 1441187618913386528) (lf 7315742795) (lf 15369109520))) (node (node (node (lf 2885902347) (lf 102266258800686) (lf 2885902347) (lf 2885902347)) (lf 3154468879) (lf 16174915729) (lf 66528305946681)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (lf 7852204085) (lf 48934106603545) (lf 3244315)) (node (lf 8117414157133615939724) (lf 103916399583387) (lf 139103322218653) (lf 3375457)) (node (lf 1876141) (lf 598083) (lf 1080994217999302828) (lf 15033171992))) (node (node (node (lf 918828891648401546) (lf 117659958689846) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416572945) (lf 133605361361107) (lf 16980599027)) (node (node (lf 963870386419851410) (lf 868453) (lf 963870386419851410) (lf 963870386419851410)) (lf 1396146674501828646) (lf 1117012018962530504) (lf 3244331)) (node (lf 35736342749213) (lf 68723839311931) (lf 1859683) (lf 3539315)) (node (lf 3288670247) (lf 14430036103) (lf 1666395641519816786) (lf 123155772080156))) (node (node (node (lf 5570207763) (lf 15369453626) (lf 5570207763) (lf 5570207763)) (lf 106114751733905) (lf 5704933397) (lf 139104664527069)) (node (node (lf 50031738740763) (lf 138554572243056) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558553) (lf 138003407790235) (lf 3375425)) (node (lf 53330676293657) (lf 139100906021021) (lf 135255501324486) (lf 3441021)) (node (lf 58827831894059) (lf 58829979607051) (lf 9224480055968940048562) (lf 15369224222))))) (node (node (node (node (node (lf 1204359) (lf 138549069316126) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 119860459298954) (lf 68727597867061)) (node (node (lf 5570453523) (lf 138550948364346) (lf 5570453523) (lf 5570453523)) (lf 8855301943827497287824) (lf 16443416787) (lf 1139548161054703804)) (node (lf 120407194837147) (lf 35737953443865) (lf 9224362949183415074970) (lf 3547567)) (node (lf 106113677910161) (lf 139101174472861) (lf 1908841) (lf 85771570872336))) (node (node (node (lf 11208417415) (lf 868387) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 1843405) (lf 16712130803)) (node (node (lf 99516339626131) (lf 16107044931) (lf 99516339626131) (lf 99516339626131)) (lf 6863008549520194945170) (lf 119311441649815) (lf 3547567)) (node (lf 51131384569877) (lf 1116998273120764072) (lf 139103322218715) (lf 3408215)) (node (lf 1400995) (lf 106115557105825) (lf 7181262891) (lf 138548129792016))) (node (node (node (lf 13624254603) (lf 123156980039726) (lf 13624254603) (lf 13624254603)) (lf 96768768688294) (lf 1080987069563076752) (lf 136905775554745)) (node (node (lf 47832447049751) (lf 131956025983066) (lf 47832447049751) (lf 47832447049751)) (lf 12148170901) (lf 48934106505241) (lf 3440927)) (node (lf 1288047087694594062) (lf 138001260109979) (lf 9298167940976811278492) (lf 3539297)) (node (lf 10846892702916925472774) (lf 1876169) (lf 1974385) (lf 16643981336))) (node (node (node (lf 25840603766799) (lf 12214681654) (lf 25840603766799) (lf 25840603766799)) (lf 97318524526737) (lf 133605092909203) (lf 16846119099)) (node (node (lf 84628054252200188107210772) (lf 16242221170) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107957911) (lf 1558296054712647754) (lf 3359031)) (node (lf 35736342749201) (lf 35738221912093) (lf 893029) (lf 3375481)) (node (lf 7046832169) (lf 7047159881) (lf 138005152948451) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 7315496973) (lf 136905641320661)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 92484965266054652776169490) (lf 14564368533) (lf 2056439)) (node (lf 120407060603019) (lf 106115288719541) (lf 53332555817037) (lf 3260741)) (node (lf 123705863938193) (lf 9298023808194401697964) (lf 16175145129) (lf 100065222246416))) (node (node (node (lf 40133852274697) (lf 16241279011) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 1974473) (lf 2023667)) (node (node (lf 98966516703378) (lf 119861129461846) (lf 98966516703378) (lf 98966516703378)) (lf 1482805) (lf 1108004270019068102) (lf 3522833)) (node (lf 121506572230797) (lf 32439015923739) (lf 139103053766861) (lf 3359067)) (node (lf 1384611) (lf 106115490054304) (lf 68726792478765) (lf 11677319192))) (node (node (node (lf 909820593553113227) (lf 131953073193006) (lf 909820593553113227) (lf 909820593553113227)) (lf 1450033) (lf 63227757748243) (lf 136905641107641)) (node (node (lf 118209782145171) (lf 15033213024) (lf 118209782145171) (lf 118209782145171)) (lf 16443187381) (lf 136903762043093) (lf 3195173)) (node (lf 87971601793174) (lf 1126003273486450842) (lf 1585320401323098144) (lf 3211625)) (node (lf 12282306727) (lf 125358554317000) (lf 16175177961) (lf 95667980976156))) (node (node (node (lf 10035244966473436872712) (lf 138550679928886) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 132503030849705) (lf 1089988771796639890) (lf 1711436585663037532)) (node (node (lf 50029859676187) (lf 16913309820) (lf 50029859676187) (lf 50029859676187)) (lf 1107986675685277862) (lf 121510733439179) (lf 3522871)) (node (lf 35736342732825) (lf 106115557187757) (lf 1941733) (lf 3506553)) (node (lf 15637749927) (lf 15638012103) (lf 138005018599635) (lf 100066161770526)))) (node (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (lf 3288702989) (lf 15906480331) (lf 134706483601589)) (node (node (lf 14161240211) (lf 133053792796736) (lf 14161240211) (lf 14161240211)) (lf 100617462112403) (lf 9003002018649834406036) (lf 3227907)) (node (lf 102815008776331) (lf 136901614297257) (lf 68725718605901) (lf 3211591)) (node (lf 1008894837821505680) (lf 11806208974138999439392) (lf 136905372803241) (lf 117657408552976))) (node (node (node (lf 1812062219) (lf 16912449571) (lf 1812062219) (lf 1812062219)) (lf 3288719399) (lf 1974417) (lf 2023607)) (node (node (lf 17044108140551) (lf 14362165334) (lf 17044108140551) (lf 17044108140551)) (lf 7852171315) (lf 1108003719927611542) (lf 3424537)) (node (lf 6936696433977169445004) (lf 1414162721943142426) (lf 123709890928797) (lf 3539291)) (node (lf 1482921) (lf 614467) (lf 139104396091565) (lf 548888))) (node (node (node (lf 95117487743115) (lf 102266795671606) (lf 95117487743115) (lf 95117487743115)) (lf 62126769446959) (lf 120410953392339) (lf 1121531563521802424)) (node (node (lf 118209782145159) (lf 133055940280416) (lf 118209782145159) (lf 118209782145159)) (lf 9002857885867424759956) (lf 136904298930389) (lf 3326245)) (node (lf 1318945) (lf 35738222026805) (lf 15101304993) (lf 3391859)) (node (lf 12282290311) (lf 1646791) (lf 132506990739632) (lf 10469531676))) (node (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 5973385299) (lf 139105067245805)) (node (node (lf 50029859659795) (lf 16912449642) (lf 50029859659795) (lf 50029859659795)) (lf 1515577) (lf 121510733373595) (lf 3506491)) (node (lf 53330676293661) (lf 139100906021045) (lf 15637995687) (lf 3375485)) (node (lf 15637881001) (lf 15638143177) (lf 9224480056519836844210) (lf 117658348077086)))) (node (node (node (node (lf 2617434119) (lf 14631067738) (lf 2617434119) (lf 2617434119)) (lf 11611234445) (lf 15906611405) (lf 139104664330421)) (node (node (lf 15944596496403) (lf 14630469699) (lf 15944596496403) (lf 15944596496403)) (lf 102816619585683) (lf 1540279456911474710) (lf 3326211)) (node (lf 120409073868939) (lf 9150449853405433594024) (lf 68725987057693) (lf 3162451)) (node (lf 352291) (lf 1441187618644951072) (lf 7315742763) (lf 9664544784))) (node (node (node (lf 5033385995) (lf 105564793733166) (lf 5033385995) (lf 5033385995)) (lf 3154436111) (lf 16175079625) (lf 1693419988130267224)) (node (node (lf 30238650327059) (lf 138552827412566) (lf 30238650327059) (lf 30238650327059)) (lf 4094074901) (lf 53332287348809) (lf 3391773)) (node (lf 8117414155484147122316) (lf 138001394393259) (lf 139103053717661) (lf 3408225)) (node (lf 1876149) (lf 630857) (lf 1135037413527748780) (lf 1875992))) (node (node (node (lf 918828892453707914) (lf 119858981978166) (lf 918828892453707914) (lf 918828892453707914)) (lf 62126769446953) (lf 120410819158163) (lf 16980599003)) (node (node (lf 963870385950048390) (lf 1876074) (lf 963870385950048390) (lf 963870385950048390)) (lf 1396146674501828630) (lf 1117015867454570696) (lf 3326251)) (node (lf 53328528793629) (lf 68723570860085) (lf 13060772240729089523746) (lf 3178869)) (node (lf 3825541159) (lf 1630343) (lf 1666395641519816754) (lf 15369207836))) (node (node (node (lf 1812127763) (lf 12483117114) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 5973385237) (lf 139104664527037)) (node (node (lf 85232590957988797898440714) (lf 136355683172466) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524816023607) (lf 1126020867820241098) (lf 3408193)) (node (lf 53330676293649) (lf 106115557138589) (lf 135255501324454) (lf 3506557)) (node (lf 90068884478223274941366282) (lf 12175328511995280900106) (lf 2007157) (lf 10604068894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x96612c8261107d 0x9643c682570f25 0x9661f883ce84af 0x1b0a482c3eb0849) (w 0x241e37e86c38f06 0x241c1ce4909828a 0x235426587c29217 0x3f40a2490d91f6)) (q (w 0x1c163538704921f 0x1a943814911873e 0x1daa489c6c9073e 0x245e38089158eda) (w 0x1d0248cc3f109c1 0x24763b5891b8eda 0x2486321891f8aa6 0x1cf2491c16b0aa5))) (q (q (w 0x1e0c3b349258d86 0x24a61858642924f 0x1bc2495c7830e79 0x249c37346f18f06) (w 0x24b626587b8924f 0x1662497c2f705e1 0x104c12c493183de 0x10ac21883ce9267)) (q (w 0x24d618587c08863 0x1b2a49bc6a50edd 0x13243de46cb8d4e 0x231c28987e29273) (w 0x24f6063890e9277 0xd6c3f1493f82d6 0x250e0bd85529283 0x10924a2c0fd028d)))) (q (q (q (w 0x59c3cd49479266 0x1704440494982d6 0x6a415280109297 0x253e0c48152929b) (w 0x1b34371c7730dc5 0x5524a8c1ad0522 0xbfc16e495381aa 0x255e1ae839892ab)) (q (w 0x2566303835f0ce1 0x12d24adc41b0bad 0xa9a4aec3eb07e2 0x884343495f8586) (w 0x1bc437e4961843a 0x25960c5815292c7 0x24ca4b3c6c70291 0x140c2ad89698906))) (q (q (w 0x1d94386496b8a0a 0x15fa386c3c10e72 0x18b42c5873983a6 0x226444a883f10b2) (w 0xe74483814892db 0x1de43bd873e92df 0xdf4330834e92e3 0x25d631a869092e7)) (q (w 0x1d0a4bbc81b0021 0x25ee38189798e8a 0x1a8c375497d8aa2 0x15424c0c2e112ff) (w 0x1dec37f4983924a 0x261e1ce89858ef2 0x2626085810f0021 0x1cf4397c7830e5d))))) (q (q (q (q (w 0x263635286f69317 0x1b14379c77b0de5 0x26364c68734931f 0x2626409898910ed) (w 0x43440fc81f0021 0x26264c481110212 0xe723bbc72f0eed 0x20e4008499192fa)) (q (w 0x205640a80109327 0x42411c8230021 0x40408188139026 0x1acc3a986d2932b) (w 0xe42051c0a3035a 0x265e1d783b30446 0x14d44ccc42d079d 0x26762ad899b8a72))) (q (q (w 0xf3a4ccc5251331 0x14124cfc5390a6a 0x268632f852f0802 0x12ba4d1c1d30489) (w 0xe724d2c4630c62 0x109c1e749a792f6 0x26ae3c186e69353 0x190a4d6c92705c1)) (q (w 0x245c3214937926e 0x26c64d586fc935f 0x18e417849b385c2 0x26de1458332936b) (w 0xb844dcc6a50dd9 0x15c434249bb8d92 0x1db439449bd8ade 0x12844e0c6c7137f)))) (q (q (q (w 0x27163c187249387 0x25fc36349c78ece 0x1b244dc82e29393 0x203e40780109397) (w 0x92249bc9370e55 0x9941d849cd8406 0x217417f88bc939f 0x74c17a49d19116)) (q (w 0x275629783ce93a7 0x218442e84c110d9 0x27664e2873c93af 0x1b223bcc77b0ef1) (w 0xbfc46c46a58d4a 0x702364c861111e 0x1a6c37249db84ca 0x70234dc6d30526))) (q (q (w 0xf0240dc8b51036 0x15c434349dd8e12 0x20e40e049df8ade 0x1a8436b483991de) (w 0x81412646a1835a 0x278631986908daf 0x140a392c7250941 0x183432b49e38126)) (q (w 0x279e330869093cb 0xd3a4edc26b13b5 0x6a417a49e986e6 0x45c0aa49eb834a) (w 0x27be13983ac93db 0x27c63e085c50f5d 0xccc4f9c6f30dd1 0x197c34849f585c6)))))) (q (q (q (q (q (w 0x27e621f899e93ef 0x1c9c4fdc77b0e61 0x23f24ffc4e913fb 0x9cc47e4a018866) (w 0x162c45c4a0390aa 0x72c2c78582940b 0x1bac3b68966940f 0x259e13c83b08dd7)) (q (w 0x6a41774a09870a 0xb141774a0b834a 0x283e4e18148941b 0x282c0e98a0d13b5) (w 0x282e20284fe93b7 0x283640085c10ffd 0x932508c1d30b05 0x28560268a1383a6))) (q (q (w 0x285e1ae835b0fd1 0x28663f2835b1105 0x1994446844d112d 0x244c0a44a1b8cce) (w 0x287640580109227 0x27ae31c89eb0021 0x287e3ee80ef1181 0x12c2510c2050491)) (q (w 0x17ac1564a2388b6 0xa541a64a258592 0x15c432a4a2786da 0x104c2234a298ada) (w 0x213a515c42507e2 0x2132516c8f10b8a 0x28b4517c5c30b82 0x210c2608852945b)))) (q (q (q (w 0x28ce2e288d29463 0x14644604a35908e 0x111a51bc7dd11b6 0x190a51cc3c50792) (w 0x7f419a4a3b8c02 0x6dc1904a3d86c6 0x6ec1914321864a 0x9541cf4325836a)) (q (w 0x1d663b68758947f 0x104c2034a418dea 0x1d563c187549487 0x7dc2eb841b0b7d) (w 0x26141cd4a458372 0x19ca524c673148f 0x1dec3744a4b930a 0xe42527c757149b))) (q (q (w 0x1a8c3be4a518596 0x42351c76b0ce6 0x16fa3b5c0d3019a 0x18bc45d45bf8ade) (w 0xb2c1a7477d8c6a 0x258c1994a538586 0x5f43dc4a558736 0x29663b9869294af)) (q (w 0x296e0d680030d9a 0x190a52ec5870c81 0x18044024a5f8996 0x1d5e3bd875694c3) (w 0x22f2531c7550ecd 0x1df445f86010c52 0x236418087bc94cb 0x18a431a88bc94cf))))) (q (q (q (q (w 0x23d417f889294d3 0x2986530880694d7 0x22ea536c2fd0f71 0xa537c6270c56) (w 0x552349c6950d26 0x1a56347811513c6 0x19124f1c6010bc1 0x29ce1708a71924e)) (q (w 0x160253ac21b0415 0xc2c3dc4a778846 0x93453a824a94f3 0x6940d3824c94f7) (w 0xbfc3e34a7b94f6 0x258c19a4a7d85fa 0x22140fe885294ff 0x20ec17f883e9503))) (q (q (w 0x2a1617e88569507 0xf3a543c11b0a05 0x1a9c37c4a89885e 0x1be630086728d4f) (w 0x223a52fc30114bd 0xbfc1cf4a8b873e 0x2a3e48e8644951b 0x70c548c1f90499)) (q (w 0x27ce4f982dc9527 0x1fca54ac3010f71 0x18ac42e4a9785fe 0x14ac4ea4a998c5a) (w 0x188a54dc4ff13ab 0x26c416f4a9d891a 0x1a22550c39b153f 0x2a962858aa38bfe)))) (q (q (q (w 0x922553c11d0a05 0x922554c221044e 0x922555c21d0446 0x1241264aad83d6) (w 0xcca558ca7b155f 0x121c2374ab3851a 0x2ade13e8074956b 0x1a2a55cc5d30b79)) (q (w 0x1dcc38f4abb8922 0x62c0a7471f8e12 0x26662918998957b 0x1e8255fc3730d11) (w 0x95e12b884f04aa 0x19d2427c1c305c1 0xc0444c4ac18b56 0x2b1601381549587))) (q (q (w 0x12c41ea84cd079d 0xf5425a4ac7896e 0x118c28443d589a2 0xf6c2124ac98cc6) (w 0x2b3629283ce9597 0x1902567c3630fa9 0xac25b49ad935a 0x122c1e74ad1804e)) (q (w 0x2b5608a815495a7 0x12d256bc1bb0511 0x12341e7496992d2 0x133426883ce95b3) (w 0x2b761ee84b695b7 0x1cc226cc4d9079d 0x6d41934a4d949a 0x1964167862495bf))))))) (q (q (q (q (q (q (w 0x148c5664ae18ca6 0x2b96333869095c7 0xa12573c4c90c85 0x1962142c287036a) (w 0x80c14481f103e6 0x1902143c24b049a 0x10b44d44ae98bfe 0x1eb63d680109353)) (q (w 0x2bae1d982cb0761 0xf040018a590e11 0xa9c16283ae8e13 0x6bc008495f92be) (w 0xebc0f88322835f 0x10fc1e74a598762 0x194c2b88ae095db 0x137420c855a95df))) (q (q (w 0x259226ec3c30792 0x156a578c151011e 0x12343424af387e2 0x22bc07987d895eb) (w 0x20ec17e87ae95ef 0x2bee0c4815095f3 0x153a57ec09301bd 0xf242a349a7934e)) (q (w 0x18cc17a45458a8a 0x189c4f245478542 0x2bfe293868893cb 0x2c0632981f70cad) (w 0x2c0e41d80670f1d 0x153a34dc69b0359 0x2c1e0a28b05924a 0x2b2427f80eb0a16)))) (q (q (q (w 0x140a564c4630cc6 0x512584c509082a 0xa5c1784b0b8176 0x2c3e3bd86c4961b) (w 0xb6016830d01d1 0xa342748a4d05bd 0xfac2c1430d889a 0x263c19a4a4d87e6)) (q (w 0x2c4e0768b0b1623 0xe6a375c6eb05bd 0x26bc1cd4b1586d6 0x2c5e08d834e935f) (w 0x161c58cc5ff0c7d 0x175a58dc57d0bea 0x27642a94b1d84fe 0x1cc2590c4a1163f))) (q (q (w 0x13ac4878731961e 0x18a432a4b0f81fa 0x136626b84d89647 0x702576c43915d9) (w 0x7540e580110406 0x175c2dc83ce964b 0xb4c1a645b987e2 0x24942a94b278592)) (q (w 0x512595c1471653 0x130c4e14b2d81da 0x1a42597cb0b0176 0x56c3d44b318cca) (w 0x19743424b338f0a 0x2cde1ed84b6966b 0x93259cc51109d5 0x262c2a74aad955a))))) (q (q (q (q (w 0x2c2c3d74b3b89d2 0x1a7c37d871a967b 0x54259fc00307fe 0xa2c2fc4b41820e) (w 0x2d160b287ae9687 0xb7c4dcc9b90e55 0x27264e482de968f 0x246c2a74b49828a)) (q (w 0x27040a447298e52 0x5125a5c49f1237 0x270c0a24b4d9652 0x1f3a5a7c0c71387) (w 0x5940b887ed0206 0x73c2c7857e96a3 0x2d56265854e96a7 0xeba5abc17b0f5d))) (q (q (w 0x1e0c3924b59870e 0x1e0e05d87ae8e4b 0x1eba5a2cb450fd9 0x1c4c1e04b5b8996) (w 0x2d760be87ae8e27 0x1b9a5afca5f0f5d 0xc0432246e79256 0x2f40be8b209257)) (q (w 0x2d8e26187ae96c3 0x2c52395c7450e55 0x1bba5b2c7470e0a 0xa425846ef8e0e) (w 0x2d8c4214b67895e 0x2dae1ae883e96d3 0x1d0c3a2877f0ce9 0x2db613f83ac8e87)))) (q (q (q (w 0x5125b7c6ef05c5 0xc2c3d74b71818e 0x2dd60f882f296e7 0x1d045bbc9bf093d) (w 0x15fc0f6865896f3 0x73c2bf4b7b8b26 0x15325bfc59316fb 0xf7c2c24b818e7a)) (q (w 0x15f449885849707 0x2e162c586529263 0x2d125c3c60d1669 0xcda3b5c80b0ed6) (w 0x3f4275480b81fa 0x12844ec854c968b 0x2e2e27084b09713 0xe6a388c7110781))) (q (q (w 0x1c7c1e04b8d9506 0x1cd63a287348e3f 0xb7a5c7c11f0a11 0x2e3441f4b91818e) (w 0x2e4e2958b34971b 0x20fa5b2cb650a9d 0x245c1cd4b9596e6 0x2e5e29a8b34922f)) (q (w 0x1a1442a4b998c26 0x2e76063883a9737 0xd3a5cfc3550759 0x161c31f4ba186e2) (w 0x2e9631786909747 0x195a5d3c3db095d 0x6a41564ba9862a 0x7660d281d8855b)))))) (q (q (q (q (q (w 0x1892311c5710c45 0x6ac2b046258ae2 0xaae0d482aa8ac3 0x82a103c1a7040d) (w 0x69c104420b834e 0x18862b886208413 0xa9a154c1a90551 0x15bc2de42a78352)) (q (w 0x16662b685988b7b 0x28922ddc56f0b75 0x18dc5084a258352 0x95e1ca82569423) (w 0x29d254ec5711539 0x18a45c24a75834e 0x2cde31a8b36970b 0x16220ffc19f03fd))) (q (q (w 0xedc1ff45898aca 0x182e2b4860a87ff 0xa4a304c5690c11 0x68414842938342) (w 0xa3e0d0828e8523 0x11522b3c5670b65 0xee422844558772 0x114e1dc845288a3)) (q (w 0xf4a0e3c19d038d 0x68c2af43d3876a 0x16ce2b78ab88abf 0x2dfa55cc65f15fd) (w 0x18cc5984aff8c5a 0x2dfe54a88bc9663 0x2dea4afc1a912bd 0x6844a84b7b8c52)))) (q (q (q (w 0x25461d189da8343 0x2cfa4edc1a71649 0x130c5b04b25876e 0x1a7634e8002967f) (w 0xa34fc69f0005 0x1a6400146978d2e 0x1a6636681ac8007 0x6b2366c6cf0359)) (q (w 0x1b4c0d646cf8da2 0x6b636a81ac8da3 0xf02369c70b0781 0x1c7420843c18e1e) (w 0x1afe3bd86be8823 0x1ae235bc76d0d6d 0x1c1c35746b98e8a 0x1aee38386ba8d5f))) (q (q (w 0x1d22360c7070d81 0x1dcc38a46d58ee6 0x1b663b986d88e0f 0x1b4a366c7750d99) (w 0x1d9434b46d38eea 0x1b3e3b286ce8d2f 0x1b42001c7530005 0x1d4c1e046d18ea6)) (q (w 0x1a7639d869c8783 0x1b7a385c73b0e21 0x1bec34f46df8df6 0x6960d280108d3f) (w 0x420d9c1b30021 0x69c00841ab8356 0x6a60d48010834f 0x420d8c1b10021))))) (q (q (q (q (w 0x1fac00846fb902e 0x1c4641880108e1f 0x4238ac82d0021 0x20d4008471d8f9a) (w 0x1d1641480108e77 0x702008c78b0021 0x340e040098012 0x3e00781c0801b)) (q (w 0x7062b183bb0abd 0x16ca2afc56b0ac1 0x18dc4a845618836 0x1d260ac8b128b67) (w 0xcca3a9c165165d 0x197434847658de6 0x1dce33186908edb 0x1dd600680090351))) (q (q (w 0x8223bdc35b0735 0x874104478b8092 0x127a3e6c353069e 0x1b123f5c643138e) (w 0x3bc5b847658eca 0x17dc24385fc902f 0x20a62198a2c8bef 0x1a24416c22b0b79)) (q (w 0xd3a41acb971063 0xda43504951820a 0x2cbe3078b849627 0x28725b0c3830761) (w 0x2e5e006800f0012 0x2eae2c381c30b05 0x1c0904bad87a2 0x2ec60778b0a975f)))) (q (q (q (w 0xbc22cfc59f0669 0x24ba5d9c2a30196 0x13245bb492f8516 0xdcc3454b778d8e) (w 0x2e7e17b8b9e976b 0x2ede06780d71439 0x2e9259ecb3d0fd9 0x135c5974bb98cc6)) (q (w 0x2ef60a887ec9777 0x1a423f5c0bd0fd5 0xc6c5cb4bbf8c52 0x13a25e0c84b0632) (w 0x1c141d04bc38e62 0x241c1cd47818f02 0x2f1e2438688978b 0x19ca5e4c28d1691))) (q (q (w 0x180428c836b130e 0x2f2e0a287ec930f 0x261a5e6c37d0d11 0x2ec5bb4bcf82e6) (w 0x2f4605e849e96ef 0x190a3f5c3010fd5 0x5845a546a38d46 0x1a425e9c4c90176)) (q (w 0x1c2c3a84bd58c6e 0x1d3c2c445678ace 0x146452547518d9a 0x12c50e4a4b962a) (w 0x2d9c27f8503011e 0x190a5b3c4570962 0x2c2a5ebc2df0bb6 0x2dcc1cd4bd982c2)))))))) (q (q (q (q (q (q (q (w 0x28725b9c83f06ba 0xec25edc119022a 0x1a125eec27906de 0x2f7e30c88319062) (w 0x2f86077851909d1 0x2e6e2ff86011735 0x1a1434582d30c45 0x2e5e4258b9697c7)) (q (w 0x114a5f2c177134d 0x70c2bf471f8e3e 0x7a42c44be78b0e 0x14fc2a083ce97d3) (w 0x2bd62458af48a83 0x2d741cd4beb97c6 0xd541c3883f172a 0xec25aec48d0d1a))) (q (q (w 0x24c2384bed870e 0x15f25f7c4b5095e 0xf6431a858d8b1a 0x2fce5ad885297e3) (w 0xe1c5fac2810761 0x5c441f878d0f9e 0x2fde0ab817d02f6 0x15f25fcc1c10bbd)) (q (w 0xfcc2eb4bfb87b2 0x2fde5fb87ae97fb 0x197430984590be9 0x2ec3f64bff8c62) (w 0x30061d781830f5e 0x2fa631f8be90c85 0xb6c6008b6b051d 0xace159835505ee)))) (q (q (q (w 0x2fa25b5c18d0761 0x28723a7c6d30e9e 0x18dc1784be98216 0x178414582db1076) (w 0x3002601c2f70166 0xfb42704c01870e 0x300e601849e980b 0x301e33989710a9d)) (q (w 0x30261cd897b0a9d 0x15fa605c6db038d 0xd42606c58507de 0xd6c5f24c0f86e6) (w 0x30461f084b497cb 0xd44609c2c50555 0x260c0a24c1586a6 0x20ec18082de982f))) (q (q (w 0x306e14582a11833 0x11ba60ec10d06a1 0x26da60fc505012e 0x198c28185f901d6) (w 0x2bb4266855a936f 0xf141f58bee9843 0x309622485e09847 0x309e31982a105dd)) (q (w 0xf3a614c2f70735 0x2c8a298c5310a5a 0xe6c33982f70bfe 0x1d1c39f87050ef2) (w 0x1b740ff4c2b8aa2 0x162c61546cf8d9e 0x2ef60ab8bbc8dbb 0x1542615c3150759))))) (q (q (q (q (w 0x147c1b187438e86 0x15f401581d8985b 0xb0c1564c2f8afe 0x75c618c2f505e6) (w 0x133c1e74c3381a2 0x16442be4c3589aa 0x18a42c88bfa986f 0x2e142488ae097f7)) (q (w 0x962570c58b0c52 0x13fa61cc48b0832 0xd741cd4c1f983e 0x30f61ae839c9877) (w 0x30fe30d83110ca9 0x310630d83770d11 0xaaa621c02701b1 0x31161a68351012a))) (q (q (w 0x311e0b280bb1641 0xbd2624c62b0d21 0xb4c3124c4b853e 0x313e1c5868a989b) (w 0x31461c4838b172d 0x2f2e05980d51795 0x314e25b857705e5 0x1a3262ac35d134d)) (q (w 0x2dec6174c5798a2 0x316e25289b498b3 0x136a62ec35d0db9 0x1a2262fc60f07e2) (w 0x2e40a24c618456 0x31964bc855298c7 0x2e02633c419079d 0x16dc3434b818a22)))) (q (q (q (w 0x31ae1b783ac98d3 0x542636c00501b1 0x162c5164c6f8302 0x31ce1ed857c98e3) (w 0x2ef45a8876b02a5 0x1dae0ab81650fda 0x5c43f68b410f9d 0x2d463d7815702ca)) (q (w 0x113424d89c51701 0x2f6c59e4b8190aa 0x30e4211850101d6 0x1b2c4e2849b0892) (w 0x212c2a787470e7a 0x2d441ef83d10972 0x12e41e88b81108a 0x15f4639884310a2))) (q (q (w 0x18a44238c710abe 0x30d42148a2c967b 0x157c2be4b819096 0x1cf44e2849b07a2) (w 0x210c2268c710a9a 0x12e442888471702 0x2ef62008c1e9703 0x2cf45c089f71089)) (q (w 0xefc1e94b3d8c52 0x1fc34f8b250e32 0x139c2748021007e 0x195a01fc49f0936) (w 0x1b34370407f8c3a 0x31c4639426384c6 0x121c1e743bf8abe 0x2c9630c83ce8dc3)))))) (q (q (q (q (q (w 0x130c0be87290935 0xf4418a87af107e 0x31c432c857d18b2 0xefc421844d0abe) (w 0x2e0659e8851108e 0xf3a5e8c4c317a1 0xf245de4bdb97be 0x20fc62e883c97bf)) (q (w 0x1a4418a8b570cce 0x10dc32c8c590f1a 0x27dc42a8a2d18e2 0x211459e88470abe) (w 0x2441a74b3d9702 0x2cf63148b3c9703 0x127c24d802107a5 0xfe226803e8043))) (q (q (w 0x173632285cd073d 0x2e5406a81970765 0x2e9c59b8c3916ba 0x76417b88471096) (w 0x101c27380050892 0x180442a842507f2 0x1cbc48a863f0c8a 0x1d1c39e87410e0a)) (q (w 0x214442988470a9a 0x21142c281ef0b0e 0xf3c21b85d50b9e 0x2cf41ed89310852) (w 0x212c2af8c7307e6 0x2e560678b3696bb 0x215462cc65f15e9 0x18fc22b8601174e)))) (q (q (q (w 0x173c2148915079e 0xfcc2a689310e82 0x31cc2c38b5b16ba 0x214c423884b07b6) (w 0x2d6e2af8851167a 0xf445aec3f90849 0x126c63bc4e718eb 0x153439e89c50e5e)) (q (w 0x2e2263cc845089a 0xf44371844f0566 0x1a642ee85df0f9e 0x166c1b1835f0afa) (w 0x190c2c381e90b5e 0x180431f866f0ce6 0x199c32f883d10aa 0x21520f4c8091092))) (q (q (w 0x18fc3008b9b13aa 0xace42585870b9e 0x1de448a81e90d21 0x1cf439f87410eaa) (w 0x210c5188c790a9a 0x2cf4429884716b6 0x7a6428884d0abe 0x7a21afc91d0a9d)) (q (w 0x176c16f444f8c6a 0x2f41808bd10b5f 0x1cf44e287470dde 0x2d6e0638148923b) (w 0x153a48ec91d0f5d 0xf945c44b9b97ee 0x177c3a7883b05b6 0x166c2d684750c6e))))) (q (q (q (q (w 0x19bc31f8643079e 0x1de448a8429085e 0x1cf439f87410eaa 0x171c42088491096) (w 0x213442a854d0c02 0xb6e4288843145a 0x20ec3a0891516bd 0x16942f14b5f8c6e)) (q (w 0x20ec48e8b5e98f3 0x28b416d8b9b0c6e 0x210c0f4885310a2 0x211c59e844f1462) (w 0xac615881a083d3 0xeba16dc18d075d 0x1d84304444f862a 0x105456946098e16))) (q (q (w 0x1fb43b58ac88e17 0x2edc06a87af080a 0x161c2c147618166 0x2b265d58644923b) (w 0xc5432a860f09b5 0x162c4238c5d107e 0x212c2148c34967b 0xbdc42785829737)) (q (w 0x183c2508b2307a2 0x210c3d784db017a 0x1cf441d86ef138a 0x211c2a78b3d0e8e) (w 0x2cf6332883d0b16 0x1ebc0bd84370f19 0x2e6c1f88b3d108e 0x2cf651681e910aa)))) (q (q (q (w 0x2cf659e8ba503d1 0x31ca5cdc4291511 0x162c5c28ba70bda 0x2eae23384b08bdb) (w 0x2cf42148b2f1511 0x2cf651681e91096 0x2da442984b90bd9 0x214c0f48847167a)) (q (w 0x24443a345ed945a 0x7a43b685ec9223 0xc0456482e08bdb 0x243c3f680d51076) (w 0x2b261ed8b370166 0x1994331883d108a 0x21143b08c18967b 0x2cc60d883d1592))) (q (q (w 0x2cf42fc828b166e 0x1b2c37789150ed6 0x1d043d78459091a 0x10bc2a683cf0e8e) (w 0x7a4423884b0852 0x1d8625c85ed145a 0x1dae212804b02a1 0x13ac3e7859d1859)) (q (w 0xcdc4ac82909593 0xc2d3859d0dca 0x3f4062806309d6 0xfc426f4291928a) (w 0x17b431d876112b3 0x2cf622c8b9a8ec3 0x2cea5b4c84b174e 0x3f448782910102))))))) (q (q (q (q (q (q (w 0x60c1d84081927a 0x5440c187ce8523 0x101c275804b01e6 0x1fb4214842507f2) (w 0x20f433188450102 0x1cbc39f87790cca 0x1d1c36586a70e7a 0x213421b878d0a9a)) (q (w 0x2154421863b1462 0x2dcc42088090bb2 0x1d1c3828665107a 0x215431d8a310a9a) (w 0x60c0758ac8976f 0x1284059815302aa 0x1fb45b98bb707a2 0x176440488410102))) (q (q (w 0x1c1421b878d1086 0x27143a386a70d96 0x2154426873d0e5e 0x28c42a6873f0ef2) (w 0x2114332883d0c76 0x10dc3c68b570cc6 0x211c3b08b690d22 0x1db42f68a2d03d2)) (q (w 0x2060f4862f03d2 0xd442f289610411 0x2e320f4c68f069e 0xfa2f6c35506e6) (w 0x153c39e89c50e5e 0xa3e372828e807f 0x31ca3b0c4c10aa5 0x1a3c1df478d8b16)))) (q (q (q (w 0x202648f863e877f 0x214c3008c730b0e 0x211c42a855f077e 0x2fca564c8510d1e) (w 0x211c4218ac9077e 0xf443c18b20877f 0x157c564cc710afa 0x18fc1f28b2096af)) (q (w 0x2104424891f0e9e 0x18043c18b698b8e 0x147428d8b5710a6 0x211c0408a2d0d1e) (w 0x2d8c42883bf10aa 0x20221dfc847077e 0x161c42987838c02 0x211c31a8c730f1a))) (q (q (w 0x2fca404c84310aa 0x210c40486350f1a 0x18a45644809908e 0x1cf42a94ac98abe) (w 0x282c5f4850296af 0x15f460183df0892 0x2dce31f86430b0e 0x2dca5c6c45f0a05)) (q (w 0x147c3e7850b123e 0x1d544e28511108a 0x211c040860116ae 0x18dc5ce8b6896e7) (w 0x2b24429860116e6 0x211c040851d0a36 0x28b442a855f1012 0x30ba564c851077e))))) (q (q (q (q (w 0x2dec314858b17aa 0x126456484b91462 0xefc516855f1012 0x2a821dfc851108e) (w 0x2be4404c35d051a 0x2cc06a883f1076 0x41c0a881550306 0x552550c667107a)) (q (w 0x2be62508ac98166 0x15f45b4cb1f07a2 0x28b42af868f0b16 0x1fb45508843020e) (w 0x211428f87cf077e 0x2154040851110a2 0xf9457c4b73908e 0x2104424863f0e9e))) (q (q (w 0x18045ab89c5123e 0x28b42e38b7310a6 0x1fb45508843020e 0x211428f87cf077e) (w 0x144428d851d10a2 0x2d8c42388550102 0x1fb44288aa11086 0x1f3c2888845077e)) (q (w 0x211c04088550a3e 0x28b422b8a888a37 0x141420085031096 0xefc3f681070a36) (w 0x2114285851f0f9e 0x211c04088550a22 0x2714564849e8e9f 0x11243a7884316ae)))) (q (q (q (w 0x142c083851b0a06 0x1f3c1df87ed108a 0x215404085110a3e 0x2efc51843bf908e) (w 0x211c28d874f077e 0x146e0eb8b82877f 0x75c3a7c3df0b05 0x21145dc83be923f)) (q (w 0x20442388550a22 0x2a862418470877f 0x18d425a8093174d 0x12345d34af987b6) (w 0x173c1e7868d090e 0x2fc40f78c510852 0x28b42af85850afa 0x1f3c1df850b1096))) (q (q (w 0x211c04088450a26 0x2dce42183db0c6a 0x2dee04b808f166d 0x2e762be83f71261) (w 0x2ede4ee87070041 0x126a5f4c72b0eb5 0x15f41e88bf3963e 0x2f8a601c6290b16)) (q (w 0x315a60cc3c90b6a 0x16142be81cf0b9e 0x17fc6008a830c6e 0xf94322863f05ee) (w 0x127c24d8bb707a2 0x1cf43a089c5122a 0x214c42088490aa6 0xefc2858a2d1806)))))) (q (q (q (q (q (w 0x144c3e7850d0a1e 0x2dcc22688470102 0x2d8c2af884510a2 0x7623e7c84716e6) (w 0x2cdc56880eb1796 0x1092424c6350a06 0x115c541c3cf0802 0xf6c32f884b1092)) (q (w 0x12e45b38a829093 0x2124361873d0aa6 0x31cc2c281ef07e6 0x212c31a83db0abe) (w 0x197c040850b108e 0x30da424c3bf0f9e 0x27dc1df484b87ae 0x2ca44234a838f9e))) (q (q (w 0xd545518b5e96c7 0x154c3a386a70666 0x1fb408d883d051a 0x214c41d8b6316e2) (w 0x211c54186290c6e 0x3ac42888491086 0x20428584490a06 0x2a0e1df87cf0cbe)) (q (w 0x20f41468c790661 0x2a8c41d83550bda 0xacc2be863716be 0xf44601842f10a6) (w 0x1d5448a849b145a 0x1d0438286a7138a 0x211c2a987470e7a 0x1f3c32f80810a16)))) (q (q (q (w 0x157c4248843077e 0xace5418851109a 0x28c42f6c62913ed 0xefc42388490566) (w 0x106c1e742b38f9e 0x1a1420d882c8f9f 0x1db4159482d8d12 0xc5c59143bf877e)) (q (w 0x18bc1df483d8b26 0xf242de42b38566 0x2126317876c877f 0x21542888b511089) (w 0x20642380810566 0x126a426c44d093d 0x2fdc0404853889a 0x2064238a2d0566))) (q (q (w 0x2d2a159c601135d 0x53a423c0bb089a 0x27f425148558196 0x20a404049fd89ce) (w 0x28c631386908103 0x195a541c62b1845 0x2e43754aa38c36 0x2d4630a86889697)) (q (w 0xc325afc6ef05c1 0xa344fa430d817a 0x2d9e2c5857c96c7 0x13625b9c09908dd) (w 0x89c3434bb7884e 0x2fde24686249797 0x18b43484c018caa 0x147c0ba8c069807))))) (q (q (q (q (w 0x306e24184e0980f 0x196261bc0f309d1 0x24c0d24c518c5a 0x5443f74c57804e) (w 0x31e6039819a98e3 0x154a62ac51118a9 0x1ec418589119222 0xaec03e80a298f7)) (q (w 0x78c10b80e508fe 0xe74095812909d2 0x1c14360872f0736 0x1f61ad87470e7a) (w 0x28e43684cb0f61 0x2d92072c101101d 0x1c8422a41e38a3e 0xdac28f89a6842f))) (q (q (w 0x21b426487b08577 0x1c86185886c88ff 0x2d96288897d1879 0x92a63ec1710f61) (w 0x10ac2034c7f84e2 0x7e4124442b884a 0x12d424189469903 0x39256ecadd07ba)) (q (w 0xc2c1d040e58206 0x132c1858c089907 0x3d407c869e9813 0xc141b2839a990b) (w 0xe6c15e8672990f 0x94c34c42bd86ca 0x29fc61e4c8984a2 0x3ec34e4c8b86ba)))) (q (q (q (w 0x14dc1e74c8d81ee 0x19945d2453b8a76 0xd441628352991f 0x3c006880e9923) (w 0x93c63d4c9390ca 0x216413a878f02fe 0x31ee124886104e6 0x219a64ac6010bb9)) (q (w 0x251a64bc8690b82 0x32661f683c510ca 0x137a64dc363180d 0x9cc1224c9d8c6a) (w 0x32862898b3a993f 0x912651c0091925 0x120c2fa4ca58aea 0xdf43454ca7891a))) (q (q (w 0x32ae05d87b09953 0x20ea656c2750491 0xb146494caf8b86 0x160c2af81d50bf2) (w 0x3272658ca070afa 0x173c2db8cb10c52 0x20ec61c8af50d12 0xf3c241848d0b8a)) (q (w 0x10cc4328c990852 0x327643385c110d2 0x1094124804d080d 0x19742af857d0baa) (w 0x171441d8c9d0d1e 0x170443484e30852 0x180431f4c9d90ce 0x161c2c5886d1963))))))))) (q (q (q (q (q (q (q (q (w 0x21a4435855f0afa 0x2d12659c8670b82 0x32cc332885716ba 0x169c19b4b5d8d1e) (w 0x2d1607e8b45196b 0x15cc65bc5d50495 0x32ee13482489973 0x160c0ea89db1926)) (q (w 0xa9450388651972 0xa2c5a28857053a 0x20ec6598ca70bf2 0xf3c241848d0b8a) (w 0x1a9c4328c990852 0x3274437851116ba 0x1cf43978741122a 0x1e3c0b485530e8e))) (q (q (w 0x21a42198861086e 0x281e25c88670b82 0x1134337859b0bb9 0x21b442e886b0c02) (w 0x281c31486350c5e 0x1de464e886f0a22 0x154c39e873f0eaa 0x10cc43084b902d2)) (q (w 0x170443484370f1e 0xd54641459b90ce 0x1d1c09f886d0e0a 0x1ec40cd8c3510b2) (w 0x37c12782730aa6 0x5440aa824902ae 0x2c025804d008e 0x1fbc2128407000a)))) (q (q (q (w 0x30e425c84e30b36 0x218421b85c51076 0x10a41e7848f0866 0x326443385c110d2) (w 0x334407459b90ca 0x281e31a84b701a6 0x15f434886630abd 0x137c5aec58b0c52)) (q (w 0x10cc2128405140e 0x21a421483cf0906 0x217c4328c990b82 0x160a26fc8670b36) (w 0x25440781d51972 0x198c58d85030bf2 0x21bc2e78c58940f 0x281c2af8cb30afa))) (q (q (w 0x1d0448a85c51076 0x137c3f781690aa6 0x218425c84370f1e 0x217c5ae886d0866) (w 0xf3c24684830b36 0x17044348c990852 0x137e4328c3910ce 0x175a503c575196d)) (q (w 0x474120820b1552 0x16040ea880f18f6 0x18bc281855f140e 0x20ec25c84df0d1e) (w 0x2d7443684330b8a 0xf3c241859b10be 0x17044348c990852 0x137e4328c3910ce))))) (q (q (q (q (w 0x137c554c4050849 0x216226fc59b10be 0x93c139851f17ca 0x9243e8885710de) (w 0x124087811f0cbe 0xf3c24185011416 0x12e4219842910c2 0x325c4328c391932)) (q (w 0x21bc5b288568b37 0xd54435868d0cca 0x1c144e2839d10a6 0x5fc2a987470e7a) (w 0x174c2bd88590d22 0x924126824f04e6 0x15ec1254a0b87a2 0x2bd458dc6910ba6))) (q (q (w 0x2d143178b4295eb 0x55442987ef10d6 0x2cc35389c50e5e 0x15345c487470e7a) (w 0x12e457a886f0a22 0x120c24684df07a2 0x1fbc62387b095eb 0x14445c480b302aa)) (q (w 0x137c1e884b910de 0x5a46384b4390be 0x271439e855302ae 0x2d0c32e886b10a6) (w 0x124433885715ea 0xf6c42e8a0b040a 0x217c26f83d10972 0x1e3c21988611872)))) (q (q (q (w 0x10a41e7848d086e 0x166c64b88651932 0x1d4e3a987b08b37 0x166a57ac2c50d11) (w 0x219a2cdc4df0846 0x2d9641d8b458b8a 0x14442a6459b8b36 0x214c22689fe9713)) (q (w 0x248e4ec892293ff 0x21a2566c48b1599 0x316643385c10866 0x3ac08a87530fdd) (w 0x31c621184de8ea7 0xf3a553c667154d 0x21a464c88650852 0x140263dc8670b82))) (q (q (w 0x31c463d84830ea6 0x203c1ed885d07a2 0x21842cd84df07be 0x1d4e4328c3918b2) (w 0x21aa638c8651871 0x1cf44e28853174a 0x21a421988611712 0x12e41ed885d0b82)) (q (w 0x137c1e8875310be 0x15e42fd4c7b90ce 0x2d0c53a80950496 0x18bc63d86651416) (w 0x1cf44e2885310d6 0xf4425c886f1712 0xf6c42e85c51076 0x217c2cd83df101e)))))) (q (q (q (q (q (w 0x218426f8c710ea6 0x123421b878f0866 0x21a421483cf0906 0x219464c88670b82) (w 0x1f441398bec8b37 0x55c0bf817510b2 0x214c4e2873d0aa6 0x1e3c2cd884910d6)) (q (w 0x12e4219843710c2 0x21a42e2883b07a2 0x219c1ed885d0b82 0x137e3a9885f09be) (w 0x92a2cdc0bb141d 0x72c2bf475384ea 0x283e0c281509417 0x262c2734b43820a))) (q (q (w 0x203a5c4c54f1317 0x328a5f6c1170226 0x9dc5b04c7190ca 0x31ee657886896c3) (w 0xa941a74c8384e2 0x18a431a89d6854b 0x32661bf83ae9927 0x21b264ec68f1951)) (q (w 0x328e26584c31532 0x329e1c1837f18e1 0x1a3c11182270d15 0xa425680de9953) (w 0x32ce0c383b2895b 0x31c265cc1cb0489 0xd3265ec36f06da 0x37a65fc351012a)))) (q (q (q (w 0x8a402e4cc18016 0x28f2661c1390276 0x3bc0a34a3d81e6 0x331e0ba87ca998b) (w 0x140a54dc65f1535 0x1f2a664c65f13aa 0xa342ef4ccb86d6 0x333e16482aa999b)) (q (w 0xbdc2ee8a4f05c1 0x293e32986590bfe 0x33462578c570969 0x16142c381c314e5) (w 0x199c5c74cd38afa 0x2b560668ad4971f 0xe7a53fca7f0739 0x34c41149b39366))) (q (q (w 0x335e04881a899ab 0x1424282848518cd 0x3366139819a98cf 0x17f2521ca430849) (w 0xb242fe4cdb88c6 0x17f22fac4630bea 0xa9e23185f5054e 0xbca2fac2051829)) (q (w 0x10642804cdd83a6 0x69c0d2824c99bf 0x338e0698adc99c3 0x924672c04d1595) (w 0x26ce17e89b299cf 0x15f42c281ef03b1 0xd6c0b9839c83b3 0x27ce4f9833299d3))))) (q (q (q (q (w 0x160a675c0cd029d 0x3343d64ced87ee 0xf6c2c24cef8f72 0x10941f58c6699e3) (w 0xf661ec83ce98cf 0xa9a679c3db03b1 0x1bc419942a78cc6 0x33de14685e099eb)) (q (w 0x111a67cca2911d5 0xa3416e4cfb8832 0x15ac2b68c7299fb 0x2b2c4b48b3699ff) (w 0x158c52d496987b6 0x9e46354d018776 0x34161ed85829a07 0xfbe1fb83ef0969))) (q (q (w 0x14e34b86ab00a5 0xd42340c6811899 0x95461e46ab8cce 0x341e0498154989b) (w 0xe540cd4d09822a 0x34406589769a17 0x33060028cc09a1b 0x2e3c23784850a09)) (q (w 0x24a62648928971f 0xbcc17780d119ad 0x3446242846e9a1f 0x3322689c55f0b09) (w 0x2f1e1e2852b178e 0x1a8a68ac58b0afd 0x26a2351c6010996 0xf5c6764d178a6e)))) (q (q (q (w 0x33b620a840687af 0x4a268cc10302a1 0x127a04fc0f1013e 0x5a43c940f1818e) (w 0x2f4268dc88f0fe6 0x3b43f14b47968e 0x153a68ec8811002 0x31c3754d1f8a3e)) (q (w 0x34860bb87ca8dd7 0x1c425dac6611769 0x348e473800d0012 0x349613582650011) (w 0x21f400680091025 0x46c33383529a4f 0x69c0d282449a53 0x349a695c00d0012))) (q (q (w 0x19941554d27801e 0x34aa696c3510696 0x8041244d2b801e 0x24006870e9a5f) (w 0x34c63fe800f0ffa 0x24699c00f1029 0x34d64488201040a 0x2244004800d1a65)) (q (w 0x175c20d85be9a67 0x34e61af86429a6f 0x34ee08981171029 0x7b416182e5063d) (w 0x34f6165834c85cb 0x188a69fc37b1889 0x2aac1a84abb9576 0xb0c69e4d418402))))))) (q (q (q (q (q (q (w 0x2aee55d86209a7b 0x350e28885130fd1 0xc723c0c7810df1 0x144c3e94d458752) (w 0x18c43b64d4790f2 0x35260808cea8edb 0x552675c11319d5 0x2b540d34d4b81a6)) (q (w 0x2b56102811b1a96 0xbd26a6c6011a71 0x226a7c63903a2 0x2cea6a8c3190636) (w 0x19446394d538a22 0x116c1e74d5595f2 0x1aae08d86aa88b7 0x2e2a6abc2ab069d))) (q (q (w 0x2e2e1e183c908e2 0xa926abca531aad 0x147c46642a58cca 0x150a6a1cd430fb6) (w 0x2446964d598916 0x1ca44264d5b8696 0x357636c874c8e53 0xeba6afc16d0f1d)) (q (w 0x107c2de4d6186da 0x358e3448687083f 0x4dc09d842100b9 0x18bc2af85808843) (w 0x28de6a18a369acb 0x17e26b3c31b0765 0x107c3444d698c5e 0x35ae0ea824a883f)))) (q (q (q (w 0x1a3c332855f0afd 0x10ec22083ce9adb 0x35c6013824a9adf 0x35ce13782691a61) (w 0x10644cf89d50a85 0x2026bac4910a82 0x7c42eb4d7783a6 0x35ee0f6824a9af3)) (q (w 0xdcc1d64d7d83e2 0x1a1c6ba868a9aff 0x36062c585d69aeb 0x2e126c1c78b14a5) (w 0x186c62087fd1872 0x19f46bc4c418cc2 0x30e42cb8b010cb2 0x1eaa6bcc6290ffa))) (q (q (w 0xc6c6bf4d8582fa 0x362663287029b0f 0x1fcc3d5817d0736 0x1a2417b831b06aa) (w 0x12e42cb86610caa 0xe7412785d69b17 0xd541be87cb02ee 0x9626c6c6610d16)) (q (w 0x17143f642598ffa 0x9662da82589b1f 0x36341be8d211b11 0x186425c82590d16) (w 0x19846bc86291b16 0x9fc6bf42598b2e 0x193c12c87f31a43 0x9663148d791b16))))) (q (q (q (q (w 0x9643fd843909b1 0x18645cd42598ffa 0x18a412c8b010c9f 0x9663fe8c411a62) (w 0x157c620c1ed0afd 0x18a430685970cb2 0x186c5c24d79970a 0x30e26c5cd791a62)) (q (w 0x1ffa6c6cd8b0ffa 0x1fb63f68d918b8a 0x35f46c74d739ae6 0x363e3ff868f0caa) (w 0xbf432a862d0fdd 0x1d1c382839b05ee 0x2c8a6c9c17d0aa6 0xd546c987f30636))) (q (q (w 0x1fec30c8d8f0d12 0x16d426c83cf0f56 0x12e43fe8d730bae 0x162c6c58d3107e2) (w 0xb2c32a4d739b1a 0x186c342868d0d1e 0x2f41468b469b1f 0x1fe43f782f7089a)) (q (w 0x197c61f86551006 0x186c3f8868f0cba 0x1a241658b22968f 0x1fdc3d587fb168e) (w 0x363c2da8c3509b2 0x162c6c68d730c36 0x9663fe82591b16 0xf3a5a3c437032d)))) (q (q (q (w 0x10cc5a34d738886 0x44433385029b17 0x364e1c486889b1b 0x19440fb83f70b31) (w 0x1f2c0b887aa8ca3 0x365e2c9857e9b2b 0x1eac3f5c4c90fd5 0x366e0ab83b29b33)) (q (w 0x1a326cec31518d5 0xbba6cfc5410716 0x11344fe4da1862a 0x36961f985989b47) (w 0x24e2628c31518a1 0x130c46c49398982 0x22c249cc9390f8e 0x4640d2492d925a))) (q (q (w 0x24b445e4da7822a 0xb24177492d9272 0x36ae4f589769b53 0x36b646984c30f81) (w 0x36be3e284c311ad 0xab26d8c00d0349 0x36ce17982ef0122 0xf2429a85bd0d19)) (q (w 0xe0c1bf8d309b6b 0xc6c18c8d309b6f 0x36ee05e87aa9b73 0x1a3c6d9833b05dd) (w 0x21345f485e29b7b 0x7bc1254be9889a 0x3346704dbf83e6 0xf0c20389049b83)))))) (q (q (q (q (q (w 0x370e2cb8d368787 0x318a66dc63119b5 0x122c4a34dc582b2 0x136c3294dc791be) (w 0xf1c2b883cd0ada 0xd441028cd69b93 0x140c51b4dcb869e 0x1b7c38d4dcd8a16)) (q (w 0x1e240bf87fa8dbf 0x9f4638471b9292 0x14a44b5494984ee 0x373e26689a892d7) (w 0xf3a655ccab10b9 0x5dc4c84dd18c3e 0x1344566499186b6 0x15861138560959b))) (q (q (w 0x31ca340c4910d01 0x18b461f4c738c6a 0x212e314884a987f 0x346a686c0d51a19) (w 0x18dc649471b8e36 0x336e3318cda9927 0x1e325c9c6131725 0x3c3ba478d8c52)) (q (w 0x2ea63168ba88eeb 0x308a68dc0d71a9d 0x5645d84c2387e2 0xa9e31882a69763) (w 0x35520d1c1a31a01 0xee438f4d018c6a 0x30ce0038c328e3f 0x311a304c5690c11)))) (q (q (q (w 0xf345e34c478986 0xaee0bb82ba978f 0x370a6a7c1bd1b3d 0x6f42dc4d55836a) (w 0x20d632e88348b73 0x37606e800701c1 0x2eca070c635174d 0x19846074ba78c66)) (q (w 0x303e31a8cf09767 0x30ca26ac4d51505 0x2c2fa4a838c6e 0x30ce31a8cf28beb) (w 0x30225e3c65f178d 0x3cc03e4c0982fa 0x33c611085bc80fb 0x1ae34b86ad00d5))) (q (q (w 0x1ab602584f7080d 0x1eca679c87d1a4d 0xdac5244d278172 0x214c30089369b3f) (w 0x370e01380de926f 0x10826e9c02702a5 0x2c1bf80a70202 0x375628585028843)) (q (w 0xeb25d7c005175d 0x8841054dd7864a 0xc3c1d64dd9809a 0xc4c1878d2a9bb7) (w 0x377e26c8ba89bbb 0x92a586c0cb1619 0x2c844474de18386 0xc4c1878b969bc7))))) (q (q (q (q (w 0x15b42b785d69bcb 0x37a608088549bcf 0x37ae06582a305e9 0xa8c69982030361) (w 0x5c43ea4ded8532 0x37c602482489bdf 0x16626f9c9bf10a5 0x3a6fac57f181a)) (q (w 0x18046034b0d961a 0x60c5ac4df786c6 0x37e61d1868696b3 0x27fa64cc1831931) (w 0x34467049ff946e 0xb4c32a4dfb8196 0x37fe0bd87aa9bfb 0x18b432a82c905e1))) (q (q (w 0x337631b8cdc9c03 0x34701c00f19c1 0x3496132826b1a4a 0x24006800f0e75) (w 0x32c0aa4e0591d6 0x230442688b09c0f 0x157c6fa4e0991ae 0x22ec30088be9c17)) (q (w 0x383e51c84da9c1b 0x226a708c5d50afd 0xd7c3224e138a22 0x385604780d886bf) (w 0x1dde5f087770ce5 0x2f861b7836d1a55 0xd2a6cec2791b39 0x385e005808f0412)))) (q (q (q (w 0x6ec513878b069d 0x13243d54a2786da 0x16dc55d8c689c33 0x387601480da9c37) (w 0x23ac473860111dd 0x264c3008d2291df 0x24006800f0e76 0x3c0d548ef91de)) (q (w 0x387e2b58009001a 0x692710c2950ee9 0x38960068e23801e 0x1892635c26518d5) (w 0x180447c4e27890e 0x18044364e2991fa 0xeb2716c86b1c57 0x2172717c31b04d6))) (q (q (w 0x36fc32d4e3188fe 0x73471082f09c67 0x134c06d41cd804e 0x38de33086869c6b) (w 0x38da71cc4a701b5 0xfb45694abb9576 0x2132569c4b1096e 0x107c71b4e3b8992)) (q (w 0xefc311441f8cc2 0xefe20f86611576 0xd2c347808f05e1 0x26d271ec29f069a) (w 0x74c1774e3f819e 0x3752721c6371c83 0x73c7104dd58892 0x391631b82f105e6)))))))) (q (q (q (q (q (q (q (w 0x25c62a789710df1 0x165c600cc0118a1 0x39261358cb89c8f 0x1d0a725c3711b29) (w 0x9fc2c785d70b52 0x34c41aa8e4b141a 0x1fec28f836f06da 0xdc43e58373100e)) (q (w 0x393631886909c97 0x164c5918bf70cb1 0x29ca5fbc31b0c52 0x29ce18084c9017a) (w 0x1a3c0e98e110495 0x1a3c5b34e4f8abe 0x394614682de96cf 0x394e3308377069d))) (q (q (w 0x33be24c80d319dd 0x395606580d10f59 0x1efc006800f0f59 0x1a2272bc7bf0012) (w 0x243a24e598cbe 0x396e46f800f001a 0x39760078009034d 0x287472fc5c50e89)) (q (w 0xa5e14b82ee943b 0x1952730c0ed0fb5 0x398e343868f0b16 0x371a732c5c51cb5) (w 0xf3c1f680810b8a 0x196c34786890916 0x15bc2da85d10caa 0x371e1d689ef1cc6)))) (q (q (q (w 0x30ba731c6610699 0x39945cb4e678b16 0x27bc6e3861b1cd3 0x2db61d6827916da) (w 0x396c2e28c9f172d 0x3400481a5034e 0xe1431d8cf9001e 0x371e3148b6d0702)) (q (w 0x2c72735c7590d8d 0x165c31486550cfe 0x19522cbcdc716da 0x21fa33fc6270c1a) (w 0x3f47304b6d8b8a 0x327c2e28bc09b8f 0x2472d81a5034e 0x15bc2db800d001e))) (q (q (w 0x2f062cb831b0632 0x191c5e08df90bad 0x191e2cb868f0c92 0x399a324c3731cc5) (w 0x387c3238315045e 0x191e2cb83190636 0x2e5c1398de71a55 0x165c18d83190c8e)) (q (w 0x70c0fc82448b2f 0x165c13c8d808c8f 0x2e43dc45979782 0xb3c7344b97818e) (w 0x175c346827304f2 0x157c6174bc1963a 0x37e61878e64993f 0x231264fc081193e))))) (q (q (q (q (w 0x244114e618b8a 0x1e12734c00d001e 0x172736c17502e2 0x39be0a0813b0086) (w 0x39c60f88273193d 0x31062af8c41193d 0x2172631c0fd18c5 0x15f463983d110a6)) (q (w 0x1d1c3778cfd10be 0x327e2a9873d138a 0xb8405e8c7310e9 0x215c2a987470dde) (w 0x55c17b8c9f0f66 0x2f463988ba993f 0x21ac739c7c505c2 0x154c3a386ef193e))) (q (q (w 0x327e0ab82f70abe 0x327c73acc731259 0x92264fc1c30abe 0x22c273bc0050416) (w 0x15f463983d110a6 0x33f4376872b1cea 0x21e446b88c110c2 0x377412581c3193e)) (q (w 0xbdc2af868f1882 0x3f43e54c418ade 0x2e5c6554c9f81e6 0xc3c7328de4972f) (w 0xec42198c409957 0x165c5e085b71ce2 0x197432f86610d1e 0x310633d85d69783)))) (q (q (q (w 0x5943cd4ddd8746 0x340084de582c2 0x39d6265854c9ce3 0x32aa734c8d11cd1) (w 0x175c13c8273163a 0x30bc6ee8bc10cf2 0x19e458e85d704e6 0x157c3478ddd1782)) (q (w 0x31041d64b1d8cba 0xc043e04bc1963a 0x3c6914c4191ea 0x348e2198a349957) (w 0x22da6eecbc104e6 0x132c59d844d18e6 0x5d428980f30f82 0x23cc3cf88f50fc2))) (q (q (w 0x19742af85970b8a 0x9cc6ee80810502 0x2db458e8b591782 0x2f0413986610102) (w 0x9cc040865f1cc2 0x37cc3634e799782 0xf4445b81470982 0x31cc07e806702d2)) (q (w 0x17143cf87ff0afa 0x17144794df38502 0x39f62e288f49cf7 0x2db42af8e7b1be6) (w 0x37740408e791cc2 0x197c32e8bc104e6 0x37762cb868f0cc2 0x118c5848ad30a05)))))) (q (q (q (q (q (w 0x37ce06382e095a7 0xec273cc0ed1b89 0x58c3de4e7f830e 0xbf40b1839a9d03) (w 0x3a162e088d49d07 0x3a044474e8791a6 0x95403389129d13 0x33de2268cf69d17)) (q (w 0x194a746c5331cb1 0xec2747c5710ada 0x14643bb4e9184e2 0x9dc1d8477786d6) (w 0x2b7e0dd8ade9d27 0x3a5642e8b971791 0x22dc74bc5c11171 0x4f274dc5b71d33))) (q (q (w 0x19c0a3413d8a16 0x62c0a84e9d81fa 0x3a8603387f69d3f 0x36ca1b2c3651625) (w 0x7545c14b138bb2 0x3a8e14d834e9707 0x3a962bf8dbf1be9 0x31ba753cb970fed)) (q (w 0x4244bb4ea9820a 0x3ab60b187b89d57 0x3332757c1f9066d 0x71a666c8bb1c1a) (w 0x1b6600f86990db2 0x1ee2758c5110aa1 0x7ac6174eb39812 0x3ad60898976985f)))) (q (q (q (w 0x2c8a75bc0f90d25 0x72c6cb4eb98b16 0x36041108d369b2f 0x3af645c8a051d77) (w 0x3afe13782691035 0x1a42760c6ef19f9 0x22c2761c5d90efa 0x3b1e0b58ec58866)) (q (w 0x156c764c5371add 0x1c8c30184509d97 0x3f464285df0bc6 0xccc05f80c30b4a) (w 0x1bc43aa8e510662 0xd741cd86fd1356 0x3b1c5368451851a 0x206444e85c11172))) (q (q (w 0x3b0c42e88bb1116 0x180e3fb8875116e 0x13b4391851508a5 0xe42d3869f09d6) (w 0x251419a80bf0186 0x1b0c378872f121e 0x183c2dc445381fa 0x281475c8d370cb2)) (q (w 0xe7417b89d1049e 0x3b1c22986fd0736 0x206444e85c11172 0x222c1ae866b10ba) (w 0x198c45788b70bb2 0x22da229c68f0fee 0x22ec40c889d08a2 0x222c3fb8ead10ba))))) (q (q (q (q (w 0x1456015842488a3 0x180c2298a6d08a1 0x114643a888b10ba 0x114e0758a0f15ed) (w 0x16e605980eb02a9 0x26ac3788e510666 0x35742c44603851a 0xf9c00f869f838e)) (q (w 0x190c7288cfd03ba 0x1da437489570c82 0x1694666401f8dfe 0x7c37987570662) (w 0x29a4532828d05fe 0x17043488ba50efa 0x19ac117885d116e 0x1ee200fc88b06ba))) (q (q (w 0x1244bb43e782f2 0x29960b787b88ed3 0x17de2fe85f708d9 0x33361278ebd0491) (w 0x25fc3dc82fd1ca1 0x2cc07583330dea 0xb8a6aec15302a2 0x7c43a4ebd8386)) (q (w 0x9246b88768803f 0x1b744964769811e 0xd7445885110a9e 0x25e42e088b9115e) (w 0x170445c84330e06 0xe7466689d09d8f 0x19ac2e08ec70736 0x333645b888b06ba)))) (q (q (q (w 0x168633a85a109d5 0x3a5a666c6631999 0x1da41f3879704ea 0x33340ab815302a2) (w 0x114443a888b116e 0x180c37e401f803e 0x3b1e1ae8ccd8736 0x21744458a6d1176)) (q (w 0x29b40ab8d5c94db 0x114400f88bb051a 0x21d442e888b06ba 0x11465dd8aec803f) (w 0xcd2536c3831035 0x35763538bbb9902 0x3a62766c5c1116d 0x14945de4ecf84e6))) (q (q (w 0xdfc5364bbd8792 0x3b460b087b894db 0x27d2769cecf003d 0x32624fac1c30166) (w 0x28141914ed58632 0x87411089ef0bae 0x109276bc8b91036 0x82c2bb8ed9809a)) (q (w 0x72c76b81bb1a6e 0x3b3445c82490496 0x7e769801f0cd6 0x2e5c17e8a9f1d05) (w 0x255254fc85d0f72 0x25e42a84ed38386 0x3b428f83330dee 0x144460b4ed786c6))))))) (q (q (q (q (q (q (w 0xb0c4f74edb81fa 0x5ec3dc4edd858a 0x9bc74c4edf8f2e 0xe241c5881a9dc3) (w 0x1a2c5fe85409dc7 0x197445a8e990b6e 0x3b9e0e5824a9dcb 0x3b8a774cbfd13a9)) (q (w 0x3bb645f8eeb9dc2 0x17fc3068a5f1179 0x14cc776ceed0d12 0x1b0c48a890f115e) (w 0x22c41cf86fd0e02 0x93c17e88bf0cba 0x1854770881a9ddf 0x3bc63458689044e))) (q (q (w 0x1974777853d1dd6 0x3712775c85d117e 0x3b41cb86fd0d86 0x93c77587d906b6) (w 0xe5e42e82fd0fee 0x22fc775cee71dc5 0x3f460b4eef803e 0x142c29988af1de7)) (q (w 0x3b9440d86150d12 0x3bbc32e88751dce 0x2e5c00f88bf1162 0x2e5c1cb8eea9ddf) (w 0x22fc43a87b90fee 0x3b9440d4ef5803e 0x3bd434486151dce 0x22fc32e8eef0a7a)))) (q (q (q (w 0x1ee43fb8b97072e 0x3bbe43a801f1116 0x371436186fd1d05 0x3bbc3ec835b01da) (w 0x222c42e88750f72 0x2d4440d4eef8fee 0x30da5a8c65d1dc6 0x28438f4ee38a26)) (q (w 0x4a404f8c370816 0x27e35f89fb0256 0x2554050c47b0c15 0x70c2ef85e30ebe) (w 0x15fc01c85a50d26 0xcdc05f80c30ba2 0x3f448789451172 0x22dc2af88af0b82))) (q (q (w 0x1a24346868f0cbe 0xa3445f8819113a 0x1b0c1ab83551176 0x4a63aa86f11356) (w 0x255472881e10db1 0x22cc45e89d10c82 0x217445d828d1032 0x102e445835706b2)) (q (w 0x29a42bf8ecd1409 0x11ee31d855d0386 0x3e419b8039028d 0x2fe05f80c30346) (w 0x11ec67e82e305f6 0x4a42ff85df0816 0x26ac3788755122a 0xa3437e87010d86))))) (q (q (q (q (w 0xd5c1ac885d1176 0x174474b40c39116 0x1a343478655116e 0x2fc17141298d12) (w 0x1bc43aa85df08f6 0x22ec14686c31356 0x196425c8552817f 0x3a620d1c8b103e6)) (q (w 0x29a40d1440b84d2 0x2fc39e840b1036 0xbec09485ff0c36 0xe7c17b89d105fe) (w 0x22fc117885d0186 0xd5c1ac8355049e 0x187c54440bf9116 0x22d477385b51036))) (q (q (w 0x360433b8eb88187 0x4a645b85c11172 0x68e2058ee116a1 0x102e7728ee716a1) (w 0x21d41468eef1175 0x2a7c3fb447b90ba 0x140c2ff8c248abb 0x1d5c457865f1572)) (q (w 0x3a5437480eb01fa 0xe5c45d80bf1ca2 0xbf43fb8b97117e 0x15741aa885d0f72) (w 0x30c2de40bf9116 0x3a540758507082e 0x243c457865f1d36 0x7c45f86ed0d4a)))) (q (q (q (w 0x1d5c2ff85e10892 0x21745cb8e510dd2 0x197c344868b10ea 0x1bb4352890f115e) (w 0x2fc77788bb1ca2 0x2e5c17e855d06aa 0x22fc42e88750f72 0x11ec3fb888b003e)) (q (w 0x22bc77988b0817f 0x30e28585330a7a 0xd6c07687651cf1 0x1ee45cb80c30fb2) (w 0x217443a847b017e 0x1fdc445801f117e 0x99c1368b50817f 0xe5e775840a8187))) (q (q (w 0x222c3fb8ead017d 0x197477688b0817f 0x333445d440b917e 0x7c45f81a308f7) (w 0x21743dc82fd017e 0x22fa0d1c8751116 0x11ec1cbc01f072e 0x21d43dc82fd0346)) (q (w 0x68e05f888b10ba 0x141e57684d70ab5 0x22c437e845319e9 0x1ee417e817d0732) (w 0x93c06188bb051a 0x55c1f387971682 0x114e3b481508187 0x1ee40be88b1129e)))))) (q (q (q (q (q (w 0x30c1f3879702ae 0x22fc44580bf0346 0x30e43a885d003e 0x183430984dd079d) (w 0x102c344818515e6 0x245445f88b50cba 0xbf4127839f0e02 0x3ac75741a38f72)) (q (w 0x2cc0e18155049a 0x22ec1468e5119fa 0x1bf44d586f10346 0x1ee417e824f073e) (w 0x102e63286ec8347 0x24b412581c319fa 0x157645887b905fa 0x33046c08e9b0415))) (q (q (w 0x3ac13081551172 0x1bcc37e8337073e 0x70c67e86e91356 0xa34124824b03f2) (w 0x6140c087970aba 0x1ee417e83971176 0x2fc06183550346 0x217400f88bf1116)) (q (w 0x114c0a9439790ea 0x7c0d1839708a7 0x222c061835510ea 0x5020d1c85d017e) (w 0x35bc0388397891e 0x1ee40be88b10ab6 0xf9c3cb8157116a 0xd540d1815708a6)))) (q (q (q (w 0x30e05f888b0186 0x33340d1c8491175 0x222c42e8eb913a2 0x6dc16982cb0512) (w 0x7c45f8223071a 0x30c3ec835b017e 0x3bc22aec88b10ea 0x9d474c460b8cba)) (q (w 0x222c3dc816f0aba 0x11ea2aec0c30fb2 0x7c45f855d0c16 0x5bc42e82fd017e) (w 0x30c3ec835b0f72 0x3b0a23dc88b10ea 0x157600f88bf0cba 0x182e67e86470661))) (q (q (w 0x1bc42ae88bb051a 0xbf41cd86fd1356 0x1f641ad885d0f72 0x11ec44588750186) (w 0x1974306868888f7 0x222c532847a8abb 0x482061c0c30fb2 0x253c0a8808f1982)) (q (w 0x7c45f85270312 0x22f2090c0bf0186 0xe7a23dc88b1d66 0x5f4285824f12fa) (w 0x1b663dc853d1162 0x153c3a38ec10ef9 0x1d7e5c2892c8e3f 0x1a4412581c30e3e))))) (q (q (q (q (w 0xfc45fe86790cfa 0x5f445a85410a16 0xbf436c853d1162 0x222c061885d0f72) (w 0x3a6443a801f117e 0x1b660268a7a8cfb 0x2aca301c60314dd 0x197432f88bb15ee)) (q (w 0x1d9430186908ecb 0x1bc43dc892d05fa 0x5dc5f2839d0dfa 0x7c45f885d1162) (w 0xd6c061850b017e 0x222c43a867d0fb2 0x2e9445d4603849e 0x1bf437887651566))) (q (q (w 0x48457b879719d2 0x217412786030a4e 0xd6c061801f117e 0x222c43a867d0fb2) (w 0x142c23d88b08c07 0x19f43ec835b0186 0x2eea23dc88b10ea 0x5cc1cd86fd0de2)) (q (w 0x149c0908af70f2e 0x7c45f89d108f6 0x19f43ec835b0186 0x11ee301888b10ea) (w 0x11ec31d8a690d21 0x333417b81288ed3 0x5dc1ad865d1176 0x21743b487d91162)))) (q (q (q (w 0x19f405f801f117e 0x11ec301888b10ea 0x2acc5378690817f 0xe7437e86f10eca) (w 0x22d457688b904c2 0x1e5c3ec817306b6 0x149c29a812115ee 0x21d433e847b017e)) (q (w 0x222c00f88bf10ba 0x1bc455940bf8186 0x241467d40c38dfa 0x197474a88ba8243) (w 0x3b3c05f41298d12 0xbdc167812888f7 0x206a094c381075a 0x33f2301c3851dce))) (q (q (w 0x19f60e1858714e2 0x19741258bc11176 0x3b3449686891172 0xe041d68b7f059e) (w 0x180c3b2c8bd10ea 0x217400f88bf017e 0x1d1c3538ab28ed3 0x1da623d8768940b)) (q (w 0xeb4537cd7d0645 0x22fc42e87650ed2 0x1d9623d80bf003e 0x1b1c4bf8de105c1) (w 0x2e5c43a80ed1b8a 0x1ee418083870fb2 0x2fc23d801f117e 0x1da63fb885d117a)))))))))) (q (q (q (q (w 0x7c45f812914dd 0x1f640768157075a 0x11ec3b483b10322 0x21d43fb8765017e) (w 0xe146bd881a8253 0x62c57583b30762 0x7c45f87650252 0x180a094c47b017e)) (q (w 0x70c38f46038702 0x21d458e86910496 0x245432285871d32 0x2dfc496854f0e82) (w 0x180c1d883ad02ae 0x7c45f885d1162 0x142c23d88bd017e 0x3a5404f46038252))) (q (q (w 0x2e5c0ac86c5161e 0x217445987f71b8a 0x114a04fc7b90a16 0x1ee4180809f0316) (w 0x22f405f885d06aa 0x267c1f187d908f6 0x149c57b88af116a 0x22fc301853d10ea)) (q (w 0x68a04fc129003e 0x55c0c587f71d2a 0x2bdc04f83b1152a 0x4a4301853d0a4e) (w 0x22fc42e887508f6 0x27e45e80bf003e 0x2fc04f85971d31 0x2aca00fc01f117e)))) (q (q (w 0xe1440d409f8de6 0x4a62e288b6817f 0x7e00f81a39086 0x19ca229c0f51d6d) (w 0x1cbc59c447b8a22 0x1c7e36a81c08c07 0x7042ef80a10bc5 0x1a6435086d50ec6)) (w 0x2fe1c080be8143 0x1a220e0c5c31085 0x267c2ad46d58c26 0xec7))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(15,117660227911766),(16,12619041168280206852168),(22,693282995252667918627511648273),(31,19109802615014329022975860717146882080),(41,1541626551262151097847801211600902),(53,163421989087055435124835434502),(62,58654213782778251633642296189116481565),(63,9187586552977241342133),(64,1425454),(79,15385102504420222361626),(80,503638508511097502809284319162434658304034),(81,1116992769656299574),(95,9335016377732847435862),(97,11843327642267988451354),(110,117659959279767),(112,14497276114),(114,6715331001493094449206),(120,12617969311018801094687),(144,1080987070703943824),(148,14362001455),(158,6936696433977169379421),(208,282280554095039643588122443794),(209,14362722390),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(224,117659422040150),(227,1324083581899038726),(230,609135415000036175628993880199),(236,9076816006644751515782),(241,37782510927659966457446429),(244,626472320013728021819298103434),(255,10994736874783114616842),(259,102266259734699),(260,95669055742090),(261,102266125508746),(267,14757908718808822603794),(299,1080959577744744497),(300,9335174030106943537182),(305,2271877479334687806636249575604240),(322,1080969475564880016),(323,5050929130352113377763055811821707),(327,14757656497436332810258),(328,869298093987979421),(329,11289920815357093109778),(331,9076626847213997572243),(338,1094478076094660755),(339,73450582456316567458594962),(340,1089973376620331187),(341,1089971177462849682),(342,1089973376486105234),(344,282280554205729115229634494482),(345,309521584070535900715876286496),(349,4612122915974116933661),(350,114859759342597481028821024),(365,869298094524833937),(370,1116998273120755879),(390,2332704912893443004169322554933273),(400,136352328261814),(402,136351858475181),(431,36573843403009611417452576),(434,123617277192009961460531234),(459,66498926925102680015872140),(479,626472622208523625060424384684),(480,14794739153262386675778),(481,14631379082),(489,179225227747334),(490,1108009217821319318),(491,135254494486694),(492,1026938926769209543),(499,963817603619627025),(503,1108013615867830422),(511,1486246156249423882),(517,170980568399904),(520,15200603556079129411596),(527,9335151511560124850348),(528,477899565403894972799394144400),(533,119860056170634),(536,15302557841),(551,1121502422705299616),(552,1121529914053132513),(553,117570471193471488694116358),(554,12470512453668838203410),(557,8412683687543608770707),(573,14020088509750865256508),(575,1116992769119412278),(598,1112498521582526610),(618,1121529362753708233),(620,1121521666642092236),(622,1117016417008984224),(623,14564114486),(643,9187564041576979857568),(650,13557358727),(653,135255098318983),(664,1026942225773822109),(669,1026944424931295389),(672,1139536064882999453),(674,1135030266232520860),(675,1094477526070509718),(686,1139547611231649980),(687,1982691),(688,1941681),(691,2271899778577775247328590166507564),(708,1621357445551554600),(710,1108018014652539078),(715,139104932995265),(716,1117024664621220008),(717,26599578080260235488075790),(719,11585046229476880900122),(720,7708172341677700124820318760296474),(727,93696068076206599713513494),(729,8412584596255769239727),(732,10670530583),(733,138554573168844),(734,131957301805228),(735,138554371571884),(742,931027628072796158036596424736),(758,16980582619),(762,75566792792319196463841419),(763,619044377546731990343564542098),(769,15237573608169932406810),(772,297140974714950986839901093940),(773,52178486817342868605389232924977979442),(784,1135043461982863540),(785,1117027414004367540),(786,1135041812513849524),(803,96768767647783),(804,1139516821147631786),(807,1139547611366039780),(808,131957033476281),(830,576930535424586147048366473271),(831,1139547611231748280),(832,134706416558269),(841,14351864145614343323654),(842,1112510068937711763),(843,14647012050793696149510),(844,14315123789751604543522),(845,2312442300355490579888528234397714),(846,14942159955973048975366),(847,33853797089749560520400902),(848,15089887040847405711394),(849,309521584070576447955929595929),(850,3514655),(851,3547451),(853,986391685037899935),(854,121509726740635),(855,3547409),(859,3449113),(860,3514649),(861,3547417),(863,3416349),(864,3547421),(865,3383583),(868,9150593972441799458873),(869,3547423),(870,14499591230488700059682),(871,2150183021712667094620374800023562),(872,14794739135668052885538),(873,14499591248083033849922),(874,9335178534809304211644),(875,102816082608267),(876,914332990683046054),(878,616566981956874076480680198176),(879,2711851),(880,1103507267192979656),(881,3186995),(883,2892087),(885,26296202859679909463449614),(887,3547447),(888,3383611),(889,3416379),(892,14020088512500852293692),(893,80273610948675),(898,3547457),(899,3187015),(900,2028448957264014187361744988487686),(901,1026942225639629000),(902,12876277769596593307714),(903,711649014735487006),(904,1089951383434608754),(905,15052993570294320398402),(906,1080944184179867760),(909,1008911880251637793),(910,702641815480746012),(911,26106216547),(912,9150404751430072582169),(914,1860035030454681622),(916,284755528881373903497283764246),(917,3514711),(919,3383643),(920,2842911),(922,3514715),(924,1108013066850066607),(925,1116972981198831736),(929,4612172460519632371744),(930,80273610948714),(932,26296350451642499535708185),(935,135255500832903),(936,277330306792363168098576302114),(937,132502896558225),(938,3383667),(939,3416435),(940,3449203),(943,9003096598640257056857),(944,1585333595798167584),(945,9335079445721628868768),(949,108862389870731),(950,16980533463),(953,16510771419),(954,1026919683100868776),(955,37783211917454912755327005),(956,3416445),(957,11806208973589243494429),(958,16576823382),(960,2535600816705977672617048215519264),(961,37783396492994137683591200),(965,95669055742107),(966,136905372745943),(982,80273610948632),(998,9224214307853307166858),(999,130307430449352),(1013,4464634531228745654297),(1014,11678236702),(1028,309519768837001462063827255318),(1029,11584965138294637936671),(1031,819735405792378934),(1033,837749804301860922),(1034,864771402066083904),(1035,86441553801710807428620317),(1037,963869287847886934),(1039,981864992377716826),(1041,1008886590141939808),(1044,1843374),(1046,1139548161054736604),(1048,9335178535360402260172),(1050,626471413319597518921848758476),(1052,1135006073687965820),(1054,136905573720233),(1059,284753715345052483775252078606),(1060,2072819),(1061,16711958729),(1062,12618090910408166268950),(1063,1396207697464320022),(1065,12618090910408166268998),(1066,824246703410593939),(1143,76171477310752275358351477),(1154,1654985),(1155,2629919),(1156,1445673074652561430),(1157,1292568831210160160),(1158,1117024664016519257),(1159,10551947470165694996502),(1160,3579064702804748009504),(1161,19647110820264355939139598),(1162,3449209),(1163,1697892797673570336),(1164,136354476007636),(1165,1544752266454679566),(1166,135253219131497),(1167,135255500972167),(1168,4464634536726706454560),(1169,1544788004408139807),(1170,2892063),(1171,3088695),(1172,13872496542762008059929),(1173,13872496536165005320217),(1174,136354475982937),(1175,1107986123713880115),(1176,74962477695180543993905350),(1177,125358889926859),(1178,66527567552569),(1179,309521584070549424160954171448),(1180,136354474958935),(1181,8855419025868775497821),(1182,86441553801713007995387935),(1183,708131022280062442320593084447),(1184,8855139778499468304443),(1185,1585320401054146577),(1186,10551947470165694996494),(1187,125358889926854),(1188,7121262966551994310710),(1189,131953878458426),(1190,1094477525801844870),(1191,123705729663121),(1192,9224218816401005338781),(1193,118209782210714),(1194,11437526296992653131814),(1195,11806479192865622130736),(1196,136354476007638),(1197,132506722082992),(1198,135254360268950),(1199,7121280982050149761170),(1200,1139548161054187691),(1201,2629947),(1202,123708011438230),(1203,1085473625686253728),(1204,135255232798870),(1205,75566276454642258394980506),(1206,68311392898444385069744174),(1207,19647258394216945615552526),(1208,309521584070576447957808676896),(1209,1139513522008596634),(1210,2048215),(1211,963850593868234838),(1212,3514721),(1213,2892097),(1214,176478126571552),(1215,3449143),(1216,1896046233139855382),(1217,157786428899360),(1218,3121473),(1219,309521584070549411513952895005),(1220,707150362641645626),(1221,1589821252104241226),(1222,2842939),(1223,2580767),(1224,3579082717203458818077),(1225,1134987379708313724),(1226,6862904954082770862138),(1227,76169447916704787734986908),(1228,125359426871515),(1229,139103523578077),(1230,1139536065151565984),(1231,1139536065151606984),(1232,139102919434394),(1233,100617126535338),(1234,1094495120471548102),(1235,29319845722916825407553568),(1236,15302664404),(1237,3383607),(1238,36574286156372784414244886),(1239,36574286084320138514333728),(1240,2629943),(1241,19647073926779507122053142),(1242,968375087236792470),(1243,6369285755799394025239218410192955),(1244,2810167),(1245,1292563883072208918),(1246,139105000005852),(1247,3449175),(1248,2810143),(1249,26599578080260235488083990),(1250,3383639),(1251,3088727),(1252,1292563883072307222),(1253,1292563332980850710),(1254,96768768712843),(1255,869298093920985248),(1256,9150548936445525671993),(1257,1107986125593895062),(1258,1139536064883155144),(1259,9150593984536427307062),(1260,2892119),(1261,8412526041763226640530),(1262,14315123807345938333762),(1263,139105000005820),(1264,16779206839),(1265,13651153631026661179442),(1266,1139547611231617208),(1267,16980558011),(1268,9335178507319298637978),(1269,7932924192900087103622),(1270,102815008735371),(1271,1085473625686343855),(1272,1425432),(1273,18136064262251954405949466),(1274,50478224155869445255217178),(1275,16980558043),(1276,1139543212178546909),(1277,3416411),(1278,27808651550416138681237526),(1279,41875225666765077449196669880588877850),(1280,138553565610096),(1281,9298028305192797995054),(1282,13023919262985399754778),(1283,135805861175471),(1284,1139543209829310624),(1285,1108013066850001065),(1286,16107421726),(1287,123705729720474),(1288,127556637876399),(1289,12282355882),(1290,111612712575115),(1291,1134992872366907451),(1292,8929061886975671803965),(1293,9261130318940826394688),(1294,95667310641286),(1295,8265123215508995563547),(1296,102816149790859),(1297,9076770979996406825107),(1298,1130538209128112274),(1299,75564985011400523086446766),(1300,136905708314808),(1301,1080987070435475600),(1302,1966254),(1303,1425521),(1304,16779256051),(1305,15033172015),(1306,15033811040),(1307,1135030266030686301),(1308,131956429463696),(1309,13872514559911175847992),(1310,94905289007702009469853725),(1311,11806208971939372072977),(1312,3039547),(1313,14631354506),(1314,9298244482376448442537),(1315,1715907196183052320),(1316,37783211921949166198521888),(1317,309520072027714081350872203293),(1318,16510427302),(1319,41377211416037469320923458104017076246),(1320,9298010295746184970396),(1321,1126002723596443802),(1322,19647258443769736931311642),(1323,963823652343128097),(1324,9150454358654328406176),(1325,2028404384168011861222355525255174),(1326,1693481561117065272),(1327,13872496542762679066649),(1328,9298275992726473170974),(1329,3088755),(1330,963817603619627037),(1331,1117015859333111863),(1332,16576872534),(1333,1116998267818156087),(1334,7896075762190894997590),(1337,4464580488031405129753),(1338,102266461053066),(1339,127558517088422),(1340,963836846482661433),(1341,102266326794378),(1342,136343804387383),(1343,19647258443765338347929626),(1344,9150422825756194070571),(1345,1089973376687267975),(1346,6863008486290155315225),(1347,9224362949183414952095),(1348,132506453704908),(1349,96722330575259264627376160),(1350,11806461178466844147744),(1351,1589837195895308344),(1352,11745411115),(1353,11744403495),(1355,7084261359569871495198),(1356,136905774252086),(1357,9335079442422691348680),(1358,1117027414004408500),(1360,1089990971155439762),(1361,9335174032858675609781),(1362,1139548157295632477),(1363,990912328639144083),(1364,14698463371),(1365,12685009069),(1366,11745444009),(1367,96218408771723),(1368,102266326794395),(1369,11585073225236054728730),(1370,1103514963975757970),(1371,7121204408759574691976),(1373,626473226892803394847127330996),(1374,1013416029702013078),(1375,9335178535359059861691),(1376,14020088508102268911676),(1377,9150449786876590481433),(1378,91819892490375),(1379,74357350635025433552846998),(1380,10671570967),(1381,1761482),(1382,8412728729038447386839),(1383,7084252354570109820987),(1384,1108003719927357575),(1385,619044377546740998092642009238),(1386,8080642281020750913695),(1387,8855301946026721869968),(1388,1103507267595632840),(1389,1026944424662982860),(1390,1108010867088343175),(1391,136352328261805),(1392,76171514204273961640632536),(1393,1026944424931451080),(1394,16510574779),(1395,13872496542762007986201),(1396,1693488158186733624),(1397,106115020226720),(1398,132506453811412),(1399,76171514222288910174322900),(1400,1013416029769162899),(1401,123709823721632),(1402,9335178535359059763379),(1404,14497276051),(1405,123705729695889),(1406,963886330949066886),(1407,136904365760681),(1408,1121531563521802409),(1409,6715398548333900587023),(1410,1292586425544015904),(1411,29319845722898681519357974),(1412,1126020317460406426),(1413,10551929440923711389721),(1414,609135414889351201539526746259),(1415,27808651491856696322809878),(1416,1292566082363932698),(1417,74355800923858063028699251),(1418,11806479192865420607517),(1419,9224358428539813773471),(1420,1693488158186733656),(1421,1126032413900202159),(1423,188572754444320),(1424,3579064714900315308054),(1425,136905574121656),(1426,9335174032309725266120),(1427,1126034609567867050),(1428,157786428866592),(1429,3579064684661128249358),(1430,10551803340134145040406),(1431,1121529914053034197),(1432,16308986039),(1433,702640708921843736),(1434,1139544862452711644),(1435,14430126230),(1437,29319845736440270149648410),(1438,1094507215904760019),(1439,3579060201954503745561),(1440,120407261962397),(1441,123707608785053),(1442,12214255663),(1443,1085490666304422044),(1444,16926990841650492131721238),(1445,16926990841650492131713038),(1446,3579064684661128249366),(1447,26599578080272879938953242),(1449,1108018014652391593),(1450,12987052816778924392473),(1451,226505905602592),(1452,1139516820946149533),(1453,10551929453568162258958),(1454,136905372688582),(1455,1950089428668301334),(1456,869289846577012881),(1457,34758831188952051053969430),(1458,12215238710),(1459,1130540411842740422),(1460,60149926284050915914342432),(1461,869298093987963025),(1462,12482723887),(1463,1950088878576943126),(1464,10551929453568162258970),(1465,1089988771796639923),(1466,9076622340315030012054),(1467,10588976081698453446681),(1468,1589819052812550166),(1469,14429675667),(1470,1108013066850066601),(1472,9224218816399394660499),(1473,135255098253447),(1474,136905574195416),(1475,1139547611231781084),(1476,29319845736440270149992480),(1477,5030646721353219882167185662197906),(1478,9224362949183616008339),(1479,5071201630088516470234298402881675),(1480,11437373169657520209951),(1481,1139544312226996437),(1482,118211594346643),(1483,117659958239255),(1484,1139544312227045589),(1485,16175104212),(1486,74962477695180543994044614),(1487,106114683740217),(1488,9224241334399142174874),(1489,1693481561117065304),(1490,2048243),(1491,1094475876803010707),(1492,1121530462130938039),(1493,9076892577736235860115),(1494,135246977228839),(1495,981886983818403975),(1496,10551947485558790660121),(1497,1139516821147566234),(1498,1139540462862344379),(1499,136904500322521),(1500,1990875),(1502,9224462031674356187341),(1503,2048249),(1505,1292583676697788442),(1506,1292568831210225696),(1507,1139531116543705242),(1508,284744042757759830836367278102),(1509,9335178535356912246957),(1510,9335178535359059812509),(1511,309521584070549411513952870417),(1512,12618009843415447429145),(1513,36573216146123571549315086),(1514,2048183),(1515,7626953570371634206016490371997718),(1516,10551929440373620023313),(1517,626473226929687871399392805064),(1518,1085473625619144864),(1519,9224462028925577117901),(1520,68915893012529460567990440),(1521,76473782579687914410311892),(1523,135255097679911),(1524,34760233285634986286137366),(1525,76473782579687914410311897),(1526,6899902026121131114550),(1527,74357867112334850120122566),(1528,132506319511753),(1529,3579064714901120925728),(1530,1085473625686147217),(1531,9298280542510689714345),(1532,13652184952592550150194),(1533,136904366022857),(1534,132506990485680),(1535,1139544311555875029),(1536,5111783788617652241584205526917300),(1537,16779255991),(1538,1117015867454554311),(1539,37783211944479808718872593),(1540,4464548965583463874585),(1541,1819479540909793286),(1542,135255098466470),(1543,15168364710),(1544,1108004270018576519),(1545,1089975025887764626),(1546,75566792792319196128297106),(1547,3579082699059637731350),(1548,76473782579687914745856205),(1549,1117015867454546120),(1550,9224218816400468451467),(1551,75566792940958327749902538),(1552,8892357587952868188320),(1553,1108018563871596745),(1555,1094477526137757862),(1556,1441253589946695712),(1557,1121502422705299632),(1558,4612172460517417549853),(1559,74357498213463478699933863),(1560,74357866968201516813566098),(1561,1017931725500956806),(1562,1121521666105204940),(1563,12765561280206010277917),(1564,15302631641),(1565,11806479192865622130720),(1566,11806479192865622065184),(1567,1139547610493149365),(1568,136346555850807),(1569,819746952006787218),(1570,75566792796825545340256426),(1571,436896997308620825),(1572,16779256023),(1573,9076640358011872919699),(1574,96718677547955175890878481),(1575,9335178530961013186717),(1576,1121523865061171383),(1577,74357535057427423850586262),(1578,309514329630174497402702397472),(1579,116009685147786),(1580,15100985398),(1581,8006855317920656318642),(1582,616566981956874076480680189984),(1583,9187582064221759414486),(1584,9335178535360200933549),(1585,86441553675610017862246425),(1586,235851754438688),(1587,1126025265866686618),(1588,9335178535360469106861),(1589,869297544769167533),(1590,819742003734659211),(1591,87421711761553),(1592,819754099772031030),(1593,15571108055),(1594,614471),(1595,1558296054712647751),(1596,1008911881526845596),(1597,131953610571830),(1598,819708462119526429),(1599,106114617491601),(1600,11812593707),(1601,8855306450176104865846),(1602,123615100291544634567647238),(1603,11806479223652350337056),(1604,117269494144196338226946082),(1605,37781330205425513064038426),(1606,122407096840658888262115334),(1607,1990843),(1608,1126002723327918234),(1609,135804719145014),(1610,13651153631026661310546),(1611,16107618358),(1612,869295895300268189),(1613,37783211944479808651763729),(1614,9335165020162131189917),(1615,711654509138894875),(1616,29319808829438021958082586),(1617,9113511280876987007001),(1618,1112517212877742250),(1619,7121294492848293650486),(1620,1139546510176166061),(1621,8929251051358054056050),(1622,132502896590993),(1623,100067235995702),(1624,13872514559911175979096),(1625,869295894964723857),(1626,11585037204685372932122),(1627,132506788946086),(1628,96768768688297),(1629,132502896615594),(1630,7121294495598012334134),(1631,1126003273486385299),(1632,117659959222411),(1633,544755278406032920444406988938),(1634,10551947455322220896270),(1635,5829873742162616893457),(1636,9335079442422691332250),(1637,5829873757557927419934),(1639,1103514961828012178),(1640,9076770979995400331402),(1641,609134810942670958924904456214),(1642,67707778714526292569571424),(1643,98416425255046),(1644,72846045570359781772984464),(1645,1094498968963571890),(1646,101167352111254),(1647,986403780874027162),(1648,96217066455174),(1649,1108010867088416903),(1650,14429806731),(1651,118209312579723),(1653,968376734960574611),(1654,121510666264714),(1655,968361341193633816),(1656,131957301805227),(1657,837768498281513018),(1659,111829918476942290041921591),(1660,135255299653752),(1662,11437499272096421175334),(1663,16510656727),(1664,1121520566459113619),(1665,1085473625619234989),(1666,135255501234342),(1667,116009148301459),(1668,120410684514451),(1669,1008894837687189569),(1670,824246153117778006),(1671,9076626847212990881930),(1672,1089992620221554834),(1673,135256172183718),(1674,1121531563320557734),(1675,125359426871453),(1676,87971601817739),(1677,968374537145409671),(1678,8855274911783164182555),(1679,12987070831177165439005),(1680,9335137974922652352681),(1681,16174661728),(1682,1026926829993599151),(1683,837701420219359255),(1684,986391134678106271),(1685,8412526042313250930856),(1686,56826413423925238221193362),(1687,102816149790893),(1688,810742502202261534),(1689,864790096045736000),(1690,58035339234529919429312576),(1691,1135039612819210412),(1692,36574286124867380446691360),(1693,7084391984856363483200),(1694,1126002723596443818),(1695,626473226671194738295756398762),(1696,1126002722925289626),(1697,1135026963334570077),(1698,6826115061372641673377),(1699,8264979100320718872634),(1700,968361891486474387),(1701,118208171556999),(1702,309521584070576447957808644128),(1703,9335151509361906786461),(1704,9187505475537685807239),(1705,37782510941183411468107802),(1706,1135044011469701289),(1707,619043166591594869076782170258),(1708,8265136760400859725980),(1709,56826413423925238221193367),(1710,15975673097578183352346),(1711,6715263390865646919705),(1712,869297544769216672),(1713,9335178535360401997996),(1714,135805256908966),(1715,1121502421899878560),(1716,1126034063570387122),(1717,11812593799),(1718,138004280074406),(1719,125359426797713),(1720,96768768532615),(1721,1085492868750606481),(1722,9335178530961550278844),(1723,12282290222),(1724,1139547611097399465),(1725,101716638163113),(1726,12416573609),(1727,1139516821147680944),(1728,136905372827824),(1729,75564763641463339335647403),(1730,711622071800832030),(1731,9335174003719671251113),(1732,176478126538784),(1733,132501956968604),(1734,990912328639144093),(1735,9335174027362191507637),(1736,10603585566),(1737,9335178535359059763357),(1738,711654509541335070),(1739,1121531562313506985),(1740,47757034509309081146548254),(1741,106115221553185),(1742,9187564022332975931565),(1743,37783211921949165929889821),(1744,9187586540330844307622),(1745,34760011924705551143452694),(1746,136355549880488),(1747,986380138286637190),(1748,9076901567341157327014),(1749,6752183951195412414550),(1750,123152416579671),(1751,1089994262777110615),(1752,68915413320611904489668742),(1753,74357866968202067710476454),(1754,76473561182720885484126380),(1755,7121294485151041167390),(1756,9187347845151808798750),(1757,711616573571579927),(1758,75869024256231153060970662),(1759,15637799081),(1760,7932888169051206008966),(1761,963870387023831186),(1762,10551785325185745502233),(1763,981870484633411611),(1764,1121531562515235030),(1765,75564800543955386132258950),(1766,76171551016680268504449117),(1767,125359426838743),(1768,9335156008563756302517),(1769,91819959640199),(1770,1126020313701392467),(1771,9150454358654328373421),(1772,130305752514731),(1773,869298094457921712),(1774,1139548710609158337),(1775,75264635309063060177035447),(1776,11812593703),(1777,554655169286210673982858067990),(1778,1008885483583037465),(1779,16175112368),(1780,824246703410618515),(1781,9076892559591005741203),(1782,4929100957977402469016370397888576),(1783,7084252339176946802713),(1784,96768768565387),(1785,11437373169657520111647),(1786,9150693078024834056358),(1787,309521584070576445756839010321),(1788,7121276478999808507951),(1789,824254949747777674),(1790,9187586561771723751605),(1791,711622069653323793),(1792,9187523484988258820246),(1793,68915413334124902462079110),(1794,1116991675178483832),(1795,100615985512595),(1796,846824135148410040490903928854),(1797,9150693079125285208230),(1798,9298249001915302977622),(1799,8855446081008490315920),(1800,1108018014652342438),(1801,9298023757610624966720),(1802,819742004003135622),(1803,56826413405907541311021203),(1804,711635267551420446),(1805,626473226892803397595906343085),(1806,963879732268687506),(1807,124806650757288),(1808,8412557571359201657000),(1809,68915413320611904489603206),(1810,8412526040113757872262),(1811,1135041812513841332),(1812,9298249016208954138736),(1813,9150404784419448447030),(1814,9150675031733708955702),(1815,1121502422705234089),(1816,1117010367546597430),(1817,9187577545776040370345),(1818,75263934283211826116313222),(1819,1139544861982556347),(1820,8006783231187345358982),(1821,103367622207080622914215958),(1822,6936818046012461760659),(1823,968375087236792467),(1824,1107986675685277871),(1825,101167352135855),(1826,8412557571909225906326),(1827,41875732796355807495099205003278450857),(1828,106114617524393),(1829,8265010643666361106462),(1830,16779206871),(1831,1130536563551690927),(1832,11437499272096421175318),(1833,1139513522210095258),(1834,824246153117777944),(1835,98967590600728),(1836,1139544860909068476),(1837,98967590600810),(1838,8412526040113959207050),(1839,80273610948655),(1840,14630469679),(1841,1139514072368562346),(1842,98967590600751),(1843,75264709154586698450321576),(1844,1008905284121591904),(1845,3039519),(1846,79171347030045),(1847,544755279439118145865691332752),(1848,564555065922452710034360025104),(1849,767595972929329581895465754662),(1850,1585333595798208537),(1851,837766299459616903),(1852,10551803352778528759833),(1853,16241279023),(1854,16643981359),(1855,869298093987979409),(1856,1008859097451470879),(1857,11806208974138932191257),(1858,131956428595296),(1859,16107962464),(1860,1008911876089978911),(1861,19647110815760756311769105),(1862,1139544860841705629),(1863,136905708314840),(1864,869298093920878737),(1865,869298093786661009),(1868,16107880534),(1870,86441553675605619815735313),(1871,123708011438234),(1872,7895918079570966880271),(1873,9224218816401206624403),(1874,9150693078024834113702),(1875,963870386419318807),(1876,102815008792721),(1877,64684431138816591129526358),(1878,963817603619627039),(1880,1585335794821455904),(1881,64681995898348245719982140),(1882,64684431147823790384267350),(1884,136905574195384),(1885,9298280541963551113387),(1886,1396207697397170198),(1887,8892294512816187367510),(1888,15975398314228970872870),(1889,16779206742),(1890,132505513230422),(1891,393702715667657787947958591520),(1892,1026944424930943121),(1893,8412728726285708402833),(1894,14362222678),(1896,963817601472126993),(1897,11437733493362508881970),(1898,1121502422235340957),(1899,37782510797047329315872797),(1900,13288956043),(1901,37782510941167465194053654),(1902,1085473625216540847),(1903,963849491604750369),(1905,12765583798204147130397),(1907,11812593833),(1908,76473450484243694521901232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522864,get4 s2522864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3aca3b2c65f183d 0xd7445888af0a22 0x7c319877310ea 0xaca3b4c8bf117a) (w 0x22c43dc892d02fa 0xd743b488bb117a 0x22f453c8875117e 0x22c452b8c5c8ed3)) (q (w 0x3b3445788b90a22 0x22fc45888750ee6 0x22ce00f87690c5a 0x35ca2d0c5a10669) (w 0x20c1584a57887a 0x300a041c3350662 0x22cc3b4801f1c9e 0x92a158ce991086))) (q (q (w 0x4a4158476983a6 0xb2c34342b19116 0x197472748b3859e 0x7c31b801f0d22) (w 0x210c76688b90562 0x15741fb85408563 0x2df233fc9e50cfe 0x2d4a421c63703ee)) (q (w 0x4a415849e58c6e 0xb1416582ee8563 0x170421988b894df 0x1dca158c8b70562) (w 0x19744f04a718c66 0x2a56127876894f3 0x36ca54fc65f17a9 0x13642ad4ab98392)))) (q (q (q (w 0x2c7675687f695ef 0x3a721f3c3e71115 0x14a59cc511160a 0x2dc20780350432) (w 0x4ac19a8675016a 0x1b043538779165a 0xd8c3a3873f0d96 0x3a4c40d405381da)) (q (w 0xac4187831314da 0x9f453640b7803e 0xac405b83af0766 0x206c05f8e92816f) (w 0x7c158830f0626 0xecc13e80be8433 0x2fe1588219075e 0x278a10cc2ff0fa1))) (q (q (w 0x80469b4a6d889a 0x178622685e096a3 0x153a5a9c2051839 0x8741c94b7d8cda) (w 0x3fa1c9c34f06a6 0x128a07fc6970d7a 0x20234bc3b50772 0x70c11a86bd8496)) (q (w 0x9741cf4235849e 0x2dc25ddc2fb16ff 0x269a5e0c0c71392 0x171447b4be58972) (w 0x3096033896e983b 0x3602666cd410101 0x3092674c22b0446 0x17044634c2584aa))))) (q (q (q (q (w 0x33ee2c5886899eb 0x160a583c0ef160d 0x130c3da4d738b26 0x3a5e2e287c09d2b) (w 0x92274cc5110e51 0x1ec274dc20104ce 0x1ed2390ca7d0e42 0xd7a561ca7d1586)) (q (w 0x2e5c6dd435f8a22 0x284c0404dbb8932 0x39760068e5c9d5b 0x3abe2b8856f1c6d) (w 0x205e40b85131609 0x224a582c5c5007d 0x144c01f4eb38b8a 0x23cc3f088a5104e))) (q (q (w 0x24761e8891c9d6f 0x32fa583c513160d 0x3b3e155800b0412 0x1e3a655c8e71955) (w 0xe6c12a87a505fe 0x6941774ee1873a 0x1f8c1b588fc9dcb 0x1f8c07788c69dd7)) (q (w 0xb8c11d83369ddb 0xcd4119839c9ddf 0x1b1436186f30dfa 0x3bce0e78db29de3) (w 0x251411c823d1915 0x25161ae80fd1de2 0x37ca77ac58b0cb1 0x2dbc3964ef79362)))) (q (q (q (w 0x5ac77b839e96df 0x1b1c11b89809df3 0x3aae0868eaa9303 0x23d446284c11d6d) (w 0x240078e709d6f 0x3bee28f87e49ce3 0x215a77ec2c90ee9 0x186432b4eff81fa)) (q (w 0x3b960d48ee49e03 0x208a540ca8111e9 0x1912781c10d0212 0xd3a782c2ff0982) (w 0xdd46984f07853a 0xdd440d4f0986f2 0x86610c87e69e17 0x31c663882ff1c09))) (q (q (w 0x34004800f0e39 0x2400787148e3b 0x8ac69b4f0d801a 0x14444624f0f8bae) (w 0x184432a4f1191ee 0x3c560af87d49e27 0x175a0fec1fd1015 0xff4276480b8456)) (q (w 0x43440a43fd81f6 0x3c6610d8e5c9e2f 0x51a78dc3851c35 0x165c47a4f1d81da) (w 0x1e7a78fc8f711e2 0x3a7643f87ff1d3a 0x3312790c2791c3d 0x1e1a4c1c5131306)))))) (q (q (q (q (q (w 0x358a662c15f02d2 0x17da791c1bb0702 0x28f446545f78eea 0x221447a89030fce) (w 0x6dc0dd82829e4b 0x331466387888507 0x331e0af8b2c998b 0x2312793c15b0fb9)) (q (w 0x25fc7774e9d9d3a 0x3bbe36286c70de6 0x1c5240bc15f102d 0xdbc7494f298b86) (w 0x3ade75b88b69d27 0xeb259cc1691671 0x5f444a4f2b84f2 0x5943da4f2d8f86))) (q (q (w 0x5ac6c24f2f82d6 0x3c70f85f69b0b 0x34004881e8bef 0x57c3d4481f801e) (w 0x28b26cacd9502ca 0xa040cb4f31845e 0x3c32799c3af075a 0x3f44424f0d91c6)) (q (w 0x230c40f4f359196 0x3cde13b8e7e903f 0x39c2324ce5d0c91 0x5ec3c3479d8f3a) (w 0x1c72736ce6d0f52 0x3cda738ce5702e2 0x19c0a44f39870a 0x3cf62c58c509e77)))) (q (q (q (w 0x3cfe3e484c3117d 0x3d0613b82811e19 0x359a75bc5c51d6d 0x30027a1c27d031a) (w 0x6dc0f581f3184e 0x5a46ff4f458626 0x1e240b287849bff 0x5c43f14dff9bfe)) (q (w 0x5c43ef4f478f86 0x36ca738ce711cae 0xe0c5b54f4994de 0x3d2e67c877496d7) (w 0x9de0c682770755 0x171451684370f3d 0x8bc05d814900ce 0xeae2a987470d96))) (q (q (w 0x2dae3f08b6b1cb5 0x3d361c1837f103d 0xb6a7a7c18d17e9 0x19c42342db870e) (w 0x3c6e0dd8f1a9ea3 0x3d4e42689c1121d 0x38847318a271cb9 0x3abc33085971e36)) (q (w 0x19845ea4e6386e6 0x130c0b283aa9eab 0xd3c5e38b728757 0x198408885331b1a) (w 0x2de0c680b696e7 0x3c92587c3f9161d 0x1b0c379873d16aa 0x2d562a58a370d8a))))) (q (q (q (q (w 0x144407e84cb1675 0x207c41c8cf31c0a 0xe0c13b4f5782ca 0x17cc62d8ba884ef) (w 0x15cc2fd45e98bd2 0x192c2be4c5b8caa 0x15dc6284f59895e 0x316c2f38f59094e)) (q (w 0x17a431989b51b42 0xbb4253858498a3 0x3d662bb84b698b7 0x2ea432a8c5b18a5) (w 0x17a462885f10bd6 0x202c1d645e98c66 0x15dc4ad45eb84f2 0x9e427083cf096a))) (q (q (w 0x3b6a5d4c1bd17e2 0x25e47584c5182ca 0xbc414581fd0dee 0x21d445b8c510166) (w 0x18cc0b288af117e 0x17a62f489e083fb 0x179c5cd80ad05ad 0xdfc1d685d518e6)) (q (w 0x175470f8c728bcf 0x3b6c6794c5384f2 0xeb41c18f4d1072 0x1e422f3c5e718a6) (w 0x19c2128799161e 0x152c51b8b550292 0x17bc0704b0f82ca 0x369451c8c731232)))) (q (q (q (w 0xf6c67f8b0f0bce 0x29c40fe81650a96 0x179e4f086330756 0x179c17685f1181d) (w 0xeac0fe85e913c2 0x36c22f3c0b314e2 0x10dc516491986fe 0x179e2f3822f13c3)) (q (w 0xbc45ea85f3166d 0xeac0fe85e70c66 0x314443a41fd94e2 0x4fa2f3c8af117e) (w 0xe0c02c8b4d01d6 0x1384587848f0916 0x12e432883d7086e 0x17bc0d58e1f01c2))) (q (q (w 0x2f541ed8c0f0b06 0xc5418781650a96 0x33c06b81fd05d2 0x29c431980b30bce) (w 0x6f45cd43d78756 0x112422c8f5709c3 0x16602c813e8bcf 0x1f64587c18d16c1)) (q (w 0x2ce42a7879700a6 0x21d440d892d0a22 0x22bc45f8819113a 0x2cda029c1650a96) (w 0xc5402983d70bce 0xeac53881fd061e 0x163c69b40539e62 0x1e420fec1b504fe))))))) (q (q (q (q (q (q (w 0x514033879901fa 0x7f479843d78292 0x2402029cb3100a6 0xe0c48c45e79df6) (w 0x17541d683b31b16 0x4a40678c7319fe 0x9c029855f0756 0x206611782ef145a)) (q (w 0x157c48ccc0f0251 0xba40298a718756 0x170447a48199032 0x2d5608785009673) (w 0x206402982ed14e1 0xc547008c009033 0x2d8604c8b3694e3 0x4a4600c5d518e5))) (q (q (w 0x31462af82c51bb6 0x2e6a629c465166d 0xf6c67f84b50906 0x157c6074c5b966e) (w 0x316e62d812899e7 0x8bc51683ab1032 0x31ca700c6371033 0x75c6d54eb19b4a)) (q (w 0x18dc7794dab9862 0xc4c0298ef3836e 0xa5451340539c02 0x38062b6857c944f) (w 0x6dc0e78dbd17a9 0x3bee189827f075a 0x391e18981b71c8d 0xeb41d98371168d)))) (q (q (q (w 0x3cc4189854b04fe 0x14e31b80531032 0xf6c070848717dd 0x3d361ed84b49033) (w 0x3caa7abc5c311f5 0x2c643464f2b870a 0x245439e854f0a16 0x17441eb86c70d86)) (q (w 0x152c79983ad05b6 0xb6e6ee85870cbe 0xf5e00680091c45 0x39f416d83811b7a) (w 0x15b477d85971e56 0x246216dcbd51bba 0x157c05982db05d2 0x377216dcc5b14f2))) (q (q (w 0xb24344868d0ba2 0x14a48cc3811bb6 0xb6e0b283ab05b6 0xb6c73183131a41) (w 0x18dc029822f14f2 0x132c2cb8e7c85b7 0x358a029c05305b6 0x301425b42db9796)) (q (w 0xf6c4a343ab8962 0x8bc0298a2c9633 0x2f2e6a3887680a7 0x17a209dc18d0275) (w 0x14c6c845e9862a 0x3016347868480a7 0x1f0a62dc3831cb5 0x37dc3f04d218b82))))) (q (q (q (q (w 0x21fc47988f50f3e 0x3a5a60ec5c5183a 0x243c3ed405380a6 0x7cc2bf4d47965a) (w 0x37de31b81cf1b7b 0x317a38ec7df0e39 0x17a679e8eb90bd2 0x17cc3ba83cd0755)) (q (w 0x18cc06a82f10532 0x17ac2f98f5898bf 0x35462f82f105e6 0x316a2f5cbd50c66) (w 0x60c64c83af0b8a 0x316e0fe80530be7 0x8f4119802f00dd 0xcd4109840f0ace))) (q (q (w 0x3cc09586750896 0x1cbc3bc8363186e 0x231435786c10d4e 0x229446e87e10f3e) (w 0x1cfc3e0887f11ee 0x171409487470e7a 0x316c7368a370a9e 0x24b45ea86630b8e)) (q (w 0x17a402981fd0bd6 0x129c26d406f8a96 0xfc45388129891a 0x3cf42c58eb916ce) (w 0x3072207c55f0c6e 0x3bec2f9844b925a 0x1bc5ea840f00a6 0x119415644a78a96)))) (q (q (q (w 0xbc424c8b3718a2 0x18dc33484a701aa 0x1be0378bd500a6 0x129e3e184c31171) (w 0x21d22b3cdad116d 0x28b22f4c7b30986 0x1e82037c22f00de 0x22043f18e291936)) (q (w 0x17ae7ab85c311fa 0x61c1d982811e61 0x343a037c05300de 0x54a2f9cee503ae) (w 0x3540a946af81a2 0x60c6f48e5e8d83 0x60c68c4a7180a6 0x3440c18152983b))) (q (q (w 0x29c60298c1d14e2 0x17bc5268497079d 0x161c2ff857f12b6 0x245479286450c86) (w 0x153c3a387410d4e 0x198c6f38a370a8a 0x29c473682f717aa 0x152c4ac892d0752)) (q (w 0x3cc4319806f062a 0x35406582e9015e 0x1bc538830f00a6 0x23dc61687e0815f) (w 0x175c2d485c510fe 0x245479286450b0e 0x153c3a387410d4e 0xbdc5ea8663146e)))))) (q (q (q (q (q (w 0x24b453883a91cda 0x256603783150a96 0x1bc1d48de712d1 0x3cc44ac8633015e) (w 0x9e440583b0815f 0x19142c38e651017 0x1d0435389151e4a 0x28dc496854f0e8e)) (q (w 0x2f5433186c10a96 0xc5418782f700a6 0x1bc5388e6d0626 0x2daa057cf31015e) (w 0x256614081230b8a 0x1a9c48a86451e49 0x161c2a687470e82 0x25645288a371016))) (q (q (w 0x2fd417b854b125a 0xc3c5ea86630d82 0x61c0378313062a 0x2be7988053015e) (w 0xce03a83f50065 0x60c1fac54b0895 0x1bc18a80af00a6 0x153622b8b368897)) (q (w 0xeac5d484651b61 0x2a0c2af8cf30a9a 0x112c334863701aa 0xc3c2a58bd51bce) (w 0x1bc1d48313062a 0x17aa225c053015e 0x3d322a6c54b125a 0x3542f589598972)))) (q (q (q (w 0x60c31b844b0a9a 0x1bc18a80af00a6 0x15361c189668897 0xf442c282e902a5) (w 0x2d0440d881f126e 0x32ac31b82f7125a 0x256e70f88391c0a 0x3546d58103029d)) (q (w 0x37a42a6895b0932 0x18dc1898315061e 0xc5405783f492b7 0x1bc2a5895b00de) (w 0x14c22580af0d82 0x37a468c8f2887eb 0x1b0449683f50bd6 0xc54029854b1506))) (q (q (w 0xfd622580af00de 0x256c52882290065 0x2bc03783130a96 0x14c0c38bf50d5e) (w 0x54a057c3f50502 0x14c1fa81870196 0xcc2e18f408453 0x8a479481510086)) (q (w 0xfd405781870d5e 0x1bc029830f0626 0xc542078bd480df 0xbd41a38154815f) (w 0x3ada114c63703ae 0x199c59880af02ae 0x60c2a5806f17aa 0x11c41d5434780a6))))) (q (q (q (q (w 0x26d4722829f079a 0x2f5433386371a06 0x23cc51d88f68757 0x1d0448a85c511ea) (w 0xeac17b89590a9e 0x199c51b834701aa 0x60c0ab863717aa 0x1bc0298b31015e)) (q (w 0x105435643478a96 0xfd63168da08757 0xac2207c2d91b75 0x18d44b440b7816e) (w 0x112e3318e4c882b 0x34622f5c5971e35 0x24470b46ad8302 0x10860dd842092b3))) (q (q (w 0x2b4a4adc1b717ed 0x165c72349678c62 0x20d629a883492d3 0x2aea51dc1bb1c35) (w 0x18a47334a718cc2 0x2b4e0b38c249577 0x3b5a5b5c1671d15 0x6f452b4ba982be)) (q (w 0x2dce1be8b7297ef 0x2bc2612c1831681 0x18dc39c4af18316 0x10860c184208e73) (w 0x25a24b3c66312cd 0x184c41a49698c5a 0x206631a8818906b 0x78a583c15f160d)))) (q (q (q (w 0x57c4c141e382ee 0x30de3168f449307 0x207c40d80b30e51 0x53c7368a371956) (w 0x152c1a0837106da 0x3bec6fc43418cce 0xd0240fcb3117ba 0x207c1d783b30502)) (q (w 0x3bec5ea80af125a 0x2f742a580531662 0x27aa057c06f068e 0x33ac0a78229022e) (w 0x2f541a380af01aa 0x69a037c05300de 0x28b2057c0d10196 0x2b9a037c22f00de))) (q (q (w 0x1f0c47d88b91c52 0xd0600685f28453 0x19221a3c2211cb9 0x3cc65045f38eea) (w 0x1bc54f8eb68c93 0x207e029818302ae 0xecc1c0827f1cc9 0x39924f5c3af1e56)) (q (w 0x27ac189830f1412 0x207e037881f1e62 0xd024f5c5971459 0x27ac40f4341961a) (w 0x376a40fc22f00de 0x822141c3810506 0x29e440f49eb8436 0x2d84156481f80de)))))))) (q (q (q (q (q (q (q (w 0x2e2c6ac84b4953f 0x2c341a089190aee 0x3544da8f2b05e6 0x3bec31c89f70306) (w 0x2f546ee856d0eda 0x12d460d84b68683 0xc3c54f82f50aee 0x1db46ee83ef0682)) (q (w 0x152c7988f5517aa 0x207c31c80d500de 0x18e44f3434180a6 0x35418a89b5153e) (w 0x1db40c385970506 0x207c037822f0682 0x14c40f86c100a6 0x1be2e188d480a7))) (q (q (w 0x3cc2029c0531465 0x14e02982838866 0x1e121a0c1111741 0x2cb21f7c7a50992) (w 0x1ab441144b78176 0x207e2e188f88d83 0x156c48cc4830a01 0x14dc1cb855a936b)) (q (w 0x1e640b087ba872f 0x2a7e0b087868a6f 0x1f8a586cb330f55 0x3812599c80102b2) (w 0x32aa5b0c36f06da 0x307a5c5c36f06da 0x56454f49339266 0x10cc5194a9f961a)))) (q (q (q (w 0x3c0d283f497bb 0x30dc7a58009001a 0x18b4514863b06da 0x227260fc223062a) (w 0x13243e04c378d2e 0x9ac0404c51916e 0xbbc19c824298b7 0x6dc04081c91b66)) (q (w 0xc4c0298c5b075a 0xa7c0d441c98c6e 0x90e59c88fa8353 0xc4e31b81d31be9) (w 0x14c04081c90abe 0x21d426088788393 0xa3e001828e90eb 0x1f8a62fc3130101))) (q (q (w 0x12de3e18801096e 0x92a64cc7690101 0x2040e98c9b84e6 0x7260e48ceb80a6) (w 0x387c2d9830f075d 0x99413583130ad6 0x1e6c79387fa8b67 0x17c41774d0f998a)) (q (w 0x9ac5d2831303a6 0x72404086330752 0x12dc44041c980a6 0x130445f44b79172) (w 0x14442a74d5991b6 0x2040e487689b43 0xe0c4e741c980a6 0x7242d98768939f))))) (q (q (q (q (w 0x14e67580530102 0x1f0a0e4c0670f3d 0x5643ee45b39666 0x2ae60db8ab89667) (w 0x33ae1c182650759 0x31cc60781ef1d61 0x118c33184fe9b57 0x36ee07683329b63)) (q (w 0x5643e34ddb86c6 0x385e1bf8e1e9bf3 0x1e225cac4671729 0x2a7c58687cb02da) (w 0x38142608e68953f 0x130446a4b0d9036 0x221270dc8fb1172 0x70c53d4e2390ea))) (q (q (w 0x327c6e387f89c8f 0x371e14f8e3e993f 0x154a71fc3d1188d 0x23c6e54e5f82d2) (w 0x3972731cd7101b6 0x1341244e658402 0x3a2e05d87c29ccf 0x87e124821f0065)) (q (w 0x3ac67978d850fe5 0x1eca75bc17b0f25 0x215276bc87102fa 0x2646184efb8302) (w 0x144c3944f1b85ea 0x1f540848f169e4b 0x34ee69d87f302be 0xd441a7829f034d)))) (q (q (q (w 0x3ade75b87b49e2f 0x1ea278acf150fe5 0x24542e64f278206 0x154c3a387410e0a) (w 0x6bc0d983268b9b 0x5ac3e543279dca 0x140a78acf1502ee 0xdf478b4f298a66)) (q (w 0x5ac3874f178cc2 0x34ee78a8d3b0212 0x3cce08981170e75 0x2dfa030c42900c1) (w 0x30243e243098612 0xb24162868c96ff 0x1a0c77442ad855a 0x2bd61648af48d07))) (q (q (w 0x3ba644d851f0fa9 0x39ba7a0c4c112e1 0x25c2fe4f458332 0x5f43c245fd812a) (w 0x43469d4f5782fe 0x197c7944d3b9e2a 0x14027acc89b1e53 0x5ac4484f5b8802)) (q (w 0x24bc1994f5d8ffa 0x24be38186f70736 0x29ea7afc4350329 0x7c473241d183a2) (w 0x30627b0c24b049a 0x4640aa4c198cbe 0x34944e6800c9ec7 0x2c08f8b8e9ecb)))))) (q (q (q (q (q (w 0xf5422d8ac6971f 0x116e08a8b8c87ab 0xc9a563ce011739 0x6ac6074b8d8c6e) (w 0x2be61ed8af919a2 0x2faa5cec465154d 0x33462698adb0836 0x3bca700c45901c1)) (q (w 0x291c33848439086 0x29065208ab2948f 0x1f02779c40115b5 0x10145c74f678172) (w 0x3a9e2078ea69ed3 0x10cc21388351351 0x3dae0598b36906b 0x1e127b6c5c51075))) (q (q (w 0x34c0a94f6f82e6 0x3dce56a83529ee3 0x3dd60b781790f0d 0x1ea25d5c0cd1755) (w 0x5e43e14f6f9ede 0x33040aa4f778f42 0x6940d78df49ef3 0xdac3008a48835f)) (q (w 0xf661ec89a49ef7 0x6fc0dc831d1451 0x3df62bd8a7a934b 0x15fc7bfc1eb1aa9) (w 0x156a7c0cabb0b16 0x45c38a4f838316 0x2b6c4ce4f858226 0x3e2647183ce9f0f)))) (q (q (q (w 0x2c27c5c3010f85 0x33d44624f8d811a 0x3e3e2e08f0c99eb 0x21627b7cf751edd) (w 0x170444a4f919586 0x1f027cac8931f27 0x3e6617e8f979a42 0x1e1e0b3815d0f0d)) (q (w 0x1cc47cdc0fd09d1 0x170446f4f9d921e 0x1ef46f287fa9f3f 0x18c45d54de59bfe) (w 0x37fe2e088d29757 0x2027d0c17f0f3d 0x5943dd4fa38b8a 0x5643f94fa58ff2))) (q (q (w 0x1ea27d3c7d50f6a 0x5f43e04fa982c6 0x34c66b4fab9126 0x3ebe1808cd29f5b) (w 0x3ec674180b91211 0x1e6a7d0cfa111a5 0x3d5e7ab87bd02f2 0x1e3a041c6a70105)) (q (w 0x39a27d9cca71e9e 0x58c3c24fb595d6 0x23527dcc1671f6f 0xd7444a4f2d9e5a) (w 0x3ea60ae8fa89f77 0x234a7dec26b1acd 0x5743fd4fab9f56 0x3c5678a888f0fba))))) (q (q (q (q (w 0x3ac44478e810ff5 0x26ee4dd81449d03 0x3ada182c3050d31 0x2f145964eb19eae) (w 0x3adc4474bc586b6 0x3a446f24eb79eae 0x13444cf4fbf82ae 0x25064a0889489a3)) (q (w 0x21fa7e0c721073d 0x5bc3e5494b9296 0x332c4034fc38f56 0x3e9c7d48fc29997) (w 0x3ea60778dc49f4f 0xd3c14e82010ee9 0x3b5c43c4fc386a2 0x35ce0e58d729daf))) (q (q (w 0x3f161f081d50b09 0x1eca7e3c205034d 0x5cc3c44fc982ca 0x93c4d94fcb8f96) (w 0x1e1e3c38fca9f9b 0xb8412781c3048d 0x91e38286ef073e 0xbd468d80cf034d)) (q (w 0xa2c52a4d1b8c72 0x74c66e82f505ee 0x3f2e05d87c494ab 0x1fa7e7c2490101) (w 0x3a9c3f7407f8632 0x6143ea4b97972e 0x3f4614c8f4a9d4f 0x128a7e9c2730101)))) (q (q (q (w 0xc6469549c19382 0x3a843cb4fd58636 0xdcc18c8c449d43 0x39927ebcd7f0cc2) (w 0x361c7eb831913be 0x34fa6c3cd7f06e6 0xb3c7134d3f8cc2 0x25d2713cb851dea)) (q (w 0xb3c18e4e658cc2 0x34c06687109faf 0x3f660c18d1902a6 0x1f9446481811681) (w 0x35b27edc51f0a22 0x30f27bfc58b1efe 0x36a432b4fdd8dfa 0x10ec6ef4fdf8622))) (q (q (w 0x288e0678a229bbf 0x1f12608c0d71821 0x3f8e47f8fe18996 0x196432b85950dc1) (w 0x1b8603882888b2b 0x2ae2116c22d027d 0x36a475c4ab983e2 0x2c06d4da98622)) (q (w 0x5f43e24fe5800a 0x11e404287089fcf 0x11e630c8b84810b 0x1a2a384cd89147d) (w 0x1e40a24fe98cc2 0x1f1203cc0b501ce 0x2d635687a302f6 0xb3c344868f1a25))))))) (q (q (q (q (q (q (w 0x3ce41c38d5114b2 0x142c7ed890116b2 0x5ec3d1815711ce 0x1c40a04fdb8f8a) (w 0x35441d88a59059a 0x35464738b591e72 0x39d41fc86030e79 0x3b546554603884a)) (q (w 0x180c47f8f431e6e 0x23243e28d511202 0x180e0a88b4101d6 0xdfc0968ab71955) (w 0x170c428412d8706 0x23e4097807504e2 0x3f6c0968bf50c06 0x34401380250052))) (q (q (w 0x225c0ab871102a2 0x1f140bd87a31fce 0x23c6374025816a 0x1f140bd87a3004a) (w 0x1f940b887c4804b 0x5943e24025804a 0x200a012c0251006 0x943e2816502a6)) (q (w 0x10d446b402582ae 0xdfc69240b5804a 0x123c06f8e6f1ae2 0x14c7ec8af112ca) (w 0x273c5db84271352 0x235c0ab85c30102 0x1e8c0b08803004a 0x239c61c87c5016a)))) (q (q (q (w 0x4be21988f8825b 0x4b601288d7025a 0x4b4301cd170ab5 0x9446b815711ce) (w 0x5b405a87a2825b 0x2d63e2812d0fca 0x9446b88e71d91 0x5bc3f281790f46)) (q (w 0x4b605a88970f8a 0x9446b8445103d 0x225c3e281790f46 0x9c53d481f816a) (w 0x5440478711156f 0x207c040894f1686 0x1e8c0b787e502ae 0x1f140b1880302f2))) (q (q (w 0x9446b80b5112e 0x1540818138903f 0x4b46b7848f103e 0x200c3d187e51d96) (w 0x1f140b1817902de 0x9446b80b5112e 0xd92012c8e702ae 0x2134446405583ba)) (q (w 0x4b60b087b4816b 0x13a0eec6370b09 0x271c573406180c2 0x3a9a40fce3b0c02) (w 0x3546288888f0a32 0x12825c7c667171d 0x74c0ee4e3b93b2 0x7762af81dc9ceb))))) (q (q (q (q (w 0x111a753c02b1485 0x33440a4ec980e6 0x199c7b94ed581a6 0xa340768bc09e6f) (w 0x3dce1468bc09e73 0x214a7ecc9b90941 0x11342764fdb8e56 0x29065208cf69fcf)) (q (w 0x13b212cc2591009 0x342423747318e62 0x340048e029fd7 0x2c0410e8e5c9c07) (w 0x1f0a580c6570596 0x34f46224fed85fa 0x93c12482569fdf 0x131c386852084af))) (q (q (w 0x1c360488c128a43 0x2e3a609c24d0101 0x21625c7c209009a 0x3e427f8c7b5017a) (w 0xa344f94f918e42 0x14f40c7855a93e7 0x3fd614682e29fe7 0x1d8a7fbc7390101)) (q (w 0x3014329443f887e 0x81a29ac6190a6a 0x16dc6274763971e 0x353c30c8bf6971f) (w 0x15c45cd4bf78b6e 0x11e65c28479180b 0x3962627c44d09d1 0x275422d4e5993aa)))) (q (q (q (w 0x1dec3ee445b879e 0x193a7fcc88f10f2 0x287c7d8464f8ae2 0x3fee44788610f7a) (w 0x39b47fecf57111d 0x40061348d2e9fff 0x400e05c81631365 0x7fa7d8c1631f61)) (q (w 0x10240ffc3ff0dbe 0x3e6c27682110082 0x1a9c39a83370666 0x3f42f1875d0eb6) (w 0x1b7e0b18b0a87ff 0x3b166cf851f1d89 0x401621985511161 0x3a8a803c16d0f71))) (q (q (w 0x14a804c9771d56 0x7c14083b3062a 0x22c2805c1570562 0x1ee40b8900d888a) (w 0x55c5fa83710fb2 0x5f48064bf5a016 0x2fd63dc8bf51116 0x2dc3ec81710f71)) (q (w 0x265c1698ddea017 0x22c4029844f062a 0x7c05b80bf2016 0x70205bc157116a) (w 0x2fd445c8aeb04e2 0x3a7c3fb40bf82ae 0x1f640b888b102b2 0x9f43dc83b106e2)))))) (q (q (q (q (q (w 0x2dc74980bf1036 0x17c03a41c182ae 0x1fdc26e81c1022e 0x1ee40b881591162) (w 0xecc1b881f50fb2 0x206c13e8d670762 0x55c05b8e93017e 0x17c532888a80bf)) (q (w 0x2dc63787d8816f 0x2fe02f888b163a 0xac405f81051639 0x2dc3ec805f1116) (w 0x17c76f88b080bf 0x7c6868152816f 0x5843ec87f71686 0x55c00287b902da))) (q (q (w 0x2de05b805f0f2e 0x1f646f48d1912ed 0x17c3cb87b902da 0x1fda05fc157016e) (w 0x17c3cb80bf1da2 0x70680387d8817f 0x1fdc0828d5b029d 0x3c640b681610fb2)) (q (w 0x1e5c45a83190f72 0x7c405f801f00be 0x265e0ab83b1075e 0x265c0ab80bf14b1) (w 0x53c21080de932f 0x1f640b08eab0fee 0x55c4cb90070f72 0x7c05b805f0f2e)))) (q (q (q (w 0xdc40e040b7817e 0x1e5c05f801f016e 0x17c3cb83e700be 0x2de1bc8f0a80bf) (w 0x82205fc2cb1bf9 0x99412441c19ef2 0xc6478943e78402 0x194c7eb86588843)) (q (w 0x265e18c83ac8ca7 0x29960e58dbd1971 0x19847f7822114e1 0x2d0e28984ea963b) (w 0x39725fac1d50499 0x358c16483bf1c5e 0x186c6b14dbd8402 0x3afc7734ddf8376))) (q (q (w 0x144c4584dfd9036 0x22bc02f8433200a 0x394c804811d0fb2 0x1984003800b0536) (w 0x22c62db8dfd06ee 0x25dc14582050699 0x3a4e0e181d512aa 0xf7c2c085d10495)) (q (w 0x3a4c126820512ee 0x16dc6fe83771162 0x187c5cd48b18cc2 0x8046fe83771c6e) (w 0x1c0c4bc88b1116a 0xbfc1cf86fd1356 0x2c9c71b4e9380be 0x37f2768c66106ee))))) (q (q (q (q (w 0x22c47498ed11a7e 0x26ac00f8ecd1172 0xe7c38189790dfa 0x22c642e805f05fe) (w 0x22ce33088b314e1 0x2afc1d58b1b0849 0x22cc6fe8a53059e 0x9cc459c373075a)) (q (w 0x1984458888b0bd6 0x18ec00f8ecd1172 0x19842f588b29163 0x18ec00f8ecd1172) (w 0xb5a459c8b1049e 0xddc14d861f0156 0x175c5cd85b71bfa 0x22d40ea857512ee))) (q (q (w 0x279c190824b1442 0x7c76688b90c76 0x2ae45988b1049e 0x22f23a8c1e70ea1) (w 0x7c33080ab177e 0x1fdc08b8eb48157 0x93c12090030696 0xc641618d371116)) (q (w 0x22c60e181bb017e 0x22ce75f8d2f1bf9 0x2c8c45988b10f71 0x29a42bf857d0056) (w 0x22ca3dcc8bd0b16 0x12345cd48b1859e 0x7c3dc88b11dea 0x29a405588b510ba)))) (q (q (q (w 0x1ee676688b9117a 0x22c605b8b532011 0x22c64588ec50fb1 0x9cc44589d117ea) (w 0x22e402f8ebf04de 0x92431d801f1d9a 0xa2c76948b3917e 0x3aac2c3834b1ada)) (q (w 0x26ac48a8bf50c82 0x1f6437e8701016e 0x222c4e88bcf073e 0x9d413782730f2e) (w 0x199c4578249049e 0x22e442e805f1166 0x22fc31d801f1d9a 0x16041ef88b0816f))) (q (q (w 0x245432085871ada 0x222c4e8839f0e02 0x3afc13782730482 0x22e402f801f049e) (w 0x1a423ecc63b1d9a 0x92a42ec24b0aea 0x199c458ca430aee 0x34dc102885d1167)) (q (w 0x7c1008ecd1172 0x1ee470680b70fb2 0x157c05588bf1176 0x360c69e40ab8346) (w 0xc9479540b78cc2 0x3b0a3dcc5970347 0x7e00f80ab0cca 0x2ae1a7878b0699))))))))) (q (q (q (q (q (q (q (q (w 0x1214279809708d9 0x19d42ce84ea869b 0x1e2e5a8824889e7 0x21844eb851f12e1) (w 0x21ac437886d0fb3 0x18f467b485d8fa2 0x1bbc06380f11ca2 0x1ccc3ac89bf0e6e)) (q (w 0xf7c2124733889a 0xd4465f84f7101e 0xd8c42e47378d1e 0x12fc38947598fa2) (w 0x18a443644bb8976 0x217245fc8591812 0xdcc1d28cbd1c66 0x2b541aa8135117e))) (q (q (w 0x218428585ff069e 0x13d434884f702ae 0x21bc3148e2c917f 0x25de2ff820b12c2) (w 0x38b42e08cfb0cb5 0x355c2b0868710de 0xce466b80911ae2 0x1ec461c8977117e)) (q (w 0x17fc43281550d22 0x13443384f709ea 0x160232dc8671eda 0x1cdc013865b1746) (w 0x21b427b84f51b96 0x1d0448a862f0abe 0x18a471888610a9e 0x1cde0ab850b0c6a)))) (q (q (q (w 0xdcc45fc4310335 0xd5409a885d0a56 0x18a443285570e6e 0x1cde0ab862f0c6a) (w 0x14b442b875910dd 0x20ec5cd87370a56 0x155c2e085c510d2 0x5540a881570846)) (q (w 0x18a431a84f710ca 0x13d4348862f10ce 0x1a4431a84f71ef2 0x7c478c44f589ea) (w 0x35c227bc3b1075e 0x179471b81e90ac2 0xdcc1a78cd70d22 0x70476e82da83d3))) (q (q (w 0xaac6678d7f0376 0x2ecc0f48fad1aae 0x3b641b9834f0122 0x2ecc1a78091095a) (w 0x18d466041e986e6 0x70476e844685b7 0x15241e28b090376 0x217c2248b09150e)) (q (w 0x3eb400f8729093e 0x61c05980910556 0x347c39e82db138a 0x147c0ab87b11946) (w 0x60c3e8818b10c2 0x70643581e910de 0x1124284865b150d 0x2a64394849f10be))))) (q (q (q (q (w 0xd544b8867310da 0x147c05981c1069e 0x1cfc3bc873d138a 0x55c3d88ca31a3e) (w 0x60c3e8818b10c2 0x7060f4886f10d6 0x7041a9870d06a1 0x17d440741c18c5e)) (q (w 0x1a3c31880d3019a 0x1a3c31785f483d3 0x219427a8c6685b7 0x267c43745e58d1e) (w 0xf0c792881f10c2 0x4d43e885e510be 0x21b40a8815710ca 0x93c1d043c38c52))) (q (q (w 0x15ec396824b0e0a 0x2a1c42f8a43109a 0x18a47188f910786 0x1ec4049862f10d6) (w 0x7c407835510b2 0xb6c6e581570382 0x5540a880b303d2 0xa220f4c68f17da)) (q (w 0x154a1d0c5d51b7e 0xe846b243c38986 0x1cc0aa868f0382 0x276442641c182a2) (w 0x179626183a18aa6 0x93410d81c114f5 0x55456280291ae2 0x75453d41c1800a)))) (q (q (q (w 0x290a339c0050cb7 0x19cc08d870d87be 0x9320e0c0050382 0x12b40aa46738af6) (w 0x19cc7be800b0092 0x1a520f4c1c103d2 0x12b6407840709ea 0x12b427ac04b1ef1)) (q (w 0x7a421284130c6a 0x3cc5a141c18382 0x12b6347896a83d3 0x5410a82bf14b5) (w 0xe7c03c80e703ca 0xc1200ac14901d2 0xe741cd825b04ba 0x23e442988c683cb))) (q (q (w 0x274a12ec65d0cbe 0x43438a42bf8c6e 0x74c36b43058212 0x1cde4718f608ce7) (w 0xafc0e98cdd052a 0x5600a839a8eb3 0x1cde3ac82e90e6d 0x217673186651c15)) (q (w 0x2454250891d0c89 0xe7c37e8701138a 0x22e4264885d049e 0x20040b188fb0166) (w 0x9346fd8d1b0f86 0xb9c17482eb05ee 0x1d6417486d70eb2 0xc3c44a82cb036e)))))) (q (q (q (q (q (w 0xc5c78642e78e6e 0xe6a173c2e70622 0x6ec39b42eb9212 0x58c3e142e785ce) (w 0x1cde0e98c26861f 0x18dc1778df71c41 0x157c10088e30496 0x74c50982e70e6e)) (q (w 0x33c06b871485cf 0x1cde2268b7681af 0x1d6644282ff10e1 0x21ac401802516b5) (w 0x231c07e888090bb 0x2476797888e9213 0x31cc56585d51ccd 0x25de3148ef492d7))) (q (q (w 0x14a4e8c3230759 0xeb436449d38c5a 0x307c1d94a5b85ee 0x376a534c315089e) (w 0xa3473c8a99931e 0x2c6e1378cb895ab 0x12845a1c9b91ca1 0x2d4e2648b51817a)) (q (w 0x1ecc44180bd0bc9 0x2a2a5bbc87710f2 0x26ac4bc86fd0aa6 0x11dc22a4a8b8dda) (w 0x1f1222ac4a10946 0x105445d447785fa 0x2f3e1ab81ac9747 0x239c05980c71745)))) (q (q (q (w 0x302673c87c497db 0x23ca60fc0ed0fc9 0x23c5c04ca38b82 0x32f631a8f4c9703) (w 0x60c5ac8a5309ed 0x13de082837d06a2 0x3cea4a8c37d12a1 0x9a43ba4b5982ce)) (q (w 0x24964928da09a37 0x11ee1ce898508f5 0xa417682a103b9 0x130c3c241dd8352) (w 0x10ec0c78af6930b 0x2edc4ce4af78a76 0x2d605a888a933b 0xa84316855f1a29))) (q (q (w 0x156451542a185da 0x360e25388d48ab3 0xbb436b82a11459 0x121c23841dd83ba) (w 0x3c02150caa10cae 0x3d7446842ed89ae 0x37f61be8fa688e3 0x15e00280570065)) (q (w 0xa543ba83171c89 0x9cc6f3429583ba 0x383639488c69c17 0x3e72716c9ef1419) (w 0x347a719c44d0a22 0x6f42284e378982 0xc443088eb888a3 0x64c13883b28c23))))) (q (q (q (q (w 0xfc457684da9c8b 0x379c75c8977091a 0x3a4e56580de9cc7 0x130c755c0bd0941) (w 0x8047ea83ac9d6b 0x111a75fc24917c2 0xb6c33282731846 0x372c51084050806)) (q (w 0x2a1a761cce101be 0x3f0c7f58dbd0a92 0x9ac3338a39069e 0x934521841304e6) (w 0x34c56280291ae2 0x60c0c38ec3000a 0x692761c14d0316 0x3b161258a211ae2))) (q (q (w 0x3b0c1e383cb088d 0x61c7628273074e 0x23c0a94ec38316 0xdcc5344ecd82a2) (w 0x2aac1a54a69889e 0x3b6626c86589da7 0x61c1388df102a1 0x3bd60248a129dbf)) (q (w 0x35d271cce390ab1 0x33c2780c9050ac2 0x3c041d58bb5082e 0x92c69282c9069e) (w 0x19841b983e71ac6 0x14c18a8cdc976b 0x38e40c58e0e9ac7 0xfdc2ac802907b6)))) (q (q (q (w 0x113c7ef82c90caa 0xfd47a48db30122 0x274c029831503a6 0x74c1fa444f84e2) (w 0x9ac132844f1fa2 0x274c31d8d630ed2 0x1092227c053062a 0x62c40044138826)) (q (w 0x1f8c46a8881165a 0x2a64596465582ae 0x358e0c381529533 0x38d2227c44f1459) (w 0x289475c4db38316 0xc541fa82f30122 0x2896227869100a6 0x28a475c861d1735))) (q (q (w 0x33a47124e0f862a 0x3d2a71ac2f1004e 0x18ec6158e3519d2 0xf5a615c3151452) (w 0xc545148c2b04f2 0x113c51280531c1e 0x19c1f78ea084f3 0x9e64e9827887df)) (q (w 0x9e413f8d5500a5 0x165c0294279889e 0x390213cc44f04f2 0xc545148c6b052a) (w 0x28b413c80530c5a 0x7760ee82f2889f 0xfd618a862d07ea 0x4a24e9cb3104f1))))))) (q (q (q (q (q (q (w 0x3ae45b383f11b66 0x289c2af89591e7a 0x25a4712836d13de 0xa540e682f113a6) (w 0x28a453483f51b3a 0x113c13c862d062a 0x2cf4070405380a6 0x5ec72a81528253)) (q (w 0x55c00287930e36 0x9e67978e88839b 0x3cda14ac52f17bd 0x6ec69f43158236) (w 0x113e67885bd07eb 0x32aa4acc9151e09 0x13042a7496986f6 0x18b40ee82ee93a7))) (q (q (w 0x28963148d9683bb 0x156c2468cd11265 0x24ce17e87c0891b 0xd1a513cb8102a9) (w 0x3ca478a43478ade 0x29a63148d729453 0x304259ec6351f89 0x198455f4bdf8c72)) (q (w 0x2a1e3338a86957f 0x2c5a4a8c66112a1 0x14bc60c4b178cce 0x30460808efa8a5f) (w 0x32ea60ccf271ca9 0x18e45114c2b8406 0x13de33084f69447 0x3f0a14ac65f0529)))) (q (q (q (w 0x18a47134cd18cca 0x135e26b85349a7f 0x36a229ac6611efd 0x379c61c4d738c5a) (w 0x15e0da80569b2f 0x12da6bac9df1ae9 0x67c36744b78b66 0x1b3e2b28750833f)) (q (w 0x2d4a05bc1bb016d 0x50c1f747518602 0x113e22785ba87df 0x2122ddc6291f01) (w 0x60476540858772 0x116e32f845a96a7 0x2c7210fc1b5043d 0x189c2104b1d86f6))) (q (q (w 0x36763338f688843 0x2c0257cc63515f1 0x19846c34b019d1e 0x87e133821e9b0f) (w 0x295258ec1bb1639 0x19846de4a558c6e 0x95448581469b53 0x2dc400f425580ce)) (q (w 0x36ce2c58d369217 0x35a26dec24f1f9d 0xdcc1a78abf069a 0x35a62608d38869b) (w 0x274a54bca970fdd 0x1fec1cd8e0f92f6 0x93c1254e258fe6 0x38d62ff8abe9c4f))))) (q (q (q (q (w 0x25c23e7c9050f9d 0x38e628f84cb02e2 0x1f72720c1910ab5 0x2aac1d84e8981e6) (w 0x3abc2f94e8f84ca 0x56c3ed45f386e6 0x139c075813c9d43 0x16ac616413d89da)) (q (w 0x36ce6748db28b57 0x130c79f85110f75 0x3b2e24c85530aa2 0x2cce6ca8b330f79) (w 0x12ca77dcaf50ee9 0xf861f08585004e 0x1a12259ce9b0101 0x7ac5ba4c6198c2))) (q (q (w 0x2a5e54b880496eb 0x23ea3acc75910ad 0x3c06434889505fe 0x15762ae822b170d) (w 0x3ec25c3c2ff1875 0xdac4434f0b86ba 0x364a789ca170fa6 0x9bc68d4d938c2a)) (q (w 0x3c9e3328e4c9a37 0x1422795c1810d5d 0x1d32688c5051a22 0x130c74c474d8e0e) (w 0x37a468c88149e5f 0x46408a88149e6f 0x1d1c7c88b5e9e7b 0x14440948551186a)))) (q (q (q (w 0x934446855f0386 0x2054026840512d6 0x254c0668acb10b2 0x554059889101a6) (w 0x284c66041298102 0x138c0408407009a 0x225c597889896bf 0x128422684b90982)) (q (w 0x2d7c21283d10946 0x14442a8873d138a 0x2d7e44580b302ae 0x14b46c68e4705c1) (w 0x21645ae819b1f22 0x127c20284491bf6 0xf4437789c5084a 0x154c59087470e7a))) (q (q (w 0x222c5af888d1d2a 0x2e6c21b84290252 0x55405985c1112a 0x152c0ab80811122) (w 0x33245afc89b0253 0x46c32d8f3c9c8f 0x224c11788911c8e 0x2f42723c3c5111e)) (q (w 0x222c58fc4c3163e 0x55c723844908ae 0x1dca723c88f0f6a 0x13bc0cd846f193a) (w 0x109403985611c8e 0x34c53d889b10b2 0x4a46fd80291ae2 0x224c1178155158a)))))) (q (q (q (q (q (w 0x32766848815111e 0x145627d851514f5 0x342440a8c9d0236 0x66c0948f58993b) (w 0x1cc5438999111e 0x2b146b8889314f6 0x8bc448815502a2 0x2b1408d865a958b)) (q (w 0x17042198894958b 0x2d7a79fc8931d2b 0x2d7e0a8822f0cbe 0xf3c2e0842f1129) (w 0x223c7238b5f1612 0x381c44988591e7e 0x2b1479e881502a2 0x3a5464e4ac59122))) (q (q (w 0x2b125afcac51126 0x46c79e81190a2a 0x4a474a888e8a2b 0x319c32f88931136) (w 0x224428a8b5f080a 0x46455b4515845e 0x5440a9811b1e7a 0x26e425145158a2a)) (q (w 0x11347f88ac585c6 0x15dc2bc8c731116 0x109412683d10386 0x225c42c828d111a) (w 0x55c0e68f3696bf 0x1e4c0ba87d50e36 0x14c00f41cd911e 0xc2c40242b18562)))) (q (q (q (w 0x3543d54c9d8f56 0x99c1368d309c8f 0x37f61b98dfc84cf 0x365274ac3b11d01) (w 0x3cde3fd8e8106e2 0x34c40fb8d371419 0xdb41b782711c8a 0x92c0e58f089c8b)) (q (w 0x39147d3837504ce 0x3a52133cdfd1e6e 0x99e1338157086a 0x99e13382751419) (w 0x14f47f98af315b1 0x16861b185a095b3 0x2aca570cc3915c1 0x11346cc498d931a))) (q (q (w 0x366622687ea95e7 0x19841448af70719 0x1a3434283a30596 0x19360f9856d0c9a) (w 0x1934176856d1351 0x162c314856d133e 0x2c946d245918b22 0x19360de81b507e6)) (q (w 0x267e7e08b5f10e1 0x224c4338a8d11e9 0x23ec264825c95ef 0x1d443e0425d8f86) (w 0x1704651886711ea 0x267c37e89c504ba 0xf44211801f1296 0x28b449880e104ca))))) (q (q (q (q (w 0x93c1e2848709ae 0x3fa4654821b037a 0x55c32e855f0cbe 0x1a2c213864d0ab6) (w 0x97611182270d1a 0x9743118d451db1 0x32a40de81b50376 0x109c326855b0cba)) (q (w 0x88c113868d0d16 0x14c39c828484bb 0x1a34213864d04ba 0x156c039865d0abe) (w 0x10cc11182270d16 0x9740de899a84bb 0x1e7c0ad87e084bb 0x19365e18144850b))) (q (q (w 0x1bcc7288b9f1565 0x266e363897f0d8a 0x267e029838714b1 0x1eea592ceff10bd) (w 0x22bc44688cb1252 0x20040ae87e2915f 0x2d7e70c88049253 0x2941e987070d61)) (q (w 0x3a423e82b5005e 0x1b1c04386b701ce 0xbe264814917a6 0x1b1c00c86b701d1) (w 0x2e45a58149005e 0x26a00cc3010992 0xc646b0402f81ba 0x26ac2d7849e856b)))) (q (q (q (w 0x23c15f447d938a 0x55c01945af8546 0x197429f86d48d6f 0x1c1e0fe8f208dab) (w 0x1ea43de81770f69 0x2f0e0b787dc973f 0x8ae165822b1cd1 0x2f4e4308bc10ff5)) (q (w 0x34546c081eb1575 0x3ffc5a0871a83d7 0xdb47834ca982ae 0x3ee409687929a8b) (w 0x11343998f9a825b 0x35863008cf68e67 0x37f602985c11125 0x14c0ab86af1d01))) (q (q (w 0x113407e84ec9c33 0x3a560298eb29c8b 0x205474a81d10101 0x18dc28d41d180a6) (w 0x3b66598855f0a37 0x746029881503a2 0x1e643d28a6d0f4d 0x345c5db855a94db)) (q (w 0x3c1e0148a429dff 0xbcc17a81f71c41 0x58c40242f38ada 0x18dc48f4f098f8e) (w 0x1cc03881369e43 0x242436f87c29e6f 0x162c48f4f3d9002 0x29ec516491f8c5a)))))))) (q (q (q (q (q (q (q (w 0x75c002891f1db2 0x30ec483890e83af 0x247e0be8c18920f 0x3e9a60cc6f10661) (w 0x6dc56b4f3f82a2 0x3d2e26487a895af 0x3d362bf81f71be9 0x1d0a7acc5c10fc1)) (q (w 0x25ec61d45cb8b96 0x36fc4b58da48e87 0x25ee0698c731866 0x3d763cf82611125) (w 0x3da61eb8e1f1a29 0x303c619802715b9 0x3db620983ce95bb 0x38027bcc0b90f8d))) (q (q (w 0x54a700cb9b1872 0x37060c086ad1b82 0x3db61ed8cff1ed9 0x1e0643687210f01) (w 0x2e22339c6731bf5 0x18b439d4f7d8986 0x3e061d38be09eff 0x54c0aa8183175d)) (q (w 0x60c6a44f9b81a6 0x259402980de9f5b 0x132c1af4fb995e2 0x3f0e0e18c0e86bf) (w 0x22c27e2c3db1485 0x19ac271878b1442 0x1ef453988d88f17 0x32045404fd190c2)))) (q (q (q (w 0x3f5e2e088fa9903 0x2a0447a8c8104e6 0xe744d882e29903 0x5540e181570166) (w 0x21b27efc24d02a2 0x20141278fdf1426 0x7e464088990492 0xcb419780eb1502)) (q (w 0x194229432d910a 0x36d2197c149028a 0x35bc56c839700b6 0x2fb4435405b8876) (w 0x2b660898710872f 0x1c424f4c66113d1 0xc0447f4c8187be 0x371418089c89b6b))) (q (q (w 0xdc47a749c98172 0xd0633383409b8b 0xf941e9874d0b11 0x3ad4170835f038a) (w 0x130405e8301005a 0x27143a386ef0d76 0xb628889d30e7a 0x5f418584cb0e11)) (q (w 0x162673d8850838b 0x1732384ccbd1175 0xf4471d474d8996 0x21464648a431b42) (w 0x239c543842f0a61 0x17546b28690950f 0x1c447628e3b87be 0x199c5438d0918ae))))) (q (q (q (q (w 0x335c4a84a878b12 0x290c42883df1202 0x23cc2e088f9150e 0x290a4a8c0b3004a) (w 0x25440cd4a878236 0x10941258ec300e6 0x22ec6d78a8702a2 0x34c01480d1004e)) (q (w 0x2a1e2a58589000e 0x1d4e125875319b1 0x27a458b88511201 0x394c65548519716) (w 0xbf40f18e9b1202 0x72c42888970336 0x17043f288f90ea6 0x1f14059802512a2))) (q (q (w 0x32c4358cd711e6 0x152c06688bb1b5e 0x1c44089858902a2 0x25ac6604851950e) (w 0x157c2e0867311f2 0x19ce428858911e6 0x284c47c8c0101c5 0x23cc2af85890b82)) (q (w 0x81400580050492 0x225a339c6730b12 0x2dfc47f4851873a 0x225c28886dd12a3) (w 0xd545c589011192 0xd4c1a586610cce 0x1c4466b8b1b011e 0x16242e08bf511f2)))) (q (q (q (w 0x37344a84a8791e6 0x394c1ba82d31d72 0x23c66b854b14a6 0xd5433987110126) (w 0x2dfe137824a92a3 0x254444b4cd98396 0x804655833f1716 0x9cc3c549518b12)) (q (w 0x12841e88a428f17 0x13044e9873d138a 0x34261208d369717 0x2e2c47f858b1a2a) (w 0x23247e285111176 0x24046e5868f0cce 0x33646558e5312a2 0x157c05985c111f2))) (q (q (w 0x94543820111e6 0x1c440478cd70b12 0x175447c46738ce6 0x23cc2af85c10b02) (w 0x16246b880270052 0x4ba339c67312a3 0x23cc33988d70b82 0x19ce23b886a825f)) (q (w 0x32aa543c30105c1 0x170447c8cd904d2 0x3c725c5c58911e6 0x30226e6cddb131e) (w 0xcd443586f70d4a 0x92412581f903a6 0x200c07683630b12 0x302644189010fca)))))) (q (q (q (q (q (w 0x1b0c50983971659 0xe7464586fd03f2 0x93c07683630b12 0x376e65188f8872f) (w 0xe5c44b8e7b84e6 0x24040ab85891812 0xe5e44187e51006 0x147c604c43311ad)) (q (w 0x342a74dc7e51202 0x342e47c84370866 0x1bbc6c08db505c1 0x154461687470b52) (w 0x2f45d14db59202 0x21ac4738db50166 0x9cc12581c300a6 0x235c3e28e9b0b12))) (q (q (w 0x220c68588970316 0x23e41cb87e502ae 0x93c1398850872f 0xd402881fe90a3) (w 0x4ac19a84eb0426 0xd635f86f313f6 0x3aaa095cca3072d 0xddc4b441ff8992)) (q (w 0x297c2658b7c8427 0x23fc3e2819111ae 0x27bc4358fd50762 0xd8c44b87e500a6) (w 0x1cf419a835506ba 0x1b1c36186f3122a 0xe5e2c488e70d8a 0x512339c7690ce5)))) (q (q (q (w 0x39ec2c446bf97da 0x8846c0832292d3 0x2df602981bb19d6 0x1afc57581831005) (w 0x72c5be83971956 0x21ac2c4824b0492 0x328c47c896900a6 0x2bac5558390872f)) (q (w 0xca41cb812b0762 0xe5e4b485890cd6 0x1bf4339c6730735 0xd7412783350de2) (w 0x16241cb88971916 0x19ce3398588872f 0x1afe4bc8fe10aa5 0x19cc44b859711fe))) (q (q (w 0x214642885888ce7 0x1bf442886731811 0x240419a86f70de2 0x339457c4673872e) (w 0x23fc2608d6b1176 0x12e42c484790492 0x10cc46b855310a3 0x2f445d496992f2)) (q (w 0x2cc20a87c516fb 0x74c435847705c2 0x1624473824b0386 0x12e423c8fe288ef) (w 0x2e8e21988d70aa6 0x11de4b486ed08ed 0x19140e185871ce5 0x14c43588510496))))) (q (q (q (q (w 0x1dbc2af89ef05ee 0x10cc46b86bf0dda 0x225c2c4859711fe 0x1a3223bc35508ee) (w 0x10bc5cd85410c3e 0x9a465588e70ba6 0x286435fc58904de 0xd5423b8273112e)) (q (w 0x240419485890ce6 0x11de6ed8397872e 0xddc1c48c1f1105 0x19ce2a58dae8713) (w 0x290a428c2c3057d 0x3aea46bc425009a 0x18dc62549698b16 0x314c3884a1983a6))) (q (q (w 0x26ca5f6c5891ad6 0x21ac600889716fa 0x93450982730386 0x157c47985c111f2) (w 0x1f1412780250b12 0x9423b81f916fb 0x44c6408a4288ef 0x4bc4f681550236)) (q (w 0x33047278bd4983f 0x11dc075815512d6 0x157c2c48c1f1106 0x1c4447985c111f2) (w 0x11dc075815512a2 0x2df223bcc1f1106 0x307c23b800b14ea 0x18d422d80de88ef)))) (q (q (q (w 0x4ac4fb89a1085e 0x3cc0aa81511192 0x239c194839701d6 0x162412481f9004a) (w 0x2b640aa412b8fca 0x116e2c4812f1442 0x1bf461d8ba31201 0xb8437689ab12f2)) (q (w 0x2b240c1889705fa 0xe5c09580eb02a2 0x23e4435845b1106 0x23cc2e08d6b03a6) (w 0x9240fc824b0386 0x1f1423b80250b12 0x74c56580e28257 0x35ac005824b009a))) (q (q (w 0x109471f88ba81c7 0x239c02680e3082a 0x38e09588030b12 0x235c00184e3042d) (w 0x524078801d00c6 0x39d436589c510d6 0x1e8c1e887470e7a 0x10dc623855308ea)) (q (w 0x239c454882f1736 0x23e42af80250b12 0x200c05d88f30b82 0x1dc2a58daf0256) (w 0x35ac3e280e30e22 0x2cc7d740038b12 0x12e447f8bed10d6 0x2be43c68fc51cea))))))) (q (q (q (q (q (q (w 0xc45d877d07b6 0x35ac2af87c501c6 0x23cc2e088f90b12 0xc12485888007) (w 0xdd42f389a68007 0x93c01283550426 0x9cc44b8b8b036e 0x162447985c111f2)) (q (w 0x38ec38840e38006 0x904071834f0536 0x17d445d86731922 0x16245298cdd1802) (w 0x23e40018b8b0abe 0x38e09788f30b82 0x6b442e80651919 0x21ac6008bbb1176))) (q (q (w 0x1b2c1cf82f719ba 0x269c3a383690e0a 0x2394454882f1b42 0x93c0958803004a) (w 0x225c5c582af0abe 0x23e413a87a304e6 0xc2c488f30b82 0x19cc38441ad8a22)) (q (w 0x6b448042138972 0x38c33386611192 0x3f2c594814501d6 0x4bc10984151176) (w 0x4ac401802511ce 0x4be6c48c3c81c7 0x4bc48083890d7d 0x2ca40a28b2d0fca)))) (q (q (q (w 0x9cc44b824f004a 0x19cc07188830b12 0x3f2c47985c111f2 0x4ac40180031716) (w 0x9460088ba804b 0x157c47985c111f2 0x15842c840038006 0x31cc6d584d304ba)) (q (w 0xc60440258abe 0x14c19140039bb6 0x4ae10e824881c7 0xb6431d85c112d9) (w 0x4be029855f1126 0x92c09785d51be9 0x1ce40e986371086 0x6b6029883f0abe))) (q (q (w 0xbcc6e58df71ae1 0xd1419c83431c42 0x18dc44881ad0402 0x20fc2af873903a6) (w 0x32dc7a641ad80a6 0x157c0d68e430e72 0x14c31b883f03a6 0x14c41f8a13025e)) (q (w 0x1da414c8d1a825f 0xf446f141ad9c86 0x544212843302ae 0x2b2c44580db0992) (w 0x2c00280b30f6a 0x742109c04d0092 0x151c7b08a53011e 0x224453d8c270cca))))) (q (q (q (q (w 0x6b47c9421780a6 0x20fc09788931122 0x84c144425d80a6 0x92c10d825d03e2) (w 0x284c0e9812f042e 0x37b2109c053107e 0x4bc31b82bf16ea 0x20fc0e9824b1426)) (q (w 0x1844144425d80a6 0x28c214cc0531a66 0x37dc0f88e430be2 0x97410988990532) (w 0x86c0978217000a 0x20fc0e9824b1426 0x9d47c9421380a6 0x84c0298893107e))) (q (q (w 0x14c41f81d30496 0x85e674838e8427 0x373a10dc0f30fa9 0x375c69b425d8f7e) (w 0xa6602982731e1e 0x390a157c7051f81 0x17043e043438516 0xe262198f96868b)) (q (w 0x55c7d3853d0ab5 0x1bbc353860a872f 0x2adc3d6445b851a 0x5440a9808f020a) (w 0x24e223ac9f11a32 0x277223bc4b90ca6 0x2e7a286c50d0a1e 0x1ef46c2839508ea)))) (q (q (q (w 0x35243d6447582ae 0xcc22a3c6ad1ee2 0x8c61468cfd0462 0x1f0a2c4ccdb0005) (w 0x9222c8c345086e 0x12474b87af04e2 0x179e7b887ad02a2 0x36542f380cd02a5)) (q (w 0x1ef423a87b502ae 0xc8c66c83be8bcf 0x19845d2460b963a 0x9cc1b9841e8ce7) (w 0xdcc7578bb48d7f 0x17cc35f8b270482 0x1afe330827304d6 0xeac125857b0849))) (q (q (w 0x182c52982cf157e 0x14c6c386610d22 0xdcc33986bf075a 0xeac10083f48757) (w 0x28b41d5c0530ce6 0x165c1928d028c17 0x182a339c0530c16 0x18a42bf460b8b2e)) (q (w 0x1c2614580aa8d7f 0x14c1d780b714b1 0xa741a6471186e6 0x82214ec6610c2a) (w 0x21a21a6c6ab1ec6 0x166a30ac7c3017a 0x38d200cc0670032 0x1d8c355459b8a16)))))) (q (q (q (w 0xc792885f0ec7 0x3abc27b87d11092 0x11fc33983ab06e6 0x1df63058053003e) (w 0x1fbc5818b290291 0xeac3c7817b0efa 0x14c3d8801f08fe 0xb2420f477d8c16)) (q (w 0x1e8e33080ab077e 0xeac3be843718f5 0x14c63d477d80a6 0x1df443083ab0866) (w 0x144c582477d80a6 0x5b4388818b10c2 0x21240018d630f1e 0xd3427b885f0fa2))) (w 0x3abc3be80b3172e 0x216c406867306e6 0x20ec00f860b08fe 0xd3602987b10756))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1982578),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,239478555724302879372056982676053456799775627191435274),(12,20106358503710165224481333289536397329),(15,14362787926),(16,12619041168280206852168),(18,9335142504363353366705),(22,170161290305775542067145802478552782938129),(23,529901812135089096124200550547),(25,6494010606653822566534),(26,567608602161276513951392656056229189337105),(31,19109802615014329022975860717146882080),(41,1581239),(42,1012672734756945604285275889698),(43,792728652911616139),(44,66497856833785376934101131),(45,626470203840308007741984841873),(47,14362001441),(48,596748156035889490339682189451),(53,163421989087055435124835434502),(55,131956428505135),(60,708186330525489717430808944659),(62,58654213782778251633642296189116481565),(63,9187586552977241415861),(64,1425454),(65,71946777714159531832689697108019986472),(66,2028471242300489109506482273075206),(79,15385102504420222361626),(80,503638508511097502809284319162434658304034),(81,1116992769656299574),(85,9224218816401005461676),(87,824252750724522122),(90,846816881224440323224990384150),(91,1139513522478555310),(95,1121531562716274869),(97,11843327642267988451354),(107,8855405529915917942896),(110,117659959279767),(112,14497276114),(113,1116998822876577960),(114,6715331001493094449206),(120,12617969311018801094687),(127,1825580289944514897476308764278790),(144,1080987070703943824),(148,3894621308654254103711385804865582),(149,103915661418669),(150,105562780213279),(151,133053188407342),(157,66498041368780108440174737),(158,856711332602670283501880361034),(207,262473513392659557448776220682),(208,282280554095039643588122443794),(209,9335169526508725649581),(210,91819019944070),(211,94018043199622),(212,842273747645841542),(213,124804368777350),(214,8966203112689713471663),(215,74962477695179439113060486),(216,95117554827398),(217,99515601338502),(224,1112489175263993910),(226,4464548950738848653329),(227,1324083581899038726),(228,648576623611994127),(230,8265006136765312401441),(232,100615112966208),(235,16711606407),(236,9076816006644751515782),(238,1121499123901980838),(241,4612122915974116999197),(242,7870367244415686452791706793541649),(244,12765583798203610259485),(245,75264709154592198961316014),(254,138554639917225),(255,12618117929805699014681),(259,102266259734699),(260,95669055742090),(261,102266125508746),(265,12281446446),(267,76171514199743421360849076),(268,9150404801458388541468),(269,7084252335878412132379),(271,788225053284245638),(276,931007081019916751987666714680),(277,8744765601171123798112),(278,71636972226331059042861204),(280,6369444173129812637842476311650351),(282,3288653839),(289,16644964472),(291,1072108970797933207916078432278),(298,19647258389713345988214801),(299,1080957378721488945),(300,9335137963375833579550),(302,123709622509592),(305,2271877479334687806636249575604240),(307,6899870500373311791134),(315,869295894763380881),(316,123158187483167),(321,1843247),(322,702640713820807199),(323,5050929130352113377763055811821707),(327,1338782651207984607975840436797446),(328,869298093987979421),(329,11289920815357093109778),(330,1139543761330290893),(331,9076626847213997572243),(332,9298276038363923882159),(334,9335146993667181863093),(336,75264709159085901977419922),(338,1094478076094660755),(339,73450582456316567458594962),(340,1089973376620331187),(341,1089971177462849682),(342,76473487377727441545355410),(343,15975997360599980179488),(344,14362820694),(345,309521584070535900715876286496),(346,1121502422638174368),(349,4612122915974116933661),(350,114859759342597481028821024),(351,100617260753046),(365,9113533845610140221579),(370,1116998273120755879),(371,1080966727188471920),(373,19647258430245742634549270),(374,9335174032859279827128),(377,74357534931311790071791766),(386,8855279414832968810608),(388,11806461178465904492561),(390,2332704912893443004169322554933273),(391,1080925487582421023),(393,9150666048727602815144),(394,8080642281020952273055),(400,136352328261814),(402,136351858475181),(403,74962477478983017499279494),(406,9150422796064212107291),(407,7890565457472423925014783756255249),(416,986394433817034909),(417,101167352111155),(418,925720),(419,130304208887976),(422,1139528366422450230),(431,309521583664748077784295014425),(434,123617277192009961460531234),(452,1843224),(457,623997344747949569275357003930),(459,9335065929973333475361),(464,34760196392146838866886678),(469,139101174456495),(479,626472622208523625060424384684),(480,14794739153262386675778),(481,1585320400987095065),(489,179225227747334),(490,74357350635025433149751443),(491,1026919682631073959),(492,73450656243293413999018188),(496,9076816016542571053191),(499,106115422871725),(503,74961296671137834283032591),(506,9335142475223409205418),(510,12765628834200420605963),(511,2332739577330310856679650824142879),(517,170980568399904),(519,86867257516055),(520,15200603556079129411596),(521,1679558),(522,15302582422),(527,9335151511560124850348),(528,1121529913448865973),(533,119860056170634),(536,15302557841),(543,9335137994166656237728),(549,16309248215),(551,8929305125891811532982),(552,1121529914053107885),(553,117570471193471488694116358),(554,846853145309220564801958363154),(557,1072109273214080734491128037431),(568,1031447472856350753),(570,123149664657432),(571,609136625290950879959669481559),(572,139104932995288),(573,309520072249192106574746091552),(574,1022573837773095336522956595222),(582,5132068673799151009868241375551648),(595,1080981565830078553),(598,74659582089931286513950874),(601,102815948218414),(603,86447051503473952019415152),(605,123314123386405015691821122),(616,9335079445721964552407),(618,1121529362753708233),(619,9335174027362191548629),(620,1121521666642092236),(622,1117016417008984224),(623,14564114486),(624,16174973101),(633,940939006552453628518105317402),(634,963881932902621323),(635,9335079428127496331421),(643,9187564041576979857568),(646,117269494288334069109948482),(650,986393883255758912),(653,15168102535),(656,168796671290074395025922142542957067337753),(663,9335169527061702992077),(664,1026942225773822109),(666,1130540411842420905),(667,981863889644036127),(669,1026944424931295389),(672,1139536064882999453),(674,1135030266232520860),(675,7932820615057198161944),(678,1085473624679514269),(684,1080983220869406864),(686,1139547611231649965),(687,1982691),(688,1941681),(691,123159664476249),(708,1017933926738837618),(710,1108018014652539078),(712,1187864),(714,616568497394383259598470086840),(715,139104932995265),(716,1117024664621220008),(717,1139516821147131997),(719,11585046229476880900122),(720,63145348290970494991996903881921765402),(725,37783101309056310470508573),(727,1094475326510293139),(729,1080950782457413665),(732,10670530583),(733,9298280541963148509358),(734,131957301805228),(735,138554371571884),(741,37783101264017565484982304),(742,36574175444400737622622240),(752,13651113095329869389874),(754,34760196392146285420027926),(755,8265109704713401802776),(756,963872581348958266),(757,9335178534260957520045),(758,16980582619),(761,9334921798841533825192),(762,75566792792319196463841419),(763,5071211540862902251870775701504168),(766,9224480055968939597971),(769,1026944424595423389),(772,297140974714950986839901093940),(773,139104932602043),(776,1121529914052763829),(778,1080963973643952151),(784,1135043461982863540),(785,1117027414004367540),(786,1135041812513849524),(803,96768767647783),(804,29319808829438023770046493),(806,27808651527870649867649046),(807,139104933028081),(808,131957033476281),(809,75264709114048804917002408),(810,5801363416200768434147452510797846),(813,102266326564999),(825,139101174456493),(830,576930535424586147048366473271),(831,76473745663674069051441309),(832,134706416558269),(833,76473450448211049077776560),(841,14351864145614343323654),(842,1112510068937711763),(843,188022327369750),(844,14315123789751604543522),(845,2312442300355490579888528234397714),(846,14942159955973048975366),(847,33853797089749560520400902),(848,15089887040847405711394),(849,309521584070576447955929595929),(850,3514655),(851,3547451),(853,986391685037899935),(854,87421711687819),(855,100616052662407),(859,6494010598407149764641),(860,3514649),(861,3547417),(862,11812519982),(863,136904768766118),(864,67705712670180088998838368),(865,3383583),(868,9150593972441799458873),(869,3547423),(870,14499591230488700059682),(871,33853797089752859659304994),(872,14794739135668052885538),(873,14499591248083033849922),(874,1139544310683238557),(875,102816082608267),(876,914332990683046054),(878,616566981956874076480680198176),(879,10551929459065653248025),(880,8855301943827363070093),(881,3186995),(883,2892087),(885,26296202859679909463449614),(887,3547447),(888,3383611),(889,3416379),(892,14020088512500852293692),(893,80273610948675),(898,3547457),(899,9298244505467333542065),(900,9224218816400737009715),(901,1026942225639629000),(902,14630862983),(903,711649014735487006),(905,15052993570294320398402),(906,1080944184179867760),(909,1008911880251637793),(910,810742502202245148),(911,26106216547),(912,136351656190009),(914,1860035030454681622),(916,284755528881373903497283764246),(917,3514711),(919,3383643),(920,1292583126337929242),(921,299616249518986732075724759071),(922,3514715),(923,86744892187379471762055193),(924,127558516924591),(925,1116972981198831736),(929,13023964301730452537376),(930,80273610948714),(932,26296350451642499535708185),(934,36574175444388092634726425),(935,135255500832903),(936,36574249186331140179812377),(937,8892339546062943690908),(938,3383667),(939,3416435),(940,9150449853955188408377),(943,9003096598640257056857),(944,1585333595798167584),(945,599229175598801197092140581023),(946,76473487305669299630932170),(948,12282364079),(949,108862389870731),(950,16980533463),(953,16510771419),(954,1026919683100868776),(955,37783211917454912755327005),(956,3416445),(957,11806208973589243494429),(960,41209759577400026497187843109288280096),(961,37783396492994137683591200),(963,711654512695713825),(965,8892199941072168656987),(966,136905372745943),(974,810742502202146832),(977,626472622208523625060424335532),(988,1139543209829384365),(998,9224214307853307166858),(999,130307430449354),(1004,337597330710339236539262759284722513477661),(1013,4464634531228745654297),(1014,11678236702),(1028,309519768837001462063827255318),(1029,1085495066498539680),(1031,819735405792378934),(1033,837749804301860922),(1034,864771402066083904),(1035,29319808829440772280672285),(1036,1103514964244234455),(1037,963869287847886934),(1039,309521584070549423609117614102),(1041,1008886590141939808),(1044,1843374),(1046,1139548161054736604),(1048,9335178535360402260172),(1050,139104530235617),(1052,1135006073687965820),(1054,136905573720233),(1057,1089995367121346729),(1059,284753715345052483775252078606),(1060,2072819),(1061,16711958729),(1062,12618090910408166268950),(1063,1396207697464320022),(1064,833266548525621398),(1065,12618090910408166268998),(1066,824246703410593939),(1082,8265105217604838694970),(1111,113648177610738081756774490),(1112,1049458571757346954),(1113,9261314966531522027658),(1119,8412724220489205293212),(1131,14631354539),(1143,76171477310752275358351477),(1154,1654985),(1155,309512515282083774287235506198),(1156,8855419042361449373723),(1157,86446092128594904578514970),(1158,1117024664016519257),(1159,10551947470165694996502),(1160,3579064702804748009504),(1161,19647110820264355939139598),(1162,3449209),(1163,1697892797673570336),(1164,8117553800061904306330),(1165,1544752266454679566),(1166,1008911873942495263),(1167,453134114898949621847144275996),(1168,4464634536726706454560),(1169,1544788004408139807),(1170,10588994101595125514272),(1171,3088695),(1172,8855148809891133005857),(1173,13872496536165005320217),(1174,136354475982937),(1175,8681480432176133911903036615426074),(1176,74962477695180543993905350),(1177,58278478815287),(1178,66527567552569),(1179,309521584070549424160954171448),(1180,136354474958935),(1181,8855419025868775497821),(1182,86441553801713007995387935),(1183,708131022280062442320593084447),(1184,8855301932278463569979),(1185,1585320401054146577),(1186,37782289463144991374442527),(1187,125358889926854),(1188,7121262966551994310710),(1189,16107651130),(1190,1094477525801844870),(1191,123705729663121),(1193,118209782210714),(1194,11437526296992653131814),(1195,11806479192865622130736),(1196,127243907094933251748798519),(1197,1135044011536949417),(1198,135254360268950),(1199,7121280982050149761170),(1200,1139548161054187691),(1201,2629947),(1202,123708011438230),(1203,8966144560948835467414),(1204,1135044011469701291),(1205,1085491769440067723),(1207,19647258394216945615552526),(1208,309521584070576447957808676896),(1209,1139513522008596634),(1210,2048215),(1211,136905372663992),(1212,3514721),(1213,74961739712802311663444107),(1214,176478126571552),(1215,3449143),(1216,10588683330128273858582),(1217,436899193714614286),(1218,648571678628700176),(1219,309521584070549411513952895005),(1220,707150362641645626),(1221,1589821252104241226),(1222,12802558334100885135386),(1223,2580767),(1224,3579082717203458818077),(1225,1134987379708313724),(1226,6862904954082770862138),(1227,1121502422705283248),(1228,125359426871515),(1229,710635919714376543991970873366),(1230,1139547610225057952),(1231,9335169500119573987485),(1233,100617126535338),(1234,1121531562514972854),(1235,29319845722916825407553568),(1236,15302664404),(1237,3383607),(1238,36574286156372784414244886),(1239,36574286084320138514333728),(1240,2629943),(1241,19647073926779507122053142),(1242,68010194907120753219731610),(1243,6369285755799394025239218410192955),(1244,2810167),(1245,16926990787607296603275286),(1246,139105000005852),(1247,3449175),(1248,1292580927314640918),(1249,26599578080260235488083990),(1250,3383639),(1251,3088727),(1252,36572035410387666330664985),(1253,1292563332980850710),(1254,96768768712843),(1255,869290946961080477),(1256,74960522106096258303525032),(1257,12987052816778924843040),(1258,1139536064883155144),(1259,9150593984536427307062),(1260,2892119),(1261,8412526041763226640530),(1262,14315123807345938333762),(1263,139105000005820),(1264,1425553),(1265,13651153631026661179442),(1266,132506319249577),(1267,16980558011),(1268,1139516821147631770),(1269,97318457401482),(1270,102815008735371),(1271,1085473625686343855),(1272,1425432),(1273,34758831188952601950732314),(1274,50478224155869445255217178),(1275,16980558043),(1276,1139543212178546909),(1277,3416411),(1278,27808651550416138681237526),(1279,41875225666765077449196669880588877850),(1280,138553565610096),(1281,9298028305192797995054),(1282,13023919262985399754778),(1283,135805861175471),(1284,1139543209829310624),(1285,1108013066850001065),(1286,16107421726),(1287,123705729720474),(1288,127556637876399),(1289,12282355882),(1290,111612712575115),(1291,1134992872366907451),(1292,842273747377504403),(1293,9261130318940826394688),(1294,95667310641286),(1295,8265123215508995563547),(1296,102816149790859),(1297,972895731307700371),(1298,136904365695145),(1299,9224218816399730229395),(1300,626465367804920604102992543777),(1301,1080987070435475600),(1302,1966254),(1303,1425521),(1304,16779256051),(1305,15033172015),(1306,15033811040),(1307,1135030266030686301),(1308,131956429463696),(1309,76473782579687914745594029),(1310,94905289007702009469853725),(1311,11806208971939372072977),(1312,287236849089221411937397956634),(1313,14631354506),(1314,9298244482376448442537),(1315,37783211994006760236449824),(1316,37783211921949166198521888),(1317,309520072027714081350872203293),(1318,16510427302),(1319,41377211416037469320923458104017076246),(1320,9298010295746184970396),(1321,1126002723596443802),(1322,453138950417373309717425946650),(1323,132506453704849),(1324,9150454358654328406176),(1325,74961665804228828026634297),(1326,1693481561117065272),(1327,13872496542762679066649),(1328,9298275992726473170974),(1329,3088755),(1330,1108009764892524713),(1331,1117015859333111863),(1332,136902486646953),(1333,1116998267818156087),(1334,7505115550092362133623752429551632),(1335,1107989424464371878),(1336,76473708765686720051503284),(1337,4464580488031405129753),(1339,127558517088422),(1340,16980533431),(1341,102266326794378),(1342,136343804387383),(1343,19647258443765338347929626),(1344,1116994973847191595),(1345,1089973376687267975),(1346,6863008486290155315225),(1347,11437526291493953937430),(1348,132506453704908),(1349,94002247481121950937776160),(1350,11806461178466844147744),(1351,1589837195895308344),(1352,11745411115),(1353,11744403495),(1354,12282355761),(1355,9150449851754554531870),(1356,37781108803955435071840278),(1357,9335079442422691348680),(1358,1117027414004408500),(1359,86871888756769),(1360,1089990971155439762),(1361,9335174032858675609781),(1362,1139548157295632477),(1363,990912328639144083),(1364,14698463371),(1365,12685009069),(1366,11745444009),(1367,96218408771723),(1368,102266326794395),(1369,11585073225236054728730),(1370,1103514963975757970),(1371,837765748092911751),(1372,74357866968201517551968425),(1373,9187564040474582171816),(1374,1013416029702013078),(1375,1139544860908855483),(1376,14020088508102268911676),(1377,136352327213111),(1378,26297162157928486757777430),(1379,9150693078024834457798),(1380,10671570967),(1381,1761482),(1382,8412728729038447386839),(1383,7084252354570109820987),(1384,1108003719927357575),(1385,2398346971400487747601),(1386,37783174879836731571675161),(1387,1080969475833340048),(1389,1026944424662982860),(1390,9076825029239383703726),(1391,136352328261805),(1392,9298280542513911333085),(1393,1026944424931451080),(1394,16510574779),(1395,13872496542762007986201),(1396,1693488158186733624),(1397,106115020226720),(1398,132506453811412),(1399,76171514222288910174322900),(1400,123708011438227),(1401,391225626700386098492039684126),(1402,1139548159443640499),(1403,96723216019022085041291296),(1404,118761685336198),(1405,123705729695889),(1406,963886330949066886),(1407,136904365760681),(1408,9187586568370605498539),(1411,3579078226246335963158),(1412,1126020317460406426),(1413,10551929440923711389721),(1414,74961665921321318558793817),(1415,106114483200145),(1416,1292566082363932698),(1417,74355800923858063028699251),(1418,11806479192865420607517),(1419,986391685037965471),(1420,125358889951444),(1421,132502896591017),(1423,3579060208550902235161),(1424,3579064714900315308054),(1425,136905574121656),(1426,8043618185727237677083),(1428,157786428866592),(1429,3579064684661128249358),(1430,10551803340134145040406),(1431,1121529914053034197),(1432,16308986039),(1433,1008893188418838559),(1434,1139544862452711644),(1435,14430126230),(1436,16643981425),(1437,29319845736440270149648410),(1438,124259243778183),(1439,3579060201954503745561),(1440,120407261962397),(1441,12654984380961251581974),(1442,12214255663),(1443,1085490666304422044),(1444,16926990841650492131721238),(1445,16926990841650492131713038),(1446,3579064684661128249366),(1447,26599578080272879938953242),(1448,284752808613717738307371589657),(1449,8412728726285641293969),(1450,8117553796212875042955),(1451,226505905602592),(1452,10551830369978246414353),(1453,10551929453568162258958),(1454,136905372688582),(1455,1116979574979878942),(1456,9150454359204419666040),(1457,34758831188952051053969430),(1458,12215238710),(1459,1130540411842740422),(1460,60149926284050915914342432),(1461,2398328957001978265617),(1462,12482723887),(1463,1544764912113598486),(1464,10551929453568162258970),(1465,9335142492817742848157),(1467,599230686903640605785663660064),(1468,1589819052812550166),(1469,14429675667),(1471,132502896582822),(1472,1126003273486229651),(1473,135255098253447),(1474,136905574195416),(1475,96718677800160054364004384),(1476,29319845736440270149992480),(1478,9150449852303505703046),(1479,9335178533709792256157),(1480,11437373169657520209951),(1481,1139544312226996437),(1482,133605092679827),(1483,117659959279639),(1484,1139544312227045589),(1485,16175104212),(1486,990912328974688403),(1487,1008911880116510744),(1488,9224241334399142174874),(1490,2048243),(1491,1094475876803010707),(1492,4612122900030191558685),(1493,1094493471136538771),(1494,135246977228839),(1495,981886983818403975),(1496,10551947485558790660121),(1497,1139516821147566234),(1499,136904500322521),(1500,1990875),(1502,9224462031674356187341),(1503,2048249),(1504,26296202859679909463449626),(1505,8264843959344669401113),(1506,19647221536757595215470614),(1507,1139531116543705242),(1508,284744042757759830836367278102),(1509,8265123232005697019962),(1510,9335178535359059812509),(1511,1000285777286429109445917474850),(1512,12618009843415447429145),(1513,4543710409148386094868209466605594),(1514,2048183),(1515,7626953570371634206016490371997718),(1516,10551929440373620023313),(1517,626473226929687871399392805064),(1518,16174022703),(1519,118761685704839),(1520,68915893012529460567990440),(1521,76473782579687914410311892),(1522,65587804796810836253736992),(1523,135255097679911),(1524,34760233285634986286137366),(1525,76473782579687914410311897),(1527,74357867112334850120122566),(1528,132506319511753),(1529,3579064714901120925728),(1530,11745443975),(1531,76473745654651475627057297),(1532,13652184952592550150194),(1533,136904366022857),(1534,132506990485680),(1535,1139544311555875029),(1536,132506319511729),(1537,16779255991),(1538,16443646164),(1539,37783211944479808718872593),(1541,1819479540909793286),(1542,135255098466470),(1543,15168364710),(1544,824246153520504977),(1545,11409866798),(1546,75566792792319196128297106),(1547,3579082699059637731350),(1548,1860019635412680746),(1549,1117015867454546120),(1550,106113543676043),(1552,8892357587952868188320),(1553,1108018563871596745),(1554,120409476554909),(1556,1441253589946695712),(1557,132502896615563),(1558,4612172460517417549853),(1559,74357498213463478699933863),(1560,74357866968201516813566098),(1561,1017931725500956806),(1562,1121521666105204940),(1563,188030850195478),(1564,15302631641),(1565,11806479192865622130720),(1567,1139547610493149365),(1568,136346555850807),(1569,819746952006787218),(1570,75566792796825545340256426),(1571,436896997308620825),(1572,16779256023),(1574,96718677547955175890878481),(1575,12765664863547799822362),(1576,117655865213017),(1577,120410952876179),(1578,309514329630174497402702397472),(1579,116009685147786),(1580,15100985398),(1581,106114751733806),(1582,616566981956874076480680189984),(1583,9150666048727602757678),(1584,1139548161054572717),(1585,86441553675610017862246425),(1586,235851754438688),(1587,1126025265866686618),(1588,9335178535360469106861),(1589,869297544769167533),(1590,819742003734659211),(1591,87421711761553),(1592,74960116241692341310070841),(1593,15571108055),(1594,614471),(1595,1558296054712647751),(1596,1008911881526845596),(1598,819708462119526429),(1599,106114617491601),(1601,8855306450176104865846),(1602,123615100291544634567647238),(1603,11806479223652350337056),(1604,117269494144196338226946082),(1606,122407096840658888262115334),(1607,1990843),(1608,1126002723327918234),(1609,135804719145014),(1610,13651153631026661310546),(1611,16107618358),(1612,12282363950),(1613,132504104591526),(1614,1116979573369020446),(1615,981871590654828571),(1616,29319808829438021958082586),(1618,1112517212877742250),(1619,7121294492848293650486),(1620,1008926725940314145),(1622,132502896590993),(1623,100067235995702),(1624,13872514559911175979096),(1625,869295894964723857),(1626,11585037204685372932122),(1627,132506788946086),(1628,96768768688297),(1629,132502896615594),(1630,14497276054),(1631,1126003273486385299),(1632,117659959222411),(1633,544755278406032920444406988938),(1634,711654512695975969),(1635,10551974491763392094230),(1636,9335079442422691332250),(1637,9297870667657008095262),(1638,1126002722790916142),(1639,1103514961828012178),(1640,73450656103665879947215002),(1641,609134810942670958924904456214),(1642,67707778714526292569571424),(1643,98416425255046),(1644,16174669993),(1646,101167352111254),(1647,986403780874027162),(1648,96217066455174),(1649,1108010867088416903),(1651,118209312579723),(1652,136905372442797),(1653,869295894897729693),(1654,121510666264714),(1655,968361341193633816),(1656,131957301805227),(1657,16242106534),(1658,16107913306),(1659,111829918476942290041921591),(1660,135255299653752),(1661,1121524412534620214),(1662,11437499272096421175334),(1663,16510656727),(1664,1121520566459113619),(1666,135255501234342),(1667,116009148301459),(1668,76171219011296498371879079),(1670,824246153117778006),(1671,1008893188419747873),(1672,75566792936451978537681042),(1673,135256172183718),(1674,1121531563320557734),(1675,125359426871453),(1676,87971601817739),(1677,8892357563211104788655),(1678,8855274911783164182555),(1679,12987070831177165439005),(1680,16107003928),(1681,16174661728),(1682,1026926829993599151),(1683,837701420219359255),(1684,986391134678106271),(1685,8412526042313250930856),(1686,56826413423925238221193362),(1687,102816149790893),(1688,810742502202261534),(1689,864790096045736000),(1690,58035339234529919429312576),(1691,1135039612819210412),(1692,36574286124867380446691360),(1693,58035339135439730027274273),(1694,1126002723596443818),(1695,9298280542513911234771),(1696,1126002722925289626),(1697,1135026963334570077),(1698,9224466517679649759386),(1699,86446239585456102966550550),(1700,968361891486474387),(1701,118208171556999),(1702,309521584070576447957808644128),(1703,9335151509361906786461),(1704,58034379909235001332031552),(1705,37782510941183411468107802),(1706,1135044011469701289),(1707,619043166591594869076782170258),(1708,9298167937122211668057),(1709,56826413423925238221193367),(1710,15975673097578183352346),(1711,6715263390865646919705),(1712,916113412467674390415538610231),(1713,106113543618705),(1714,135805256908966),(1715,1121502421899878560),(1716,36574286124867380379582496),(1717,11812593799),(1718,138004280074406),(1719,125359426797713),(1721,1121528810648805542),(1722,1139548160517537980),(1723,12282290222),(1724,1139547611097399465),(1725,101716638163113),(1726,12416573609),(1727,1139516821147680944),(1728,136905372827824),(1729,1080987070233444441),(1732,176478126538784),(1733,132501956968604),(1734,990912328639144093),(1735,9335174027362191507637),(1736,10603585566),(1737,9335178534809303949469),(1738,86871888371745),(1739,132505983983792),(1740,36574286205931623916429337),(1741,106115221553185),(1742,1089991520709730443),(1743,37783211921949165929889821),(1744,12987070831177367224352),(1745,34760011924705551143452694),(1746,136355549880488),(1747,986380138286637190),(1748,42041744304102182934816051328898687147),(1749,136355549823191),(1750,123152416579671),(1752,1094495670428688586),(1753,1135044011469807792),(1755,7121294485151041167390),(1756,9187347845151808798750),(1757,11584825526706189361181),(1758,11408908334),(1759,15637799081),(1760,7932888169051608719494),(1761,963870387023831186),(1762,1085473625619013777),(1763,968376736571383955),(1764,1121531562515235030),(1765,75564800543955386132258950),(1766,37781108803955435071840270),(1767,125359426838743),(1768,9335156008563756302517),(1769,91819959640199),(1770,1126020313701392467),(1772,130305752514731),(1774,1139548710609158337),(1775,9335178538109181067445),(1776,11812593703),(1778,123155906691105),(1779,16175112368),(1780,824246703410618515),(1781,9076892559591005741203),(1783,7084252339176946802713),(1784,96768768565387),(1785,11437373169657520111647),(1786,9150693078024834056358),(1787,124257096310953),(1788,1116958680500396061),(1789,824254949747777674),(1790,12281847872),(1791,15033311328),(1792,1094507215904809175),(1793,1026919682832433320),(1794,1116991675178483832),(1795,100615985512595),(1796,846824135148410040490903928854),(1797,132506520658095),(1798,39881261723601134788936035002602487830),(1799,11843354684208932642848),(1800,1108018014652342438),(1801,9298023757610624966720),(1802,819742004003135622),(1803,8375691108107611865245),(1804,123157584338977),(1805,9150666047630171045977),(1806,963879732268687506),(1807,124806650757288),(1809,9150593984536695742522),(1810,37222278495847171376844260680000602142),(1811,11745411121),(1812,9298249016208954138736),(1813,9150404784419448447030),(1814,7121289990348647677982),(1815,1121502422705234089),(1816,1117010367546597430),(1817,2535585955985303265378411156332566),(1819,106390084357094681826557981),(1820,37783396492990286909382681),(1822,6936818046012461760659),(1824,1013430876934512797),(1825,101167352135855),(1826,104576326557677776622018591),(1827,968374535332282392),(1828,106114617524393),(1829,8265010643666361106462),(1830,16779206871),(1832,11437499272096421175318),(1833,1139513522210095258),(1834,824246153117777944),(1835,98967590600728),(1836,9335151504965135564988),(1837,98967590600810),(1838,1026919682631098536),(1839,1585320401054195729),(1840,14630469679),(1841,1121528812729204912),(1842,16980304059),(1843,111612242813067),(1844,1008905284121591904),(1845,3039519),(1846,85771571437601),(1847,544755279439118145865691332752),(1848,6641602578040792817697),(1850,124258102993071),(1851,837766299459616903),(1852,10551803352778528759833),(1854,16643981359),(1855,869298093987979409),(1856,123158188507169),(1857,11806208974138932191257),(1858,131956428595296),(1859,16107962464),(1860,8264843959346414444571),(1861,1080925489058799639),(1862,1139544860841705629),(1863,106114617548960),(1864,869298093920878737),(1865,909827190421602438),(1866,12281446447),(1868,309519770017737215563647942678),(1870,708167595791306957865349406752),(1871,123708011438234),(1872,8043483027159472398353),(1873,9224218816401206624403),(1874,9150693078024834113702),(1875,119857975738503),(1876,102815008792721),(1878,12282314798),(1879,139103590383803),(1880,1008911879311728673),(1881,12885426223),(1882,12618009843414642122777),(1883,123158188392481),(1884,136905574195384),(1886,1396207697397170198),(1887,75264044855605821913292968),(1888,15975398314228970872870),(1891,393702715667657787947958591520),(1892,8855446073860725022881),(1893,12987642854850899402784),(1894,10738720915),(1895,5071201620718345153965102822965420),(1896,1139540460647653546),(1897,6899884020519922909338),(1898,7932964730244871307328),(1899,1008911882129981473),(1900,12550856839),(1901,37782510941167465194053654),(1902,1085473625216540847),(1903,869290946021433483),(1904,792356585258722879859044245536),(1905,12765583798204147130397),(1906,9076626847211648532614),(1907,11812593833),(1908,9298023790046486437952),(1909,9298239962829606625341),(1910,8855419025868774957083),(1911,86742604520875811462660118),(1912,86742825904327641916506138),(1913,8412728727938801524939),(1914,100617059262603),(1915,11843201539279130247199),(1916,240186664156269352916145717279),(1917,76473782489603823409397928),(1918,1103507265045233832),(1919,1121521666641625245),(1920,9150666030035837517881),(1921,8264983604474263158880),(1922,113643491624268673533354039),(1923,119856901996679),(1924,1116979577060073505),(1925,37781330205429360616488985),(1926,1080962878159519856),(1927,1135039612819316912),(1928,1135026959979126877),(1929,1135009371148263485),(1930,1008911880251736097),(1931,76471457997153916479946886),(1932,1026919682966642856),(1933,74357867080793157906251926),(1934,10551803340134145040398),(1935,869262905857409130),(1936,15570755719),(1937,9335178535360402038965),(1938,284755528844466903997535723542),(1939,16309215419),(1940,1139531116342124698),(1941,824246153520488583),(1942,1080987068757049377),(1943,309519770017737215010201083926),(1944,1966127),(1945,9150427321111833264248),(1946,9150566947541339070491),(1947,6936772995170834743441),(1948,284752505349182113926925770781),(1949,10551749296938616537105),(1950,708174246064032567529772343361),(1951,864779099855601697),(1952,309521584070576447957741568032),(1953,1121502421430018193),(1954,37222846517228019213326998165016182928),(1955,1080949679992872993),(1956,74357866981713966171349158),(1957,702628068296679452),(1958,9150693078024834195622),(1959,1085473625686122641),(1960,2332702436106670014641409597054993),(1961,284753715345052498618726211606),(1962,16980074679),(1963,123154966519841),(1964,10469908508),(1965,990912328639291546),(1966,864770300876505137),(1967,1013415480080449692),(1969,120407194779787),(1970,8412584591307429970059),(1971,58277807513623),(1972,75264709154587797827715240),(1973,14430126103),(1974,135254360359112),(1975,85771571175457),(1976,118208238706823),(1977,284752505349182113926925770778),(1978,702640711069343769),(1979,1080943082922844193),(1980,1116958681976791063),(1981,309521584070553915114117136413),(1982,240188176272914189469111025689),(1983,9113515811417938247800),(1984,68915893012529460500824225),(1985,1013430876934512799),(1986,8855279415932480438384),(1987,9335079445721561792672),(1988,1080980472493310064),(1989,1080930438539059255),(1990,116562393989269),(1991,1080962878159519851),(1992,136352328237113),(1993,131954281111616),(1994,16107700288),(1996,131945757876279),(1997,8043748796172604792967),(1998,27808651527885493341773846),(1999,1876081),(2000,1008885488482263073),(2001,1425515),(2002,981871586695659553),(2003,105563720744993),(2004,10551947467966604615705),(2005,123158188081185),(2006,968380033428332691),(2007,609134810942670958924837101590),(2008,2398346975798534291481),(2009,72844901894741361357668368),(2010,67706967134359789363265632),(2011,648554082684100624),(2012,1013427576855847046),(2013,8855301915236033339451),(2014,1121502421832769696),(2015,8265010643115799986209),(2016,11807033199941621514272),(2017,15168364583),(2018,14631493770),(2019,842269349062525062),(2020,837722860897443871),(2022,53497365842395795596451862),(2023,11812552750),(2024,74961665777164343940145190),(2025,132504104607790),(2026,75264044855604722401665196),(2027,136355548954731),(2028,1400667868462891030),(2029,15827824379233628250182),(2030,15200680102428179562528),(2034,117658348609675),(2035,12765664862997775466522),(2036,1139540462862303419),(2038,1080925487582617655),(2040,864791189852258327),(2042,11437499272096353927190),(2043,127558516924462),(2044,792349332072929274772731658272),(2045,4543799551110257259723393423638559),(2046,1008911879311720481),(2047,1008911880117420065),(2048,132503701938349),(2049,2398324453952576544793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522864 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12841e88d650b05 0xa2c16f86ed0e56 0x7dc23fc6610156 0x9f41d682f703da) (w 0x11f439e427d86e6 0xa741b987a28e23 0x24b45cb827d0be6 0x182c1a68193030e)) (q (w 0x19cc029801f0756 0xa0405b83ac8efb 0x2e5c13e85f30efa 0x7c0c98187125a) (w 0x182c33983ab06e6 0x1ca205bc34d00a6 0x1fe413ecd990b36 0x166e3d582590ff6))) (q (q (w 0x211c3bec5c50391 0x1e8c00c87988f47 0x1e947a888ca8033 0x19c48d40198032) (w 0x643dd8785109a 0x2040918b730b36 0x19cc1d5801f032e 0x2dc0ab834d00a6)) (q (w 0x66001860b125a 0x2de3f3827d0fb5 0x3c944228f251cc1 0xdcc75784f7016e) (w 0x1ea479287ba816f 0xdcc75784f7016e 0x1bbc38482de816f 0x2dc5338e090e5a)))) (q (q (q (w 0xeac1b98661003e 0x55c1a680530ce6 0x64001860b125a 0xa7400c8763053a) (w 0x6633983ab06e6 0xeb417b81ed08fd 0x642f9827f0b1e 0x19cc1d58373003e)) (q (w 0x182c496834d00a6 0x6405e89f08033 0xd3402983ab003e 0x1eec26488ca8033) (w 0x2de25084a3089a 0x3abc0db85571df5 0xeac33980ab0032 0x2ac767866106e6))) (q (q (w 0xdcc3308053174a 0xeac51686730756 0x185449d8e0c8033 0x191446c419791aa) (w 0x245439e85870a9e 0x1b1c36181c30b02 0x2d3c5b889bb07a2 0x1244f5427d9666)) (q (w 0xec452c8d3d14a6 0x14c3058019075e 0x661d583730cc2 0x9fe21f84d11841) (w 0xa14ec9ab0d69 0x323c001434d8cca 0x13462b88efc88ff 0x29622abc0b90711))))) (q (q (q (q (w 0x149c281458f80a6 0x16ec210855e8b37 0x68a305c0530b16 0x5120d1c59700a6) (w 0x17ac05546739336 0x2ff46ba40ab8cc2 0x1c2642480028d6b 0x1d8e3148c2f0d7d)) (q (w 0x7a3c2c44d1589 0x1eb625c84d3109a 0xa3d7c5c11cb5 0x9cc12147c59462) (w 0xb840e182450fcb 0x14c43686c712fe 0x2c6c5b089ee848b 0xbdc47a8fd71007))) (q (q (w 0x12c2124245848a 0x20be5bd83db0e76 0x47447d878b1195 0x81447a81a70b82) (w 0x20bc00c82451206 0x69c3f28d6a834f 0x9166fc87e6834f 0x1934289843311b1)) (q (w 0x170447d847f089a 0x22f443680c711ea 0x232c1228b7b057e 0x42408e88050fce) (w 0x3ac04780950226 0x21c1b3869a8fcb 0xe7417d82f9089a 0x1bf444c82e30946)))) (q (q (q (w 0x1b0c0d3897f137e 0x31c5b889bb0d8e 0x109443681c307a2 0x91446587e7049a) (w 0x4340258ef5117a 0x1cec4178805023e 0x20cc4748bf51e66 0x924127832901d6)) (q (w 0xb845b08f90810f 0x70c1ce86fd1356 0xd54124824d049e 0x284c4368b611132) (w 0xf443c288bc834f 0x93452181c3166e 0x21b400580990122 0x23ac66880031426))) (q (q (w 0x199c465834b0516 0x139a1b3c1a706a2 0x17842f1866d0b46 0x226445e839d089a) (w 0x170447d88031802 0x26ac39a87570dfa 0x93c17186ed0dd2 0x93412482c30386)) (q (w 0x284c43683671a5a 0x3344001855f11ea 0x240c1a5828b11d6 0xd4433388cb0cc2) (w 0x3a9c12641a7834e 0x21e3f2808686cf 0x91406381a7834e 0x38141ed8375117a)))))) (q (q (q (q (q (w 0x199c5568aab1486 0x2c19d8e4310da 0x226478481a69007 0x381445e8c6b018e) (w 0x335c04c829b166e 0x200c71e834b10da 0x1f940058007155a 0xa6c19148038286)) (q (w 0x88c4d1482f853e 0x2d841658e05063e 0x2ab4401882f0696 0x2cc0d3431f8fca) (w 0x20140a8815502ae 0xc7e3f28aad063e 0x2cdc0d380c71179 0x5541bc8805048a))) (q (q (w 0x335c04c8e0510da 0x32fc1a98c91053e 0x1c00587e5063e 0x2aac702431f955a) (w 0x21c5568c9106a2 0xd9e1b3873a8fcb 0x200e2be85d51b49 0x2cc06389ed1009)) (q (w 0x226446c817f034e 0x1c413984330f4a 0x108c2e0804f11f6 0xf6c45e81d310da) (w 0x1a3c2af82491006 0xd9c1268087155a 0x199c33288f5063e 0x1de427940718fca)))) (q (q (q (w 0x273c599408793f6 0x69e0a18157123a 0xc7e05e84751fe1 0x127a1b3c4750f69) (w 0x255c3f844f38972 0x2252332c7f3100e 0x107473747e59e7a 0x107616682cb0282)) (q (w 0x1eaa3c4cfb70f11 0x59e3c4817902ce 0x1dda3c4cb6b0101 0xd741994777889a) (w 0x14c45aa482f81fa 0x118c001483b880a 0x18ce319800288c7 0xa331c6630005))) (q (q (w 0x189c00146318c62 0x185e30b80028c4f 0xa2fcc5f90005 0x176431145fb8bf6) (w 0x18962ec86248c47 0x157a41fc94d0005 0x17bc001455f8bb2 0x17c62f880028bdf)) (q (w 0xa155c5d90555 0x1834001465d8cba 0x184e30980028c1b 0xa22cc4590005) (w 0x1184001445d88ba 0x11ae2ec846a88c3 0x11ca237c5d908dd 0x11a400144738bb2))))) (q (q (q (q (w 0x119e233800288d3 0xa334c5d90cd1 0x1764310462f8c5e 0xaa62ec82a88c43) (w 0xa307c60f0005 0x176455a42a38546 0x21762ec8a9c9093 0xa435c5d915dd)) (q (w 0x2cd400148839662 0x225e5cc80029117 0x2fba454c5d917c5 0x2cbc00148bb8bb2) (w 0x23265ff8002917b 0xa472cba70005 0x176454148e79726 0x23e65d2800291e7))) (q (q (w 0x308a47fc9b70005 0x17645f549018bb2 0x13562ec84d49237 0x30c2153c2a70005) (w 0x17642fa491d8bb2 0x1a062ec86808beb 0x355a152c2a50005 0x1dcc001494d8bb2)) (q (w 0x25462ec8a3a8ee7 0x23ba4abc5d91c51 0x176453848ef8bb2 0xefe2ec83be92db) (w 0xa4adc5d912b5 0x112c001499b9c9a 0x259e4b380028897 0xa4d0ca790005)))) (q (q (q (w 0x17645de467f8cfe 0x8a62ec82289347 0x20624dbc5d91e91 0x17642f548198bb2) (w 0x14be2ec852e8bd7 0xab24f5c5d91e35 0x176442142ad8bb2 0x28c62ec8d9c9087)) (q (w 0xa2fec5fd0005 0x33440014a3b9b62 0xf661ec800294e3 0x34fa53acbab0005) (w 0x176455c4a798bb2 0x17de2fb80029507 0x333a54ec5d91889 0x17645bb4ab58bb2))) (q (q (w 0x108621080029573 0x36a256ccbb90005 0x17642274aef8bb2 0x18463088002889f) (w 0xa150c5d90541 0x176414a445188a2 0x2c0e2ec8c14852b 0x1232550c5d91541)) (q (w 0x1764679448d8bb2 0x2c765ca8002960b 0x34421fac5d907e9 0x15740014b278bb2) (w 0x2cbe79380028abb 0xa598cd930005 0x3804001476d8eda 0x1b5636a8002966b))))))) (q (q (q (q (q (q (w 0xa570c5d915c1 0x17643b24b559a8a 0x16be2d780028ecb 0xa41ac8350005) (w 0x17640124b619bd6 0x4be2ec812e804b 0x344a001c1ad0005 0x176405541ad8bb2)) (q (w 0x83e107839c8157 0x54a2ecc9411101 0x36cc4f7494182ae 0x2dd62cb827316e7) (w 0x46c00283dd1485 0x9cc12443dd9a96 0x2f846df8f0e96ef 0x29125bec2731bce))) (q (q (w 0x3afc14c4a45836a 0x2df44f78a451bce 0x22cc5294b8b84e6 0x29145c5858b0646) (w 0x28840298b7d13de 0x3340aa432384e6 0xdcc6bf894d1167 0x9cc191876d0cc2)) (q (w 0x2bbc41f432380a6 0xdcc4ef89e9040a 0xc8c1ee86611766 0xa947e38350907f) (w 0x157c6d542a5869a 0x277e1918b2f129b 0x3db4515807f1ec9 0x256c1ed8ce119fe)))) (q (q (q (w 0x3342af818717f6 0x55459781511d3e 0xc8c41f89df0c56 0x45c670407f87ba) (w 0x1fc191c11307ba 0xf761ee8ce080ff 0xf7241fc2ff1ef5 0x1a421eec3231166)) (q (w 0xc8c1ee895305b6 0x18043c680709167 0x1f242e0847b0f86 0x26cc3e087bd0f76) (w 0x3e44351447b8abe 0x2252351c7b51132 0x1ba43bc8ac10f1a 0x3ae47c9495b9126))) (q (q (w 0xd2c55583d705a6 0xb8c170828b05ee 0x223c6a886a312b6 0x2244449888d1136) (w 0x55c4f680b308f6 0xd342af8aad02a2 0xc8c4a9807f0cc2 0x70c510824f0cce)) (q (w 0xf7410288b3049a 0x1b74560886888f7 0x144437f87810ef2 0x217c4378861073a) (w 0x55c23d885910ce 0x1fc330834d02a2 0x93c333832312a6 0x11ee1ee88b31442))))) (q (q (q (q (w 0x134c5608cfb0ca5 0x146437f886d0ef2 0x21bc3e8839d130e 0x1a8e42c886710be) (w 0xbdc2bb82a1095d 0x256c26982e10ca6 0x35444bd81c30abe 0x1a8c4d9888d1136)) (q (w 0x2c23d8a0f0712 0x55c4f680b305b6 0xd342af8aad02a2 0x93c333807f0cc2) (w 0x70c19189531442 0xf7410288b3049a 0xb6e4b58ad68543 0x288403f855f15f6))) (q (q (w 0x254c69688b3069a 0x81415083550016 0xb6a23dc32307ba 0x21bc1b587d10d5a) (w 0x2884330807f10b2 0x34b4459834d0abe 0xc8c4a982a106aa 0xb6e1ee82050016)) (q (w 0x3f043e08eb91a41 0x4a4447436b9366 0xdac449889b0253 0xb6c17189ab0dfa) (w 0xa2c55a82c308f6 0xa841aa834b1a5a 0x2884126824f0386 0x55c459834d0cc2)))) (q (q (q (w 0x27b44a981510166 0xc8c1ee800b040a 0x168203fc22f00fe 0x4a2150c0f30a32) (w 0x2b2c3b584330096 0x226c1178f9507b6 0x196c40a41299126 0x4a476a841485b7)) (q (w 0x40c0aa41299122 0xf761c48b9e8647 0x3dd40be84350fb9 0x421eec3dd02de) (w 0x346467781791b82 0x55c06680d307ba 0x1d1a1eec15702a6 0x269c2a7824f1aba))) (q (q (w 0x2b2c7338ce088f7 0x111c4d98388895f 0x240403981c3049e 0x104c257896b080a) (w 0x2cc1ed8acb181e 0x1431a815102aa 0x2b2a1eec3dd0016 0x111a1eec3dd0096)) (q (w 0x10144808073004a 0x104c257896b0ed6 0x1431a83db1596 0x26ac72840258016) (w 0xf7467044478dfa 0xf761ca80cd167a 0x1a2c34485b51ba1 0x137c24b45a1837e)))))) (q (q (q (q (q (w 0x1a8e0058acb08e6 0x1e0646084c11195 0x1a3c68a824112d1 0x1a3c684857e9123) (w 0x92c2e8857e9167 0x2b409f45d18d1e 0x88421485be815b 0x24064aa88ca8b7f)) (q (w 0x223442f8b3f0f75 0x1f42a8495b9182 0x22643f385130c92 0x2214474883311b2) (w 0x274c4ec885280fb 0x27ca4b5c5130982 0x223c43080f306b6 0x261e4b5887914b6))) (q (q (w 0x13044aa89b910a5 0x1f443ee87d5051a 0x113403e89870fa6 0x1cb47608ab8930f) (w 0x123c17b88530d46 0x261c23c8eb90972 0xac40568fff12b6 0x197456581d313b6)) (q (w 0x19dc33c867b0cbe 0x10cc02280490016 0xf4421b856f0f9e 0x173c6ee8dd9084a) (w 0x82c2b0824b0386 0x8842df8661040e 0x132c14e80e6840f 0x219c46987c105c2)))) (q (q (q (w 0x106c678429d91ea 0xf243e74207840e 0x33d220bc4170ade 0x92451645bf8cbe) (w 0x81c20b85bd044e 0x105e61c868c844f 0x26dc516824b0ac2 0x16f6330865d0d1e)) (q (w 0xa345168a910661 0x173e330894b0cba 0x173c1aa82270d19 0x1a9c2de84df1872) (w 0x192c1e888530e5a 0x12e42af86bf0b0a 0x19742df86610562 0x89e31d868f19f2))) (q (q (w 0x1a3c11386510afd 0x11d2113c65d0abe 0x3dc4360447582fa 0x157c60782268b7b) (w 0x1cdc58542278cba 0x19466af87b08b9f 0x19de0598abd172d 0x21647a18ca71cfd)) (q (w 0x19e60b2817d0fde 0x19ee0e5826d0495 0x2182351c4950c45 0x194421a87d118fa) (w 0x88c1c746518fa2 0x55c4328602871f 0x32ba360c4df0ca2 0x19e452c8ca70cf6))))) (q (q (q (q (w 0x55c0bd878f1292 0x1b04430817d10b2 0x21a233cc6510f62 0x5ec3c78679086e) (w 0x19e63d886c110c2 0x21643f7837f0521 0x1ec4328817d02ca 0x2d4c3c747378cf2)) (q (w 0x21640b181790fde 0x1cdc43084df15d6 0x1ec4328815710ca 0x137c5a947378cf2) (w 0x5f43f7878f10c2 0x1944432816302f2 0x3ecc64147cf8f62 0x1b04430817b0f1e))) (q (q (w 0x194439b87cf10b2 0x194633c81b70f62 0x19e668b8dcf1c81 0x1b060598cbd172d) (w 0x301239bc1911dfd 0x239c27046138c26 0xbdc51f47cf8b6e 0x252661c847891cf)) (q (w 0x192c23c495b837a 0x1a2c63082230bae 0x256e32f85b712b6 0x2a0417f82310731) (w 0xcc437787050102 0x3ffa118c28d0d4e 0x1a421ccc433195a 0x175c10e8987994a)))) (q (q (q (w 0x256c4a882230b6e 0x31824d3c7cf0cbe 0x23d434182ff15d2 0x269c1188fa30ee2) (w 0x161c1bd8355037a 0x254411185b70bae 0x8c63e7865f12b6 0x224c2e289870101)) (q (w 0x175c10e85eb0462 0x256c4a882230b6e 0x26ba118c7cf0cbe 0x10cc07085ff1c46) (w 0x318448d84870732 0x21fc34183cf1f46 0x8c444288710eb2 0x14bc2f581bd05b2))) (q (q (w 0x8741c5837b06aa 0x254411185b717fa 0x8c63e7865f12b6 0x1cac3b3884d115d) (w 0xc7c72886ed1356 0xb6400f8ed7125a 0xe661e284e0863f 0x10fc5048231063d)) (q (w 0x3ffa18fc157037a 0x188c1e78d4f087a 0x28242db81bd0376 0x10dc7ff443d82ae) (w 0x28242db8d4f0a5f 0x17fc0ab81bd087e 0x353a18fc399063e 0x6ec42e85b707e2)))))))) (q (q (q (q (q (q (q (w 0x55c504852e8733 0xc7e18f83990866 0xfc60dd837b12d9 0x3eaa18fc5b7063e) (w 0x8747ff8cad1f46 0xc7c384443f8716 0x9fc1c2843e863f 0x9fa1c2c157037a)) (q (w 0x9fe18f8157037a 0x14fc2a083eb1175 0x1a343518140887f 0x8947ff8399087e) (w 0x55c0de81bb04f6 0x6c20a0c5b70eda 0x206202bc0cd00ae 0x9ee0dd868d10ba))) (q (q (w 0x3c541f080570961 0x14fc6cb84851ffe 0x2ff42af843d04f6 0x55c2db876d0282) (w 0x1a3c4a8863080af 0xe1413f8a0900ae 0x15e0ab8231063e 0x15c0ab8a091585)) (q (w 0x55c4fc850680af 0x15c2cb852e8283 0x9fe2218bf684f7 0x15c2cb827b1d62) (w 0x165c13d827f1ffa 0x6f402b814100ae 0x1a3430c84e080af 0x9a455d41418b6e)))) (q (q (q (w 0x50213dc1b51b02 0x10bc2a041418716 0xe640a0c1bd0282 0xc7e1f5858c84ff) (w 0x157c18f81bd0a81 0x5041c589510d1e 0xe164bc8760863f 0x10cc3de43998eb6)) (q (w 0x36643d98cf70732 0x5042ff83f100ae 0x16dc1c5831f0d1a 0x230426089208733) (w 0xe6444682ff0866 0x17fc0d1823100ae 0x16dc1c5831f0d1a 0x68c070801e8347))) (q (q (w 0x188c243827f05b2 0xc7c34681410376 0x22c20d1c5b70716 0x3e8c13485d71856) (w 0x8c40d188f504ff 0x2020a0c1410b6e 0x1b5427041a384d2 0x1fc20a0c38b0282)) (q (w 0x21dc43c8875102e 0xc7e16c801f0fa6 0x1fc21c5c2d90f71 0x30a1cccdf319fa) (w 0x21fc079877b06b6 0xf8646287e11126 0x3e441f085b704fd 0xe2c330865d05b2))))) (q (q (q (q (w 0x9fe11880570282 0xf821f5c2691f45 0x15c11888931266 0x1974330838b0282) (w 0x11e4325841687c3 0x175c13f81bd19d2 0x9fe1f083eb0b6e 0x9ea10dc21b1119)) (q (w 0x21e213dc5b70abe 0x1a1428584330aa2 0x24544bc86410bfe 0x21c41cd87010e06) (w 0x175c2c388850eb2 0xfae74488c087c3 0x1bc44bc8ab30aa2 0x281220bc6fd0e06))) (q (q (w 0x22343ea855101e6 0x105e20b839b1ff2 0x86417f80f31195 0x1d1c3538ab30436) (w 0xb6420b86c90aa2 0x88c1f0850b0866 0x9ec1f8895106aa 0xe2c13f82310282)) (q (w 0x86616c85b700ae 0x230220bc9170c81 0x1bd4465888d12b2 0x240221ecab31482) (w 0x1d5419885e10476 0x3b8437e89ab0de2 0x10f410d82490102 0x10cc40c8437003e)))) (q (q (q (w 0x86448d8c610bfe 0x175c2c383e1051a 0xfc41aa8223043a 0x16dc16c827b12a2) (w 0xe2c0a080570462 0xbfc20b421984fe 0x15746cb84788477 0xf861248fa284f7)) (q (w 0xf8444943f191ea 0xe2c02b83f10476 0x1ad410e85d70b0e 0x157220bc5b704fe) (w 0x8640de84171292 0x1a1c10c8612882f 0x9fc2db84170446 0x10f6111827a882f))) (q (q (w 0x10f43ac897d0735 0xdee1bd887110f2 0x24541998f050435 0x1d1c3a083f10d4e) (w 0xe2c285837b0aa2 0x12142fc828b00ae 0x7c4b085d70b0e 0x50420c8543166a)) (q (w 0x222c63482230c5e 0x17fc0de82310b6e 0xb6413f8219082e 0x86e1f088d280af) (w 0x31a4111896100ae 0x9ec13f84170bfe 0x105c2ff8c690446 0x2bb202bc21904fe)))))) (q (q (q (q (q (w 0x15c2db8897037a 0x124457640578432 0x6f413f868b0d0e 0x8662db805706aa) (w 0x124410c84190a85 0x15c1aa868b0d0e 0x16dc118814104fe 0xd842d8867480af)) (q (w 0xf4c38b86d30d9a 0x8e0f083e50046 0x5065998d950ff5 0x86604085c511bd) (w 0x2052111cfbf0101 0x9ee6a486ad1ee2 0x2f0a1b0c0cd19a9 0x37bc447437b82fa))) (q (q (w 0x32ca1bdc36706f6 0x358a03ac07503ea 0x166c51441f586c2 0x17f4048896687c3) (w 0x18c433182a70b12 0xfc66df8e02854f 0xaa220bc48308d5 0x129c0cb42c5858a)) (q (w 0x10f630087ea8833 0x178a21fc48508d5 0x1c143aa839b0656 0x2e243a3873d0b46) (w 0x11344e98b3b007e 0x45c2fa44438982 0x208c0bf88148963 0x19243f144e18022)))) (q (q (q (w 0xa345b745079102 0x14be25c84df109a 0x3da229fc9850f35 0x9a44bb8b85059e) (w 0x35e4329426984de 0x150e0898a2684df 0x9046f385c11f11 0xf1e1e683cb078e)) (q (w 0xf1c1a98cd702a9 0x150c1bb83d71cb6 0x198425881a50226 0xf1e7aa81cb03aa) (w 0x3cca1e5c2ff0735 0x1cb21e6c11b0e1a 0xf4422684a3055e 0x5540598a431196))) (q (q (w 0x14ac45f42af879a 0x198404986950b36 0x3692295c15102aa 0xf7c2c085d503e6) (w 0xabc1be852a8a87 0x5540a881571b96 0x12c44758899079a 0x16267e386290cc2)) (q (w 0x6e446f87531f1d 0xdf41bb852b0b36 0x24c7668661144e 0x2252295c11302aa) (w 0x2bdc2e08d3519b2 0x2dc39687050796 0x2cc2958a4307a2 0x5541aa837702ae))))) (q (q (q (q (w 0x16240898a271d9a 0x92c12785431f8e 0x7041e3855f049a 0x7c25889e70c52) (w 0x198400c80811eaa 0x226c226843c878f 0x1c141e5888d0f6a 0x290c1e880b70e5a)) (q (w 0x132423e8ae68a57 0x1de448a86f90f92 0xe6c37e86ff0e02 0x14ac28a86950a16) (w 0x3e441aa81570166 0x44c5138ecd02aa 0x132634784b10382 0x150e6b581d50a85))) (q (q (w 0x18a42af84c919c2 0x132634786370962 0x93c1578ae30d29 0x70c1ba824b0ea6) (w 0x336421782e11c0a 0x170437e88fb1356 0x372c1aa8f910736 0x226447581c119c2)) (q (w 0x55c0aa80b311ea 0x12c431483cd02a2 0x13242a1868f0c6e 0x18dc314801f0abe) (w 0x159c2e08d82879b 0x1bf44e284a10963 0x1cc1444543873a 0x1a4433382ae8b13)))) (q (q (q (w 0x55c2c4858b1132 0x338412781f31d9a 0x2e0c36b824b0afe 0x2c5a0f9c3cd0abe) (w 0x1bf405b839b06aa 0xb8437689ab0e56 0xa6c05981571f22 0x38147e3815502a2)) (q (w 0x21b403888991e66 0x1bbc7cc82e0855f 0x12e426f84a10e5a 0x70c12089690ca6) (w 0x26941eb45898396 0x3e522c6c34b017e 0x1634120858912d2 0x44c0aa80b319ae))) (q (q (w 0xf342af8b830016 0x16262bb83d10396 0x33842c6ccc113d9 0xf4415785890b63) (w 0x70c1e6855f1706 0x2b5a0f9c1f30396 0x28843b585d500e6 0xabc5728a42855f)) (q (w 0x7cc2be856d07e2 0x3f1a0f9c3cd0abe 0x284c36b80af1432 0x3a92057c1d31db2) (w 0xabe2af824b1c22 0x1cb437782e1192d 0x175c1e880b70b13 0x199c1038a431162))))))) (q (q (q (q (q (q (w 0x70c12085e18d22 0x2cc31d8f91055e 0xabe08981550016 0x217c4378e31126d) (w 0x200c1aa83d10a56 0x2ab4124834b1a52 0x2cc66b855f055e 0x3b340aa8f9102ae)) (q (w 0xf34003800b0226 0x2bc00f81f30c76 0xabe2af8b8283e7 0x2bc1e681f30b62) (w 0x35943148da483e7 0x754157826b04e6 0x39a2157cd6b07be 0x20e43ce871d180e))) (q (q (w 0xe9c12581cb11de 0x289c496835506da 0x60c578868f0c52 0x33840898ecd030e) (w 0x2bc0f9858d055e 0x17846e48fd4879b 0x92c1d681c305ee 0x1282295c58d003e)) (q (w 0x1ca446945898b12 0x12c40cb8cf50b82 0x7c19f852b04e6 0x44c0aa80b302ae) (w 0xf343488667146e 0x33845788ecd0306 0x7cc057858d055e 0x9241d3834a879b)))) (q (q (q (w 0x3b340aa8cd7079a 0x16341578ce10226 0x2be1e380af03e6 0x3c320f9c60114b9) (w 0x2bc04042af8f5e 0x3c4c567889a815f 0x12c628c8c4e879b 0x238a295ce0b11c5)) (q (w 0x39c22c6cf9f0866 0x23440de81b9037e 0x15bc2b88687070e 0x5422d8c68f0b1a) (w 0x237c7d18249074e 0x3ac07681f90ffa 0x1d1c3538ab30662 0x18d4475881b13a6))) (q (q (w 0x16c4317828d0c52 0x14c1c388650fbe 0x23440de81b9037e 0x15c434383550b1a) (w 0x1a3c4de850b0ade 0x110c40d45b190fa 0x18dc31a88eb18e2 0x6f40dc81bf0c52)) (q (w 0x163446888a3104a 0x110c0a884708887 0x34cc2c6868f11f2 0x230c0de81bf0372) (w 0xe3409881350a66 0x6f40df887d0b62 0x142c2b785710d0e 0xf2a098c68f137a))))) (q (q (q (q (w 0x18d445a41359c1e 0x142c1aa8865026a 0xdf43ef8177137a 0x1a3c2b785710d0e) (w 0x17cc699858d11a2 0x6f40df81b90262 0x4c631b862911d6 0x1efa0bbcf9f11c5)) (q (w 0x18dc477886514be 0x154c3a089150c5e 0x6e40de81bf161a 0x18d42c688d111d6) (w 0x862098c1310c52 0x1efa1c6cde704e6 0x5dc1c68d3302fa 0x6f40dc858d11a2))) (q (q (w 0x3632098c131037e 0x2cfc3df41778a52 0x15ac39c8218871b 0xf441c642198ada) (w 0x15ac67f857d1036 0x6fc0dc8d330262 0x15b42c688d1037a 0x1732098c21910ca)) (q (w 0x3e8a0dcc2ff0982 0x4c446f85c10a56 0x1c3c0eb8b5e8263 0x220c5188472837b) (w 0x127c4e38644837f 0x201464e85870433 0x36c0de81d71e42 0x24c22480b31fca)))) (q (q (q (w 0x36e3fb80530fe6 0x26a20dec4331419 0xba4582438d8262 0x32743a642e98cae) (w 0x1fcc40082e9100a 0x14c74087fb1c8e 0x12ac0de8459090e 0x1542221c0db094a)) (q (w 0x1f2c28984719316 0xfe4023804b0272 0x12a42248199084a 0x24c2528bdf0e1e) (w 0x14c0de8e810ff6 0x115c3fc84850912 0x36e221843701b6 0x28340dec1311735))) (q (q (w 0x260c51a40db81b6 0x110e7d188c50fc2 0x110a244c0fd0e61 0x3e8c4628199027a) (w 0xd544fd8a2d0866 0x2d640338ad30d8a 0x3e8c3cf4067845e 0x11c74a8067027b)) (q (w 0x11241178af9080a 0x2f7c212805307f2 0x19e05980db094a 0x338206dc489121d) (w 0x10940338081142a 0x19e04984a517be 0x12ac25282e91b55 0x10dc22c855f090e)))))) (q (q (q (q (q (w 0x19e09880670862 0xf24174c4070849 0x11741e7444388da 0x1614209855f149a) (w 0x18dc22184898262 0x110e62b80670126 0x4e6023804b0271 0x19e0338fe50885)) (q (w 0x7260408fa30391 0x24c03384a91c39 0x1ffc79d879e80cf 0x14ae6ac89028887) (w 0xf361e68f1310e1 0x15ae0ab8cc31a1d 0x3722b6c923093d 0x3f243f8456f80ce))) (q (q (w 0x315c5268f6c8ae3 0x36c42b458d8956 0x19c62145b190be 0x24c63645e18126) (w 0x1784607406780ce 0x16322f0c56f0abe 0x15bc03385e108b2 0x1a44012866880cf)) (q (w 0x12ac22b8ce10abe 0x26a404980d300fe 0xe4a012c13100ce 0x2b5c33386850556) (w 0x9c1258a7b0ac2 0x6140a680df1982 0x10cc21a855b0316 0x26a42428483090e)))) (q (q (q (w 0x24c012847300ce 0x330478340258262 0x9422c845d01be 0x20a409889a90126) (w 0xe4e254876a804b 0x3432242c6330ee5 0x35404982b1037e 0x2a0c2f7456180ce)) (q (w 0x92c14382891d4a 0x1a4450981d30406 0x20a467081bf0c6e 0x10d44d484330906) (w 0x9402980d101aa 0x9609880670126 0x11bc202866318cd 0x3b22143c13108da))) (q (q (w 0x1da414383c50792 0x24c6708ef502a2 0x19c06a80d1004a 0x21c42d5889a8adf) (w 0x1f544478893112a 0x15be2b78a2c8b57 0x17862a989d90939 0xbdc1858f7f05dd)) (q (w 0x1d1c3828a3e85df 0xbbc21b85530022 0x335c04084c302fa 0x338462b8e5503a2) (w 0x158403380d10126 0x121c3af41d18ade 0x5fc5cd85530906 0x159c24f42ef8262))))) (q (q (q (q (w 0xbbc39e89c50b8a 0x2de42a942ef8892 0x10dc75b853f0bd7 0x14c01280b30892) (w 0x178229fc56f0ac2 0x175450883d10ebe 0x1da41438483090e 0x5fc17780811dea)) (q (w 0x158401284490166 0x19c06a81d10ade 0x3df2177c53f0126 0x11cc44689a11c26) (w 0x14c22483f9080a 0x10941e885e08be7 0x3adc3da84c30be6 0x74429f806d05de))) (q (q (w 0x9404984490166 0x158403380d500a6 0xe7c54a808080db 0xc2c3968705147e) (w 0x2e1449c88d9093a 0x2e6c3cd8483090e 0x158422480b3086e 0x1ef4029888f0ade)) (q (w 0x746098802500da 0xf440e884371d6d 0x746012856f00a6 0xc2c39687051875) (w 0x2e1449c88d9093e 0x121c23989a111b6 0x2e6c20281570906 0x21e40e884250ed6)))) (q (q (q (w 0x223c3de8823037e 0x3542b0856f00da 0x1124059805301a2 0x4c401280670126) (w 0x236c2d4896c80db 0x49c2088ff90526 0x144091835b162a 0x1aa438980a50062)) (q (w 0x1a8416b86b30dca 0xa2c03d86d10d9a 0xb041f4809d0902 0xb7c0f38355042a) (w 0x3f041e580e901ce 0x17fc38286bb0dde 0x1fac10c872d138a 0x24e419088d9093e))) (q (q (w 0x228441084490166 0x1ef444782fd119e 0x126406f801310c2 0x6f474340138126) (w 0x2e12018c0250906 0x23540de8051890e 0xc401288d30b82 0x9403683f90026)) (q (w 0x157c1ee81d88027 0x170446a81bd08b2 0x34c25584a911a6 0x21844478013003e) (w 0x4e036802500ce 0x19c06983dd1865 0x24b42f5403180da 0x9422480b3003e))))))))) (q (q (q (q (q (q (q (q (w 0x70c60940d180da 0x3442af8030837f 0xc422c8b9a8063 0x142018c13101a2) (w 0x4c01881bd0906 0x28c23c886e8063 0x25e427385530a22 0x28fc6de40518e6a)) (q (w 0x1e3c0288703073e 0x1014026885f086e 0x112406984a5101e 0xfe403680670126) (w 0x7c26185ea80a3 0x2cc01887b100a2 0xc6009806d0892 0x3e440de848312ed))) (q (q (w 0xc6036803105ee 0x4c417b85951f21 0x22642658cd280a3 0x11642af8051170a) (w 0x12a420981bd090e 0x4c05984a50956 0x1b401888590f6a 0x14458f801e80a3)) (q (w 0x112401887b510b2 0x2be2018c01300da 0x146252806701a6 0xfcc2578ec902a1) (w 0x266a051cc731866 0x24c051855f0bde 0x19c069806d004a 0xc4028804b0806)))) (q (q (q (w 0x101c31484888063 0x9c009841301a2 0x1b406f8cc10052 0x11b2009c0310126) (w 0x28d2018c3c90802 0x1d4c5c2802501a2 0x37c0a88027004a 0x28e4033809300da)) (q (w 0x7460128483090e 0x34601280d11d0d 0x3440ecc6270ee5 0x61c0e8846f037a) (w 0x101c27d8c2502a2 0x1b40498cc10062 0x1632009c0670026 0x1a42018c457080a))) (q (q (w 0x28a068c0130956 0x24c0a684131736 0x19c069806d004a 0x1443b581310952) (w 0x12a445d80d10bde 0x4c01884ab094a 0x162c051405180ce 0x940498c7312f6)) (q (w 0x12c03380d300da 0xf2422c84070abe 0x4e009803100a2 0x2bf2012cce11439) (w 0x109403680290952 0x24c01240138026 0x101c27d8150804b 0x9401484250826))))) (q (q (q (q (w 0x96009815700ce 0x55c03683931981 0x4e03380250026 0x190432286010a55) (w 0x209c788803e804b 0xf3a018c8c5114a 0x4c44ea40518262 0x1b60988ada80cf)) (q (w 0x2bb2051c1311261 0x4c44a340d18262 0x61e09884d8829b 0x32007c131001d) (w 0x4c4004400d8262 0x7460988a888013 0x2f6a10ac1311869 0x4c461c42c18262))) (q (q (w 0xe4e098853085df 0x338a1e4c131176d 0x4c42a043cf8262 0x101e09884148807) (w 0x1dd2208c13118cd 0x4c454d44158262 0x11b60988cc888af 0x2662237c1311add)) (q (w 0x4c438544898262 0x12960988d2a893b 0x2f82254c1311a49 0x4c433f44ab8262) (w 0x13ee0988d1689b3 0x2c62298c1311cb9 0x4c41ea453f8262 0x15060988ef287ab)))) (q (q (q (w 0xf622b0c13114e1 0x4c457143d98262 0x16360988f868adf 0x295a29dc1310a75) (w 0x4c472c45958262 0x17ae0988e028bc3 0x3f522f7c1310bed 0x4c427b45f38262)) (q (w 0x12b609884ac89ef 0x10c22fac1311e31 0x4c41eb44318262 0x1236098848c87af) (w 0x346a2fbc1311339 0x4c457045fd8262 0x18660988adc8c27 0x3e02325c1311ed1))) (q (q (w 0x4c402d467f8262 0x1a0e098883480b7 0x20ea001c1310005 0x4c433c46858262) (w 0x180e09886028cf3 0xa9a345c1310e6d 0x4c456642a78262 0xfc609883f08d2b)) (q (w 0xd7a098c13104d1 0x1e7c47a88f702f6 0x3e8c51a87c1118a 0x1a8e1398a3484d3) (w 0x1292354c0bd150d 0x1ad657583b31afa 0x922366c1830a9a 0x21841c5832512d2)))))) (q (q (q (q (q (w 0x37a1c5ca3500a6 0x2c6f8815519ce 0x37e124820b1cee 0x1a8c51a80530716) (w 0x86e351821a8717 0xfaa368c59712d1 0xcc419a828d15b2 0x299c17086e90de6)) (q (w 0x92c56481c30da2 0x86c0fc820b1be2 0x28d4366805310c2 0xe2c1d6835510f2) (w 0xe2c1d6812b0d46 0x3a14095c6a3146a 0xe2e00c88d30437 0x234c1c5807f0435))) (q (q (w 0x34dc50386908437 0x92446082010cce 0x3a1c09582730f16 0x38a10dc21b11b6) (w 0x9cc57583b31afa 0x35f41158d811d0e 0x3a1c13983b10766 0x17cc4b48cba81c7)) (q (w 0x2dcc2cb822b84e6 0x27ba1c5c2730b2e 0x1a9448546a39556 0xcd402686f71596) (w 0x3b412481f90416 0x39a443c837f0fba 0x1fec43081fd0cfe 0x9cc07181570436)))) (q (q (q (w 0x1a8c4f7835500a6 0xe047738e688da7 0x9cc4f786a30da6 0x1f7474688c08d47) (w 0x70c4dd80ed01fa 0xb3c3de80b90496 0x1fec43c8d7d1cd2 0xbdc13981570436)) (q (w 0x15c07186a3074a 0xe961d5805310c2 0x294c08e8d6b1f8d 0x199c69782491cd2) (w 0x291446d878b1182 0xeae3518273074a 0x3f430082a71181 0x2e400f89bb135a))) (q (q (w 0x70c2b987bd1fa2 0x218469b824b0b0e 0x14c0ab821b0ff6 0x38c17b838b11b2) (w 0x1a8c13983a511b6 0xe2c19283ab10f2 0x234c74286a300a6 0x5740638bc48437)) (q (w 0x327c1b18034854f 0x1f121c5c5190542 0x36e471643a5869a 0xeae3f88e4b07ce) (w 0x3e8a351c2670f0d 0x182c38346d3845e 0x30da36bc5bb1b02 0xeec64a46e5818e))))) (q (q (q (q (w 0x399400c46f58772 0x19042c382988e17 0x12ac4f7876705ee 0x1bd4420875504e6) (w 0x22b40fe86d30c02 0x190631d847f0e16 0x199c55d878b113d 0xb6423f86910abe)) (q (w 0x165c45681fd0c52 0x1eda320c6411156 0x227431488ab0ea2 0xed44ba869111f2) (w 0x1c362608bf28da7 0x22ac3ca88a102ea 0x1f5c36884370866 0xee41da86cd0492))) (q (q (w 0x31c590417584e6 0x1ad64e786b48d9b 0x1b34389c4c30f6d 0x331c3eb86b502ae) (w 0x1cb43658273076a 0x1b3643980c70d2e 0x1b3438bc4330435 0x32f20bac1750fea)) (q (w 0x22aa070c0e10026 0x10042af82151f5e 0x385444f85010cc6 0x2cc00980db0f6e) (w 0x1a3c16c83b9076e 0x1fd407084b907b6 0x33425746cd880e 0x365c36644af880e)))) (q (q (q (w 0x5d444e84af01c2 0x9cc6b588730da6 0x1ad40af87d68d9b 0x1b340ab843301c6) (w 0x5d444e84af0fea 0x19047d182731ad6 0x5d610a80e081c7 0x1cac37246418852)) (q (w 0x1bd4264875b0fea 0x18a4455889d0cd6 0x40f0869e8993 0x10cc4504001877a) (w 0x37cc0008f0503c3 0x1cb44e286ef0ece 0xf1c3fa80c70d2e 0xbfc26488ad00ae))) (q (q (w 0x25d4314889d1156 0x38c44485c70d22 0x1eda000c22f08fe 0x1d5c2ee866d1d06) (w 0x27f439687270e0a 0xedc1da80c70d2e 0x2ba1dec3b90776 0x12641de87f52002)) (q (w 0x8bc23f80e31112 0x199c44f8661115a 0x298c32243bd8002 0x161c45582ff0dea) (w 0x384639878d0972 0x198445683bd113a 0x157c07188890002 0x2f43db400188fe))))))) (q (q (q (q (q (q (w 0x60008fa2877b 0x13b40ea8da7113d 0xee41db80eb1562 0x29ec17e884e878f) (w 0xf1c0aa8cc10f6e 0x1cb439386ef13f6 0x222416c83bd0d2e 0x12640008fa301c6)) (q (w 0x1b7c1958b90877b 0x1bbc3db82fd1d06 0x1a5c39687050d96 0x22241de87f5018e) (w 0xcae000887301c6 0x3ac0768cc30fad 0x123c21b8b4d0332 0x5342098aa90916))) (q (q (w 0x38425c83db1142 0x2e406d889f0286 0x1edc0b183b9076e 0x4439832b113a) (w 0x621980e31112 0x1edc1dec1c31365 0x2cc2198f571a0a 0x101c12782750baa)) (q (w 0x43fa83cf095e 0x3e8c195889d0c6a 0x645280e31112 0x38e1dc83b50e19) (w 0x2292195c4d301c1 0x41e3c8a70b82 0x12667d188a48003 0x442d86330d21)))) (q (q (q (w 0x1c4c24d44c98cc6 0xee41db847089db 0x2400686fa876f 0x19745988b8f001e) (w 0x144428988ad0fae 0x1e540bf83b70a16 0x222406885951142 0x227c000885b00a6)) (q (w 0x387c46440098992 0x19745988b8f0bde 0x144428988ad0fae 0x442d86330a16) (w 0xeda068c4c9113e 0x22242a580d108ea 0x227c000885b00a6 0x2600481e10992))) (q (q (w 0x73c4528b7f1f45 0xf1c000885b0012 0xac55084b48013 0x40448e86fb15a2) (w 0x2408381050206 0x442d80d50c72 0xae000885b12a6 0x37a43ca86ad0df5)) (q (w 0x22240ab817f1c32 0x442d88a100a6 0x1edc2618bf281a3 0x22741dc83b501a2) (w 0x101a015c8a10056 0x346000885b01aa 0x92c0248c7902a1 0xafc0e98a131bf6))))) (q (q (q (q (w 0x216c029802b0932 0x13b444e402b8002 0x1cac06883b9076a 0xac14585e30eb6) (w 0x228400483b90776 0x3461ad8dba8057 0x12620bfc2ef01c1 0x38c44e41cf845e)) (q (w 0x229c2c58c0f1156 0x242af87390b82 0x222401587f502d6 0x21040e988a100a6) (w 0x6000885b039e 0x263828e27073d 0x532000c0011149 0xae1ed80e1099a))) (q (q (w 0x22942e08433114d 0xdd475140018002 0x73e2af834c81c7 0x304479586ad1029) (w 0x34c066899283c3 0xede57a82aa876b 0x5121dcc90d1a71 0x398442243bb9622)) (q (w 0x1e4c0b087f2878f 0x136a0b3c1670f6a 0x3f41dd44718c1e 0x12665348a2c8777) (w 0x12d647e85c111ed 0x31541cf8a850f65 0x13266d087470e0a 0xfde07083f718e5)))) (q (q (q (w 0x1dea067c0cf18a5 0x354c446416f82de 0x260448944cd911e 0x136447e44ed8292) (w 0x165614b8b1289b3 0x22522eec3db158d 0x17647d845ef84e2 0x17b447d466d912a)) (q (w 0x200456a89c911fa 0x17b6440828d0fc6 0x42c08a80eb0f86 0x29fa34bc869023a) (w 0x3bc478e8239047a 0x1f8c440880101d6 0x2254494811d0bb2 0x8f6040810b022a))) (q (q (w 0x19c234fc62f13ed 0x1a7c47e83630b3e 0x2dc436286f30ef2 0xafc45c85ff10d2) (w 0x23c45168c530bf2 0x23c07586630c5e 0x4544008097012a 0x42c3f1811d1102)) (q (w 0x23c15f8696812f 0x3bbc5b8459f812a 0x21a445c828d018e 0x20411e805318a6) (w 0x200404780eb0b3e 0x25c08e8881022a 0x25e08a810b0b66 0x235211ec2e70f99)))))) (q (q (q (q (q (w 0x23521dcc8fb0772 0x20042d981650a52 0x128401186448b3f 0x27143bc89150d52) (w 0x1d0430286070dde 0x35a43a3873d0e7e 0x20ac2cf830113a6 0x2004063850b11c2)) (q (w 0x190a011c7c30002 0x2a622cfcb91124e 0x314a338c7e30b66 0x1a5e003800b19ae) (w 0x1a7e7948f230bb1 0x235470d802311f5 0x22e41c985291096 0x14a633888008047))) (q (q (w 0x31c28188810046 0x22e45ea88691002 0x225478082ea8047 0x3c8c34f83e11a3a) (w 0x8c47e8f291bbe 0xaa40aa8801018e 0xa2c5ea8869058a 0x157c003800b19ae)) (q (w 0x22e456c8099012e 0x74c53d40238d2e 0x204338c00b07c3 0x1f0a34fc8f10b8a) (w 0x9240e1824f2006 0xaa40dd820b14f6 0x554400869f10d2 0x2b6444a85c50102)))) (q (q (q (w 0x23c4003800b19ae 0x25e41e1469f812e 0x70c17186cd8dda 0x1f0c46a80c7049a) (w 0x200406385290322 0x23f445c809702aa 0x14c43484e30b7e 0x82c7d183af02ae)) (q (w 0xb1415481bb0586 0x1a5c011869f00a6 0xa2c56c888111e2 0x8e003800b19ae) (w 0x3c34162c26b1dcd 0x8c14d8a2d07ce 0x1a5e5568f0c8a53 0x20fc3f181770771))) (q (q (w 0x18ec553850b15b2 0x5dc46a43b985fe 0x5de40085b302d6 0x23f456c89570771) (w 0xee451288fa8773 0x3c3434b83390d0e 0x113c2af829b10d2 0x2b643338b09053e)) (q (w 0x335c04b815502ee 0x14a444a80070016 0x199c6a080990046 0xee651680970046) (w 0x16cc0b583411129 0x199c20845299002 0xe3470d4687812e 0x117c07880511096))))) (q (q (q (q (w 0x100445c80f18892 0x235429485508d2f 0x14a628589790912 0x20043438697154e) (w 0xd4c2af8201015e 0x21a456c8097045e 0x1a7e1dc86670e56 0x1244311884b00a1)) (q (w 0x14a4248c3b90536 0x2b642af8401154e 0x2b64200855f01e2 0x22e443488010e56) (w 0x154446a40f18d0e 0x142c0a78157071a 0x1424282809308be 0x3c43338979012e))) (q (q (w 0x5543408dca8a53 0x2a9c56c80070d3e 0x25c33380f11a0e 0x188c24887cc8c47) (w 0x10042af8d07154e 0x2c33380f10a52 0x8f2078cad9012e 0x104211ec00b053e)) (q (w 0x2b1214fc4f109de 0x199c1e88a7b0386 0x2f52277c505084a 0x386c2a944f189f2) (w 0xe3439e88d50ad6 0x10c44258697138a 0x100402884f110d2 0x23422f84650016)))) (q (q (q (w 0xa7c04981551002 0x23656c80970abe 0x21a414680c709dd 0x141433382bf1102) (w 0x2b64005829f011a 0x119445c80990892 0x24c04b81551002 0xea416b408d945a)) (q (w 0xe7444a83a70952 0x9242ef824f0bfe 0x55c19881f90b4a 0x17641e186548127) (w 0x26645c80b302ae 0x3ca40c18fbb11f9 0x1d5c37e80930132 0x26ac35289790de6))) (q (q (w 0x70c17186ed0dd2 0x2240488a7b0f86 0x5440aa80b3019a 0x25c04688f10016) (w 0x2b64440828d145a 0x2e40b188088113 0x8c16482a88127 0xbf4049402395b2)) (q (w 0x2b6444a87c30127 0x23f404488011102 0x26604b808d1e52 0x5843458d8301cd) (w 0x1ae43b387a10452 0x1bb44d58c530862 0x3ca44408ad91ca2 0x2e4054809d0132)))))))) (q (q (q (q (q (q (w 0xb64011809b0f86 0x2244008097011a 0x38bc0998d66813b 0x23ec6758f0d04d6) (w 0x1f0c04e82f70602 0x23404b809b014e 0x28b404c82d90046 0xe4c7ad82148047)) (q (w 0x3741fb8af91b56 0x157c00580070046 0xb6456c8097011a 0x34742f640238112) (w 0x2b6404480230f86 0x8c33888688047 0xee41a04023945a 0x38c44a80898c4a))) (q (q (w 0x16cc0bb8f290a5a 0x2b6404b81571d9a 0x8c0468aa70cce 0x14b407180888133) (w 0x199c56c80971e52 0x2260468023154e 0xf9c1dc82c509a1 0x10b42a4409d8046)) (q (w 0x2a9c0448b0900a2 0x25c04e89e9011a 0x23ea099c0230cce 0x1f0c06e8e391892) (w 0x1dfc37c88fa82ef 0x2b642af80f1144a 0x234553850b047a 0x3c344f488fd06aa)))) (q (q (q (w 0x25c04e834f06da 0x8a6011866707ce 0x26c114831502ed 0x4cc291849311aa) (w 0xd3c4f4835511fa 0x2b6404487e3013a 0x234333823d154e 0x36aa044c023012e)) (q (w 0x1c0c0788af9042a 0x157c00580070736 0x199c584823d15b2 0x26404680970046) (w 0xd547f68089112a 0x199c11e8869069e 0x22444a8023012e 0x2a9c56c855f0922))) (q (q (w 0x23401186671612 0x342011ca2d012e 0x1dea044ccc7131e 0x74c5b0408d888e) (w 0x22e42538b20812f 0x12f42d686088133 0x7fc33a82b7098e 0x27143bc82df0942)) (q (w 0x367c37e86ff1356 0x146477582fd162a 0x62c3f188fd112a 0x26446a81850e12) (w 0xf6c0ab88b90c2a 0x23c45218ecd07a2 0x1f0c01188c70016 0x4317809710d2))))) (q (q (q (q (w 0x24ec7a3854e813b 0x5ec63787a081e3 0x27604e8a2c8267 0x1792099c1330f85) (w 0x8c46381550166 0x4cc45c81010f86 0x3b32099c09d0202 0x4ce09988d5030a)) (q (w 0x5de57d808f129d 0x141c059811302a9 0x360c49d8f470e52 0x22e4226817711aa) (w 0x4cc01188c7013a 0x14c0cd885482ef 0x360c28381970226 0x231c45c844d11aa))) (q (q (w 0x1f0c3d0816d0046 0xb9c51642298fc6 0xa7e17e808c847b 0x142c39584f30ab5) (w 0x1134728830d0dda 0x13a42858f828553 0x1bdc39587350f5a 0xebc47d83551566)) (q (w 0x62c15482f70602 0x5b4079829f112a 0xaa622688690f42 0x24405782011da5) (w 0x2204516822f02aa 0x1f0c70386150552 0x1f8c01188c71172 0x27409981770452)))) (q (q (q (w 0xb6405e82a88123 0x21a415f8a2c8553 0x2547c288810552 0x5dc1148091011e) (w 0x1c45c81330fc6 0x2743e18023118e 0x24406684068123 0x25615088f08123)) (q (w 0x23f204ec2fd02dd 0x3c204ac709012a 0xe7a066c8d51b06 0x26ec36186fd046a) (w 0x231c440890918c6 0x3c63e182fd0aae 0x12a4354842111f5 0x290c35a81c30aee))) (q (q (w 0x25fc099c8b914f6 0x318c44a86c70cf2 0x28b4463800b01e2 0x1f0c011847f1102) (w 0x1e82078c0911002 0x4ca0b7c161086a 0x25fc516800b0cf2 0x1f0c0b78c630d8e)) (q (w 0x8c463847f1102 0x3782099c0911002 0xbf448989bb049e 0x5bc0788133112a) (w 0x242451687c30aae 0x8c048880108fe 0x330c2d78a2c81e3 0x2c213838d0152)))))) (q (q (q (q (w 0x10d427d80f110d2 0x3c3416785f881e3 0x22e40f68adf08ce 0x2cc05d82f105ea) (w 0xa8c02980911002 0x22e2099c7c30c66 0xd7417580bb163a 0x15720b7c0911002)) (q (w 0x24240b788fd0a7a 0xc5c4418f0d1102 0x24440080230622 0x64444a87c302ae) (w 0x3ec20bbc2f701e2 0x2f34344890906aa 0x1f0c32e853d0c1a 0x3c2a114c191112a))) (q (q (w 0x1a4211ac8811212 0x23f411a82a9869a 0x189c0bb88690452 0x1f0c04888010046) (w 0x5de0788191112a 0xd3417381330f11 0x23f2099c0911002 0x24240b7c16f1342)) (q (w 0x5dc19081331102 0x244400802305ee 0x64444a87c302ae 0x4ce078818f0f42) (w 0x1f0c47d830b02dd 0x24440089091102 0xd7426c416f8046 0x390c040417786aa)))) (q (w 0x5bc0bb82550453 0x200401188811212 0x64444a81570122 0x4cc078818f0f42) (w 0x99c8830546 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,1085468677548400754),(4,15975668589031089176608),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,1728663),(10,239478555724302879372056982676053456799775627191435274),(12,139102583791803),(15,14362787926),(16,12619041168280206852168),(17,131956093378672),(18,7626810007714493832351594782195768),(21,1843415),(22,170161290305775542067145802478552782938129),(23,529901812135089096124200550547),(24,623987670500229227685098479648),(25,6494010606653822566534),(26,567608602161276513951392656056229189337105),(31,19109802615014329022975860717146882080),(40,14228750536),(41,1581239),(42,1012672734756945604285275889698),(43,139104395567159),(44,66497856833785376934101131),(45,76473413541193956875018385),(47,14362001441),(48,596748156035889490339682189451),(51,139103053766856),(53,163421989087055435124835434502),(54,123709622509772),(55,131956428505135),(56,1116995523670524024),(58,58337164811516112069075084),(60,708186330525489717430808944659),(62,5030592236878516348427212140724256),(63,118210050777247),(64,1425454),(65,71946777714159531832689697108019986472),(66,2028471242300489109506482273075206),(67,126035128862779262621941786),(68,29318849468124207614500886),(70,284745856257174233466464870422),(72,131952066846832),(73,37783174906860529969782809),(74,7708172398804352034625892760641565),(75,9076622339214847139954),(76,72543444887797787447787542),(78,11806208973589176360985),(79,15385102504420222361626),(80,503638508511097502809284319162434658304034),(81,9150693078024834318534),(85,626470504780324192504849481843),(86,66498779238556251163148428),(87,7896048731246677614638),(90,846816881224440323224990384150),(91,103372308143959300899389462),(95,1121531562716274869),(97,11843327642267988451354),(102,106394327572168925619912816),(103,120410953146515),(104,11584848044704326213661),(107,8855405529915917942896),(109,27506087995559712257204246),(110,117659959279767),(111,6863008547320903336095),(112,1769687),(113,9224214309501433757843),(114,6715331001493094449206),(120,72543850932373181688594544),(127,1825580289944514897476308764278790),(144,1080987070703943824),(148,9298127392634360291392),(149,8892339555959890501728),(150,105562780213279),(151,100613031985198),(152,9187586566721337958575),(153,72543851035955973118115952),(154,299610809352780439751368302624),(156,8117481711128026448011),(157,66498041368780108440174737),(158,11678122000),(160,123155906789409),(166,14564360390),(179,105563720646689),(186,16711868620),(191,1810647),(195,136904298930380),(203,39881383673095563170409568009250856992),(207,262473513392659557448776220682),(208,282280554095039643588122443794),(209,132503030833198),(210,91819019944070),(211,8264929570068720001055),(212,842273747645841542),(213,124804368777350),(214,135253219131507),(215,74962477695179439113060486),(216,95117554827398),(217,99515601338502),(220,36574175444400187866800160),(222,1974484),(223,11408883751),(224,1112489175263993910),(226,4464548950738848653329),(227,1324083581899038726),(228,95667175546895),(230,8265006136765312401441),(231,16846184635),(232,16174973132),(235,16711606407),(236,16711901298),(238,1121499123901980838),(240,7084373970457988309056),(241,4612122915974116999197),(242,7870367244415686452791706793541649),(244,12765583798203610259485),(245,75264709154592198961316014),(249,13873000950870357991480),(250,67707778867653077879570528),(254,138554639917225),(255,12618117929805699014681),(259,16846266539),(260,95669055742090),(261,102266125508746),(263,11806208974138261200928),(265,12281446446),(266,136903762043084),(267,76171514199743421360849076),(268,36573843362474465589395478),(269,123158255755360),(271,788225053284245638),(273,8265010643114658218017),(275,9335183041708808675494),(276,101167352135726),(277,9298280541960933941423),(278,71636972226331059042861204),(280,1139543211574140983),(282,4868318102953192130084776423186457),(285,36574286156377732552253472),(286,131953946189936),(289,16644964472),(290,1116978477548183583),(291,1072108970797933207916078432278),(298,19647258389713345988214801),(299,1080957378721488945),(300,9335137963375833579550),(302,123709622509592),(305,2271877479334687806636249575604240),(307,6899870500373311791134),(308,623996741465770990965812428856),(311,626472924587557009098223911094),(315,869295894763380881),(316,123158187483167),(317,64986847074673984699244608),(318,22655795667755685370933429531407807846659712565270),(319,1139548710608674871),(321,1843247),(322,702640713820807199),(323,7896161342677503328395),(327,1338782651207984607975840436797446),(328,869298093987979421),(329,11289920815357093109778),(330,1139531116610953331),(331,9076626847213997572243),(332,9298276038363923882159),(334,5030592233853249869933799001997332),(335,284745856257169717222252421142),(336,940939013525403961419945697309),(337,100617327632498),(338,6936818041062712983666),(339,26296534919090934823247901),(340,16510312562),(341,819754100241612915),(342,76473265944722270825103475),(343,131953476337832),(344,14362820694),(345,309521584070535900715876286496),(346,1121502422638174368),(349,4612122915974116933661),(350,114859759342597481028821024),(352,76473782584190413452181704),(365,7084387490052225187904),(370,1116998273120755879),(372,119860459257994),(373,19647258430245742634549270),(374,9335174032859279827128),(375,1810649),(377,74357534931311790071791766),(386,8855279414832968810608),(388,11806461178465904492561),(391,1080925487582421023),(393,9150666048727602815144),(399,4543799557759496850596632258363447),(401,87421711728779),(402,136351858475181),(403,74962477478983017499279494),(405,16711950551),(406,9150422796064212107291),(407,7890565457472423925014783756255249),(416,986394433817034909),(417,101167352111155),(418,925720),(419,130304208887976),(422,16845856882),(431,309521583664748077784295014425),(432,8265109706363072757856),(434,123617277192009961460531234),(435,123158187483160),(437,53174069194956868903872586283430969366),(445,123158188490785),(450,1932110767105695776),(452,1843224),(453,312071160099040055815785258366232608255925964108963857),(454,1843412),(455,9298023808194401697969),(459,9335065929973333475361),(460,767579045237236939775961128998),(464,34760196392146838866886678),(466,16711639154),(469,75263897281646633958195230),(474,9298127374490807648380),(475,76473782453554135669293171),(477,27505276271257128777539606),(478,50475051293364720217825302),(479,626472622134502461034737270899),(480,14794739153262386675778),(481,1585320400987095065),(483,14631157850),(484,16711950553),(485,11806461178467179749408),(486,1135012671697158205),(487,135254359924871),(489,179225227747334),(490,9076811512392449179795),(491,98967590600871),(492,8080646800016024371314),(494,559613883976872751732485529655),(496,102266863739018),(499,106115422871725),(501,8265123215508995792923),(503,74961296671137834283032591),(504,128105185665196),(506,9334894774494520754291),(510,12765628834200420605963),(511,2332739577330310856679650824142879),(513,139103053611165),(515,1761430),(517,170980568399904),(519,86867257516055),(520,137453651968154),(521,1679558),(522,98968060395688),(523,981904030141407347),(524,326708295050078089514039919502504076435488),(526,66497746189357978435690640),(527,9335151511560124850348),(528,1121523863517569138),(533,119860056170634),(536,1736849),(542,37783396492984790827851801),(543,995415378779332723),(545,86444025922149901821804566),(549,14698602610),(551,8855504620655008465011),(552,1121528813467312242),(553,117570471193471488694116358),(554,846853145309220564801958363154),(555,1139531116342493384),(556,118211795902578),(557,1072109273214080734491128037431),(558,120410819158130),(560,117112149532786),(561,120410953375858),(564,120410684416114),(565,981902380739747955),(566,1139531116342476954),(567,15101231249),(568,75264672184532411711291506),(569,981902380672106611),(570,123151812403233),(571,609136625290950879959669481559),(572,139104932995288),(573,3549661868815204458824508392079386),(574,1022573837773095336522956595222),(575,1532018),(578,14698340466),(580,15101305051),(582,626473226782046360417191854195),(588,136905305407657),(590,121510599155912),(594,810744701695393960),(597,7121294495597609738408),(598,9113705002735938805914),(599,968370688653254790),(600,104576695600647841765367834),(601,102815948218414),(602,16913399932),(603,86447051503473952019415152),(605,123314123386405015691821122),(612,3772978834236021518457662347804704),(614,4543799551108154024646519560601626),(618,1121516168412733555),(619,9335174027362191548629),(622,1117016417008984224),(623,14564114486),(624,67706930105748257946779681),(630,160949132097927575430135726094),(634,963881932902621323),(635,1139516821147476125),(637,15101304989),(643,4868238865723254535751849076211744),(646,117269494288334069109948482),(650,986393883255758912),(653,15168102535),(656,168796671290074395025922142542957067337753),(661,9298276029016866521177),(663,537320987417808517285672173590),(664,98967590625448),(666,1130540411842420905),(667,981863889644036127),(669,123709890822301),(671,14564384980),(672,1013430327245988043),(673,39881383663163327694845489117760061462),(674,1135030266232520860),(675,7932820615057198161944),(678,1085473624679514269),(683,123698749366295),(684,1080983220869406864),(687,1859699),(688,6936818041063652671602),(691,123159664476249),(694,29319698144469982288011286),(695,123709890977992),(696,837756398619541537),(708,594266228228793806206156455958),(710,1139534415212937376),(711,1116998823077904544),(712,1187864),(714,74355800923858062089019507),(715,139104932995265),(716,1117024664621220008),(717,9335178524913632428186),(719,299616551602849651702133833759),(720,76473782548150619974631605),(725,623994323614014674715026128928),(728,4422025862299828705672540457263126),(729,1080950782457413665),(732,10670530583),(733,9298280541963148509358),(734,554662123266328911722218397792),(735,139105067204698),(741,37783101264017565484982304),(742,36574175444400737622622240),(743,299616249482075199291347124249),(744,9261351022819687129254),(748,8855301948774091194429),(750,9150693078024834457815),(752,1139544860841803964),(754,34760196392146285420027926),(755,8265109704713401802776),(756,963872581348958266),(757,98967791960232),(759,8855234388731628486720),(760,138003944464498),(761,9187347845152077373612),(762,98967926169768),(763,139104932864160),(764,9224480056517621858418),(765,9076897086833086054514),(766,1085466478256726191),(769,123709554950301),(773,9298280541960933908654),(775,136905641074802),(776,1121528810648805490),(777,1135044011470069875),(778,1080963973643952151),(779,134704470073458),(780,1108009767576977582),(784,1135043461982355571),(787,16712130674),(791,2023538),(792,16577650802),(793,16577388658),(800,16712081623),(803,96768767647783),(804,29319808829438023770046493),(805,9187586566718921998504),(806,27808651527870649867649046),(807,139104933028081),(808,12214255649),(809,75264709114048804917002408),(813,102266326564999),(814,16980598898),(817,16846119026),(818,792357794553666578273781809182),(820,1135045109437907059),(822,4868253730072292988437552492134425),(825,3914940843157395123115444261830678),(827,8301998709604642668567),(828,123709488111773),(829,11745435793),(830,576930535424586147048366473271),(831,7121294495597542572193),(833,16980385906),(834,986403780538114187),(837,136904298733725),(841,14351864145614343323654),(842,1013431426891849943),(844,14315123789751604543522),(845,2312442300355490579888528234397714),(846,14942159955973048975366),(848,15089887040847405711394),(849,56523739139064219654430750),(850,3514655),(851,3547451),(852,11437526309087280939033),(853,986391685037899935),(854,87421711687819),(855,100616052662407),(858,869291496851112093),(859,6494010598407149764641),(860,3514649),(861,3547417),(862,11812519982),(863,136904768766118),(864,118759470907415),(865,3383583),(868,9150593972441799458873),(869,3547423),(870,1400672816264904729),(871,33853797089752859659304994),(872,1121528811319853227),(874,1139527816330846322),(875,76171514199767610885062830),(876,914332990683046054),(878,616566981956874076480680198176),(880,8855301943827363070093),(881,3186995),(883,2892087),(885,26296202859679909463449614),(887,3547447),(888,3383611),(889,3416379),(892,14020088512500852293692),(898,3547457),(899,9298244505467333542065),(900,2072690),(901,16980123835),(903,711649014735487006),(904,874021033058849703535061688342),(906,1080944184179867760),(907,132504104591456),(909,1008911880251637793),(911,26106216547),(912,136351656190009),(914,1860035030454681622),(916,284755528881373903497283764246),(917,3514711),(919,3383643),(921,299616249518986732075724759071),(924,127558516924591),(925,1116972981198831736),(929,13023964301730452537376),(930,80273610948714),(932,26296350451642499535708185),(935,135255500832903),(937,8892339546062943690908),(938,3383667),(939,3416435),(940,9150449853955188408377),(944,1585333595798167584),(945,9187523508077935861934),(946,76472675644423707869921395),(949,108862389870731),(953,16510574706),(955,309520072913274905323253260317),(956,3416445),(958,79167991570447),(960,9150593986729276547159),(961,37783396492994137683591200),(962,284753715308082447079826571286),(974,810742502202146832),(977,2920951736641185593540425841631257),(998,9224214307853307166858),(1004,337597330710339236539262759284722513477661),(1010,708174246064059604523786567767),(1013,4464634531228745654297),(1014,11678236702),(1028,309519768837001462063827255318),(1029,1085495066498539680),(1031,819735405792378934),(1033,837749804301860922),(1034,864771402066083904),(1035,29319808829440772280672285),(1039,309521584070549423609117614102),(1041,1008886590141939808),(1044,1843374),(1046,1139548161054736604),(1047,94905288935630121780789279),(1048,9335178535360402260172),(1054,136905573720233),(1057,1017915782649421939),(1059,284753715345052483775252078606),(1060,1103499570611110003),(1061,16711958729),(1062,12618090910408166268950),(1063,1396207697464320022),(1064,833266548525621398),(1065,12618090910408166268998),(1077,76171514222283411542409331),(1089,12550856818),(1096,76171588022775453735837867),(1108,76473782579684614801621107),(1113,623997648787388079427984654507),(1118,1121528812863660146),(1131,14631354539),(1138,828762947421626482),(1139,11806749408842458857489),(1145,837770146676269171),(1148,2048114),(1151,6369285755798545470503273898672187),(1154,1654985),(1155,309512515282083774287235506198),(1156,8855419042361449373723),(1158,1117024664016519257),(1159,10551947470165694996502),(1160,3579064702804748009504),(1162,3449209),(1164,8117553800061904306330),(1166,74355800919345115539062899),(1167,453134114898949621847144275996),(1168,4464634536726706454560),(1170,10588994101595125514272),(1172,8855148809891133005857),(1173,13872496536165005320217),(1174,136354475982937),(1175,8681480432176133911903036615426074),(1177,58278478815287),(1178,66527567552569),(1180,136354474958935),(1181,8855419025868775497821),(1182,86441553801713007995387935),(1183,708131022280062442320593084447),(1184,10671538209),(1185,1585320401054146577),(1186,37782289463144991374442527),(1189,16107651130),(1190,136355549732979),(1192,76473782579687361432887411),(1193,118209782210714),(1194,11437526296992653131814),(1195,9298239943588489093232),(1198,135254360268950),(1199,7121280982050149761170),(1201,2629947),(1202,123708011438230),(1204,1135044011469701291),(1205,299616249703454172813558284317),(1207,19647258394216945615552526),(1208,309521584070576447957808676896),(1209,1139513522008596634),(1210,2048215),(1211,136905372663992),(1212,3514721),(1215,3449143),(1220,707150362641645626),(1222,12802558334100885135386),(1223,2580767),(1224,3579082717203458818077),(1226,6862904954082770862138),(1227,1121502422705283248),(1231,9335169500119573987485),(1232,16980041842),(1233,9224385467181820387443),(1237,3383607),(1240,2629943),(1241,19647073926779507122053142),(1242,68010194907120753219731610),(1244,2810167),(1247,3449175),(1248,1292580927314640918),(1249,26599578080260235488083990),(1250,3383639),(1253,1292563332980850710),(1254,96768768712843),(1255,869290946961080477),(1256,74960522106096258303525032),(1257,12987052816778924843040),(1259,9150593984536427307062),(1262,14315123807345938333762),(1264,1425553),(1265,13651153631026661179442),(1266,132506319249577),(1267,16980558011),(1269,74356723270068946821365875),(1271,1085473625686343855),(1272,1425432),(1274,50478224155869445255217178),(1275,16980558043),(1277,3416411),(1279,41875225666765077449196669880588877850),(1280,138553565610096),(1281,9298028305192797995054),(1283,135805861175471),(1285,1108013066850001065),(1286,16107421726),(1289,12282355882),(1291,1134992872366907451),(1293,9261130318940826394688),(1295,8265123215508995563547),(1296,102816149790859),(1297,972895731307700371),(1298,136904365695145),(1301,1080987070435475600),(1302,1966254),(1303,1425521),(1304,986405978688807027),(1305,15033172015),(1306,15033811040),(1307,1135030266030686301),(1308,131956429463696),(1309,990912328974811250),(1310,94905289007702009469853725),(1311,11806208971939372072977),(1313,14631354506),(1315,37783211994006760236449824),(1316,37783211921949166198521888),(1317,309520072027714081350872203293),(1319,41377211416037469320923458104017076246),(1320,9298010295746184970396),(1322,453138950417373309717425946650),(1327,13872496542762679066649),(1328,9298275992726473170974),(1330,1108009764892524713),(1333,1116998267818156087),(1334,7505115550092362133623752429551632),(1335,1107989424464371878),(1337,4464580488031405129753),(1338,972895727683526770),(1339,127558517088422),(1340,9298280541962477658227),(1341,102266326794378),(1342,136343804387383),(1345,74355800919351164530925683),(1349,94002247481121950937776160),(1350,11806461178466844147744),(1351,1589837195895308344),(1353,11744403495),(1355,9150449851754554531870),(1356,37781108803955435071840278),(1358,75564800543959236167942259),(1359,86871888756769),(1360,981904029939548275),(1361,9335174032858675609781),(1362,1139548157295632477),(1363,990912328639144083),(1364,14698463371),(1365,12685009069),(1366,11745444009),(1367,96218408771723),(1368,102266326794395),(1369,11585073225236054728730),(1370,1103481976277581939),(1371,837765748092911751),(1373,9187564040474582171816),(1375,1139544860908855483),(1378,26297162157928486757777430),(1379,9150693078024834457798),(1381,1761482),(1387,1080969475833340048),(1388,1794162),(1394,16510574779),(1397,106115020226720),(1401,391225626700386098492039684126),(1403,96723216019022085041291296),(1404,118761685336198),(1407,136904365760681),(1408,9187586568370605498539),(1409,75564763627946491797192819),(1411,3579078226246335963158),(1415,106114483200145),(1417,74355800923858063028699251),(1421,132502896591017),(1422,118209782112370),(1424,3579064714900315308054),(1425,136905574121656),(1426,8043618185727237677083),(1427,75565944363699989470396531),(1428,157786428866592),(1429,3579064684661128249358),(1430,10551803340134145040406),(1433,1008893188418838559),(1435,14430126230),(1436,16643981425),(1437,29319845736440270149648410),(1438,124259243778183),(1440,120407261962397),(1441,12654984380961251581974),(1442,12214255663),(1443,1085490666304422044),(1444,16926990841650492131721238),(1445,16926990841650492131713038),(1446,3579064684661128249366),(1447,26599578080272879938953242),(1448,284752808613717738307371589657),(1450,9224241334399343476850),(1451,226505905602592),(1453,10551929453568162258958),(1454,136905372688582),(1455,1116979574979878942),(1457,34758831188952051053969430),(1458,12215238710),(1459,1130540411842740422),(1460,60149926284050915914342432),(1461,2398328957001978265617),(1462,12482723887),(1464,10551929453568162258970),(1466,1121528811319918767),(1467,132504104591530),(1469,14429675667),(1472,1126003273486229651),(1473,135255098253447),(1474,136905574195416),(1475,96718677800160054364004384),(1478,9150449852303505703046),(1480,11437373169657520209951),(1483,117659959279639),(1486,990912328974688403),(1488,9224241334399142174874),(1492,4612122900030191558685),(1494,135246977228839),(1495,981886983818403975),(1496,10551947485558790660121),(1503,2048249),(1504,26296202859679909463449626),(1507,1139531116543705242),(1508,284744042757759830836367278102),(1509,8265123232005697019962),(1511,1000285777286429109445917474850),(1512,12618009843415447429145),(1513,4543710409148386094868209466605594),(1514,2048183),(1515,7626953570371634206016490371997718),(1516,10551929440373620023313),(1518,16174022703),(1522,65587804796810836253736992),(1523,135255097679911),(1524,34760233285634986286137366),(1528,132506319511753),(1530,11745443975),(1532,13652184952592550150194),(1536,132506319511729),(1537,16779255991),(1541,1819479540909793286),(1542,135255098466470),(1543,15168364710),(1544,824246153520504977),(1545,11409866798),(1547,3579082699059637731350),(1548,1860019635412680746),(1549,1117015867454546120),(1550,106113543676043),(1554,120409476554909),(1556,1441253589946695712),(1557,132502896615563),(1558,4612172460517417549853),(1561,1017931725500956806),(1565,11806479192865622130720),(1567,1139547610493149365),(1568,136346555850807),(1571,436896997308620825),(1572,16779256023),(1574,96718677547955175890878481),(1575,12765664863547799822362),(1576,117655865213017),(1577,120410952876179),(1578,309514329630174497402702397472),(1580,15100985398),(1581,106114751733806),(1582,616566981956874076480680189984),(1583,9150666048727602757678),(1585,86441553675610017862246425),(1586,235851754438688),(1591,87421711761553),(1593,15571108055),(1594,614471),(1595,1558296054712647751),(1599,106114617491601),(1602,123615100291544634567647238),(1603,11806479223652350337056),(1604,117269494144196338226946082),(1606,122407096840658888262115334),(1608,1126002723327918234),(1609,135804719145014),(1611,16107618358),(1612,12282363950),(1613,132504104591526),(1614,1116979573369020446),(1615,981871590654828571),(1616,29319808829438021958082586),(1618,1112517212877742250),(1620,1008926725940314145),(1622,132502896590993),(1624,13872514559911175979096),(1626,11585037204685372932122),(1627,132506788946086),(1628,96768768688297),(1629,132502896615594),(1630,14497276054),(1632,117659959222411),(1633,544755278406032920444406988938),(1634,711654512695975969),(1635,10551974491763392094230),(1637,9297870667657008095262),(1638,1126002722790916142),(1641,609134810942670958924904456214),(1643,98416425255046),(1644,16174669993),(1646,101167352111254),(1647,986403780874027162),(1648,96217066455174),(1652,136905372442797),(1654,121510666264714),(1658,16107913306),(1659,111829918476942290041921591),(1662,11437499272096421175334),(1664,1121520566459113619),(1666,135255501234342),(1671,1008893188419747873),(1674,1121531563320557734),(1676,87971601817739),(1679,12987070831177165439005),(1680,16107003928),(1681,16174661728),(1683,837701420219359255),(1686,56826413423925238221193362),(1688,810742502202261534),(1691,1135039612819210412),(1692,36574286124867380446691360),(1693,58035339135439730027274273),(1697,1135026963334570077),(1699,86446239585456102966550550),(1700,968361891486474387),(1702,309521584070576447957808644128),(1706,1135044011469701289),(1709,56826413423925238221193367),(1712,916113412467674390415538610231),(1713,106113543618705),(1714,135805256908966),(1716,36574286124867380379582496),(1717,11812593799),(1718,138004280074406),(1721,1121528810648805542),(1723,12282290222),(1724,1139547611097399465),(1725,101716638163113),(1726,12416573609),(1728,136905372827824),(1729,1080987070233444441),(1732,176478126538784),(1733,132501956968604),(1735,9335174027362191507637),(1736,10603585566),(1740,36574286205931623916429337),(1741,106115221553185),(1744,12987070831177367224352),(1745,34760011924705551143452694),(1746,136355549880488),(1747,986380138286637190),(1749,136355549823191),(1750,123152416579671),(1755,7121294485151041167390),(1759,15637799081),(1761,963870387023831186),(1762,1085473625619013777),(1763,968376736571383955),(1766,37781108803955435071840270),(1769,91819959640199),(1770,1126020313701392467),(1774,1139548710609158337),(1778,123155906691105),(1780,824246703410618515),(1784,96768768565387),(1785,11437373169657520111647),(1786,9150693078024834056358),(1787,124257096310953),(1790,12281847872),(1791,15033311328),(1795,100615985512595),(1803,8375691108107611865245),(1805,9150666047630171045977),(1809,9150593984536695742522),(1810,37222278495847171376844260680000602142),(1813,9150404784419448447030),(1817,2535585955985303265378411156332566),(1819,106390084357094681826557981),(1825,101167352135855),(1826,104576326557677776622018591),(1828,106114617524393),(1832,11437499272096421175318),(1833,1139513522210095258),(1835,98967590600728),(1837,98967590600810),(1839,1585320401054195729),(1841,1121528812729204912),(1842,16980304059),(1845,3039519),(1846,85771571437601),(1847,544755279439118145865691332752),(1850,124258102993071),(1852,10551803352778528759833),(1854,16643981359),(1856,123158188507169),(1857,11806208974138932191257),(1859,16107962464),(1861,1080925489058799639),(1863,106114617548960),(1864,869298093920878737),(1865,909827190421602438),(1868,309519770017737215563647942678),(1870,708167595791306957865349406752),(1871,123708011438234),(1872,8043483027159472398353),(1874,9150693078024834113702),(1876,102815008792721),(1878,12282314798),(1881,12885426223),(1882,12618009843414642122777),(1883,123158188392481),(1884,136905574195384),(1886,1396207697397170198),(1891,393702715667657787947958591520),(1893,12987642854850899402784),(1894,10738720915),(1896,1139540460647653546),(1899,1008911882129981473),(1900,12550856839),(1901,37782510941167465194053654),(1902,1085473625216540847),(1903,869290946021433483),(1905,12765583798204147130397),(1906,9076626847211648532614),(1908,9298023790046486437952),(1910,8855419025868774957083),(1914,100617059262603),(1915,11843201539279130247199),(1916,240186664156269352916145717279),(1920,9150666030035837517881),(1921,8264983604474263158880),(1922,113643491624268673533354039),(1926,1080962878159519856),(1927,1135039612819316912),(1928,1135026959979126877),(1930,1008911880251736097),(1931,76471457997153916479946886),(1934,10551803340134145040398),(1935,869262905857409130),(1938,284755528844466903997535723542),(1940,1139531116342124698),(1942,1080987068757049377),(1943,309519770017737215010201083926),(1944,1966127),(1946,9150566947541339070491),(1947,6936772995170834743441),(1948,284752505349182113926925770781),(1951,864779099855601697),(1952,309521584070576447957741568032),(1954,37222846517228019213326998165016182928),(1957,702628068296679452),(1958,9150693078024834195622),(1959,1085473625686122641),(1961,284753715345052498618726211606),(1962,16980074679),(1964,10469908508),(1966,864770300876505137),(1967,1013415480080449692),(1969,120407194779787),(1971,58277807513623),(1973,14430126103),(1974,135254360359112),(1975,85771571175457),(1976,118208238706823),(1977,284752505349182113926925770778),(1979,1080943082922844193),(1980,1116958681976791063),(1989,1080930438539059255),(1990,116562393989269),(1992,136352328237113),(1993,131954281111616),(1994,16107700288),(1996,131945757876279),(1997,8043748796172604792967),(1998,27808651527885493341773846),(2000,1008885488482263073),(2001,1425515),(2002,981871586695659553),(2003,105563720744993),(2004,10551947467966604615705),(2005,123158188081185),(2006,968380033428332691),(2007,609134810942670958924837101590),(2008,2398346975798534291481),(2010,67706967134359789363265632),(2012,1013427576855847046),(2014,1121502421832769696),(2015,8265010643115799986209),(2017,15168364583),(2018,14631493770),(2019,842269349062525062),(2022,53497365842395795596451862),(2023,11812552750),(2025,132504104607790),(2028,1400667868462891030),(2029,15827824379233628250182),(2030,15200680102428179562528),(2034,117658348609675),(2035,12765664862997775466522),(2036,1139540462862303419),(2040,864791189852258327),(2042,11437499272096353927190),(2043,127558516924462),(2044,792349332072929274772731658272),(2045,4543799551110257259723393423638559),(2047,1008911880117420065),(2049,2398324453952576544793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522864 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x323436d81c705c1 0x1b0c4d5814900ca 0x3a0c78686fd03b6 0x38c1aa83791f62) (w 0x1c084834d054a 0x55c01188c71056 0x1f0c17e8b6b0102 0x63c3d08191112a)) (q (w 0x3c409988690aae 0x5be00080911002 0x23f41aa86d50719 0x5bc48482351f62) (w 0x1f0c44a813310d2 0x200401180f10322 0x19a434840f18122 0x8c31c80f10267))) (q (q (w 0x24bc35287e482df 0x8c04888011212 0x14c44a888106ba 0x23ec2e787c282ef) (w 0x22e407881770c5a 0x244400890902de 0x5de3358023118e 0xc0c37e820f033d)) (q (w 0x1b0c02085a7060e 0xeec17580db0f86 0x11340bb80b3028a 0x3c4470816f1172) (w 0x24241ae89450cd6 0x225444080911002 0x8f401188c700a6 0x1c0848f168083)))) (q (q (q (w 0x12f4290416f8016 0x36c4df8409093e 0x1f9405d86c71f3a 0x200446388e1089a) (w 0x5de00087c31102 0x8c0bb802b1171 0x3c4091854b0122 0x10447e816f00a6)) (q (w 0x20040298895061e 0x1d5c67b40418122 0x180c213806c82df 0x3ac0548cc280db) (w 0x1b2c5ec8427071a 0x156c25c884d0e5a 0x1e8403688b909f6 0x3c401188c70016))) (q (q (w 0x24440085570f86 0x1b621a804110d2 0xdf47f4841b089d 0x24245e440a98a7a) (w 0x134c6d541779102 0x5dc4ba80e1039e 0x1f0c0c8889505fa 0x21a42ab806d02ae)) (q (w 0x24440080f10082 0x1aec00a420f8046 0x1cb403187050d96 0x56000884d108e) (w 0x277428b83fb1b45 0x194521869307a2 0x2f645ad80fb11e2 0x238441580770016))))) (q (q (q (q (w 0x2444008023118e 0x18a42c2423d8002 0x128c0e183d10abe 0x1b1c4bf89bf1be6) (w 0x113440f88fb047a 0xbf400a84c7097a 0x64444a818f0f42 0x21a42ab806d02ae)) (q (w 0x24440080f10082 0x20ac4708023118e 0x5610788b90f86 0x5dc00a80a911f9) (w 0x55c0c8889505fa 0x21a43e1855700da 0x200401180f10082 0x31d425140158122))) (q (q (w 0x27ec463844d1fce 0x51436389bf0d8a 0x200401180151dda 0x134c57c40418122) (w 0x5da036c00b000e 0x20040118e651f16 0x2a602088b90122 0x2a4036c06d11f5)) (q (w 0x23c2054c0411172 0x255c03640f18b3a 0x146427580f10cde 0x1f8c46380a911fa) (w 0x514362877913f6 0x200401180151dda 0x16cc02088b90122 0x20042ab8091002a)))) (q (q (q (w 0x34046d540418122 0x2f52036cdc70abe 0x1b401180a98cd2 0x1932036c04110d2) (w 0x22e422680f19d16 0x231c47e851900da 0x8c4008eed0fc6 0x21a402988951252)) (q (w 0x1b604880150082 0x225449480f11001 0x2002078c44d00a6 0x156a107c0911d16) (w 0x26fc42684b91ebe 0x142c10781450d8e 0x200477688c701e2 0x14c44a89290046))) (q (q (w 0x24400a804110d2 0x134c2af85dc81e3 0x21a407888b90c72 0x14e41ea420f8082) (w 0x22e431c800b01ae 0x1b4020886901e2 0x83c511846e80db 0x3c445c804110d2)) (q (w 0x654036855a81af 0x14c00a8091041e 0x1b606b804110d2 0x220206bc0c705d5) (w 0x1bcc47c8095069a 0x3ea4362877913f6 0x1f0c463805310d2 0x21a4154866c812b)))))) (q (q (q (q (q (w 0x342078c62f1dda 0x1bcc18383030342 0x1d2436282eb03f6 0x176445c84b70176) (w 0xb644418b1d1102 0x25444a88f101e2 0x238403b87c30b66 0x200400a8eed0fc6)) (q (w 0x5603680230122 0x22544348f0101ad 0x2560638b4c80db 0x2ee434889502d6) (w 0xf02068c0010d39 0x434940d78002 0xfe000803e81e3 0x114a0cac0011909))) (q (q (w 0x407f41a18002 0x7ee00084ba81ff 0xa3a035c00100d5 0x4197420f8002) (w 0x6000850c847b 0x362147c3710ac1 0xca415842a58016 0xafe0a18b328553)) (q (w 0x2d52162c6291a29 0x197c2cd42cf869a 0xbc631a8d0485cf 0x192a17ac05312bd) (w 0x1a3c0d643038c52 0xc1e0298676835b 0x782098c6290261 0x18a40f541e180a6)))) (q (q (q (w 0xc360dd841c83d7 0x25a18ac5970c15 0x14c19340978c66 0x2ae1b980aa862f) (w 0x3fea190c0531719 0x197c2464327857e 0xd3616c836a865f 0xdae0708aa1166d)) (q (w 0x4647b180130a11 0x10142084373880a 0x1e7c12a889286fb 0x32dc39c42558ffe) (w 0x3e8c43f439383a6 0xe9e242855f0726 0x154a1d4c3931f45 0x313438189790ace))) (q (q (w 0x10cc5658fa111a6 0xea447b80531126 0x157c1c98081086e 0x4f41d38405090a) (w 0x12142af8393086e 0xe9e1ed8aa8827b 0x12141d38a310279 0x3bd41d4ca2d027b)) (q (w 0x55c0298f3e8773 0x80c144824a8777 0x284c0e98ea515fe 0x2a0c14443c180a6) (w 0x1a3c1e043d580a6 0x12142af84050822 0xf061dc813d145a 0x92c059824f0a85))))) (q (q (q (q (w 0x4bc0e982b1123a 0x10441e8868f1596 0xea41178425086a 0xf341dc83bb0782) (w 0x121402984050016 0x74c4f543a9827a 0x1044342868f0026 0x43c2428405120a)) (q (w 0x4f609e8a2d0752 0x4f4333811f0821 0x2574033413d880a 0x142428286390026) (w 0x1214202800b164e 0x9521d4c13d0cbe 0x20c421b8fa71f46 0xdcc029868906aa))) (q (q (w 0xa5408780eb0102 0x197c27f8765090e 0x101424283a7027a 0x241403342558752) (w 0x19e09e840504aa 0x197c0338ef50821 0x1042033c405027a 0x1094347857b155e)) (q (w 0x24e44e1413d880a 0xdce7c8858884ab 0x2dc21d4c13d0d21 0x9521dcc0c71382) (w 0x270c3fd4255972e 0x1fec28f8a488777 0x1fcc40387cb14c2 0xeea12ac255152e)))) (q (q (q (w 0x389440243bb9642 0x31c5b143c1952e 0x9521fbc94b192e 0xf34202842507a2) (w 0x3ac1d3801f0cbe 0x4641d48fa70cc6 0x956033811f021e 0xeea1fbc3f71419)) (q (w 0x95409884b9172e 0x37c41fb842507a2 0x197c08783cd1f4e 0x198c024824d0386) (w 0x3ac08f81190752 0x101403383a7003e 0x3ac1e683f70866 0x197c08c811f021e))) (q (q (w 0x19c1d3801f0cc6 0x1241d4824d0386 0xa344e5814484ab 0xeee4a58a0d192e) (w 0xfde50680c7192d 0x9c454f8b970775 0x9340e1825504e6 0x4641d486631be2)) (q (w 0x3ac024810f023e 0xe32024c3a700ce 0x124482856f136a 0x1ad41c84255880a) (w 0xe461388e9115d6 0x54474782551bca 0x1044333865f02ae 0x14021d4c4050092))))))) (q (q (q (q (q (q (w 0x2c51c8121050e 0x1241d383bb880a 0x2642e0856687f7 0xfec76f8b971642) (w 0x101421283d10436 0xea403383a7003e 0x12dc5968f588133 0x252c506872d0d96)) (q (w 0x2e5c0c884490946 0x15bc74f82550a02 0x10941e889050132 0x101402484110cce) (w 0xea403383a7003e 0x9562bb8d368133 0x264139824b139a 0x124208865f084a))) (q (q (w 0x9541254099880a 0x19946f9885884ab 0xea638286ef073e 0x31c14689e31009) (w 0x128c4eb8e230a56 0x7c396875d0936 0x10247c883a88813 0x4c241815514f2)) (q (w 0x1840e186850892 0x93c2ea88b30afe 0x7c21283d104aa 0x199c32f813d00ce) (w 0xe9c0de86630abe 0x2642198ca9120a 0x10140248411086e 0x89402740619856)))) (q (q (q (w 0x2ab437042558406 0x2462027c255009e 0x150c2d543a985de 0x2e5c09b8fa7079a) (w 0xea45808657059a 0x10c4039861d02a2 0x164c1f88289086a 0x114120857f1d4a)) (q (w 0xf441278255009e 0x199c32f813d084a 0x157c03383a7003e 0x12420284110cc6) (w 0xdca027c0610132 0x1ab45cb84770ca6 0xa3460c4137803e 0xe6c4a58c970dfa))) (q (q (w 0xbdc32c872084ab 0x4dc1e685ab04aa 0x10d421883a90d6e 0x199c32f813d07a2) (w 0x70c03080990cc6 0x72c21280670aee 0x7e400283a70496 0x10440278249008a)) (q (w 0x252a04cc4050092 0x28340638ac5051a 0x11240098c9702aa 0x2641fd856f0a02) (w 0x184027824b0386 0x12420886670cc6 0x24141e883a7003e 0x1260338405084a))))) (q (q (q (q (w 0x2e1c47a404f9052 0x23dc433889310fe 0x5a40e48b5a80c3 0x28d443387ff0f3e) (w 0x29e420486cb1f46 0x7c1dd82870752 0x1240058449074e 0x10941e886670cbe)) (q (w 0x19c1be8663080a 0x7246e64099809e 0x21fc3ff87e1051a 0x4de7d188f710ce) (w 0x13c04c86851a1e 0x2414333865f0092 0x19c1be8663080a 0x13c7498f62809f))) (q (q (w 0x19c202800b000a 0x502027c04913c2 0x2660278119021e 0x26409ec435153d) (w 0x2660278119021e 0x13c08c80490fd9 0x11241dc8b6482d3 0x2414075804908ae)) (q (w 0x5a404c842507a2 0x19c2028acb003e 0x10dc09b4169809e 0x43c0248169145a) (w 0x2b6404c8119023e 0x140a027c067009e 0x202033c66308c6 0x74c6b9409994f6)))) (q (q (q (w 0x4de244855a821f 0xf320b4c2ff17ad 0x264212ac1170206 0x280444d88db146e) (w 0x17046f88a03049e 0x45c4438119045e 0xa1e47b81030fd2 0xf6198803d0665)) (q (w 0x5da061c0c30739 0x32d2199c2fd0172 0x36e36280db0de6 0xdce05984070561) (w 0x220414681771782 0xccc3e1437d9212 0x127c6ea854e8667 0x1bf438189c512f2))) (q (q (w 0x59420582de874f 0x59463243bb8172 0x143c2ed8b3a87e3 0x3c406b829301f6) (w 0x29435886b30dc6 0xfa400b807b0902 0xadc0b280e901ce 0x1aec3a38552802f)) (q (w 0x297c32282e1002e 0xeec1f8876f0dda 0x5e26581650172 0x338203dcaeb0949) (w 0x3b3468c80d79ba6 0x17ba074c1571cda 0x9c67040fb84ea 0x3b3476f80279ac6)))))) (q (q (q (q (q (w 0x5f40b881570faa 0x3b3468c802682e3 0x346475482da804f 0x3a40b880271d9a) (w 0x3eaa013c17d02ae 0x92c13880fb0b82 0x5440828ab081d3 0x9c0748e6d02ae)) (q (w 0x1ea013c54b02fa 0x9c40ea81cb043e 0x9c7408de518fe 0x2784013c54b02ae) (w 0x5ec0138fa30f3e 0x3e8c074c7c1004f 0x33840828ab681f7 0x3ec766815102a6))) (q (q (w 0x152c6f281571a32 0xe0c1bf879c81f7 0x3ee07d8e6c82e3 0xd9a0bdc4170135) (w 0x226a0bec54b004e 0xb8a10fc80702d6 0x2f9c32242938166 0x271437787670d52)) (q (w 0x3ebc1e884a10e5a 0xade18080bd0abe 0xadc00f83db1f5d 0x69216dc55f00a6) (w 0x2cc0248c0f18a6 0x7c2af8b3d05b6 0x2d22024c053056e 0x337216dc3010172)))) (q (q (q (w 0x2a4c19b436790a2 0xa3416d43bb92aa 0x2acc4b183ca87d3 0x2554323833687e3) (w 0x21c21fdc6ed0dee 0x3792204c88d01fa 0x70c178426d84da 0xc9413b441b85c2)) (q (w 0x9c2c8427780a6 0x39b2192c54b1bca 0x3ea20ec54b0bce 0x9c192841d0a8e) (w 0xe243de402782ae 0x10766a485bc864b 0x55c60e836102a5 0xa040374361804e))) (q (q (w 0x111c03a8032888f 0x544021821b0102 0x1f740b6879b1ee2 0x55c013832506c2) (w 0x1f740b6879b03ea 0xce013832506c2 0xca021c2c30829 0x35ec1d940338056)) (q (w 0x2a7a03ac17104d6 0x86c01984350cf2 0x2c3c7da4171804e 0xbc20fac02702ae) (w 0x7d46cd81f703da 0x10d403741f5886a 0x20401381f50502 0x5c4517402782e2))))) (q (q (q (q (w 0x1bc22285b280df 0x9e01980270282 0x9c54f86791bc9 0x3d643f140278066) (w 0x1be06989408067 0x3dbc3c9816d0fa9 0x50621a816681a7 0x9c740806f004e)) (q (w 0x504740406f80de 0x17d20b8c02702db 0x7c6125824d03e2 0xdea0fac21f11b5) (w 0x12e407041f7804e 0x7dc0ab841c843f 0x55c23a827a8503 0x7de14081f7004e))) (q (q (w 0x3ada13dc2f705b9 0xe220fbc02703ee 0xe22069c02701a6 0x9c40a801102f2) (w 0x34640ab8d4900de 0x460fb80d302ae 0x46008843503ed 0x5c2013c0410e29)) (q (w 0x32b404040118022 0x34e13a808080df 0x5c600283df0855 0x154a009c01302a5) (w 0xb8a0bcc51d03f6 0x1b0c4d58b5b0036 0x3842b341f7818e 0x9d625c854b03f7)))) (q (q (q (w 0xa0613988910491 0xeb417b86cd05bd 0x3a4124820b043a 0x1f0445b80bd009e) (w 0x1a44333887f051a 0x6b216ec05310ce 0x1d1c1e886ef1d7a 0x9c43cf89431642)) (q (w 0x199c43f828d05ba 0x2f413a80e90d22 0x14c43387c1116e 0x337a0d6c62903b2) (w 0x1d14200846516f6 0x18ac0278b8302ea 0x6b462486630abe 0x112c31a8048835b))) (q (q (w 0x1f040d688f504ea 0x1ffa16ec05310ce 0x3ac08a887f07d2 0x21fa1b0c503154e) (w 0x23dc55f86ef1ca2 0x2f4421e85ff0e5a 0x1f0405e83010fd6 0x1f821c4c05310ce)) (q (w 0x23dc3ff827d0a3e 0x2ac400c811b0222 0xd84075874503aa 0x152c1c484490a06) (w 0x2f4180804f01d2 0x1a3c2af82dd116e 0x6b447a8ad90092 0x14c43387c104ea)))))))) (q (q (q (q (q (q (q (w 0x153c3888d6884fb 0x3a456c827d0a16 0x6b447a830104ea 0x1f0416e88b7017a) (w 0x9220d6c05310ce 0x1ca421085d7068e 0x165c6aa8f110b16 0x6b446280e904e6)) (q (w 0x14c43387c1017a 0x13d4212427591ea 0x3ac147427d9486 0x2ec45b8887f0fc2) (w 0x126413e87ff18c6 0x1b2c4e28eb507a2 0x368401887470e7a 0x14c43380e90cd6))) (q (q (w 0x23d40d688c50f82 0x1972018c8b704ea 0xc447b86910bca 0x231407488f50c52) (w 0x1f0445b80bd035a 0x2c82018c05310ce 0x3f404a4275817a 0x9f43ff8817002e)) (q (w 0xc4180827507a2 0x231407488dd104e 0x219c3e088b7035a 0xf6c46b403180a6) (w 0x9f6139824904eb 0x123c521818d0271 0x2b2c0a68a2b0916 0x152c13e80e107b6)))) (q (q (q (w 0x2b2a09cc031035a 0x1fc43f81e907f2 0x1b2c3978fa90ffe 0x144c2a787470e7a) (w 0x219c07481390fc2 0x6b446287c100a6 0x12e40fd40318062 0x5d2018c54b0062)) (q (w 0x3a7209cc3db0826 0xf445ae82910d96 0xf0c59087e10e8e 0x16a423f887f185a) (w 0x157c38384371e1e 0xc542c586d71e3e 0x28b42e185970b76 0x18ec018808101d2))) (q (q (w 0x22dc05e854b0ace 0x14c43387c10272 0x15340fe8e5a82eb 0xc40c1899f145a) (w 0x3f45a6418d82ea 0x1ffc05c8017035b 0x3a446e8827031a 0x132c02988670602)) (q (w 0x1f843e0817511ea 0x2e42658b4c831b 0x396c13b844283d3 0x28b43b881fd0d96) (w 0xc404080e914be 0x1ffc05c817511ea 0x7ee3e0805310ce 0x1ac4052823f0539))))) (q (q (q (q (w 0x152c41380690342 0xc04018808101d2 0x219c05c817511ea 0x29607a87c100a6) (w 0x29213bc4cb1651 0x23dc0fd86070c0a 0x7a413b81490fc2 0x1ffc05c817511ea)) (q (w 0x3a43e0805310ce 0x2f1c7c6813a814b 0x2941c38f290a66 0x7a407582770886) (w 0x23d4018808101d2 0x63446287e102ea 0x14c43387ff0172 0x1e407f40a58f82))) (q (q (w 0xdc03486b90d4a 0xb6c16f8b4b0dda 0x29443f83410516 0x3a441387ff0172) (w 0x219c18080310102 0x5d447a84cb00a6 0x63446287e10f82 0x26ac72888f8806f)) (q (w 0x1a4728866280d3 0x309401b40699356 0xde3f0818d118a 0x3a403484cb16ad) (w 0x1f040ba88f50602 0x22da034c05310ce 0x9a4016858705e2 0x1c247a788f70f3e)))) (q (q (q (w 0xb8451685c30386 0x3a42a589ab1ca2 0x23d418080310102 0x14c43387c102ea) (w 0x23143f0803706fe 0x132c0748b5700d2 0xb63e0817511ea 0x23dc7888d4d059d)) (q (w 0x5c3ff84f7020a 0x3a446e8827118a 0x132c02988670602 0x1f843e0817511ea) (w 0x822034c87f006e 0x199c0888351009e 0xc4016887f00d2 0x1f8401b837f0376))) (q (q (w 0x41c7cd8744805b 0x60c0a78103020a 0x2e445b87ff1f5a 0x1f8401680b3017a) (w 0xb63e0805310ce 0x32f459b895d1835 0x5d42a580378c6a 0x1f0405e88b70166)) (q (w 0x2312034c05310ce 0x1e6016851315b2 0x160c45b83d103fd 0x19140e1858705e2) (w 0x1bbc4e2891505c2 0x1d1c39e87410c5e 0x132c18080790a9e 0x1f040ba88f500d2)))))) (q (q (q (q (q (w 0x1e6074805310ce 0x11f41708fc3116d 0x34e43a3873d0dde 0x1a426583010a9e) (w 0x219c3e0817511ea 0x1e42af80e900a6 0x4940938ab2814b 0x1ba435c86f301ce)) (q (w 0x28b2073ce510dda 0x645ce83b70156 0x23dc32f80e710fe 0x142c289851f118a) (w 0xb40348079014a 0x5d447a83010996 0x14c43387c10062 0xd541e5401981d2))) (q (q (w 0x17fc382802d8d12 0xc62a989210e8e 0x1a6074840b1ca1 0x1af203cc0e91b11) (w 0x29612781c3046e 0x2482055c0e90815 0x33f443f40e78c02 0x23dc0188661014a)) (q (w 0x142c05589210c02 0x1e431d82d915ee 0xc600c889301d2 0x223446682bb1181) (w 0xf9c04040798fb6 0x2ae1008080814b 0x358207fc21b1469 0x232a083c93d1cd6)))) (q (q (q (w 0xd741594111909a 0x223420485ce824b 0x16c44088016824f 0x86427280fd0aca) (w 0x11343948f250b9e 0x21dc3668e508277 0x213209dc13b10be 0x1d0c6d0414f9686)) (q (w 0x1fc40918016831b 0x215c408887b063e 0x215c0d687ee83d3 0x1fca0d6c30110be) (w 0x14c62c4127824e 0x144401f4127824e 0x26fc0b4849e83f7 0x221a0b4c91512fe))) (q (q (w 0x215a100c8771d32 0x234a10cc7ef1ea6 0x32ec040417582ea 0x71c06886da846f) (w 0x9a6077864c838f 0x2d44df81690221 0x130459c40b5937e 0x210c18941119c36)) (q (w 0x23a4000864c84ef 0x12fc063844d01fa 0xaa44eb87810982 0xa3e0dc88c68003) (w 0x3fd2071c10901c5 0x8c38a4291818e 0x2a5c2e68800853b 0x3d4a154c7f3100a))))) (q (q (q (q (w 0x24fc43f42bb818e 0xb3e46288671126 0xb6e1ae83f118b1 0x2e1a16ec1f119b9) (w 0x79216fc4c11b12 0xd9c16e42f181e2 0xd6c1f842dd83a6 0x240c1ae8ab28627)) (q (w 0x295218ac89910da 0xbdc1a1431f8166 0x1b143798907105e 0xd741f84341921e) (w 0x2c4c14b82ac8687 0xa5e0e986371c86 0x3f41ae831f0681 0xc7e2ab8b48855b))) (q (q (w 0xfa43da4341851a 0x5c3d9434790b2 0xd9e10f82b086c3 0x1d9c14b82f70c89) (w 0x214c3e989c50806 0x161c1588e2312d6 0x303c60683d10ba2 0x74c73a8bd50e72)) (q (w 0x221443f88791f46 0x2caa14bc55f0c6e 0x38425c838981fa 0x72621b81c8876f) (w 0xf6c73a8a35076e 0xe4e2af8392876f 0x23d426081c90711 0xac41c98a351f46)))) (q (q (q (w 0x7262af8297076e 0xac407e85cf0f81 0x3e8c015887f11ea 0x334a0e4c1c90726) (w 0xf6c25c82979a4e 0x215c442863501c2 0x21e4711856c876f 0x113421982b1018e)) (q (w 0x215c3ac83b70562 0xf0e2af81c910e2 0x12e446c8f791699 0x1ed463283fa87cf) (w 0xf9c1f484b90f7a 0x137c14684330c32 0x157c31a80e11802 0xa3406380da87e3))) (q (q (w 0x226443688f5127e 0x36e22680fd11b2 0x130414682ff17a5 0xd645e743f993ae) (w 0x3c406881e50612 0x1e3c3a380630e0a 0x3141c484370ec2 0x2184431880d0182)) (q (w 0x50c1fc82bb1ea6 0x130415d406381fa 0x18c42c888f01e3 0xfc4158843301b6) (w 0x36e0e483c301fa 0x202099c6370266 0x23dc0e4c945055a 0x36643d941e59126))))))) (q (q (q (q (q (q (w 0x18042af83b70562 0x221442b8759110e 0xdca184c13301b6 0x1bdc352890f127a) (w 0xc5607e886d062a 0xfa43e483430f69 0x2f021a1c0e109be 0xb6c437828d05fe)) (q (w 0x226a031c0fd00c6 0xac40318859020e 0xc2407e83150686 0x303a031c0db0266) (w 0x18c38440db834a 0x4ce46b8a12820f 0xb6e43f83db1f46 0x3682184c1d30011))) (q (q (w 0x10cc18ac8791c46 0xc17b83090e8e 0x21fc16d8fa3110e 0xb6e031810710e2) (w 0x2cdc0598b4d1465 0x12e407e81bd08b2 0x4cc040802b01c2 0xd0e16d806307b6)) (q (w 0x10cc481876111b5 0xbdc15683090e8e 0xac411780030426 0xab47d181e4855b) (w 0x18c08382db0686 0x12e40f18360855b 0x21e216dc81110f6 0x1d6416d83438866)))) (q (q (q (w 0x21c4442888710ae 0x2d3448388da85b7 0x11647c88b370166 0x3f407084b9037a) (w 0x3dac60b43618056 0x223c26685110892 0x226c07e80e10972 0x38416d83610866)) (q (w 0xb6e156810700c6 0x2e4478281e70d35 0x1bbc48a8369073e 0x4d407b86070e0a) (w 0x2546b487470e82 0x21e471183150a22 0x2214408887b0562 0x221c42b87590866))) (q (q (w 0xab4083806310e2 0x236c04a886e80c7 0x21c39f40f78a56 0x275c43085111b42) (w 0x1b220f3c86701fa 0x79c06389071db6 0x3de07e80f706ba 0x223c06384c11699)) (q (w 0x10cc07b88591132 0xb6c158806301fa 0xf1a031c2ad020e 0x3de38480630726) (w 0x2302083c3db0265 0x4ce21988cb0ec2 0xc243a381070562 0x3e8c054800305ee))))) (q (q (q (q (w 0x18c44680f7118a 0x31cc25c867c8153 0x4ca07bc0e1181e 0xac45c886ed12f2) (w 0x232c17f855f01ee 0x2a442f828d111a 0x4ce384806310ee 0x12e421985531181)) (q (w 0x10cc46041e781c2 0x79c15882df055b 0x23345c3870312f2 0x232c054885f0266) (w 0x18e0318877111a 0x18e03184370259 0x2a6031833310d1 0x388a02dc18f00b5))) (q (q (w 0x9da096c4b901c2 0x18c4a541338abe 0x4ce0998a2c83cf 0x12e426080e10561) (w 0x4ca16fc5cd05b7 0x2a6054813380c6 0x22143ac85cd10f1 0x1c7c0004309825a)) (q (w 0xac422682bb07fe 0x6436828d11b2 0x21b400083e701c1 0xc2407e85c30b82) (w 0x173218ac1330152 0x2cc5e4433386ce 0xd86070840709be 0xfe415d85cd10c1)))) (q (q (q (w 0xc5439083610562 0x50c054830901fa 0xbfc19940a98266 0x231c460885f0372) (w 0x4cc03180a91196 0xa347c8831e8153 0xc26442886d01fa 0xc2418ac2ff192d)) (q (w 0x3841a084de8613 0xac47b98c58863f 0x79c07e8309063e 0x33d4054813300c6) (w 0x4ce13c80a980c6 0x2a413cc1430281 0x37f41a340a98266 0x5ba099c8710812))) (q (q (w 0x24f45e086c50c7a 0x4ca0b7c2b10576 0x2a444c889502da 0x382054c0630286) (w 0x3f9453d41338bba 0x1c2425a430985ba 0x2a4031894b0392 0x3f120e4c06319ea)) (q (w 0x5c60b88407054a 0xa9643089d70b99 0x3841ed81711455 0x2ea18fc14302e3) (w 0x235418f82b11c36 0x79c07e81c900c6 0x1c842e68dfe8177 0x37fa18fc0e10972)))))) (q (q (q (q (q (w 0xc5415283338372 0x2ec59c831f0562 0x23f205dc1c900c6 0xac4036835d0d06) (w 0x72405480630056 0x1b605d81e701fa 0x1bf402d8f5d073d 0x1b0c01988f706aa)) (q (w 0xa9c2e0890705d6 0xc5464b80c7127a 0x1b459c802b0562 0x18c0f380fd0176) (w 0x3e540318cf50392 0x74c184405b80c6 0x58c1a2830e80db 0x18c7ca805b00c6))) (q (q (w 0x18e13b808080b7 0x13044b8813510dd 0x236c06388088153 0x58e06381688177) (w 0x72644289d310f1 0x284a0f3ce750101 0x33c0d242a78db2 0x33e28d804f181e)) (q (w 0x38426f82ff01ed 0x161c3c188868613 0x3e8c39c89f7061f 0x221443c887f025a) (w 0x3e8a18ac55f0c6e 0xc7e02788f507c2 0x18dc0e985951dc9 0x52406281a083a7)))) (q (q (q (w 0x51e6448239028e 0xbdc18581d313e1 0x5262af851b009e 0x1d820d0c04f07c1) (w 0xd5c0a3430b8e8e 0x1c14365839b073e 0x5240d080810616 0x157c06782b1062a)) (q (w 0xbdc0924147863e 0x27dc0e988ed0293 0x68631b88dd1f46 0x27dc0e98149106d) (w 0x6840a388271f46 0x146c31b804f0982 0x157c06782b1062a 0xf8451a4147863e))) (q (q (w 0x28b20a3c04f028e 0x2024481414984ee 0x2dec059846d1f22 0x2cf40d28c5308ca) (w 0x21b40278bf1181e 0x3ca422f81bc8343 0x2fd439d41d38216 0x13c118820b03a6)) (q (w 0x302c148427790da 0x3e44d581f701a2 0xa341ce80c30dfa 0x7de3a3855081a3) (w 0x96e12d84370f49 0x1b2c39e817903ed 0x1a64131823d0d86 0x23a42e3825b0d42))))) (q (q (q (q (w 0xbec48180c71066 0x3420fbc86d05f2 0xbec0fb80c301ea 0x240c1ae886d1066) (w 0x1f9c13b89031012 0x68415880c70112 0x21b42e28fa3051a 0x157c44288d911ea)) (q (w 0xa5a068c05b028e 0x2a920d0c63507b6 0xf2c0e4864306aa 0x91c38087410ee2) (w 0x68415880c702c6 0x157c32f82310416 0x5e20e4c12d009e 0x6841588df300aa))) (q (q (w 0x1c143778979073e 0x190c69c87710ede 0x72444386010566 0x4b442b87591f46) (w 0x21ec408887910fe 0x34402d81470abe 0x74c5fa880e80ab 0xd6c4a887d10416)) (q (w 0x5e632f804f06aa 0x31401c82f100d5 0x1a9c6638f1d066a 0x1d843a387050d96) (w 0x1dc0e987d101da 0x2034431804f101e 0x3e8c0bc865b05fe 0x1b2417f88670b8a)))) (q (q (q (w 0x15418482b1009e 0x16c2af80d1028e 0x130406380688073 0x1c0a03bc8d310ce) (w 0xac40bc839b070a 0x1d820bcc55f0612 0x5e40d0c1630e82 0x157c18482b10982)) (q (w 0x1bf4424802c82f3 0x26ac29981d31e52 0x2f4c5c887dd01d6 0x50c430828d1e72) (w 0x3e8a016c65f0612 0xe403b802d02f2 0x51c02a83090562 0xb62af80d100b6))) (q (q (w 0xe602d81470e41 0x130409281a110dd 0x5e405d886082f3 0xc24158802d0072) (w 0x51c2af80d100aa 0x170414e402d80b6 0x90c17f80770073 0x252c51682b10cb6)) (q (w 0x51c0168c971b56 0x3a0402d804f0abe 0x1714097402d8286 0x3e4407b40559126) (w 0x2d3203bc8591132 0x2ee06384c101da 0x226c3008f910b3d 0x130405d87d503a6))))))))) (q (q (q (q (q (q (q (q (w 0x196c40a80770562 0x15442c828d1f46 0x21c402d804f0abe 0xb444788931132) (w 0x224c7c981431d02 0xf4c22a402d805a 0xb456c805a80ab 0x12e40758b4c805b)) (q (w 0xb8203bc0b301c2 0x1a541ec40bb8dce 0x20b2068c5230a4a 0x197c2938433065e) (w 0x51e219802c825f 0x16c242855f0292 0x5e60a3894a8293 0x63c37e8f5d15ed))) (q (q (w 0x9c01989ab0b82 0xbfc32d8f391ca2 0x325c0638243145a 0x51c6d582b102f2) (w 0x16c027855f025e 0x28ea0c7c02d0292 0x63c38441a18a82 0x51c0a48c96831f)) (q (w 0x3c0417f8b388393 0x74c40484b483a7 0xac40e480c702f2 0x5242af81471b56) (w 0x16e02d8ad9031e 0x34607080d10341 0xbac4a580ed0065 0x51c7c94149879a)))) (q (q (q (w 0xb413c805b1126 0x26ac37883ba805b 0x20446b824c80b7 0x5e62d48a46828f) (w 0x63e17d825f073d 0x36020d0c73f0aa1 0xd7417b85ff02f2 0x21bc4bb8b850262)) (q (w 0x1704413417989be 0x77c0ce81c68393 0x156c220856e838f 0x86c04041938326) (w 0x3d40e382e283ef 0x36a0e3c28d1ca2 0x64c1f740db8356 0x133c7b641938972))) (q (q (w 0x14211ec62901c2 0x112422e802107c6 0x141428187190802 0x8633180eb032a) (w 0x1dc033848b0a7d 0x1462318b3701c2 0x2a3a03bc0b90649 0x27bc3b0858705ee)) (q (w 0x82c110821d0bae 0x325c7d182730492 0x275c10ec05310ce 0xac4027805310da) (w 0x24e42a942478a96 0x70c14886ed12f2 0x13c00c8fa314f6 0x91e15882470a96))))) (q (q (q (q (w 0x9360298c5910c1 0x170432d8c9b004d 0x70c0278c411f46 0x1b1c4bf829104b7) (w 0x9341468b5b0dd6 0x97e12380ff0562 0xcc05181910959 0x12841e8842d0866)) (q (w 0x70c14886ed0e56 0x2cb4075882914f6 0x934063804f16e2 0x3942131c0ff0abe) (w 0x1b1c4bf829104b6 0xac412680c704c6 0x1f9a12dc24701fe 0x1bb43528b2d1e96))) (q (q (w 0x64453d81c30522 0x12e40c981370102 0x13c07f825f04b6 0xac4123824d018e) (w 0xc3c2eb419395b2 0x92410582210462 0x14c42b804f0982 0x21fc7d1894b04e6)) (q (w 0x2b64158894b0686 0x36a0c9c193110a 0x86a06dc04f18a6 0x12e44bc802b0aa6) (w 0x32c4443422181c2 0x1bb4171828d110a 0x36c05982210ede 0x161c30c8b3d13ee)))) (q (q (q (w 0x157c6078c730386 0x38426f84b90c6a 0x3fa06dc0530326 0x64c06d80d100a2) (w 0x3465948b5a80a3 0x1ac37689791cbd 0x1ae07a80f9038e 0x6c00e8fd905c5)) (q (w 0x217c5cb8f528037 0x152c0a1805313ae 0x231c07888fa803b 0x2ca40358b7081b7) (w 0x34415d801b103a 0x200dc28d018e 0x170c00d87810982 0xac400e80db0b82))) (q (q (w 0x1444a6854b00a6 0x14c64b40019296 0x444492893c8037 0x762a58cf5096a) (w 0x1eec62383d11f5d 0x1ae0638f3501fa 0xac400d87090039 0x14c0b8800100a2)) (q (w 0x252c2a580510286 0x217c5cb82188003 0x152c0a1805313ae 0xc0409d401d8562) (w 0x3cd407e84c10f76 0x31c02982730ce6 0x36e7d1801881a3 0x144000801d01a2)))))) (q (q (q (q (q (w 0x4b41d040d18562 0x7406380d110ee 0x762a580510562 0xe04377827b0759) (w 0x9fc2a983d70e8e 0x7bc0e189750cd2 0x157c6398c01181e 0x14c07084df0972)) (q (w 0x137c0008051051a 0x346029801d01c2 0x2c1c3d98301002d 0x221443b80370166) (w 0x137c068887b1022 0x14c00e80e10972 0x51200bc54b00a2 0x36843a386cb0d82))) (q (q (w 0x217c592870910de 0x50c02984df13ae 0x7600b854b00a2 0x25403585730495) (w 0x1c2413980510532 0x400b862f01b6 0xac42a5801d1272 0x1ecc0d681e8802f)) (q (w 0x21dc42b812d018e 0x14c1588017110a 0x5e2a580510286 0x400b827d01b5) (w 0x348c516400180a2 0x49c3d840178002 0x21b443080e10562 0x76029839509be)))) (q (q (q (w 0x3f46d5828d02dd 0x33d42af894b0486 0x50c0288001003a 0x3f403b867280d7) (w 0x144000801d055a 0x5c03582730286 0x76000806b0686 0x2b1a035c00101fd)) (q (w 0x123c1e88e6f1c2e 0x9ac1c68555169e 0x1ad44e783910972 0x1c240c8860309ba) (w 0x5c1588053192e 0x1e7a03bc01d0c5e 0xe2c1508095886a 0x33d411781430066))) (q (q (w 0x3463bc89fb0de6 0x24f403b80db8d8a 0x1ac67a84b501fa 0x325c00b87090562) (w 0x1ae00e805300a2 0xcc12e80db1cf1 0x38410d84b50cf2 0x325c00b870900d6)) (q (w 0x7402980510002 0x400b87171296 0x5e0c886b48003 0x28b40ba865b0071) (w 0x2a6200ec04f0002 0xa3434580330aae 0x27dc4a58c97096a 0x43148053003a))))) (q (q (q (q (w 0x2a8c0e18226803b 0x9944bf8f0d05c6 0x5dc33986c705ee 0xa343e180b918c6) (w 0x19a407e8a250b82 0x157c0ba894b192e 0x28b45df862919ea 0xe60008053003a)) (q (w 0x1612028c2ed0719 0x9941e88aa307ae 0x19cc1dc84b905ee 0x31c22682bb1782) (w 0xa3451280fd0c52 0x33d42af8c970cd2 0x28b45df801d00a6 0x401c832b0562))) (q (q (w 0xa04348401d9296 0x18a4029855f0b76 0x400e80398b2e 0x1ae76d821a803b) (w 0x1b14035868b01a1 0x33d40a183f7127a 0x14c64b894b15b2 0x45168709096a)) (q (w 0x4e4158406b803a 0x396a035c00100d6 0x3e8c0ba81fd08a2 0x1de2c584210b2e) (w 0x7403b822b16e9 0x6000806b0b2e 0x4da00ec57110f1 0x9c46f2406b8792)))) (q (q (q (w 0x338203bc1570766 0x196c07485c10046 0x28b4000804f0436 0x12b415b87c08173) (w 0x5643e040d18216 0x1d1462880d10066 0x90c32d80270b82 0x1944008805f02ae)) (q (w 0x2e40278a2d00a6 0x55c05c806b0002 0x3e9446040b98002 0x2e444dc884c81a3) (w 0x34403b82f7125a 0x4402f80c70286 0x740298651051a 0x2e451680010286))) (q (q (w 0x69c1d184a481a3 0x1dc18d83191f7e 0x40a1839501a2 0x16940cf40d1945a) (w 0xec0ef82b90422 0x394455983371c8a 0x1bbc35389fb0296 0x1cb439385630d96)) (q (w 0x12e4297884d17d2 0xa34008805f018e 0x180a01dc0fd0ca2 0x1ccc12240db82ae) (w 0xec2ad80db0a16 0x1944008805f02ae 0x1eca078c22f00a6 0x14da07cc79102c2))))))) (q (q (q (q (q (q (w 0x10d407c80b901e2 0x3c600080d1145a 0x3f63cc868b1d41 0x3f401d80db153d) (w 0x34421a80f901e2 0x50c516822f0172 0x28d201dc00100a6 0x405ccfa301d2)) (q (w 0x161c01287e681a3 0x15c4058ce90706 0x3b40fc8e49094a 0x1dc43798ab30662) (w 0xd54728845b0dd2 0x1dc1d88aeb05ee 0x50c14680d104e6 0x14c32880c702ae))) (q (q (w 0xec000801100be 0x760008143003a 0x7600e84330075 0x3482012c0e911a5) (w 0x28b410d802502ca 0x2aac528403b8002 0x1dc38483b10d6a 0x50c01d80d104e6)) (q (w 0x7600e800102ae 0x56c01dc5c10f41 0x395a068c033050a 0x273c1bf807502c2) (w 0x1554186407582ae 0x1d41d7868b0b1e 0x34400b80db04d6 0x28b40008157086a)))) (q (q (q (w 0x600e8433003a 0x395a00bc01911a5 0xe5418d8319034e 0x20200cc14300ee) (w 0x70c354401d93de 0x3b3406b8ab080eb 0x32e4252407782a2 0x15c139820b15d6)) (q (w 0x400b8a0d1f46 0x3e8c00b40d1809e 0x34406dc07701af 0x1d1c71b40d1809e) (w 0x3dc22d87cb0562 0xbdc1aa8db7100a 0xecc1d8855f0072 0x3e8c0fe827315b2))) (q (q (w 0x1fec3f88017141a 0x36c0688001100e 0x13040fd40d1809e 0x201c04381a081d3) (w 0x327c3e580570a26 0x35f41aa8db71a62 0x9cc1d98aeb0762 0x1fc400b8a0d1f46)) (q (w 0x406887f90ff6 0x12c749815281a3 0x36c002800b02a2 0x1ea025c0d100a6) (w 0x1ee1398e8f19b2 0x34639f8363010d 0x12c00d807b01ad 0x12e03d8b648037))))) (q (q (q (q (w 0x1fea06bc2731ad5 0x8f206dc0010256 0x450640ed89aa 0x3e632d871481e3) (w 0x24346d581970561 0x3b420c82b081fb 0x24407c804f01fa 0x14c2af8a2d0b82)) (q (w 0x6c0788183002e 0x3442a740ed81fe 0x243401984b501e6 0x60c3848d4319ea) (w 0x1704506894b15b2 0x5c076801b0002 0x347c10f80cc81a3 0x12d41b180870e7e))) (q (q (w 0x24ec32e803301e6 0x764348818319ea 0x189c2e08a0d1296 0x3b400d800101a2) (w 0x2212066c0ff002e 0x202068c7b31256 0x161c6ee40ed8ea6 0x10bc53984030b42)) (q (w 0xf5c2af80f70562 0x92c38481c30396 0x1eac1808fa304e6 0x9643f88017070e) (w 0x2d1c06680570002 0x24b207ec0cd0036 0x9cc06f40ff843e 0x5c02980fd1f46)))) (q (q (q (w 0x2b6206fc0cd00ae 0x92c3fc85750092 0xa64180858706be 0x201c40282db0f56) (w 0x3e8c066827301be 0x2ea024c001002e 0x92c2078ecb0386 0x2dd456c82b105ee)) (q (w 0x9cc02480390c82 0x33406f80171f46 0x55414682928073 0x245427e8ad901a2) (w 0x1a4421288d70dde 0x281c2bb87470e82 0x24b414c85530b0e 0x1d4c25789690386))) (q (q (w 0x6c0c180df16ee 0x5c7d180d704e6 0x33406d80cd0072 0x23d40ff87c08073) (w 0x2ee13880808093 0x33674f8baf1f71 0x202068c1ab035d 0x8bc10440d783aa)) (q (w 0x37e102808081b7 0x20207ec1cb0101 0x99404041278482 0x4de10180808257) (w 0x20209dca210101 0x2ab404041439556 0x52e6528080828b 0x30ca0acca070101)))))) (q (q (q (q (q (w 0x35f40404161845e 0x5c66df808082df 0x2aea0bac4ab0101 0x3b740404177845e) (w 0x64e11785ba8323 0x1f320cbca250101 0x2cf4040419f845e 0x69e6b580808343)) (q (w 0x2020d6c5eb0101 0x70404041af8be6 0x71e58d80808383 0x2020e5cbf50101) (w 0x3a3c04041d59416 0x7a6133808083bf 0x2020f7c5150101 0x299404041fb8bfa))) (q (q (w 0x7ae11781ea8407 0x202102c22f0c31 0x19fc040420999b2 0x86611787628423) (w 0x202038c0710101 0x3f1c04040038006 0x87e23d80808437 0x202098c1310101)) (q (w 0xf7404042219706 0x8ae33d8080844f 0x202118c8910101 0x338404041298252) (w 0x1fe03f80808483 0x202122cab10101 0x1a8c04042478756 0x92e25780808493)))) (q (q (q (w 0x202004c0090101 0xf540404097812e 0x9661438080849b 0x202087c10f0101) (w 0x392404041f183e2 0x976136808084b7 0x2e203dc07b0101 0x2ddc04040b9845e)) (q (w 0x97e1538080845f 0x202131cc7f0101 0x1dc040426585ba 0x3e607c808080ef) (w 0x20200cc0190101 0x5e40404107820e 0x1b6036808082f3 0x20202dc05b0101))) (q (q (w 0x4402f40819f7a 0x2bac0ef83d680bf 0x8ae11580bb04c6 0x3ea131c7710c85) (w 0xe40fb81570456 0x219a01cc0390172 0x7a07dc03900a6 0x8ae25c84c301c2)) (q (w 0x109446b84050439 0x175c368857710da 0x1a447e9801f040e 0x8ac0e080ed045e) (w 0x137c64b85c501c2 0x6c3d8818310c2 0xe400087ef0ca2 0x1aa200dc0fb00a6))))) (q (q (q (q (w 0x3b60ff8039975a 0x3ee0a8825900ed 0x1dc2c68d190199 0x62c798812f084e) (w 0x336384801b01e2 0x70c67a83d10f09 0x1dac00f812f8166 0x36ac4b282450232)) (q (w 0x3cc42af815100ee 0x6c0c58053051a 0x17ea08cc0f11296 0xf5c2bc838d0c2e) (w 0x77c17a876b01fa 0x3b340098077048a 0x62c3178f3102a2 0x1ac33440138036))) (q (q (w 0x4c08c86290d22 0x6c078818b019a 0x4c219801a8027 0x1ae0298c970027) (w 0x43f7818b0095 0x14c009801b00d6 0x39442dc805a8003 0x6e31883ce8027)) (q (w 0x285c51b84b9043d 0x3ac080811514ea 0xed400d81550482 0x15a42b185de8037) (w 0x61c21d81668097 0x476b4053872e 0x6141e4860280b7 0x1f0c17e818c80d7)))) (q (q (q (w 0x474040cd9b06 0x1cbc63b84a281e3 0x223208ac73d138a 0x20ba08cc88f1c66) (w 0x4620c1c93d131e 0x202208cc7f3018e 0x2e420c5c2fd017a 0xe9a0efc39b1362)) (q (w 0x31c54c41ff81d6 0x7be0f787f2843b 0x20143fd84c10551 0x8ae14788ca843f) (w 0x2302117ccc10645 0xb6c03e422b8456 0x7c115844d0002 0x6e43f3407d85b2))) (q (q (w 0x113403e85070c92 0x1f616c801f0456 0x23643ee83eb0625 0x5f4447407d80fa) (w 0x6e64dc82e082fb 0x3172050c18f0141 0x3fc4797418f8a22 0x40a0422b8f6a)) (q (w 0x1f0404e87e08483 0x99e05e87c084b3 0xb02135c0011f29 0x8bc03e426d852a) (w 0xccc04880f9009e 0xb450682431296 0x157c6d5801f0002 0x6145a0407d85b2)))))))) (q (q (q (q (q (q (w 0xa7c0a7803319ea 0xbfc3e08c51017a 0xca138c2d9003e 0x185407c829f045e) (w 0x9c42e080410f86 0x36ac506801f00fa 0xb64000802d0486 0x1064a5826b0abe)) (q (w 0x1f62af884b0479 0xd643ab86fd0141 0x77c37489ab06ae 0x209c499828d1722) (w 0x18ec33585c111ba 0x252c020807d003e 0x28650682d904d6 0xaea11ec65f04d9))) (q (q (w 0x100c11e8cf51b06 0x28446a80890066 0x157c4258a0d07ee 0xa34020807d003e) (w 0x8f616c826b1296 0x53a136c0f31319 0x1f042b382fd017a 0x3b8a138c2d9003e)) (q (w 0x401985d904da 0x24407c822f1296 0x113413885c111aa 0x18a411e86910b7e) (w 0x252c020807d003e 0x142048c2d904d6 0x9c027837d05ee 0x18a41108a0d0142)))) (q (q (q (w 0x9e04880410abe 0x81c1c6857709ad 0x93c12b86bd11ae 0xcc1ad80f30186) (w 0x1ac2df865f0312 0x24401386910bee 0x9ac4a580410c52 0x5ac0298e86804f)) (q (w 0x1060008a0d005a 0x914027812f0ed5 0x1040a8807702a6 0x55c02f894b051a) (w 0x3e2013c26b004e 0xd14020c04f0046 0x24c00f818319ea 0xb64506802d00fa))) (q (q (w 0x252c1468027096a 0xd12028c0011f2a 0xbf43e18ec705fa 0x9c25a80511d8e) (w 0x1464a580011f2a 0x14e01285c11e59 0x1ae000805f8282 0x54c07589f50489)) (q (w 0xd74146806b02a2 0x55c25a894b1f2a 0x3cc4000802700a2 0x1462648876804f) (w 0x1f6059884f0489 0x23e2048c0270e11 0x17040124093804e 0x2ce416f8dfe804b))))) (q (q (q (q (w 0x198c0c68cf48143 0x235447d809305b6 0x9ac0e980a111fa 0x2444a5802705b2) (w 0x1f40a840938002 0x14a03ec15702a6 0x24e04980a18002 0xbaa061c0910969)) (q (w 0x3e61ae8c3b03fe 0x3c4436185cb1fb9 0xd7416c8001059e 0xbf407c412f8b82) (w 0x4bc33185670f82 0x4e400f8091018e 0x24c13580c30b82 0x3e616c80271296))) (q (q (w 0xd7428f85cb1321 0x6047ae89b2825f 0x26403b80bd0386 0x4bc019822f0f82) (w 0x4e400f80f90ffe 0x252c16c80010b82 0x3e6061826b0126 0x4e402080cd19e9)) (q (w 0x24c4a580c301f2 0x2847988e8704d6 0x28622e838c8127 0x1de0c28d1900ed) (w 0x1f0402480390c89 0xe616c801f18a2 0x1704150804119e9 0x245403b80330072)))) (q (q (q (w 0x1bc44e2872f0ef2 0x1bf437f87011356 0x12d41218b870056 0xb431781d3141a) (w 0x252c01382d90002 0xae048826b0126 0x1c6439184c700a9 0x33d44e281950042)) (q (w 0x241c37e80f500ca 0xbf47418fb112de 0x7243e08f5d0f3e 0x8625a835d0b82) (w 0x198c07580a10a05 0x843e182351f62 0x10b400084350a76 0x7c1fb84b506ba))) (q (q (w 0xac50682d90656 0x252c049826b0122 0x3e640a44021804e 0xcac00f83f70042) (w 0x24c16c8001141a 0x86015809104d6 0x96437f80350129 0x1bfc04e403581e6)) (q (w 0xd42e080870f86 0x33d401980f30a32 0x12d43b9807706ba 0x244135894b0042) (w 0x24c01580270c4e 0x9e03580219e62 0x10d43cf81730fc1 0x8404985c100ee)))))) (q (q (q (w 0x3dda013c26b004e 0x24c1358027086a 0x552010cf310042 0x3fc40a74027848a) (w 0x22347c880f7003e 0x21c416c82db03de 0x157c000802d1132 0xae3848001111e)) (q (w 0xac01ac4330041 0xae00088930b8a 0x3f3a01cc227080d 0x26410581c31f9a) (w 0x8bc0278bca8083 0x5a43a080410a9e 0x1ecc01c801f017a 0xb6443c805b025a))) (q (q (w 0x157c015802100ae 0x401687f1110a 0xe62024c0210866 0x2a5c35e81c30816) (w 0x157c184801f05b6 0xb6402488050056 0x244202ac001005a 0x10dc38d8055049e)) (w 0x1fec54b880505b6 0xac000802d05b2 0x558042 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,1085468677547900974),(4,15975628001108501577760),(6,98967590600843),(7,98967590600851),(8,1761313),(9,562197980963429750360708189828344537563182),(10,131956496031856),(11,15033966698),(12,75263897281575707069374488),(13,2810198823741847308252290135356717856354320416),(14,1085473625686343726),(15,14362787926),(16,16107651127),(17,131956093378672),(18,15033311265),(19,837760800827555886),(21,1139547057649352759),(22,136352328269855),(23,529901812135089096124200550547),(24,299616250035522591037837475895),(25,16107405340),(26,15101018167),(27,136354475991190),(28,68312241624313810511126574),(29,131951059886096),(30,1414163272303001611),(31,2332739577028116335812482997436448),(32,3772954079363063970826313227509782),(33,101716839465128),(36,76473708513418611740041262),(37,203417369485362),(39,1794187),(40,36225235863973193558133676611251601440),(41,131956429291553),(42,626472621544197627529495240750),(43,139104395567159),(44,66497856833785376934101131),(45,123157785034785),(47,131954281529377),(48,792357796619728951528634794016),(49,74962256271178172065538094),(51,990912328974418034),(52,284758249148921950406141468694),(54,963872587120885806),(55,132502560841774),(56,1116995523334570030),(58,11437733493363985276953),(60,623989487689375270816709279792),(61,132504104468526),(62,93698613925032311761780769),(63,118210050646062),(64,1121502421430042670),(65,71946777714159531832689697108019986472),(66,2028471242300489109506482273075206),(68,29318849468124207614500886),(70,284745856257174233466464870422),(75,824246152849145902),(76,102265722585134),(79,15385102504420222361626),(81,9150693078024834318534),(82,106115422855214),(84,41874373565388964303945757211415248928),(85,102815948431406),(86,66498779238556251163148428),(87,7896048731246677614638),(90,69955653855569445169670854628402978838),(91,103372308143959300899389462),(92,15032770593),(93,106114751537198),(95,1121531562716274869),(103,124259512541367),(104,9150693078019465101446),(105,132503030603822),(107,11208286254),(109,94569476735023),(110,117659959279767),(111,102815813951534),(112,1769687),(113,1126002723327811731),(114,6715331001493094449206),(115,37783396492990288788652064),(116,2535600816706494325583344669311008),(118,846844687698563319342251302937),(120,123157785853985),(125,9297996770651906474030),(126,11342766126),(127,16644833369),(131,119861197332526),(135,1121528810648805422),(136,74962256262186360202010711),(138,13023815697238279733270),(140,304929226118659872957430184508468146659360),(144,1080987070703943824),(146,309521584070535900715809177632),(147,97318256042030),(148,9298127392633285771310),(149,106114751766574),(150,1117015865373171770),(152,1121528812863365166),(153,1117027963626078423),(154,299610809352780439751368302624),(155,95119232557102),(156,2040023),(157,102816149495854),(158,123705662603297),(160,123707944321057),(161,12684992558),(162,11409891374),(163,119860056342574),(165,1112517212877701166),(166,14564360390),(172,135805861175342),(176,1017931725500629039),(177,1042382087327481035551121268767),(179,105563720646689),(182,12886196257),(183,12416524334),(184,15637749806),(186,7121294495597609680942),(187,9187564040474582122543),(188,5111783787104280605602260137132064),(189,4422102624257213091369524367876211),(190,123158187737121),(191,1810647),(195,136904298930380),(197,309519769648685224554079191065),(198,309514329630174497402702463008),(199,616566981956874075930924376096),(200,1085473625216540718),(201,9298280541963148509231),(203,136904365645870),(207,9224214307851964858415),(208,124259243450414),(209,132503030833198),(210,91819019944070),(211,11812266030),(212,842273747645841542),(213,124804368777350),(214,98967590600750),(215,9187347845152077348910),(216,95117554827398),(217,99515601338502),(220,1544765462204956694),(222,1974484),(223,11408883751),(224,1112489174189391918),(226,4464548950738848653329),(227,132502561038382),(229,11409612846),(230,8265006136765312401441),(231,16846184635),(232,16174973132),(234,1108013066849951790),(235,16711606407),(236,16711901298),(238,1121499123901980838),(239,215421214094086426220741001247),(240,824246153520488512),(241,4612122915974116999197),(242,623979814991158923319480418335),(243,124258102992942),(244,6899793932026177134622),(245,9187564045975093166127),(247,986393875805749278),(248,101716906524718),(249,13873000950870357991480),(250,9298167925029865488417),(251,123158255108142),(253,1085466478256726062),(254,138554639917225),(256,41875103893066900871162440650368221206),(257,1108009764556972078),(258,1108009767576977455),(260,16174620718),(261,102266125508746),(263,143617366974359995321851920390),(264,7121294495597072752686),(265,12281446446),(266,136903762043084),(267,76171514199743421360849076),(268,9187523508077935861807),(269,842267148361449518),(270,309511306134885213076501815325),(271,5030631860631401515556407588683806),(272,135255097925678),(273,8265010643114658218017),(276,101167352135726),(277,3894673291858595650811247907569696),(278,71636972226331059042861204),(279,963870386487009419),(280,76171588022775453735804974),(283,132502762373166),(285,36574286156377732552253472),(288,123707541667873),(289,16644964472),(290,102265722724398),(291,75263897281637281398374430),(292,56523111940708485220802590),(293,968370687579308078),(294,4990067029938970824465911424901166),(298,9298023791699646570557),(301,106114281971758),(302,8264938575075259826209),(303,914332991219875886),(305,1945621567262883896),(306,12282150958),(307,58279955193879),(308,27808651527870649867673622),(311,626472924587557009098223911094),(314,14631493803),(321,1843247),(322,702640713820807199),(328,93695994163116321102151711),(336,940939013525403961419945697309),(337,100617327632498),(338,41210611658976957437749214670743846944),(341,819754100241612915),(343,131953476337832),(344,14362820694),(346,1121502422638174368),(350,114859759342597481028821024),(351,123155771564063),(354,136905372745894),(365,102262702350425),(367,56219515233106182904676384),(370,1116998273120755879),(371,1139534415481421978),(372,119860459257994),(373,19647258430245742634549270),(375,1810649),(377,74357534931311790071791766),(385,1121528810447405224),(386,8855279414832968810608),(387,1013427576855805975),(388,68312241727899903831056443),(390,8117400657879807271056),(395,9150693046683383709830),(400,1116993322700849286),(403,554663031141388825649828298783),(406,9150422796064212107291),(409,67704310519439662506237984),(422,6490975243520691827964165797183510),(434,123617277192009961460531234),(437,981902926334279795),(445,123158188490785),(450,1932110767105695776),(454,1843412),(455,9298023808194401697969),(466,16711639154),(468,986407629701595290),(476,26297162157928485549760538),(478,50475051293364720217825302),(479,626472622134502461034737270899),(480,41210611604507597074156980532410581022),(485,11806461178467179749408),(486,1135012671697158205),(487,135254359924871),(491,98967590600871),(506,9334894774494520754291),(507,1080963976730959895),(510,12765628834200420605963),(515,1761430),(519,86867257516055),(520,137453651968154),(522,98968060395688),(523,981904030141407347),(525,11438026279014730489878),(527,9335151511560124850348),(536,1736849),(542,37783396492984790827851801),(543,995415378779332723),(551,8855504620655008465011),(560,117112149532786),(564,120410684416114),(565,981902380739747955),(568,75264672184532411711291506),(569,981902380672106611),(572,139104932995288),(575,1532018),(590,121510599155912),(600,104576695600647841765367834),(601,102815948218414),(602,16913399932),(623,14564114486),(624,67706930105748257946779681),(630,160949132097927575430135726094),(664,98967590625448),(666,1130540411842420905),(669,123709890822301),(674,1135030266232520860),(684,1080983220869406864),(687,1859699),(691,123159664476249),(715,139104932995265),(716,1117024664621220008),(752,1139544860841803964),(756,963872581348958266),(760,138003944464498),(764,9224480056517621858418),(765,9076897086833086054514),(775,136905641074802),(776,1121528810648805490),(777,1135044011470069875),(784,1135043461982355571),(791,2023538),(800,16712081623),(804,29319808829438023770046493),(806,27808651527870649867649046),(807,139104933028081),(808,12214255649),(809,75264709114048804917002408),(817,16846119026),(820,1135045109437907059),(837,136904298733725),(850,3514655),(851,3547451),(852,11437526309087280939033),(853,986391685037899935),(854,87421711687819),(855,100616052662407),(862,11812519982),(863,136904768766118),(865,3383583),(868,9150593972441799458873),(871,33853797089752859659304994),(878,616566981956874076480680198176),(887,3547447),(888,3383611),(889,3416379),(892,14020088512500852293692),(898,3547457),(900,2072690),(901,16980123835),(903,711649014735487006),(906,1080944184179867760),(909,1008911880251637793),(912,136351656190009),(914,1860035030454681622),(916,284755528881373903497283764246),(917,3514711),(919,3383643),(930,80273610948714),(935,135255500832903),(938,3383667),(939,3416435),(940,9150449853955188408377),(944,1585333595798167584),(953,16510574706),(955,309520072913274905323253260317),(956,3416445),(958,79167991570447),(960,9150593986729276547159),(962,284753715308082447079826571286),(977,2920951736641185593540425841631257),(1004,337597330710339236539262759284722513477661),(1028,309519768837001462063827255318),(1033,837749804301860922),(1034,864771402066083904),(1035,29319808829440772280672285),(1039,309521584070549423609117614102),(1041,1008886590141939808),(1054,136905573720233),(1059,284753715345052483775252078606),(1061,16711958729),(1077,76171514222283411542409331),(1108,76473782579684614801621107),(1118,1121528812863660146),(1131,14631354539),(1138,828762947421626482),(1139,11806749408842458857489),(1145,837770146676269171),(1151,6369285755798545470503273898672187),(1162,3449209),(1167,453134114898949621847144275996),(1174,136354475982937),(1178,66527567552569),(1184,10671538209),(1193,118209782210714),(1209,1139513522008596634),(1211,136905372663992),(1212,3514721),(1220,707150362641645626),(1226,6862904954082770862138),(1227,1121502422705283248),(1232,16980041842),(1233,9224385467181820387443),(1237,3383607),(1241,19647073926779507122053142),(1250,3383639),(1256,74960522106096258303525032),(1259,9150593984536427307062),(1265,13651153631026661179442),(1266,132506319249577),(1267,16980558011),(1275,16980558043),(1277,3416411),(1279,41875225666765077449196669880588877850),(1286,16107421726),(1293,9261130318940826394688),(1295,8265123215508995563547),(1305,15033172015),(1307,1135030266030686301),(1308,131956429463696),(1310,94905289007702009469853725),(1311,11806208971939372072977),(1313,14631354506),(1315,37783211994006760236449824),(1317,309520072027714081350872203293),(1319,41377211416037469320923458104017076246),(1328,9298275992726473170974),(1333,1116998267818156087),(1334,7505115550092362133623752429551632),(1335,1107989424464371878),(1337,4464580488031405129753),(1339,127558517088422),(1342,136343804387383),(1349,94002247481121950937776160),(1350,11806461178466844147744),(1355,9150449851754554531870),(1358,75564800543959236167942259),(1359,86871888756769),(1369,11585073225236054728730),(1370,1103481976277581939),(1378,26297162157928486757777430),(1381,1761482),(1387,1080969475833340048),(1388,1794162),(1394,16510574779),(1401,391225626700386098492039684126),(1407,136904365760681),(1409,75564763627946491797192819),(1425,136905574121656),(1442,12214255663),(1448,284752808613717738307371589657),(1455,1116979574979878942),(1459,1130540411842740422),(1460,60149926284050915914342432),(1462,12482723887),(1464,10551929453568162258970),(1469,14429675667),(1472,1126003273486229651),(1474,136905574195416),(1483,117659959279639),(1488,9224241334399142174874),(1492,4612122900030191558685),(1503,2048249),(1514,2048183),(1518,16174022703),(1522,65587804796810836253736992),(1532,13652184952592550150194),(1536,132506319511729),(1537,16779255991),(1543,15168364710),(1544,824246153520504977),(1545,11409866798),(1556,1441253589946695712),(1565,11806479192865622130720),(1567,1139547610493149365),(1575,12765664863547799822362),(1576,117655865213017),(1578,309514329630174497402702397472),(1580,15100985398),(1581,106114751733806),(1582,616566981956874076480680189984),(1583,9150666048727602757678),(1591,87421711761553),(1593,15571108055),(1603,11806479223652350337056),(1608,1126002723327918234),(1609,135804719145014),(1611,16107618358),(1612,12282363950),(1614,1116979573369020446),(1616,29319808829438021958082586),(1632,117659959222411),(1634,711654512695975969),(1637,9297870667657008095262),(1638,1126002722790916142),(1641,609134810942670958924904456214),(1643,98416425255046),(1652,136905372442797),(1654,121510666264714),(1658,16107913306),(1662,11437499272096421175334),(1676,87971601817739),(1686,56826413423925238221193362),(1691,1135039612819210412),(1693,58035339135439730027274273),(1699,86446239585456102966550550),(1706,1135044011469701289),(1709,56826413423925238221193367),(1714,135805256908966),(1716,36574286124867380379582496),(1718,138004280074406),(1723,12282290222),(1724,1139547611097399465),(1728,136905372827824),(1732,176478126538784),(1733,132501956968604),(1735,9335174027362191507637),(1736,10603585566),(1744,12987070831177367224352),(1745,34760011924705551143452694),(1746,136355549880488),(1747,986380138286637190),(1749,136355549823191),(1750,123152416579671),(1761,963870387023831186),(1762,1085473625619013777),(1778,123155906691105),(1780,824246703410618515),(1785,11437373169657520111647),(1786,9150693078024834056358),(1787,124257096310953),(1795,100615985512595),(1805,9150666047630171045977),(1813,9150404784419448447030),(1833,1139513522210095258),(1841,1121528812729204912),(1854,16643981359),(1856,123158188507169),(1868,309519770017737215563647942678),(1878,12282314798),(1881,12885426223),(1882,12618009843414642122777),(1884,136905574195384),(1893,12987642854850899402784),(1896,1139540460647653546),(1900,12550856839),(1901,37782510941167465194053654),(1908,9298023790046486437952),(1915,11843201539279130247199),(1916,240186664156269352916145717279),(1921,8264983604474263158880),(1927,1135039612819316912),(1928,1135026959979126877),(1930,1008911880251736097),(1944,1966127),(1947,6936772995170834743441),(1952,309521584070576447957741568032),(1954,37222846517228019213326998165016182928),(1958,9150693078024834195622),(1962,16980074679),(1971,58277807513623),(1992,136352328237113),(1994,16107700288),(2003,105563720744993),(2023,11812552750),(2025,132504104607790),(2029,15827824379233628250182),(2034,117658348609675),(2043,127558516924462),(2044,792349332072929274772731658272),(2047,1008911880117420065),(2049,2398324453952576544793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522864 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xbfc14689ab0025 0x8bc3b08ff88027 0xe7c1278fcf0416 0x4c00f86fd0e7a) (w 0x15c16c80010612 0xac17f855f0042 0x1f9a032c0550092 0x2f40468041045e)) (q (w 0xe400f8f910f8e 0x15c16c800100ca 0x1242af802b0042 0x370c122404980aa) (w 0x440a98151011e 0xb6402a804902ae 0x7a024c709006a 0x157c034830904ce))) (q (q (w 0x23d4535870905b2 0x28cc43f88f505b6 0x12401580010b8a 0x398a015c0210866) (w 0x16d46bc81ed042a 0x1afc0f581770432 0xbdc75c40498b16 0xc0c0e1861b19fa)) (q (w 0x15c2af81970d7e 0x6e475a40558b16 0x19643c87b3017a 0x2d443768fdb0f75) (w 0x85400f806500aa 0x17841778d8f0b6a 0x3ae425c83ed05ee 0xc0c30d80bf170a)))) (q (q (q (w 0x15f40ea81c307a2 0xb642af86bf0092 0xac2c5862900ae 0x9ba02ac7090042) (w 0x18a42c58439030e 0x8416c800100aa 0x29f403e402b8056 0x2234115801e80ab)) (q (w 0x223c2e281ef0252 0xb64449889b0fe6 0x1a6000802d0056 0x1d6443c812d01cd) (w 0xac16c8887110a 0x1cf43b0406b8002 0x201c01c8013003e 0x157c16c88db1206))) (q (q (w 0xcb40f9857e8027 0x33f455983310386 0x1c044d586f1122a 0x40168c3b0dfa) (w 0x1de1ae828d0abe 0x18d403b8039152d 0x157c000802d05b2 0x103426280848073)) (q (w 0x1be409289e3148e 0x12c0ce832d0c02 0x33f45598331007a 0x26ac37887550ef2) (w 0x202437e86ff0192 0xa34000802d1876 0xe400f8a7d06ba 0xb401582d90026))))) (q (q (q (q (w 0x4e03580690002 0x23d453582db0249 0x4c2e28a3311ee 0xac000806900d6) (w 0x407d81f48027 0xe605c81570056 0x27a01ec4370e35 0x1540a886e901d6)) (q (w 0x5f401c835d007a 0x4c0ab80b900b6 0x262009c0010042 0x1f5411787b500ea) (w 0x1a9c39787790542 0x1d1c39e873f0dde 0x4a4446801f1b42 0x1fcc44782db03de))) (q (q (w 0x21c4449889b1132 0x4016802b05b2 0x93c03380508097 0xf3c12582ef132a) (w 0x221c31782d901c2 0x321c36740518056 0x26cc4d583e50dfa 0x834354806514e6)) (q (w 0x2f404c80410386 0x1ecc028801f045e 0x1fc409681e30fa6 0x221c442875910f2) (w 0xac2e382d91022 0x4c000802d0042 0xef460940418096 0x134059824f0f92)))) (q (q (q (w 0x101c1e7824b1596 0x6e46d862f0036 0x13635483850dd9 0x70c0138cc10131) (w 0x6c00f87c9009a 0xb6446d8903100e 0x4c000802d0056 0x362200dc0410096)) (q (w 0x1fec61d804d85b6 0xb416c8a97100a 0x12c020801b0002 0x1754545841a80a3) (w 0x2cc25c824f1f22 0x101c07083cf0496 0x30ea032c62f05b2 0x1947c8892d1b12))) (q (q (w 0x4c02580410036 0x14416c80010042 0x1ef4076864480cf 0x26ac4e28915125a) (w 0x236461d86fd0e02 0x7c31780670d92 0x10400d805100ca 0x401080130096)) (q (w 0x13447a401385b2 0x4c2e28a3300c2 0x4e000802b05b2 0x7e468c806f1ffd) (w 0x23c19a80d7034a 0x54c37980eb048a 0xd7402a86e902a2 0xe401e805b02fa)))))) (q (q (q (q (q (w 0x8400981570172 0x4e01084330002 0x112400dc4230a01 0x184c3ea810b158a) (w 0x13c0e181a507a2 0xb14110857d1752 0x18a42af828d0232 0x31c447889b0b16)) (q (w 0xb64320801f0fe6 0x10606b874e8073 0xe476d8ad91119 0x226c3f9888f018e) (w 0x7c015800110e2 0x8400982d90c82 0x74422f801a8073 0x2624409801b8852))) (q (q (w 0x18a42be84e3009e 0xac2af86130b16 0x293a025c0210026 0x14442268da30b46) (w 0x12c10088770972 0x221c43c87f1018e 0x190400f802b10fe 0xf4416281c305b2)) (q (w 0x162c314855f0afa 0x8b2025c0210026 0x12546c08d371e1e 0x12e45c2813110d6) (w 0x1cac5b884a101d6 0x31c14886ed0d4a 0x15f41e882c50386 0x1362c586290abe)))) (q (q (q (w 0x1c3c00dc10b0035 0x201c0c787f9009e 0x7c025804d0ff6 0x15f401c80410c82) (w 0x157c309858b0c52 0xb64010802b0026 0x1f4c28f86dc8097 0x4c010888710f2)) (q (w 0x136000802b079a 0x201c3f480c70111 0x8743d4405191b6 0x1f2c28f8c5c80ab) (w 0x1440c580550ff6 0xac025804d051a 0x840098641003e 0xb12025c03905b2))) (q (q (w 0x3d12028c1ab034a 0xc3410b831d036a 0x4c015802105b2 0x1fea02ac0010332) (w 0x25e447f8ecb1a8e 0x1bf438186c30de2 0x1541e6804d0736 0x120c75c840f05ee)) (q (w 0x22f4307848b091e 0xe40258429037a 0x43208437003e 0x4c314802b05b2) (w 0x108c1d440398042 0x15f46d3865309b6 0x42af8669058a 0x104320869105b2))))) (q (q (q (q (w 0x10bc10486290b16 0x10601580210026 0x12e52185790131 0x8bc660819b02a5) (w 0xc7416185fb0096 0x22f430784831d72 0x8240208663037a 0xb640008641086e)) (q (w 0x4c31480210d22 0x1c6a01cc0390083 0x8400084370082 0x76446240398072) (w 0x21fc47b818f0abe 0x28cc05c81931126 0xb6400080390b8a 0xd401080130056))) (q (q (w 0x1fec64e82de8027 0xb440088050fe6 0x1c8415240218002 0x36ac42c886910da) (w 0x4009855f00c6 0xd60098c968057 0x25e4198855310f1 0xe7437e87030de2)) (q (w 0x8a409f828b06aa 0x2b5c51c81f10162 0x24b4039819b0242 0x7e40228151049e) (w 0x91412f86bd01aa 0x25c1328ead0132 0x8401a8d770426 0x262010c0010056)))) (q (q (q (w 0x303c015c2651fca 0xe601a8d770abe 0x4dc0a880730499 0x3ab412286bd0132) (w 0x18a401c80351aee 0x41c01540398042 0xe401a8d7703b2 0xe3c09f40218042)) (q (w 0x2b5c090819b0162 0x54402280731472 0x304c35e809904be 0x26840108097048a) (w 0x401c80351aee 0x1944008806c8043 0x9140a840118026 0x55c3288d770022))) (q (q (w 0x8600980210023 0xae04c804f028d 0x37dc0b785f10451 0x10d4126828917aa) (w 0x304c04c86bd026e 0x401a86371aee 0x11e40bc40218042 0x2da4521403589be)) (q (w 0x19243e8822f01ca 0x49201cc85f089a 0xe44fb886f1f22 0x384158886113ae) (w 0x704110886d09be 0x215c01a802d0fde 0x4c000802110b2 0xd601084330abe))))))) (q (q (q (q (q (q (w 0x218416d8f910319 0x21bc42b800110b2 0x21840c7801310da 0x1c2442f886f0866) (w 0x215c01a862f0ee6 0x84009800110b2 0x3fdc2ea86bc806b 0xd46bb80210abe)) (q (w 0x368421987fa8073 0x268440387f916be 0x201c61d870312f2 0xc17b82130fe2) (w 0x268456c81070562 0x8401c8001005a 0x1c9437e4041806a 0x93c1e8892d073e))) (q (q (w 0x1af401584330166 0x41c1588041004e 0xbdc6bb821315b2 0xd401080390006) (w 0x9c08781f0804f 0xd46bb80390006 0xe00980110042 0x1abc41180cb1281)) (q (w 0x3644001401182ae 0xa010c001005a 0x9e00988670b8a 0x3aca015cf310005) (w 0x492016c0030002 0x171443f88f7126a 0xc16d89f7005a 0xc73e80270c6e)))) (q (q (q (w 0xe606a8036806b 0x1063cf81c50f81 0x304402040458d5a 0x144c3f08045062e) (w 0xc01c82b1007e 0xb6c01088f30c6e 0x23144138027005a 0x39f400185c5006a)) (q (w 0xb60018a330006 0xd601386370ee6 0x94412982330105 0xd7462a818d0e8e) (w 0x231478888f70a9e 0x3acc00988dd10fe 0x1714000800305b6 0xb401380031342))) (q (q (w 0xc5198e7d006a 0xd621680a2805b 0xaa01ccb6d0005 0xb601680418866) (w 0x1160e681e106f5 0xdec6f48d190641 0x194402081570d5e 0x4c0008021005a)) (q (w 0x33a4327868c8043 0x2bfc016c3d70b6e 0x30fc177855f058a 0x1f82025c58b08f2) (w 0x23dc62e851f0036 0xe42e28a331126 0xb142be81a50c26 0x18b40eb804f0abe))))) (q (q (q (q (w 0xac001804b0b16 0x6e0008021004e 0xe42e281e51189 0x4025801b0073) (w 0xac00180270042 0x17e430781bc8037 0x198c31682a308d2 0x12e0eb804f00a2)) (q (w 0x12c00087090071 0x84001801b004e 0x10cc0018d910056 0x904078801b8056) (w 0xbbc016401b8036 0x162c1628aff187e 0xac23c89a10abe 0x692016c021004e))) (q (q (w 0x13c1628da71c0e 0x300c0eb855f0cd2 0x8400d802b004e 0x40c02c4039805a) (w 0x1a9c0068a3d0faa 0x123c3a3883d0916 0x6f4765860f117a 0x18b43b9888d1136)) (q (w 0xc4388893102a 0xb4000821703ae 0x9c01c801b0c22 0x8401586410562) (w 0x25dc2388eb8801b 0x1d1c3828a3f05ee 0x31bc3c885e90a9e 0x144436e83cd04aa)))) (q (q (q (w 0x444388771026 0x1dcc01681d70006 0x9c01c842f0c5a 0x8401586410036) (w 0x1c14473404b801a 0x1e9c30787471d72 0x13621b81bd1d96 0xd7475c87051851)) (q (w 0x3b2c026860f0e8e 0xc006804b037a 0x18b401c8773005a 0xac32082b1004e) (w 0x28f43ea400d8042 0x21c4449889b111a 0x1a9c08083cd0736 0x123c3a3809b0e0a))) (q (q (w 0x6f47658461117a 0x32c47282a305ee 0x1dcc32082b1001a 0xc000802d0072) (w 0x9c316801b0056 0x1040018a330042 0x54c48f8c6e8007 0x37a468c84e10022)) (q (w 0x1abc1bd80450246 0xc328804102ae 0x600980010036 0x2001c44502cd) (w 0x57c0f4400d8652 0x62008c001198a 0xa6c000401382ca 0x6e1b680008033)))))) (q (q (q (q (q (w 0x2010c3770001 0x47c000402786ea 0xb608e80008057 0x201cc11b0001) (w 0x4340004041822e 0x12e0828000808b 0x2026c3490001 0xdc400040518226)) (q (w 0x166084800080ab 0x202dc3510001 0x19840004061869e 0x1961a9800080c7) (w 0x2033c34b0001 0xcfc00040698cce 0x1b6055800080d7 0x2039c0df0001))) (q (q (w 0xce4000407586de 0x1f619d800080ef 0x2041c3790001 0x4ec0004085867a) (w 0x22650d8000810f 0x2046c9e70001 0x1aac000408f88fe 0x24e6ad80008123)) (q (w 0x204acd2d0001 0x35b40004097999a 0x2760ba80008133 0x204fc3bf0001) (w 0x107c00040a19ca6 0x2c625980008157 0x205ccf030001 0x67c00040bd9a76)))) (q (q (q (w 0x3267aa80008187 0x2065ca9d0001 0x14d400040cd95ca 0x37e768800081ab) (w 0x2072cba10001 0x2e0400040e7860a 0x296052800081db 0x2078c44f0001)) (q (w 0x2c0c00040f383ba 0x3de1fa800081eb 0x207ccdc50001 0xbcc00040fb8422) (w 0x40e006820e8203 0x2082ced90001 0x32440004107856a 0x1c603880008213))) (q (q (w 0x2085c21b0001 0x2bc000407f80fe 0x4361d28000815f 0x2006c00d048d) (w 0x1c2c000410f8492 0x45e0d480008227 0x2071c0e30001 0x25cc0004119839e)) (q (w 0x46e0a281ac8003 0x48c0084097812e 0x3400981f6823b 0x27400e400d8e36) (w 0x4e7e98d55035e 0x7602280590365 0x139c08185a30bc5 0x30406282bd07fa))))) (q (q (q (q (w 0x1c1439787550ef2 0x1d1c39e873f022a 0x42404b409d889a 0x1de03b809e812f) (w 0x2de00f8b97016d 0x14c2060c68f0195 0x20603681070102 0x1fca009c5970025)) (q (w 0x117c45440c59996 0x32e034852705ce 0x3e52081ca6d0f2d 0x90c19985c1002e) (w 0x157c6d5801f192e 0x3a62011c023004a 0xfdc67a84b50222 0x36ac00f811303ee))) (q (q (w 0x425a40258abe 0x205c39480330a22 0x3e5419988d51c36 0x325c12183f719ea) (w 0x36ac00f8025043e 0x15411140258abe 0x14c0fb811d0066 0x1af2011c023004a)) (q (w 0x9629880fd18b6 0x1b403480610036 0x113421e87c080a7 0x90c67a85c1096a) (w 0x7c0898053192e 0x8c00a855f1b56 0x291c2e4823a80a7 0x90c25a82ff0c02)))) (q (q (q (w 0x3c40658c971f2a 0x1a403089a306aa 0x32e00a855f1b56 0xcc1aa80ef05d5) (w 0x6031800100c2 0x425a881f0f81 0x33d47ca85c105fe 0x325c1218a0d07ee)) (q (w 0x36ac00f80530196 0x601180150abe 0x3d32029c0e5153d 0x1ac1d783b1024e) (w 0x55c21a80530d1e 0x157c01180010282 0xfcc0b885988003 0x8e06b83df0b02))) (q (q (w 0x23c2af80010216 0x6c03a83d68003 0x26ac6f98a0c80a7 0xf2c17f801f0dfa) (w 0x37d40e180710266 0x9c1eb40758406 0x57408740278106 0x3e5403a80270066)) (q (w 0x80c64b8df500a6 0x19c347811906aa 0x3592000c00100ca 0x35c1ef81b71b4a) (w 0x42c110810b0556 0x6401240758abe 0x23c036800100ea 0x1d400c8076804b)))))))) (q (q (q (q (q (q (q (w 0x98a03bc06d0002 0xbfc3008e1b0012 0x90c7ca84b50666 0x157c6d5801f192e) (w 0x1d743a58bf88107 0x23740ef800906ca 0x170417f8601104e 0x90c5068f95096a)) (q (w 0x1dc0418015192e 0x6429881db01fa 0xa2c6d58075003e 0x157c012800100da) (w 0x50412e86bc8013 0x1d400c853101fa 0x94000800900da 0x2940074009811e))) (q (q (w 0x9612d810901ea 0xfdc25a8e9919e9 0xb8c64b40758982 0xf4405b872d0dde) (w 0x1d40fb8035060e 0x70c00080690516 0x1c4012868f1bea 0x96c2af8dab003e)) (q (w 0x10a01ac0090226 0x55c1d883af0256 0x96c012807d006a 0x33d2012c0090002) (w 0xf4464b83f70f0a 0x2b5c21883c50146 0xa2c06882ab010e 0xd62af8dab003e)))) (q (q (q (w 0x223c46a833310c1 0x3e54130834c8087 0x26ac3ab86fd0206 0x283406382e30dd2) (w 0x31642af8dab003e 0x2c403a8043002a 0xd400c8621001e 0x80c6fa81c305ca)) (q (w 0x25c347806300d2 0x72c0388dab003e 0x9400480010516 0x42420a40018abe) (w 0x17a004c06301ee 0x60478001004a 0x2b40bf843f005d 0x362c21481bd00ba))) (q (q (w 0x1a4039806d086e 0xb340d3810b00c2 0x14c407d83ad0322 0x44c0fe807b1fa6) (w 0x160200ac06d0002 0x35c1ef822102b2 0x3c3c2ba86bc804b 0x3ba47a040358d22)) (q (w 0xe6a021c89b111e 0x1f643e8405d9dee 0x29da02fc86d10de 0xd409384110baa) (w 0xbaa01ac0010abe 0x10c05482ff143e 0xee2021c0c7146e 0x232c3f3844d01de))))) (q (q (q (q (w 0xf0446b83d10086 0x14c40718a3700be 0x7c1aa806d0412 0x18401a843304ea) (w 0x284012810b002a 0x42af82090a62 0x15dc46b401580da 0x1b469b80358d7a)) (q (w 0x49c2ea80988087 0x28400a80690086 0x403682090a62 0x14c4012810b0032) (w 0x157c03680010412 0x1ec001803c802b 0x400a803d82ae 0x18c0048064802b))) (q (q (w 0x2cc7c88cd28013 0x137c0298433006e 0xf6c0708c0f0972 0x14e2af81c700e2) (w 0x304a02fc0fb00f5 0x14641344027804e 0x226c3ea888d0112 0x6fc02e406180d2)) (q (w 0x176063806105fe 0x217c3e88e2b0eed 0x1a402e885910de 0x298452587ca80bb) (w 0x1fcc54b87f9100e 0x1d402e807080eb 0x17c029801f004e 0x19c347806906aa)))) (q (q (q (w 0x40e3800900ca 0x6444e84053802a 0x40e38fd300be 0x1a404b405d802a) (w 0x1a440a58f0e80bf 0x2402d810903f6 0x335c01b405b838e 0x68460080870866)) (q (w 0xde00080530abe 0x21846d085110139 0x8dc20a406593ae 0x2244f14075838e) (w 0x1d5c37e8a8d1136 0x31c17186e91356 0x2034032801e80ef 0x21bc42f8c5900cb))) (q (q (w 0x93c03b885910ce 0x6cc60980870386 0x7c14580750032 0x2bca03ac0710396) (w 0x1d43f787f914c2 0x18203ac071003e 0x1d2030c859018e 0x17402f805b006e)) (q (w 0x40e3800900a6 0x23c000803d002a 0x58c1998e1a8003 0x325c5b886c71f2a) (w 0x187c1c64009803e 0x157c6d580090156 0x1b40758009941a 0x560898001010a)))))) (q (q (q (q (q (w 0x33d422685190c99 0xde00f8b97096a 0x12d467a89fb0961 0x283201ecb710d8a) (w 0x5401bc033006e 0x8c0858059005a 0x3ac2af8dab0486 0xf464b40158002)) (q (w 0x27c029c033141a 0x42c0168059002a 0x3ac6d5801f0046 0x157c000808500da) (w 0x3e5409e81f6802b 0xcc0088a0d02ba 0x157c011810b00b2 0x42a00ac001002a))) (q (q (w 0x157c000802d004a 0x3fc05a4023802a 0x16e5b880c70d8e 0x324c430844d1941) (w 0x7c02d885f0fa2 0x11342608ca080b7 0x20143fc87cb0ff6 0x44c046843300b6)) (q (w 0x8c13a801f01d6 0x157c012810b00b2 0x1ea02dc001002a 0x313c3c0405d9b16) (w 0x1b1436380b513f6 0x216202fcb71018e 0x219c437885f00ca 0x17e00f8a3700be)))) (q (q (q (w 0x28dc02f80c50781 0x16402d805d0866 0x9413a810b003e 0x542af800101d6) (w 0x69c08540238046 0x3c5438d805901a6 0x8c0ab807b0006 0x560478001002a)) (q (w 0x72c3a285c10e29 0x4016802b0047 0x8408d4025802a 0x114011402181ee) (w 0x84029402380b2 0x862af8dab003e 0x44c07b8009013d 0x94011802100e2))) (q (q (w 0x14c00080eb002a 0x3ac6d5801f0046 0x942af80150002 0x16402280d08013) (w 0x6cc0d8811a8043 0x8e0e5802d0056 0x3f3c08d85d301bd 0x547e7402581ee)) (q (w 0x298454b8d688057 0x7c02f8a370ff6 0x46c600801d0866 0x940158fd30346) (w 0x3ac0e580710046 0x157c00a80090002 0x8e2e087448013 0x8400e80550181))))) (q (q (q (q (w 0x10d401d82848043 0x4450681f702b6 0x540e580210066 0x2e2008c0010012) (w 0x447d380bd0282 0x2400a80010396 0x1bc001871a8003 0x240ab800100f6)) (q (w 0x3262000c08f002a 0x1a42001cc5f1bee 0x431b80030232 0x1a42ea80428007) (w 0xa453781b301da 0x15fc0f385310202 0x1b4039855f13ca 0x18dc001808d1aee))) (q (q (w 0x23c0008ead0002 0xe20b802e8003 0x18a4591865905aa 0x5ec32940098032) (w 0xd400482cd01ba 0x14c403589970032 0x1a413a806d032e 0x157c00086290d22)) (q (w 0x26c30e846a8013 0x42a008c01905ae 0x37400840098012 0x3cdc56b4011814e) (w 0x1a405380110632 0x3bc01e401180d6 0x33d4010c033002b 0x1a44034801f192e)))) (q (q (q (w 0x2832012ca0d0c52 0x325c67a8033002a 0x1a440088024802b 0x14c408580190142) (w 0x157c314806d032e 0x2600480010272 0x882008c063177d 0x962af80010c52)) (q (w 0x240ab808102d9 0x2efa004c001004a 0x260008009009a 0x4012c069177d) (w 0xbe06c836a8057 0x80c04a8143055d 0x3d408c80010c52 0x127405640338012))) (q (q (w 0x15dc212814d008e 0x2ad41618b230cae 0x18a4101802700ce 0x304c07a81191096) (w 0x195c2bb8558806b 0x2ec0338ab51646 0x18a4083801b0632 0x2f9424b401b9826)) (q (w 0xee1aa82d1064e 0x12e426f802100f1 0xec03382c7092e 0x151451b8a0d00c2) (w 0x10c421a861d003e 0x93c01a801b0512 0xcc0dd81b3010e 0x464101802f08e6))))))) (q (q (q (q (q (w 0x4008862901ea 0x48200dc02b0012 0x3f3c112813f19da 0x157c10180270162) (w 0x8947e740218c52 0x22c010853b027e 0x212c007802700ce 0x4314855f0406)) (q (w 0x6c005802b0012 0x3e09c80008017 0x440078015003d 0x2e015800b0002) (w 0xb4c32b800f0005 0x6403382d10596 0x4314801b0016 0x39a001c02b0012))) (q (q (w 0xc02c80450046 0xdc5bd802e8017 0x400880250016 0x46a001c00301d6) (w 0x1a2c54f400b8162 0x4005800d0282 0x2e00481cb0006 0x40ab810702d9)) (q (w 0x240e580030016 0x8dc1814003811e 0x4342af823101aa 0x2631486910022) (w 0x2e16482c31d71 0x10cc00f89ff00f1 0x19c075801d0c82 0x93c09884b90016)))) (q (q (q (w 0x6ec05f8d370026 0x8c41e880d70012 0x157c0348b670132 0xc086858b0d22) (w 0xe00080110c52 0x35dc079831103e1 0x24a000c0010006 0x6c2001c1550286)) (q (w 0x144020806d0396 0x6ec03680030002 0x23c000807f015e 0x2bc0368eac8007) (w 0x23c001800100fe 0x224c80187c08003 0x42e2823f0472 0x3cc400040038226))) (q (q (w 0x29ac7b384ec8013 0x12408985c51126 0x157c00080030012 0x45a280011b22) (w 0x2e31a82048007 0x17144498a6b09d9 0x224c5358ef8801b 0x171411f82391466)) (q (w 0x2c00f80c7001a 0x10cc000855f0326 0x5a001c0030012 0x4219800b8b8a) (w 0x46c880090006 0x211a001c001168a 0x22dc3e084330ace 0x10dc3be400d8c82))))) (q (q (q (q (w 0x2406688c5001a 0xc00085c50c5a 0x13c08b80c2801b 0x2f72007c00100d2) (w 0x18fc3b789791b42 0x180446285870972 0x23dc0678c7301c2 0x18e4046855f11ea)) (q (w 0x42e2800d0006 0xb43a240118012 0x1e8a009c04f001e 0x28cc3e08c51088a) (w 0x23dc00988c501d2 0x23d441388b70192 0x17140048011020a 0x36440018001001a))) (q (q (w 0x3e46f240038002 0x3a04001400d857e 0x32008c0030282 0xc00480110866) (w 0x36a001c0011b22 0x30c07a82ab0376 0x460348a42801b 0x64a009c04b06f5)) (q (w 0xba200ac0010092 0x58200bc3df0852 0x36a00cc0010abe 0x24402788f700ae) (w 0x35a41aa88c50c02 0x13040188135007e 0x224c00a8a6b11ea 0x157c5198867104e)))) (q (q (q (w 0x240018019003e 0xfa00ac0010b8a 0x23140648f111b5a 0x28cc0078827116e) (w 0x1714001801512a6 0x44006400f8002 0x1c0aa81050052 0x4001800f000a)) (q (w 0x1440208744800b 0x10401c80170006 0xc00085c5000a 0x55c0a840058012) (w 0xe00180050026 0xe001800b0001 0x23c00182830001 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h59 h61 h71 h76 h95 h97 h103 h104 h111 h115 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522864 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3977,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1051,(R u103 Z1880 103),Z2966⟩,⟨⟨(R u1 Z421 1),Z4061,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1228,(R u34 Z2137 34),Z3222⟩,⟨⟨Z645,Z4166,Z645,Z645⟩,Z1404,(R Z2324 u111 111),Z3616⟩,⟨Z805,Z1539,(R (R u115 Z2643 115) u119 119),Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),(R u98 Z1949 98),Z3013⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,Z1274,(R (R Z2195 u47 47) u59 59),Z3328⟩,⟨Z669,(R Z1443 u76 76),Z2355,Z3703⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1632 u64 64),Z2710,Z3914⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4020,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1156,(R u104 Z2055 104),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,(R u18 Z1306 18),Z2229,Z3458⟩,⟨Z723,Z1483,Z2375,Z3760⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2808 55) 63),(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4041,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1202,Z2100,(R u127 Z3154 127)⟩,⟨⟨(R Z563 u76 76),Z4145,(R Z563 u76 76),(R Z563 u76 76)⟩,(R (R Z1366 u31 31) u59 59),(R Z2275 u76 76),Z3546⟩,⟨Z782,Z1509,(R (R Z2539 u97 97) u117 117),Z3848⟩,⟨(R u18 Z974 18),(R u115 Z1792 115),(R (R Z2935 u59 59) u61 61),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1072 u117 117),(R u34 Z1910 34),Z2989⟩,⟨⟨(R u65 Z434 65),Z4065,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1234,(R u98 Z2152 98),(R Z3226 u128 128)⟩,⟨Z650,Z1412,(R Z2328 u111 111),Z3632⟩,⟨Z812,Z1545,(R Z2670 u51 51),Z3897⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4008 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1119 82),(R u104 (R u103 Z2040 103) 104),(R u127 (R u115 Z3049 115) 127)⟩,⟨⟨Z492,Z4097,Z492,Z492⟩,Z1283,Z2211,Z3352⟩,⟨Z694,Z1447,Z2359,Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),Z1649,Z2753,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4026,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2064,Z3106⟩,⟨⟨Z532,Z4130,Z532,Z532⟩,(R u82 Z1323 82),Z2233,Z3465⟩,⟨(R (R Z749 u31 31) u47 47),Z1493,Z2381,Z3765⟩,⟨Z948,(R u98 Z1739 98),(R u55 Z2860 55),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z317,Z4046,Z317,Z317⟩,Z1212,Z2109,(R Z3175 u117 117)⟩,⟨⟨Z590,Z4149,Z590,Z590⟩,Z1375,(R (R Z2299 u47 47) u61 61),Z3574⟩,⟨Z786,Z1515,(R u34 (R u18 Z2561 18) 34),Z3859⟩,⟨(R u18 Z985 18),(R u34 Z1815 34),Z2944,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3985,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1081 18),(R Z1929 u40 40),Z2995⟩,⟨⟨(R u65 Z446 65),Z4072,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1259,(R u98 Z2160 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨Z654,Z1424,Z2332,Z3639⟩,⟨Z819,Z1551,(R u115 Z2681 115),Z3902⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4012,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1130,(R u104 (R u103 Z2044 103) 104),(R u127 Z3056 127)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4115,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u18 Z1290 18),(R Z2219 u111 111),Z3412⟩,⟨Z707,(R (R Z1469 u31 31) u61 61),Z2364,Z3735⟩,⟨(R u82 Z902 82),(R (R Z1656 u95 95) u128 128),Z2773,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z262,Z4031,Z262,Z262⟩,Z1184,Z2086,Z3117⟩,⟨⟨Z555,Z4134,Z555,Z555⟩,(R u82 Z1331 82),Z2254,Z3491⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R Z1497 u95 95),(R (R (R Z2459 u40 40) u47 47) u64 64),Z3816⟩,⟨Z960,Z1746,Z2898,Z3944⟩⟩,⟨⟨⟨(R u104 Z395 104),Z4050,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1216,(R Z2115 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z625,(R Z4158 u117 117),Z625,Z625⟩,(R Z1390 u95 95),Z2308,Z3589⟩,⟨Z790,Z1529,(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨(R u82 Z1007 82),(R u104 (R u98 Z1836 98) 104),Z2956,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3995,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1095 18),(R u104 (R u98 Z1942 98) 104),Z3003⟩,⟨⟨(R u65 Z452 65),Z4077,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1265,Z2170,Z3323⟩,⟨Z659,Z1433,Z2339,Z3651⟩,⟨(R Z828 u76 76),(R (R Z1628 u31 31) u64 64),Z2699,Z3908⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4016,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u55 Z1139 55),(R u104 Z2051 104),(R u127 Z3063 127)⟩,⟨⟨Z518,Z4120,Z518,Z518⟩,(R u18 Z1299 18),Z2223,Z3437⟩,⟨Z719,Z1478,Z2369,Z3745⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1668 1) 34),Z2795,(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z281,Z4035,Z281,Z281⟩,Z1192,Z2093,(R Z3122 u128 128)⟩,⟨⟨(R Z559 u76 76),Z4139,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1341,Z2266,Z3498⟩,⟨Z778,Z1502,(R u104 Z2479 104),Z3837⟩,⟨Z964,(R u115 Z1780 115),Z2912,Z3950⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4056,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1223,(R u34 Z2122 34),Z3211⟩,⟨⟨Z632,Z4162,Z632,Z632⟩,Z1395,Z2319,Z3596⟩,⟨Z794,Z1534,(R u115 Z2636 115),Z3874⟩,⟨Z1023,Z1852,Z2961,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3978,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1052,(R u103 Z1882 103),Z2971⟩,⟨⟨(R u1 Z423 1),Z4062,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1231,(R u98 Z2145 98),Z3223⟩,⟨⟨Z646,Z4167,Z646,Z646⟩,Z1406,(R Z2325 u111 111),Z3618⟩,⟨Z806,Z1540,(R (R u115 Z2645 115) u119 119),Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1113 82),(R u104 (R u103 Z1985 103) 104),Z3015⟩,⟨⟨(R Z483 u2 2),Z4088,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1277,(R (R Z2196 u47 47) u59 59),Z3333⟩,⟨Z671,(R Z1444 u76 76),Z2356,Z3706⟩,⟨(R u18 (R u1 Z840 1) 18),Z1643,(R u55 Z2712 55),Z3915⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4023,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1176 u71 71) u95 95),(R u104 Z2056 104),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z529,Z4126,Z529,Z529⟩,(R u82 Z1316 82),Z2230,Z3460⟩,⟨Z724,Z1490,Z2377,Z3762⟩,⟨Z917,(R u98 Z1735 98),(R u63 (R u55 Z2815 55) 63),(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z302,Z4042,Z302,Z302⟩,Z1205,Z2102,(R u127 Z3162 127)⟩,⟨⟨Z564,Z4146,Z564,Z564⟩,(R (R Z1367 u31 31) u59 59),Z2276,Z3553⟩,⟨Z783,Z1510,(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R u18 Z981 18),Z1799,(R (R Z2938 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3982,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1074 u117 117),(R u34 Z1912 34),Z2991⟩,⟨⟨(R u65 Z440 65),Z4068,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R u98 Z2154 98),(R Z3227 u128 128)⟩,⟨Z651,Z1413,Z2329,Z3633⟩,⟨Z813,Z1546,(R u115 Z2678 115),Z3899⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1120 82),(R u104 (R u103 Z2041 103) 104),(R u127 Z3050 127)⟩,⟨⟨Z495,Z4099,Z495,Z495⟩,Z1285,Z2212,Z3375⟩,⟨Z695,Z1453,Z2361,Z3722⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1653 u95 95),Z2755,(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4027,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2065,Z3111⟩,⟨⟨Z550,Z4131,Z550,Z550⟩,(R u82 Z1325 82),Z2242,Z3467⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1494 u95 95),Z2435,Z3774⟩,⟨(R u115 Z950 115),(R u98 Z1740 98),(R u55 Z2863 55),Z3940⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4047,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1213,(R Z2111 u97 97),Z3177⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,Z1377,(R (R Z2300 u47 47) u61 61),Z3575⟩,⟨Z787,Z1516,(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨(R u82 Z997 82),(R u104 (R u98 Z1826 98) 104),Z2945,Z3962⟩⟩⟩,⟨⟨⟨⟨Z88,Z3986,Z88,Z88⟩,(R u18 Z1082 18),(R u104 (R u98 Z1932 98) 104),Z2997⟩,⟨⟨(R u65 Z447 65),(R Z4074 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1260,(R u98 Z2161 98),Z3317⟩,⟨Z656,Z1425,Z2333,Z3641⟩,⟨Z823,Z1552,(R u115 Z2682 115),Z3903⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4013,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u55 Z1133 55),(R u104 (R u103 Z2045 103) 104),(R u127 Z3057 127)⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,(R u18 Z1293 18),Z2220,Z3417⟩,⟨Z709,(R (R Z1470 u31 31) u61 61),Z2365,Z3737⟩,⟨(R u82 Z903 82),(R (R Z1657 u95 95) u128 128),Z2776,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4032,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1187,Z2088,(R Z3118 u128 128)⟩,⟨⟨Z556,(R Z4136 u117 117),Z556,Z556⟩,(R u82 Z1332 82),Z2255,Z3493⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R Z1499 u95 95),(R (R (R Z2460 u40 40) u47 47) u64 64),Z3823⟩,⟨(R u115 Z961 115),(R (R Z1769 u39 39) u51 51),(R u104 Z2901 104),Z3945⟩⟩,⟨⟨⟨(R u104 Z399 104),Z4051,(R u104 Z399 104),(R u104 Z399 104)⟩,Z1217,(R Z2116 u97 97),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z628,(R Z4159 u117 117),Z628,Z628⟩,(R Z1392 u95 95),Z2309,Z3591⟩,⟨Z791,Z1530,(R u115 Z2624 115),Z3866⟩,⟨(R u82 Z1009 82),(R u104 (R u98 Z1837 98) 104),Z2957,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3996,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),(R u104 (R u98 Z1943 98) 104),Z3004⟩,⟨⟨Z455,Z4078,Z455,Z455⟩,Z1267,(R (R Z2191 u47 47) u59 59),Z3324⟩,⟨Z660,Z1438,Z2341,Z3670⟩,⟨(R Z829 u76 76),(R (R Z1629 u31 31) u64 64),(R u55 Z2701 55),Z3909⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4017,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u55 Z1142 55),(R u104 Z2052 104),Z3071⟩,⟨⟨Z519,Z4121,Z519,Z519⟩,(R u18 Z1302 18),Z2224,Z3439⟩,⟨Z720,Z1480,Z2370,Z3756⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1669 1) 34),(R Z2800 u117 117),(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z287,Z4036,Z287,Z287⟩,Z1196,Z2094,(R Z3123 u128 128)⟩,⟨⟨(R Z560 u76 76),Z4140,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1344,(R Z2271 u76 76),Z3505⟩,⟨Z779,Z1503,(R (R Z2484 u111 111) u128 128),Z3840⟩,⟨Z970,(R u115 (R u103 Z1789 103) 115),Z2922,Z3951⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4057,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1224,(R u34 Z2125 34),Z3212⟩,⟨⟨Z633,Z4163,Z633,Z633⟩,Z1399,Z2320,Z3613⟩,⟨Z795,Z1535,(R u115 Z2640 115),Z3875⟩,⟨Z1032,Z1860,Z2962,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3979,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,(R u103 Z1893 103),Z2977⟩,⟨⟨(R u1 Z424 1),Z4063,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1232,(R u98 Z2148 98),(R Z3224 u128 128)⟩,⟨Z647,Z1407,(R Z2326 u111 111),Z3619⟩,⟨Z807,Z1541,(R (R u115 Z2646 115) u119 119),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1114 82),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3016⟩,⟨⟨(R Z484 u2 2),(R Z4093 u117 117),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1280,Z2200,Z3337⟩,⟨Z678,(R Z1445 u76 76),Z2357,Z3716⟩,⟨(R u82 (R u65 Z859 65) 82),Z1644,(R u55 Z2713 55),Z3916⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4024,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1177 u95 95) u119 119),(R u104 Z2057 104),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z530,(R Z4128 u117 117),Z530,Z530⟩,(R u82 Z1319 82),Z2231,Z3462⟩,⟨(R (R Z747 u31 31) u47 47),Z1491,Z2378,Z3763⟩,⟨Z934,(R u98 Z1736 98),(R u63 (R u55 Z2821 55) 63),(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z305,Z4043,Z305,Z305⟩,Z1210,Z2103,(R u127 Z3163 127)⟩,⟨⟨Z581,Z4147,Z581,Z581⟩,Z1369,Z2285,Z3559⟩,⟨Z784,Z1513,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R u18 Z982 18),(R u34 Z1802 34),Z2942,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3983,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1076,(R u34 Z1922 34),Z2992⟩,⟨⟨(R u65 Z441 65),Z4069,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1248,(R u98 Z2157 98),(R Z3229 u128 128)⟩,⟨Z652,Z1414,Z2330,Z3635⟩,⟨Z817,Z1547,(R u115 Z2679 115),Z3900⟩⟩,⟨⟨⟨Z158,Z4010,Z158,Z158⟩,(R u82 Z1121 82),(R u104 (R u103 Z2042 103) 104),(R u127 Z3051 127)⟩,⟨⟨Z504,Z4101,Z504,Z504⟩,Z1286,Z2216,Z3385⟩,⟨Z705,Z1455,Z2362,Z3724⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1654 u95 95) u128 128),Z2761,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4029 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2076,Z3112⟩,⟨⟨Z551,Z4132,Z551,Z551⟩,(R u82 Z1328 82),Z2250,Z3488⟩,⟨Z751,(R Z1495 u95 95),(R (R (R Z2456 u40 40) u47 47) u64 64),Z3793⟩,⟨Z951,(R u98 Z1742 98),(R u55 Z2866 55),Z3942⟩⟩,⟨⟨⟨Z353,Z4048,Z353,Z353⟩,Z1214,(R Z2112 u97 97),Z3196⟩,⟨⟨Z621,Z4151,Z621,Z621⟩,Z1381,(R (R Z2302 u47 47) u61 61),Z3578⟩,⟨Z788,Z1527,(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R u82 Z998 82),(R u98 Z1827 98),Z2946,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3988,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1087 18),(R u98 Z1936 98),Z2998⟩,⟨⟨(R u65 Z449 65),Z4075,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1262,(R u98 Z2163 98),Z3318⟩,⟨Z657,Z1427,Z2335,Z3642⟩,⟨(R Z824 u76 76),Z1606,Z2690,Z3904⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4014,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1135,(R u104 (R u103 Z2046 103) 104),(R u127 (R u115 Z3061 115) 127)⟩,⟨⟨Z513,Z4117,Z513,Z513⟩,(R u18 Z1296 18),(R Z2221 u111 111),Z3432⟩,⟨Z713,(R (R Z1471 u31 31) u61 61),Z2367,Z3739⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1663 1) 34),Z2793,(R Z3925 u76 76)⟩⟩,⟨⟨⟨Z275,Z4033,Z275,Z275⟩,Z1190,Z2089,(R Z3119 u128 128)⟩,⟨⟨Z557,Z4137,Z557,Z557⟩,(R u82 Z1334 82),Z2257,Z3495⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1500,(R u104 Z2472 104),Z3833⟩,⟨(R u115 Z962 115),(R u103 Z1777 103),(R u104 Z2904 104),Z3946⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4054,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1218,Z2117,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z630,(R Z4160 u117 117),Z630,Z630⟩,(R Z1393 u95 95),Z2310,Z3593⟩,⟨Z792,Z1532,(R u115 Z2629 115),Z3868⟩,⟨(R u82 Z1010 82),(R u104 (R u98 Z1838 98) 104),Z2959,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3997,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),(R u104 (R u98 Z1944 98) 104),Z3007⟩,⟨⟨Z459,Z4081,Z459,Z459⟩,Z1268,(R Z2192 u47 47),Z3325⟩,⟨Z663,(R Z1441 u76 76),Z2343,Z3671⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1630 u31 31) u64 64),(R u55 Z2703 55),Z3911⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4018,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u55 Z1145 55),(R u104 Z2053 104),Z3087⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,(R u18 Z1303 18),Z2227,Z3445⟩,⟨Z721,Z1481,Z2371,Z3758⟩,⟨(R u82 Z912 82),(R u34 Z1714 34),(R Z2802 u117 117),(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4039,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1199,Z2096,(R u127 Z3151 127)⟩,⟨⟨(R Z561 u76 76),(R Z4143 u117 117),(R Z561 u76 76),(R Z561 u76 76)⟩,(R (R Z1363 u31 31) u59 59),(R Z2273 u76 76),Z3521⟩,⟨Z780,Z1504,Z2488,Z3841⟩,⟨(R u18 Z971 18),(R u103 Z1790 103),(R (R Z2933 u59 59) u61 61),Z3952⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4058,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1225,(R u34 Z2126 34),Z3220⟩,⟨⟨Z634,Z4164,Z634,Z634⟩,Z1400,Z2322,Z3614⟩,⟨Z796,Z1536,(R (R u115 Z2641 115) u119 119),Z3876⟩,⟨Z1038,Z1872,Z2964,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1071 u117 117),(R (R Z1903 u97 97) u117 117),Z2978⟩,⟨⟨(R u1 Z426 1),Z4064,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1233,(R u98 Z2151 98),(R Z3225 u128 128)⟩,⟨Z648,Z1411,Z2327,Z3620⟩,⟨Z811,Z1542,Z2647,Z3896⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4007 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),(R u104 (R u103 Z2039 103) 104),(R u127 Z3045 127)⟩,⟨⟨Z491,Z4095,Z491,Z491⟩,Z1282,Z2205,Z3339⟩,⟨Z690,(R Z1446 u76 76),Z2358,Z3718⟩,⟨(R u82 (R u65 Z862 65) 82),Z1646,(R u55 Z2716 55),Z3917⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4025,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1178 u71 71) u119 119),(R u104 Z2063 104),Z3101⟩,⟨⟨Z531,Z4129,Z531,Z531⟩,(R u82 Z1322 82),Z2232,Z3463⟩,⟨(R (R Z748 u31 31) u47 47),Z1492,Z2379,Z3764⟩,⟨(R Z940 u51 51),(R u98 Z1737 98),Z2859,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z308,(R Z4045 u117 117),Z308,Z308⟩,Z1211,Z2106,(R u127 Z3166 127)⟩,⟨⟨Z588,Z4148,Z588,Z588⟩,Z1370,(R (R Z2297 u47 47) u61 61),Z3572⟩,⟨Z785,Z1514,(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨(R u18 Z983 18),(R u34 Z1813 34),Z2943,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1077 18),(R u34 Z1924 34),Z2994⟩,⟨⟨(R u65 Z443 65),Z4070,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1256,(R u98 Z2158 98),(R u127 Z3253 127)⟩,⟨Z653,Z1421,Z2331,Z3637⟩,⟨Z818,Z1548,(R u115 Z2680 115),Z3901⟩⟩,⟨⟨⟨Z159,Z4011,Z159,Z159⟩,Z1129,(R u104 (R u103 Z2043 103) 104),(R u127 (R u115 Z3055 115) 127)⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4114,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,Z1288,(R Z2217 u111 111),Z3399⟩,⟨Z706,Z1464,Z2363,Z3733⟩,⟨(R u82 Z901 82),(R (R Z1655 u95 95) u128 128),Z2762,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4030,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1182,Z2080,Z3113⟩,⟨⟨Z554,Z4133,Z554,Z554⟩,(R u82 Z1329 82),Z2252,Z3489⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1496 u95 95),(R (R Z2458 u47 47) u64 64),Z3794⟩,⟨(R u115 Z952 115),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u104 Z2897 104),Z3943⟩⟩,⟨⟨⟨(R Z378 u40 40),Z4049,(R Z378 u40 40),(R Z378 u40 40)⟩,Z1215,(R Z2114 u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z622,Z4152,Z622,Z622⟩,(R Z1389 u95 95),Z2307,Z3579⟩,⟨Z789,Z1528,(R u98 (R u82 Z2586 82) 98),Z3863⟩,⟨(R u82 Z1000 82),(R u98 Z1828 98),Z2955,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1088 18),(R u98 Z1937 98),Z3001⟩,⟨⟨(R u65 Z450 65),Z4076,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1264,Z2166,Z3321⟩,⟨Z658,Z1429,Z2337,Z3644⟩,⟨(R Z825 u76 76),(R Z1627 u31 31),Z2691,Z3907⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4015,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u55 Z1136 55),(R u104 (R u103 Z2047 103) 104),(R u127 (R u115 Z3062 115) 127)⟩,⟨⟨Z517,(R Z4119 u117 117),Z517,Z517⟩,(R u18 Z1297 18),(R Z2222 u111 111),Z3434⟩,⟨Z718,(R (R Z1473 u31 31) u61 61),Z2368,Z3741⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1666 1) 34),Z2794,(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z276,Z4034,Z276,Z276⟩,Z1191,Z2091,(R Z3120 u128 128)⟩,⟨⟨Z558,Z4138,Z558,Z558⟩,Z1337,Z2261,Z3496⟩,⟨Z777,Z1501,(R u104 Z2476 104),Z3835⟩,⟨(R u115 Z963 115),(R u115 (R u103 Z1778 103) 115),(R (R Z2907 u119 119) u128 128),Z3947⟩⟩,⟨⟨⟨Z406,Z4055,Z406,Z406⟩,Z1222,(R u34 Z2119 34),Z3208⟩,⟨⟨Z631,(R Z4161 u117 117),Z631,Z631⟩,Z1394,Z2311,Z3595⟩,⟨Z793,Z1533,(R u115 Z2630 115),Z3873⟩,⟨(R u82 Z1011 82),(R u98 Z1839 98),Z2960,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1108 82),(R u98 Z1948 98),Z3010⟩,⟨⟨Z460,Z4083,Z460,Z460⟩,Z1273,(R (R Z2193 u47 47) u59 59),Z3327⟩,⟨Z664,Z1442,Z2345,Z3697⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1631 u31 31) u64 64),(R u55 Z2704 55),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4019,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u55 Z1148 55),(R u104 Z2054 104),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z524,Z4123,Z524,Z524⟩,(R u18 Z1305 18),Z2228,Z3452⟩,⟨Z722,Z1482,Z2374,Z3759⟩,⟨(R u82 Z914 82),(R u34 Z1719 34),(R Z2804 u117 117),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4040,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1200,Z2097,(R u127 Z3153 127)⟩,⟨⟨(R Z562 u76 76),(R Z4144 u117 117),(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R Z1364 u31 31) u59 59),(R Z2274 u76 76),Z3525⟩,⟨Z781,Z1507,(R Z2511 u51 51),Z3842⟩,⟨(R u18 Z972 18),(R u115 (R u103 Z1791 103) 115),(R (R Z2934 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z4060 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1226,(R u34 Z2132 34),Z3221⟩,⟨⟨Z643,Z4165,Z643,Z643⟩,Z1401,(R Z2323 u111 111),Z3615⟩,⟨Z797,Z1538,(R (R u115 Z2642 115) u119 119),Z3878⟩,⟨Z1046,(R Z1875 u39 39),Z2965,(R Z3976 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
