import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2546039 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 133051376877596) (lf 155659) (lf 155659)) (lf 1417379) (lf 50033081294923) (lf 1941677)) (node (node (lf 25840603766799) (lf 131953610063926) (lf 25840603766799) (lf 25840603766799)) (lf 4094042157) (lf 132506252353737) (lf 136905641107641)) (node (lf 14161240211) (lf 12282388627) (lf 53332287332377) (lf 3506479)) (node (lf 10551681742394114621454) (lf 1581121) (lf 13060808269526108487714) (lf 3482023))) (node (node (node (lf 4764852231) (lf 133051511095326) (lf 4764852231) (lf 4764852231)) (lf 100617059377319) (lf 14832771277) (lf 62129454063665)) (node (node (lf 113809185431687) (lf 737347) (lf 113809185431687) (lf 113809185431687)) (lf 1360112928808026126) (lf 133605092925651) (lf 1958111)) (node (lf 30238650327047) (lf 12416622741) (lf 6241869851) (lf 3522881)) (node (lf 999886538786652302) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 9663873040))) (node (node (node (lf 9740205152083120300038) (lf 15033172003) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3825541159) (lf 122609439694991) (lf 1990771)) (node (node (lf 44531361898505) (lf 14362034262) (lf 44531361898505) (lf 44531361898505)) (lf 35737416572945) (lf 16443449557) (lf 3326217)) (node (lf 48929945346057) (lf 101167352037526) (lf 15101304989) (lf 3424599)) (node (lf 53328528777233) (lf 118211393167559) (lf 136905372803303) (lf 136349106503696))) (node (node (node (lf 13624369291) (lf 123156980039726) (lf 13624369291) (lf 13624369291)) (lf 15637749897) (lf 62128917192777) (lf 16712114419)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 122609976631495) (lf 3522847)) (node (lf 10671579283) (lf 136902151184553) (lf 1585320401054597152) (lf 3309923)) (node (lf 864779649745649808) (lf 5973352521) (lf 15906660555) (lf 16107044888)))) (node (node (node (node (lf 1138823) (lf 95668115193886) (lf 1138823) (lf 1138823)) (lf 1876137) (lf 13893197963) (lf 15906480301)) (node (node (lf 43432789794827) (lf 113262583201856) (lf 43432789794827) (lf 43432789794827)) (lf 11879686315) (lf 8855446076609906966728) (lf 136905573990584)) (node (lf 10182981059645553156114) (lf 8929043885775664726162) (lf 123709622509781) (lf 3326259)) (node (lf 1288046537603203086) (lf 1441187618913386528) (lf 860261) (lf 3309941))) (node (node (node (lf 10134560903) (lf 12214255651) (lf 10134560903) (lf 10134560903)) (lf 127004935774343) (lf 14832738445) (lf 1657386792259289136)) (node (node (lf 96217938911371) (lf 16107044931) (lf 96217938911371) (lf 96217938911371)) (lf 1071953480082866318) (lf 133055135768722) (lf 3195139)) (node (lf 118209782145171) (lf 30239992635415) (lf 12765561280206010400794) (lf 3293509)) (node (lf 35736342749213) (lf 1745101) (lf 1071984270166999238) (lf 95667175669776))) (node (node (node (lf 110512261177481) (lf 15436374118) (lf 110512261177481) (lf 110512261177481)) (lf 7046832169) (lf 8781650092566125297806) (lf 7718199347)) (node (node (lf 82209907429036952849072136) (lf 126458199326806) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524526737) (lf 16443416725) (lf 3490065)) (node (lf 1269787) (lf 35737953558553) (lf 15101321431) (lf 3359067)) (node (lf 53330676293657) (lf 118210990497927) (lf 136904835915945) (lf 1335320))) (node (node (node (lf 42333143965709) (lf 131953073193006) (lf 42333143965709) (lf 42333143965709)) (lf 11745468587) (lf 123709085573325) (lf 16443662517)) (node (node (lf 1812127763) (lf 15436914790) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497320616) (lf 999917878962176150) (lf 3260709)) (node (lf 51129237069845) (lf 1116998273120780456) (lf 123710025212065) (lf 3457383)) (node (lf 1008911880453062800) (lf 7047028745) (lf 15235375275) (lf 10940022812)))) (node (node (node (node (lf 1335435) (lf 113260301500446) (lf 1335435) (lf 1335435)) (lf 1026919682631073954) (lf 6241787981) (lf 16175194287)) (node (node (lf 43433863536647) (lf 12885729344) (lf 43433863536647) (lf 43433863536647)) (lf 15906250925) (lf 8855446076609906933904) (lf 25368084570)) (node (lf 17044108140563) (lf 3557187605) (lf 136903762043081) (lf 3506487)) (node (lf 122606352326807) (lf 12953518240) (lf 1908965) (lf 3424633))) (node (node (node (lf 11208351879) (lf 548899) (lf 11208351879) (lf 11208351879)) (lf 127005875298439) (lf 43435743043599) (lf 132507057856689)) (node (node (lf 113810124955783) (lf 13825163342) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622125) (lf 6241853525) (lf 3326211)) (node (lf 118209782145159) (lf 1396146674501730326) (lf 53332555816989) (lf 3342667)) (node (lf 53328528793625) (lf 1630279) (lf 1071983720075411622) (lf 113259361976336))) (node (node (node (lf 2885902347) (lf 16241680498) (lf 2885902347) (lf 2885902347)) (lf 12416524455) (lf 62127843434573) (lf 133605898215603)) (node (node (lf 114910844559501) (lf 15033172058) (lf 114910844559501) (lf 114910844559501)) (lf 132503030849705) (lf 1540279456911474710) (lf 3424537)) (node (lf 50029859659795) (lf 35737953443865) (lf 14967038111) (lf 3375457)) (node (lf 123705863954589) (lf 127007486173319) (lf 132506789159081) (lf 548888))) (node (node (node (lf 112711552966797) (lf 12214362166) (lf 112711552966797) (lf 112711552966797)) (lf 11745452171) (lf 132505178595529) (lf 9150688575524852891828)) (node (node (lf 5570453523) (lf 16242221170) (lf 5570453523) (lf 5570453523)) (lf 8855301943827363070096) (lf 1777753) (lf 3309863)) (node (lf 8117288054694580748428) (lf 1458346) (lf 123709890896033) (lf 3178861)) (node (lf 811043) (lf 14564335817) (lf 129757540335786) (lf 10469531676)))) (node (node (node (node (lf 1543577607) (lf 10604027934) (lf 1543577607) (lf 1543577607)) (lf 30239724199943) (lf 14027432139) (lf 16040911055)) (node (node (lf 96216999387275) (lf 133053792796736) (lf 96216999387275) (lf 96216999387275)) (lf 26941189316623) (lf 63227757764691) (lf 1999068)) (node (lf 47830836387863) (lf 7852236853) (lf 1117012018962530504) (lf 3375425)) (node (lf 720663361889681550) (lf 614467) (lf 57731273252903) (lf 3187075))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (lf 8486322021408760414342) (lf 1504246261309030414) (lf 1085498367919587504)) (node (node (lf 7600842263877932630150) (lf 126457662455886) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 35737416622097) (lf 14564368595) (lf 3514795)) (node (lf 963870385950048390) (lf 100617327796375) (lf 15101305045) (lf 3490127)) (node (lf 18143888220177) (lf 56630151012359) (lf 66527500755017) (lf 15369109520))) (node (node (node (lf 10403045515) (lf 11677491246) (lf 10403045515) (lf 10403045515)) (lf 11879653513) (lf 53331750412305) (lf 133605831098546)) (node (node (lf 7674638247921714299016) (lf 16107044954) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766673) (lf 119311441748167) (lf 3359007)) (node (lf 87421711769739) (lf 106115288719529) (lf 53332287299617) (lf 3514795)) (node (lf 106113677893777) (lf 1646665) (lf 9150634525732254580904) (lf 15033171992))) (node (node (node (lf 17043571204107) (lf 123157516910646) (lf 17043571204107) (lf 17043571204107)) (lf 3288703019) (lf 132505178595473) (lf 1693419988130136120)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 66526963769431) (lf 3309867)) (node (lf 990879889489035404) (lf 11946770586) (lf 1013431976714698912) (lf 3285391)) (node (lf 1859747) (lf 14564270217) (lf 1974509) (lf 123155772080156))))) (node (node (node (node (node (lf 548875) (lf 136349911810076) (lf 548875) (lf 548875)) (lf 1482915) (lf 50033081278475) (lf 16175177933)) (node (node (lf 43432789811215) (lf 133053121708086) (lf 43432789811215) (lf 43432789811215)) (lf 7315267629) (lf 123709085524113) (lf 136904835801273)) (node (lf 14161436819) (lf 16308953267) (lf 66526963769417) (lf 3522863)) (node (lf 1288047087694594070) (lf 35738222010417) (lf 16309346531) (lf 3506545))) (node (node (node (lf 2617434119) (lf 136350046027806) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 15906513101) (lf 1657386792527921232)) (node (node (lf 96217938927759) (lf 15033172035) (lf 96217938927759) (lf 96217938927759)) (lf 97318524510375) (lf 133604958691475) (lf 1949918)) (node (lf 47832447049751) (lf 16443187381) (lf 6107586635) (lf 3547567)) (node (lf 1318945) (lf 1679561) (lf 128108608413863) (lf 85771570872336))) (node (node (node (lf 9740205152083657170950) (lf 15033720928) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 2751782921) (lf 8781650092566125297862) (lf 7852679251)) (node (node (lf 44532435656719) (lf 123159664394326) (lf 44532435656719) (lf 44532435656719)) (lf 62126769446953) (lf 14564368533) (lf 3293453)) (node (lf 48932092846089) (lf 100617260679318) (lf 14832803997) (lf 3473751)) (node (lf 53330676293661) (lf 127007486189767) (lf 132506789404873) (lf 10469212184))) (node (node (node (lf 13624500363) (lf 11677769774) (lf 13624500363) (lf 13624500363)) (lf 8560118009301034123400) (lf 53331750363153) (lf 136905641320661)) (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 122609976631447) (lf 3178789)) (node (lf 10671579275) (lf 864792845495992488) (lf 12986944727638820388896) (lf 3342691)) (node (lf 1008894837821505680) (lf 7047094345) (lf 15906660523) (lf 16241279000)))) (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (lf 1482925) (lf 113263389532298) (lf 1974511)) (node (node (lf 43433863536651) (lf 117660629778496) (lf 43433863536651) (lf 43433863536651)) (lf 11611234445) (lf 8265082710607389065360) (lf 136904768684216)) (node (lf 99516339626131) (lf 1482805) (lf 136903762043093) (lf 3359031)) (node (lf 88521357615255) (lf 1441187618644951072) (lf 893029) (lf 3342709))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (lf 100617059360903) (lf 15906480269) (lf 132507192074417)) (node (node (lf 113810124955787) (lf 16241279043) (lf 113810124955787) (lf 113810124955787)) (lf 1071953480082833550) (lf 1744981) (lf 3227907)) (node (lf 100615985488007) (lf 11437233557518980268054) (lf 1810525) (lf 3342661)) (node (lf 53328528793629) (lf 1876173) (lf 1071984270166999206) (lf 100065222246416))) (node (node (node (lf 1138699) (lf 16107044899) (lf 1138699) (lf 1138699)) (lf 7046897705) (lf 8781650092566125265038) (lf 134706483716307)) (node (node (lf 97316511015053) (lf 131955757547606) (lf 97316511015053) (lf 97316511015053)) (lf 132503030849709) (lf 1761367) (lf 3522833)) (node (lf 17044376608787) (lf 66524816023607) (lf 15101321423) (lf 3539291)) (node (lf 53330676293649) (lf 127007083520135) (lf 128108608430249) (lf 11677319192))) (node (node (node (lf 9887797121271134789642) (lf 133052584837166) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11745468587) (lf 132505178595533) (lf 16712114389)) (node (node (lf 3422740499) (lf 16107044965) (lf 3422740499) (lf 3422740499)) (lf 8855234388183685070992) (lf 972895731106496662) (lf 3309861)) (node (lf 121506840682651) (lf 1116998273120764072) (lf 123710025113761) (lf 3506535)) (node (lf 319523) (lf 14027399367) (lf 130857723248842) (lf 95667980976156)))) (node (node (node (node (lf 1335443) (lf 117658348077086) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 7315529805) (lf 1958119)) (node (node (lf 43433863667727) (lf 15369502784) (lf 43433863667727) (lf 43433863667727)) (lf 15906218125) (lf 8855446076609772716176) (lf 16443613405)) (node (lf 30238247673875) (lf 7852171315) (lf 136904298930389) (lf 3522871)) (node (lf 87421577519247) (lf 12953452704) (lf 1941733) (lf 3449251))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 6715398561535624495238) (lf 1504246261309063238) (lf 132507057660081)) (node (node (lf 113811198697607) (lf 123159127523406) (lf 113811198697607) (lf 113811198697607)) (lf 62125695688749) (lf 7852466261) (lf 3350935)) (node (lf 819742003734659206) (lf 1396146124410372118) (lf 53332555767837) (lf 3359055)) (node (lf 35736342749201) (lf 47834058006599) (lf 1908841) (lf 117657408552976))) (node (node (node (lf 5033517067) (lf 16644333688) (lf 5033517067) (lf 5033517067)) (lf 11342766217) (lf 53331750412361) (lf 134156727894226)) (node (node (lf 114910844690577) (lf 827482) (lf 114910844690577) (lf 114910844690577)) (lf 106114751783057) (lf 1540279456911376406) (lf 3490073)) (node (lf 50029859659787) (lf 66524816023577) (lf 14966972575) (lf 3440993)) (node (lf 106113677910161) (lf 127008023044231) (lf 136904835670185) (lf 13825064984))) (node (node (node (lf 918828891648401546) (lf 113261912113206) (lf 918828891648401546) (lf 918828891648401546)) (lf 1433771) (lf 114912858284177) (lf 2039929)) (node (node (lf 10134659219) (lf 16644874360) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 53332287348821) (lf 3326247)) (node (lf 990879889489084564) (lf 1458330) (lf 123709622460577) (lf 3244397)) (node (lf 1368227) (lf 15638077641) (lf 130857051963562) (lf 113260167282716)))) (node (node (node (node (lf 4764803079) (lf 15369224222) (lf 4764803079) (lf 4764803079)) (lf 56628540203047) (lf 14832738507) (lf 16040911023)) (node (node (lf 113809185431691) (lf 136352327729216) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899417126) (lf 63228026216531) (lf 1933532)) (node (lf 30238247673863) (lf 7852171285) (lf 1117015867454554312) (lf 3440961)) (node (lf 999887088878043286) (lf 680003) (lf 1612345848116297798) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 14362632278) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486322024707295297670) (lf 1504245711217672206) (lf 1085498367919390896)) (node (node (lf 7600842271574581174410) (lf 131955220676686) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 62126769446959) (lf 14832804051) (lf 3547567)) (node (lf 963870386419851398) (lf 828762948696850582) (lf 123709890928797) (lf 3539279)) (node (lf 35736342732825) (lf 98530627489893313900199942) (lf 66528037642313) (lf 126453501706256))) (node (node (node (lf 11476787339) (lf 113261375242286) (lf 11476787339) (lf 11476787339)) (lf 15637815465) (lf 62127843434513) (lf 2007157)) (node (node (lf 7674638256168252850316) (lf 16241279066) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607917) (lf 119311441748119) (lf 3440927)) (node (lf 10671595675) (lf 136902151184567) (lf 1585320401323098192) (lf 3539297)) (node (lf 123705863938193) (lf 5436416071) (lf 9150666052578913616040) (lf 827416))) (node (node (node (lf 25839664226315) (lf 12214640694) (lf 25839664226315) (lf 25839664226315)) (lf 4094009387) (lf 132506252353741) (lf 1693419987324829752)) (node (node (lf 12013723795) (lf 133057014022256) (lf 12013723795) (lf 12013723795)) (lf 133602945179827) (lf 53332287348761) (lf 3359023)) (node (lf 1302559) (lf 35738221977629) (lf 1013431976446263456) (lf 3375473)) (node (lf 434221) (lf 15638012041) (lf 16175177933) (lf 15369207836))))) (node (node (node (node (node (lf 548883) (lf 10603487262) (lf 548883) (lf 548883)) (lf 1417385) (lf 12175256454401242972170) (lf 16175177901)) (node (node (lf 43433863553039) (lf 136351656640566) (lf 43433863553039) (lf 43433863553039)) (lf 7315365933) (lf 132505178546321) (lf 136905574121688)) (node (lf 1220629) (lf 133602945163411) (lf 53332287234073) (lf 3277107)) (node (lf 1288047087694594062) (lf 1441187618913452080) (lf 1089997568963535010) (lf 3539313))) (node (node (node (lf 4765048839) (lf 11677319203) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 14027432077) (lf 1657386792527921200)) (node (node (lf 113810124972175) (lf 827459) (lf 113810124972175) (lf 113810124972175)) (lf 97318524477583) (lf 133605092909203) (lf 3162371)) (node (lf 100615985488019) (lf 1499191) (lf 6107586587) (lf 3178821)) (node (lf 18144022470681) (lf 1745097) (lf 131407143526567) (lf 86871082516496))) (node (node (node (lf 110510650499207) (lf 1876131) (lf 110510650499207) (lf 110510650499207)) (lf 3825606697) (lf 8191291231262545068174) (lf 7852679219)) (node (node (lf 44533509398537) (lf 14362124374) (lf 44533509398537) (lf 44533509398537)) (lf 62126769446929) (lf 16443482325) (lf 3244303)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 14832738461) (lf 3490135)) (node (lf 35736342700049) (lf 113812943986823) (lf 132506789404841) (lf 10603446296))) (node (node (node (lf 15944059559947) (lf 15369355310) (lf 15944059559947) (lf 15944059559947)) (lf 1400875) (lf 62128917192721) (lf 136905641320629)) (node (node (lf 3422724115) (lf 133055940280416) (lf 3422724115) (lf 3422724115)) (lf 132504104607889) (lf 122609976533143) (lf 3195173)) (node (lf 711654513434574986) (lf 1116998273120780468) (lf 123710025212121) (lf 3359079)) (node (lf 1008911880453079196) (lf 5436416009) (lf 15906463915) (lf 16643981336)))) (node (node (node (node (lf 1335431) (lf 105563719991326) (lf 1335431) (lf 1335431)) (lf 1876141) (lf 1679437) (lf 16175194343)) (node (node (lf 25840603750407) (lf 12885639232) (lf 25840603750407) (lf 25840603750407)) (lf 15906218155) (lf 8855378520966094717072) (lf 1121530463204868280)) (node (lf 116560313360530) (lf 3825639475) (lf 123709622509769) (lf 3424567)) (node (lf 88521357615247) (lf 106115288670369) (lf 958565) (lf 3252619))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 127005875364007) (lf 1695823) (lf 132507191877809)) (node (node (lf 113811198697611) (lf 16643981379) (lf 113811198697611) (lf 113811198697611)) (lf 1071952929991475342) (lf 6241820755) (lf 3285391)) (node (lf 118208171532423) (lf 1396146674501828646) (lf 53332555817045) (lf 3162439)) (node (lf 18144022437905) (lf 1876181) (lf 8781695141208057757862) (lf 105562780467216))) (node (node (node (lf 1812062219) (lf 16107462768) (lf 1812062219) (lf 1812062219)) (lf 7046766601) (lf 8781650092016033906830) (lf 134706483716275)) (node (node (lf 114908697059469) (lf 133055269191766) (lf 114908697059469) (lf 114908697059469)) (lf 106114751783081) (lf 47834326425623) (lf 3178773)) (node (lf 17044376608779) (lf 66524279136281) (lf 15101321375) (lf 3244381)) (node (lf 88521357631633) (lf 127008023109831) (lf 136905372803273) (lf 12214255640))) (node (node (node (lf 86321394720907) (lf 136351119769646) (lf 86321394720907) (lf 86321394720907)) (lf 11611234443) (lf 114912858316945) (lf 16712114357)) (node (node (lf 3422773267) (lf 16108003440) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497320592) (lf 999917878962077846) (lf 3326245)) (node (lf 121506572230797) (lf 12013887643) (lf 123709890961617) (lf 3539303)) (node (lf 352291) (lf 14564270279) (lf 130857723248810) (lf 100066027552796)))) (node (node (node (node (lf 89070240874630) (lf 10603937822) (lf 89070240874630) (lf 89070240874630)) (lf 30239724216359) (lf 7315628109) (lf 1958095)) (node (node (lf 81605370651179753903570950) (lf 126456722931776) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1062946280693907596) (lf 1728595) (lf 16376496348)) (node (lf 17044108140551) (lf 4094107701) (lf 136904298930377) (lf 3277117)) (node (lf 122606218076311) (lf 106115221553312) (lf 2007269) (lf 3506553))) (node (node (node (lf 11208417415) (lf 13825064995) (lf 11208417415) (lf 11208417415)) (lf 8486322024707362447522) (lf 12322785372643846045710) (lf 132506789224625)) (node (node (lf 113811198828687) (lf 13825253454) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622121) (lf 7852499029) (lf 3449251)) (node (lf 963857191810515078) (lf 101717107957927) (lf 53332555702301) (lf 3440975)) (node (lf 53328528793617) (lf 56630687948871) (lf 66528037642343) (lf 9664413712))) (node (node (node (lf 9597722763) (lf 100067235512366) (lf 9597722763) (lf 9597722763)) (lf 15637749927) (lf 62127843434569) (lf 134156727894194)) (node (node (lf 6493974569610265067656) (lf 1876058) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607919) (lf 1540278906820018198) (lf 3522841)) (node (lf 10404368996933625331722) (lf 106115288719541) (lf 1008928926440472734) (lf 3473761)) (node (lf 123705863954577) (lf 963883583378350214) (lf 9150666052579048063144) (lf 14362001432))) (node (node (node (lf 918828892453707914) (lf 117659958689846) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745452171) (lf 132506252353743) (lf 1693419988130267224)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 63225610018867) (lf 66526426882133) (lf 3162411)) (node (lf 990879889489084556) (lf 1392794) (lf 1013431976714764496) (lf 3309933)) (node (lf 1400995) (lf 14027399305) (lf 1941613) (lf 117658213859356)))) (node (node (node (node (lf 1543626759) (lf 126454441230366) (lf 1543626759) (lf 1543626759)) (lf 88858040197222780681601030) (lf 15906480331) (lf 16040714415)) (node (node (lf 87420906365063) (lf 13825065027) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899417102) (lf 50033618214931) (lf 16376496348)) (node (lf 47830433718279) (lf 12416622771) (lf 6241869907) (lf 3473729)) (node (lf 999887088878043278) (lf 811075) (lf 1612345848116297766) (lf 3342715))) (node (node (node (lf 1122313) (lf 737315) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 114912858300559) (lf 1085498367650955440)) (node (node (lf 7600842271574581174406) (lf 133054732320846) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 62125695688721) (lf 16443416787) (lf 3211529)) (node (lf 48930482233367) (lf 101167352135846) (lf 15101305037) (lf 3244369)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 66528037642281) (lf 131951059927056))) (node (node (node (lf 13624270987) (lf 117659421818926) (lf 13624270987) (lf 13624270987)) (lf 12416524425) (lf 62128917192781) (lf 66528306159669)) (node (node (lf 7674638256168252850312) (lf 16643981402) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 122610110881991) (lf 3473695)) (node (lf 10537361555) (lf 136901614297257) (lf 1585320401323098144) (lf 3162467)) (node (lf 123708011454621) (lf 7047028807) (lf 16040960227) (lf 1875992))) (node (node (node (lf 25839664226311) (lf 15369420854) (lf 25839664226311) (lf 25839664226311)) (lf 3020251149) (lf 123709085556881) (lf 136905641238745)) (node (node (lf 14161207443) (lf 136355548954736) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 66526426882073) (lf 3440943)) (node (lf 17044242358287) (lf 35738221912093) (lf 1013430876934635680) (lf 3441009)) (node (lf 10773348927599370633250) (lf 8560262142083443769480) (lf 16175177901) (lf 126454307012636))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10940039198) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482921) (lf 13893214411) (lf 132507057627309)) (node (node (lf 25840603750411) (lf 12885450816) (lf 25840603750411) (lf 25840603750411)) (lf 7315234829) (lf 132506252353681) (lf 136905574121656)) (node (lf 15944596496403) (lf 16308920467) (lf 66526963769369) (lf 3309875)) (node (lf 1288047087694561294) (lf 1441187618913452064) (lf 827491) (lf 3178869))) (node (node (node (lf 9597689991) (lf 11678277678) (lf 9597689991) (lf 9597689991)) (lf 127005875314855) (lf 15906611405) (lf 1657386792527724592)) (node (node (lf 113811198713999) (lf 15435874371) (lf 113811198713999) (lf 113811198713999)) (lf 1071953480082866342) (lf 117661972979858) (lf 3187075)) (node (lf 118208171532435) (lf 31339772698647) (lf 6107521051) (lf 3227973)) (node (lf 18144022470673) (lf 1876169) (lf 127008828350631) (lf 10939924496))) (node (node (node (lf 110512261111943) (lf 15435874339) (lf 110512261111943) (lf 110512261111943)) (lf 3288670217) (lf 8781587041621250719886) (lf 64329148424243)) (node (node (lf 82209907429036952849072140) (lf 15369683030) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783085) (lf 14832803989) (lf 3457297)) (node (lf 84628054252200188107210760) (lf 35737953558569) (lf 1008927826794610844) (lf 3539287)) (node (lf 53328528744465) (lf 127008023060679) (lf 136904835915977) (lf 286744))) (node (node (node (lf 24740957921293) (lf 126455514972206) (lf 24740957921293) (lf 24740957921293)) (lf 1342096881098178570) (lf 101553310987325458780586000) (lf 16443662549)) (node (node (lf 5570207763) (lf 136354475212896) (lf 5570207763) (lf 5570207763)) (lf 7084346957107568115856) (lf 999917878962176198) (lf 3227941)) (node (lf 1286173) (lf 1116994424628740264) (lf 123710025212113) (lf 3424615)) (node (lf 1008911880453079184) (lf 7047159881) (lf 16040878251) (lf 86871887822876)))) (node (node (node (node (lf 1204363) (lf 10603749406) (lf 1204363) (lf 1204363)) (lf 1876149) (lf 5167996941) (lf 16175194319)) (node (node (lf 43432789794823) (lf 123158187999296) (lf 43432789794823) (lf 43432789794823)) (lf 11879686285) (lf 8855446076609906966672) (lf 942171)) (node (lf 1237015) (lf 4094074931) (lf 136904298930391) (lf 3473719)) (node (lf 122606352326811) (lf 12953518256) (lf 1876195) (lf 3375481))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (lf 127005338427527) (lf 44535523139655) (lf 132507057856721)) (node (node (lf 96217938911367) (lf 117661569302606) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 5704933397) (lf 3293443)) (node (lf 118209782210711) (lf 1396146674501828630) (lf 53332555817037) (lf 3211591)) (node (lf 35736342749209) (lf 125358554317000) (lf 1071984270166769830) (lf 9664225296))) (node (node (node (lf 2885804043) (lf 16241279011) (lf 2885804043) (lf 2885804043)) (lf 11879653543) (lf 1712209) (lf 134706483585203)) (node (node (lf 97317584773263) (lf 136353804124246) (lf 97317584773263) (lf 97317584773263)) (lf 97318524493969) (lf 1540279456911474758) (lf 3375385)) (node (lf 50029859676187) (lf 35737953542169) (lf 14967038159) (lf 3318163)) (node (lf 106113677910173) (lf 118211393151111) (lf 136905372803241) (lf 12885426200))) (node (node (node (lf 95118293082253) (lf 105565330604086) (lf 95118293082253) (lf 95118293082253)) (lf 1417387) (lf 123709085573321) (lf 16443416757)) (node (node (lf 5570256915) (lf 16241279077) (lf 5570256915) (lf 5570256915)) (lf 8855301943827497287824) (lf 999917328870719638) (lf 3162407)) (node (lf 720662262378037388) (lf 11946770586) (lf 123709890961569) (lf 3211625)) (node (lf 417827) (lf 15638012103) (lf 130857723052202) (lf 105563585773596)))) (node (node (node (node (lf 1105927) (lf 123155906297886) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 7315496973) (lf 1958063)) (node (node (lf 87420906365067) (lf 131954281152576) (lf 87420906365067) (lf 87420906365067)) (lf 1433647) (lf 50033618231379) (lf 1999084)) (node (lf 30238650343447) (lf 7852204085) (lf 1008925627905638600) (lf 3350935)) (node (lf 122606218076303) (lf 581699) (lf 1892455) (lf 3539321))) (node (node (node (lf 13355901063) (lf 13825761358) (lf 13355901063) (lf 13355901063)) (lf 8486285992611741450374) (lf 1504246261309063182) (lf 1085498367919587536)) (node (node (lf 6420178585566483398790) (lf 15369617486) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62125695688745) (lf 7852433429) (lf 3482023)) (node (lf 963870386419851410) (lf 101717107957911) (lf 12839352759550854397980) (lf 3457359)) (node (lf 53330676293663) (lf 47834057990151) (lf 62129454243913) (lf 123154966773776))) (node (node (node (lf 10403029131) (lf 105564793733166) (lf 10403029131) (lf 10403029131)) (lf 12416589993) (lf 62128917192783) (lf 134156727763122)) (node (node (lf 7674566190327676371080) (lf 15435874394) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 122610110882003) (lf 3244315)) (node (lf 87421711769747) (lf 136901614297269) (lf 1843297) (lf 3490145)) (node (lf 123708011454623) (lf 1035941177416278150) (lf 8855486620552901755048) (lf 737304))) (node (node (node (lf 1171471) (lf 12214550582) (lf 1171471) (lf 1171471)) (lf 1400971) (lf 123709085573265) (lf 1693419988130267192)) (node (node (lf 12013707411) (lf 133056342933606) (lf 12013707411) (lf 12013707411)) (lf 11289920812058490978322) (lf 48934106603545) (lf 3195179)) (node (lf 990878240020267148) (lf 11946770586) (lf 1013431976714764448) (lf 3342701)) (node (lf 1466531) (lf 15638143177) (lf 1639370194458083372) (lf 10469720092)))) (node (node (node (node (lf 2617368583) (lf 131951999451166) (lf 2617368583) (lf 2617368583)) (lf 88859811120682653817520134) (lf 13758980237) (lf 1974385)) (node (node (lf 96216999387271) (lf 14362001475) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899384334) (lf 63227757748243) (lf 16376496348)) (node (lf 47832447000599) (lf 16443154611) (lf 6241869899) (lf 3506497)) (node (lf 999887088878010510) (lf 696397) (lf 1612345848116068390) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 1335386) (lf 40133852274697) (lf 40133852274697)) (lf 3288670247) (lf 122609573945543) (lf 1085497268139327664)) (node (node (lf 1187857) (lf 136353267253326) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 14832836821) (lf 3260681)) (node (lf 31337759301641) (lf 101167352135830) (lf 123709890863261) (lf 3359063)) (node (lf 35736342732817) (lf 98531217821732469624815622) (lf 108807456308923179341512744) (lf 133050571571216))) (node (node (node (lf 11476885643) (lf 11677679662) (lf 11476885643) (lf 11476885643)) (lf 15637881001) (lf 62127843418129) (lf 13724904574675183108148)) (node (node (lf 7674638256168252833928) (lf 15369764960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 122610110881943) (lf 3490079)) (node (lf 10537361547) (lf 136902151184565) (lf 1585320401323032608) (lf 3228003)) (node (lf 123708011454609) (lf 4899528713) (lf 16040960171) (lf 15435874328))) (node (node (node (lf 43431850270727) (lf 126456051843126) (lf 43431850270727) (lf 43431850270727)) (lf 7315234859) (lf 132505178579089) (lf 136905641238713)) (node (node (lf 12013756563) (lf 136355683172466) (lf 12013756563) (lf 12013756563)) (lf 16308936883) (lf 66526963769429) (lf 3457327)) (node (lf 10551681742394114621454) (lf 1423171020843745308) (lf 1859683) (lf 3457393)) (node (lf 1384611) (lf 1663051) (lf 1941709) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24063db82bd10c1 0x215a481c58b0bed 0x1eb2482c2bd058a 0x241648287a90576) (w 0xeba483c4570865 0x2414314490987e2 0x2436040829c9217 0x1c64487c79f0ec9)) (q (w 0x244e3cf86d89223 0x245e0c189158e32 0x239a48cc7930df9 0x1f7a48dc8e10b6a) (w 0x247e2da891d8a0e 0x1f82490c79f0e31 0x248e47e88e30a0e 0x1122492c05b016d))) (q (q (w 0x1aec390492788da 0x23e448e88e08e43 0xe2c35c871e923b 0x5241b949298dbe) (w 0x24b63c987909257 0xe2c33b892f8e36 0x1e443c9877c9263 0x24d61f8851a9267)) (q (w 0x1bea49bc5830b51 0x1e4c3a949398f3e 0x158449ec7911277 0x15824a0c679127f) (w 0x16d433a4943836e 0x251e4898750928b 0x1e7c3c74949830e 0x2536487878e9297)))) (q (q (q (w 0x253e2da89450b36 0x254647a84650f75 0xcfa4a9c6b70ed1 0x255e1a1895584a2) (w 0x1c2a37dc9210df5 0x141c3ea49219296 0x256612a85da9297 0x24224adc02f0895)) (q (w 0x1dea4aec44b0832 0x11cc1d7495f8f3e 0xfd401d446d88da 0x1aec37043f5887a) (w 0x258e3c6877292c3 0x1b9e0fe85f70dce 0xe842fb89630e4d 0x1b263ac86c892c7))) (q (q (w 0xa6a4b2c2730559 0x9941ba49678436 0x25ae181833e92d3 0x1dea4b6c64b0bd5) (w 0x13f43ec496f9272 0x25ce0a4837492e3 0x1ffa4bac2bb0715 0x1b724bbc8d90a62)) (q (w 0x15824bcc6ff0f02 0x11324bdc465038e 0x16d4485495d92ba 0x6dc0d987b69217) (w 0x7dc183801492fb 0x23041e688d692ff 0x260e0ea819e9303 0xcb24c2c12f0341))))) (q (q (q (q (w 0x16f431249878696 0xfc427642b7856e 0x257c3b245bd87d6 0x24cc31249898c46) (w 0x25e40c2498b8cf6 0x6c408b8186931b 0x26461468696931f 0x264e2a681d7033d)) (q (w 0x1c9a4cac5f90c6d 0x198432b49978f1a 0xe2448a81869333 0x266e23a857a922b) (w 0x1d5a4cec83b0029 0x268638f899f8eb2 0x1e0439b49a38abe 0x269e1708394934b))) (q (q (w 0x1ce24d4c4810af5 0x26ae38087398eb2 0x157a35ac6b50e19 0x1e7c3a449ad928e) (w 0x26be2a081788e93 0x57c41fc83f0029 0x20bc00a49b182ba 0x210e4218014905f)) (q (w 0x1caa4d7c1dd135d 0x26ce37683a10d66 0xeba4dac3cd0885 0xe4a4dbc53d0a72) (w 0x22c24dcc69b0522 0x1bfa4ddc83f0156 0x1c7414f86ff8d6e 0x11a623483ae937b)))) (q (q (q (w 0x21161d788450029 0x1c64385c79f0e15 0x1c424e0c331137f 0x1b7c19889c38d72) (w 0x164c2ca8694938b 0x27263c98740938f 0x273626989cb8db6 0x1e3c4e7c79f0e7d)) (q (w 0x1b664af86d893a3 0x1e124e9c6b50db5 0xcca4eac6290d76 0xa7a4ebc6df1386) (w 0x20ac00a49d98dfa 0x1aee35d87029057 0x222c43a834b119d 0x27764e7875093b7))) (q (q (w 0x239a4efc6b90dbd 0x278643c888f0696 0x278e35c87570abd 0x6024f2c0b50551) (w 0x1ae438049e7939a 0x1c1235cc6df053e 0x1ab637482f70d5a 0x1b7e463883b0421)) (q (w 0x1a5a41dc7250741 0x27ae2c989e98b2a 0x1ace0fe86b30dd9 0x1a22376c0590559) (w 0x152435149ed8cc2 0xe3c144837093df 0xdcc02f837093e3 0x27d649c875093e7)))))) (q (q (q (q (q (w 0x2ac41749f7853e 0x7cc0fb834293f3 0x58c0b0883e93f7 0x27fe13982a693fb) (w 0x17ba4fcc9f91111 0x18743514a0184e6 0x281633086549407 0x1a8a503c5830bd9)) (q (w 0x1e7c3994a098a96 0x10e4506c7511417 0x5fe4e9817e941f 0x1b72508c6610d09) (w 0x285621c8a13934a 0xe4a386c9190e19 0x28540c3491985b6 0x61a50ac80910b6))) (q (q (w 0x202442e8a17939a 0x286e11682ac9433 0xdd250ec929030d 0x1bb635082710dda) (w 0x5250fc8270029 0x20dc00a49fb93f6 0x163c2ca8652906f 0x288e13882a89443)) (q (w 0x289614f8979030d 0x18f2513c1f3046d 0xfcc2ec4a2984aa 0xdc2515c63b0c72) (w 0x16543434a2d85f2 0xfdc31e4a2f8b22 0x10642494a3187e2 0x28ce225844d07e2)))) (q (q (q (w 0x17ba51ac6b70efd 0x13e44364a3780c2 0xea42494a3990ba 0x95c1c94a3b874a) (w 0x28fe1e8844a947b 0xd961b4820706c9 0xda6102820b06cd 0x1892520c2b90715)) (q (w 0x95c173496f92de 0x291612882349487 0x291e43b821b11ad 0x994524c2f306e1) (w 0x293649e85629497 0x1f52527c31d06e5 0x1c341504a518392 0x29563cc86a494a7))) (q (q (w 0x295e0fe80070dc6 0x1ed252cc5b30ced 0x19e252dc9fd013a 0xd243ea4a5d8a0e) (w 0xa7437d838894bf 0x1a9c352800694c3 0xcc4490867a8d4b 0xd241a587e48d4f)) (q (w 0x8d60f9823494c7 0x19e2532c471075d 0xd3452e4a67869a 0x29362838a4d14bb) (w 0x1612534c21b0b41 0x67a2c2c1f90b1e 0x1adc3874a6b8162 0x17c03085f294db))))) (q (q (q (q (w 0x18ec1f9848a94df 0x1742f94a718c72 0x26fc4c34a7380b6 0xd2c1c54a758716) (w 0x158c49e867a94ef 0x29e62da867a8ac7 0x1cca53dc5f90bd9 0x1adc38e495f92be)) (q (w 0x29f632d86948d6f 0xaa253fc4c50a8d 0x1adc3bf4a8184e6 0x1a623bfc38b0d6f) (w 0x17e434a4a838cb6 0x2a1e1a687d4950b 0xa72544c34b1019 0x1304338496f92de))) (q (q (w 0x26fe4df832e9517 0xd3408b817f065d 0x2a362fa8a7c82ff 0x1da2547c24f0551) (w 0x196c34b476994da 0x2a461ac838e94db 0x1a6a549c4710895 0x131434d4a958bea)) (q (w 0x11942da8562952f 0x2a6608f87d88ac7 0x225a54dc2af0c4d 0xae43de4a9d8c7a) (w 0xa5c15d8a9f90d2 0x2a7e4828a9e9543 0x226a551c9cf0ef5 0xfb41eb4aa5869a)))) (q (q (q (w 0x13b2553c4ef09d2 0x1d9a554c50d0782 0x18644da4aab8f26 0xd401c84ee936b) (w 0x2abe25f83ae955b 0x27e644480b113f1 0x18dc31d825b0bb1 0x2ace26083ae9563)) (q (w 0x2ad6284850d075d 0xeba55bc3cf09dd 0x8141b54ab98a2a 0x17c430985849577) (w 0x2afe25d83ae957b 0xbb2560c4fd0cf1 0xcc2176c2ef040a 0x175a177c59f0ed2))) (q (q (w 0x1da6342868904be 0x19da561c25b0d15 0x11bc2344ac58cb6 0x1c0e4ea870288d3) (w 0x275619f8251144d 0x1f2400a4ac78686 0x82c17583928f93 0x1df43144ac9840e)) (q (w 0x1c52a87249597 0x7fc00a4a558742 0x2b3612b836683ff 0xeba567c3930722) (w 0x25c0ce4ad18902 0x2b562bf865495a7 0x15da56bc3030685 0xea428c857b0842))))))) (q (q (q (q (q (q (w 0xc0c1bc4ad98746 0xd5411b833c95b7 0x26cc0fe4237840e 0x15e41f885769367) (w 0x2b7e260869495bb 0x2b8604b81d50339 0x1261048049075d 0x1582571c3ed07a9)) (q (w 0x1d643c14ae588ca 0x2ba656b885495cf 0x194a575c30306e5 0x9dc1ba4aed898a) (w 0x2bc627d855c95df 0x2bce2e985110d09 0x2bd6342825f0d11 0x2bde27783ed09d1))) (q (q (w 0x2be642a80810f55 0x1914356c6ad03f9 0x10a406c4afb8626 0x184c5034afd8842) (w 0x60c4e584d0940f 0x2c0614389b295ff 0x2c0e0c189470ab9 0x1962582c1190305)) (q (w 0x11f42bc4b078606 0x100c52a4b0983be 0x160c3294b0b8802 0xcbc4e98186961b) (w 0xc7c3278670961f 0x15dc0ed848c9623 0x2c4e1d483a50aea 0x2c562d9865b0ce9)))) (q (q (q (w 0x18e258bc5a90ca6 0x170431e4b1985c2 0x134c4ee85609637 0xe844cb873c963b) (w 0x125c52a499788ce 0x144c55c4b1f893a 0x2b4623d8ad09573 0x1582590c31f06e1)) (q (w 0x2c960c28b23928e 0x16d4283893f0cf5 0x1e840d387c2927f 0x2a3e54782ac964f) (w 0x2ca603080590891 0x1952573cae70ead 0x1841ba4b2b8606 0x160c3508b2d8be6))) (q (q (w 0x2cc60d887ca965f 0x2cce2b08a0d0865 0x270e19789c30e89 0xcba59ac2f3065d) (w 0x2cde0c189d393a6 0x1da418e85fd0421 0x1f2a59cc68915ea 0x17e44344b3b823e)) (q (w 0x1d0449d855c967b 0x60c29284d08e83 0x1c8c3cf86e10e7e 0x48c370c75b0ea2) (w 0x13444e581869277 0x2d065918182967f 0x60a5a1c4570c45 0x2d1609189cd939a))))) (q (q (q (q (w 0x1dac2cd85b51679 0x2b6e13b8ada967b 0x15725a3c3030cad 0xb7c1ca4b498a0e) (w 0x1ea40e387ca9697 0x2d3e0d587ea969b 0x2d463b085810b35 0x17c5a9c30306e1)) (q (w 0x2d5e333865296ab 0x195a5acc5e306f1 0xf5c2754b5b8cce 0x13f43a284d296bb) (w 0x1a625afc7cb0eb2 0x195c59c8b61897e 0x198e43288270cc6 0xc0c413c5e306e1))) (q (q (w 0x4643e54b39960e 0x2d96295869896c7 0x2d94598893b0ab9 0x28e459c88550cce) (w 0x217442f880910c2 0x24ee2a785530a96 0x21842a88b311011 0x141c3e54b678a92)) (q (w 0x1574573862296d3 0x21a45b285b508ae 0x2da42fa85f90cce 0x216c2a4886116ce) (w 0x1cae39583a096cf 0x134a5b5cb3910a9 0x2cf43ac87451676 0x7243e54b3b876a)))) (q (q (q (w 0x15fc59d4b6d90ae 0x216c42e86670ca6 0x2d3e5a7855c9677 0x21b451c8b3b16d5) (w 0x2d6e1818b5a9677 0x2d5a5b5cb6309a5 0x48c5af8b3d0afe 0x15344048b5b10aa)) (q (w 0x21741da8b3b10c2 0x21b449d885b16ce 0x2d5a331c8670cc6 0x198e331893b8b06) (w 0x215a59dc6150d45 0x253433d4b3d86a6 0x219c43485b50b36 0x26264c4859a96b7))) (q (q (w 0x1a8a317c62f0d09 0x2d9e3298b5f8bba 0x2dbe08f81c91639 0x26225b8c4fb0f95) (w 0x1d125b9c5b508ae 0x199c5b347458eb2 0x2dd613b897e96cf 0x188a331c66316cd)) (q (w 0x16d44a28b679266 0x1c4a5bbc86710d2 0xdc27447138e46 0x115c5bb4b7989ce) (w 0x2b9c2ad4b7790d2 0x26dc34c4b7b8c46 0x2dfe170838e96fb 0x139a5c0c7130665)))))) (q (q (q (q (q (w 0x1a2a5c1cb7907ae 0x115c3134b8586ba 0x2e262ff83ae970f 0x289a331c8650cc6) (w 0x2e2e19e833f006a 0x133a5c6c30310a9 0x115c1da86231546 0x2e3e30586a29547)) (q (w 0x1f2a5c8c1230305 0x1e643924b9386a6 0x1e22392c3a10eba 0xe8432f87290e9e) (w 0x12f425d8698972b 0x198c43285ff075e 0x2e5e2da859a8cc7 0x1a2a5ccc3590679))) (q (q (w 0x2e6e2e485ab04a2 0xe825cec6130d45 0xe41ea47278e4e 0x16c25cfc5a90b56) (w 0x17ca4acc5a912b2 0x17043424ba196ea 0x2e961ad83409747 0x198c5d3c6610d2d)) (q (w 0x2eae07c83789753 0x2d425d6c6610d29 0x2c7c35785b70e9e 0x100c24e801d000e) (w 0x241c21c84cf09a6 0x1e7c3b587330e7e 0x156c3ab87510eb2 0x175a00ec457076a)))) (q (q (q (w 0x13c45b545b784aa 0x134c4ee855a96a3 0xe8639483a096d7 0x1ca632d857f0ca5) (w 0x156c5d7c51f120d 0x1e7c3c987510e6a 0x1d9e22b87650ece 0x1e4c565c2831595)) (q (w 0x2ddc3b887910bee 0x1d7432d87990cea 0x21642bf85810ca6 0x16d43208863104a) (w 0x17de434845710ce 0x156c3b8c52b0d29 0x1d9432d879f0ea2 0x219c2da859b129e))) (q (q (w 0x29f23b2c86908ae 0x1e3c2ad89450a56 0x146c5c1494f8ea2 0x2ec65d48b3b14fb) (w 0x2ec45d9c9b70d35 0x1d925d8c8650cc6 0x17de42d83b50bee 0x219c3318a391676)) (q (w 0x1d9642e886d081a 0x1d945dacbb310c1 0x21941d786631762 0xa0c4b147659752) (w 0x18a428184ff1763 0x21643bd894f0c46 0x19d24a7c5b510c6 0x14ac32d855b127a))))) (q (q (q (q (w 0x2ede2da869b0d2e 0x2da4434886708ae 0x15242a7886110b6 0x15145a74bb990da) (w 0x1e4c3a9869b0a56 0x1a5c32d86750f22 0x17dc2da85531012 0x21a420688671472)) (q (w 0x2ed45dc885d10da 0x21941d78ba90eca 0x28342af45f78cc6 0x11640da8083086e) (w 0x157c28f84368ecb 0x127424b8b0a8f23 0x10cc26785b90046 0x1ccc39f859b0b42))) (q (q (w 0x1d443ac879f0ed6 0xed42ad8b6b0eae 0x2ac4210869a893b 0x21941d786631752) (w 0x6122fbc5f70c16 0x1cce39b87810dba 0xcba39bc0830872 0x182c558473f8246)) (q (w 0x17ac031840a8eaf 0x2e4c42b40638bda 0x219c5cb88688f3f 0x199c29c8694969f) (w 0x21643b8849c9753 0x1a5a3b8c863104a 0x17de33185f70cce 0x15ea5dac44f0c51)))) (q (q (q (w 0xdca5dcc579097e 0x26dc34a4bbb82b6 0x2efe1da8906977b 0x139a5e0c44f0ac1) (w 0x24ec2fb4bc3879a 0xebc20d869a9277 0x160c2f588651276 0x17de2fb86130cc6)) (q (w 0x167249dc5c10c6d 0x27442674bc58426 0x198c4328bb2978f 0x2f2604181849767) (w 0xcf25e5c3490715 0x1a8a5e6c33f006a 0x1842054bcf8aa6 0x2f4e1ad868897a3))) (q (q (w 0x8ea119c1f30465 0x1654338423b83e6 0xc260fb83088ce3 0x175211cc1f30471) (w 0x16442eb45d58b22 0x176e2c885da8baf 0x26d22ecc5910bb1 0xe0454f49b58a9e)) (q (w 0x29160f98a44953f 0x2c42545c5951515 0x16242df4b118b2a 0x197e2c6865e8b7f) (w 0x10121dfc397077d 0x7b413344058732 0x99e0f782f683db 0x87a10ec1eb0439)))))))) (q (q (q (q (q (q (q (w 0xe5c1de421f83d6 0xeee1cb83ba85ef 0x2ada0f8c1f10b01 0x152455443bd8a9e) (w 0x2aa62a68ae08b03 0x8da1fac3c507e9 0x58c57742378406 0x2b8629d8b12956f)) (q (w 0x2c2a57dc58d15f5 0xe6c58f4b0b8732 0x2c7e27d8b6e9627 0x1a24ec4f90939) (w 0x1ac400346af8d5e 0x1aa635480068d63 0x7f2003c6ab000d 0x1b940fe46ab8dc6))) (q (q (w 0x1b9637481fc8dc7 0x1a420fec6eb03f9 0x1e4c36846918f3a 0x1b1e3c086c68da3) (w 0x1b2a369c7590da5 0x1c8c36a46cb8e46 0x1ba63cc875c8dab 0x1bba375c7990e59)) (q (w 0x1e6437a46ef8f32 0x1bde3cd86f68deb 0x1b8a354c79b0d51 0x1e343af46e38f36) (w 0x1e3c680068e47 0x1afa393c78d0e4d 0x1de437246bf8ef2 0x1b0e3a786c28dcb)))) (q (q (q (w 0xe82357c74f0d5d 0x1c5c36043a18e9e 0x1bce38b86f28d83 0x1ac2384c7170e11) (w 0x7cc00a46b18e2e 0x80e101801483e7 0x520fcc1f90029 0x7dc00a41f583ea)) (q (w 0x806100801483ef 0x5238bc8330029 0x212400a472d900e 0x1d6642880148e9f) (w 0x523aec84d0029 0x214c00a475f8fd2 0x563d380148ef3 0x842006c00d0421))) (q (q (w 0x4c10840118022 0x161c1ce81f08027 0x84625e8b1083e3 0x28da2c3c1ef15f5) (w 0x2f1c4a2478180be 0x1e4e01c81f28f1b 0xf5a3ccc3830ced 0xc41a1479b8066)) (q (w 0x4400681f68f3b 0x1fa6213863a8f4f 0x201e00580fd158d 0x1342419c6af0e0d) (w 0x5ca424c67913a2 0x24b433d484d82b6 0x214e0a78b9090a3 0x2bb24e8c6031561))))) (q (q (q (q (w 0x12f432c4a378976 0xec44ac44bd8caa 0x67402a817095db 0x4940fc417182b2) (w 0x28d43134afb8256 0x2dbe07e84a69623 0x14fc23e81db0af1 0x24be497867a978f)) (q (w 0xabc2d98bd58716 0x1a8a5ebc63b0c6e 0x3450f4bd98c1a 0x195a5edc0110026) (w 0x1ccc21b4bdd892a 0x2f7e041845b0e67 0x2b525f0c14f1609 0x6b45ef4ad585e6))) (q (q (w 0xc14092833e97c7 0x2f9e1e98a1e97cb 0x10e25f4c11915fd 0x212203fc07f0772) (w 0x1a3c42f43b9823e 0x2fae5d9884990d6 0x21941af836117b5 0x188c4af843297db)) (q (w 0x5d4068839297df 0xe4c2fa8a9a97e3 0x272c0c04a9b8d36 0x2e4e5c9838a97e7) (w 0x1faa5fac95910cd 0x47c2684bf7829e 0x2fee2fa862297f3 0xee25fec03103e5)))) (q (q (q (w 0xecc58543b9869a 0x6b459f43b7876e 0x18a585c4fd0232 0x2a0c33c4bff8bf2) (w 0x300e4e7878f1803 0x16fe371876f0b7d 0x279a371c09d033d 0x2fd23b7c3b50106)) (q (w 0x279e43283b1076a 0x18a25fac54b1675 0xbaa602c38b0d6e 0x40c4034c0786b2) (w 0x215c4828b92900f 0x2e4e0ed81a303ba 0x5e40ba80f50219 0x302601984ee81eb))) (q (q (w 0x1dc2605c41b0bd5 0x192c4338ab1089e 0x21b4432857f0b06 0x1dc630585f70cc6) (w 0x2f6a606cc0b00c5 0x10845424bdb90ca 0x182c2c1864b1562 0x3046295869a981f)) (q (w 0x219c2c1861313cd 0x17dc24a84cf076a 0x9dc5f389589827 0x219450385830c26) (w 0x2f9e2fb84a50cc6 0x21745f38bb710cd 0x156c3a889cf1826 0x198c436886908ae)))))) (q (q (q (q (q (w 0x30563348bda976f 0x2ac431b8a850b8a 0x17b420c841b04de 0x198c43280630bd6) (w 0x2afc5424ab18c16 0x2edc558864b181e 0x219433185f71822 0x2184347886b10b6)) (q (w 0x15141d74abf90be 0x1fac34d8bb78a86 0x306643281ab182f 0x305e432814f182d) (w 0x21b44308b69157d 0x306e1d4851a957f 0x12a256fc4bf15bd 0x307627684e701fa))) (q (q (w 0xdca60fcb6910d9 0xb941c94c21863e 0x30961d180629847 0x309e1f783eb0c6d) (w 0x30a631d83f30c71 0xe2a49bc613126d 0x160c2f54c2b8f3e 0x241a617c613185b)) (q (w 0x18c1ff83a315da 0x10b430985830bd6 0x19ec18b865e95db 0x199c25086529863) (w 0x30c661886749867 0xe4a61ac6690ca9 0xb7c5ed4c3783b2 0x1c9c3a685369873)))) (q (q (q (w 0x1d3630589948a6f 0x13044cac3ed0a35 0x30ee094865709de 0x188c31484151761) (w 0x26842ae4bb18b6a 0x30fe3218944987b 0x1952620c3ff086d 0x16cc49b4c438cb6)) (q (w 0x28d426786230762 0x31163a88755139e 0x311e2d883ef0b55 0x21a4624c5f90d35) (w 0x25b45424c4b88ae 0x219a4b6c60b0bf2 0x2e742bf8c4d893a 0x17e46088c4b00c6))) (q (q (w 0x209442c88630c16 0x313e1d1885f085a 0x125c2ad893d1861 0x2a8a628c68f0a3a) (w 0x1e1c628878d151a 0x1d9c2cd81f10dd2 0x2e7443383b50b6a 0x17dc627886908ae)) (q (w 0x1d9e42f868f10d6 0x313c3b8c7711561 0x28e442e886d085a 0x1e1e42f868f10d6) (w 0x1d4c219851f0ab5 0x133c3a189c9134a 0x2e741da88668f1b 0x1e1c43484570f1a))))) (q (q (q (q (w 0x21744368767092a 0x31323b3c85f1472 0x18c608857f0b06 0x10b4412885910c6) (w 0x2cba3c3c6a110be 0x2f6c1148a1f16ea 0x196462382ff060e 0x2a8e2fb86a10b06)) (q (w 0xed42da87291311 0x21a4551886716ee 0x1e1c2fa85f90c02 0x1ca62fb83a31896) (w 0x2a143258c251561 0x30d400947878bf2 0x18c25386010206 0x279c2e583a3074a))) (q (q (w 0xed44338583126e 0x21a422b878d0762 0x1a8439484950f0e 0x21b421688650ece) (w 0x1a3c4358a3910ba 0x1a4c329472990be 0x2efa3b3c58315da 0x1d9c433801d0802)) (q (w 0x115c2ad87511416 0x218c4328b8f10d2 0x28e442e882510b2 0x14ac42f868f10d6) (w 0x106c031401d8e52 0x31123b3c583185a 0x219c30987670bea 0x115c2ad878d076a)))) (q (q (q (w 0x7424a8b8f10d2 0x21ac51c885d085a 0x1ca4295885f0d1e 0x1e1e3268696803b) (w 0x151c031815b06e6 0x1dc44c4c3a3074a 0x217c2ab842d0bf2 0x219c1e585a88ee3)) (q (w 0x16cc2da8b750bc6 0x56c5bd837506e6 0xe944c485470bea 0x1d444e78c130746) (w 0x1dc443484570ab6 0x14ac00e86a10aaa 0x217c347886b0e52 0x21b4216885d1472))) (q (q (w 0xf4c276401d8aae 0x1dc61d18c1a8e53 0x30c24c4cc2709cd 0x1ddc3c58903073e) (w 0xa0c12283170d66 0x24b431489450cf6 0x2dec3aa8753146a 0x2da418bc5b50ab6)) (q (w 0x1dde4348457073f 0x279e1f883f70e99 0x262251cc7131669 0x262630585f913ce) (w 0xc0c42a834d065d 0x218c18b4aa385e6 0x21a44338457104a 0x1e244968c3095db))))))) (q (q (q (q (q (q (w 0x14b45d883a10efa 0xc5e2da83170a5e 0x2fbc0f884010e49 0x1c9622b85b516e6) (w 0x2b2a18bcb69062d 0x2b2e5a789031556 0x2cbe33482ff0ca9 0x18c2e5860117b6)) (q (w 0x160c30983c7126e 0xc5c4334b358746 0x2afa18bc3d9166a 0x9445ed4abf8aae) (w 0x2afa5b4cad7067e 0x31244348457062e 0x10b4412885910c6 0x217c347886b10da))) (q (q (w 0x303c1d74317803a 0x21942fb8ab10942 0x192c34b4ab18bf2 0xe8c4c4864b80c6) (w 0x2afe30585f91562 0x2f9c1cfc39f10cd 0x21ac436882510c6 0xe7a5b9c8690a56)) (q (w 0x20944318b73166a 0x2afc434852b10da 0x7c4565439f90d6 0x1c941d087610eea) (w 0x16d428184ff081a 0x12844338aed075e 0x218c43285f717ce 0x1a3c435886d10b2)))) (q (q (q (w 0xdd2392c86908ae 0x2b2e13b876182be 0x2afc4348457073d 0x217c347886b085a) (w 0x14a21cfc317003a 0x244c3a481850862 0x219c22b840d129e 0x12843b38869075e)) (q (w 0x1c9460c8c17092a 0x21942fb86631562 0x1a3c435886d085a 0x1a8418b852b10be) (w 0x741cf85511012 0x1c9638c838a8863 0x2c6448988570f3e 0x5245ed81830ba2))) (q (q (w 0x43c2f7837304de 0xabc20586690c9a 0x18c565869709d6 0x309c4f38c291662) (w 0x1ddc1d1886d0bf2 0x14ac436882510c6 0x219c2a888090d42 0x74347886b166a)) (q (w 0x155c1d18547085a 0xe7c18b8431074a 0x17e43bb474990be 0x2cd443387490c96) (w 0xe7c35084310746 0x1a3c43583170a56 0x2094431801d10be 0x15e200ec86d085a))))) (q (q (q (q (w 0xed4267431795a2 0x10c649b8866873f 0x1ea40418439076a 0x113c24183f307d6) (w 0x1dde13783748e93 0x152418b85090aed 0xe941f58c1c862f 0xe941e38c1c8f3f)) (q (w 0x12941e48a1e929f 0x26a2558c4e909da 0x170c2c24abf93ce 0x182c3a680630b87) (w 0x2d8c2684aed8bf2 0x212455f8bb29633 0xcf25b9c01d10c2 0x2b1434b4b778606))) (q (q (w 0xbac3be8601125a 0xabc1a282570c52 0x30aa5d8c3930722 0x24140df87850e42) (w 0x16d45d888571216 0xfac49b87a910ce 0x1fac22783f30906 0x21a45d98add0a82)) (q (w 0x47c08e821c977f 0x134c2cf86f30586 0x273c48787630716 0x1e5c3c781f10e42) (w 0x6ec1a9867b16b6 0x47643488670b6a 0x43c08f821315d1 0x273c48784d30b3e)))) (q (q (q (w 0xe441a2867b0f1e 0x16d41da811d10ae 0x21743e5893710ce 0x13c428683ed07ee) (w 0x19044368bbf0af6 0x2ecc56e85410fd6 0x21a400e88611092 0xd144b5421d96e6)) (q (w 0xe2c42a810f0ec7 0x53c0d488530306 0x246460a869692d7 0x1c844b0896b10ae) (w 0x1fac1da859b0eda 0x1504157857f10ce 0x18c3b385b30ba2 0x17e43a6857d0c76))) (q (q (w 0xe8c216848113ce 0x217435088491766 0x217c2a688090a92 0x25ae00e8861043a) (w 0x242a3a4c7491765 0x282c433877b1536 0x120c1f58749126e 0x1d265d9844f07e6)) (q (w 0x166c4a2857f1885 0x1c4c4a9878f1546 0x2d443a38743139e 0x46443385b5076a) (w 0xfb41fb87cb126e 0x15f254dcbb309e2 0xc1c25347498e92 0x1a4c551c6530caa)))))) (q (q (q (q (q (w 0x2d6e3b3858315d3 0x215c3e584fd0239 0x219c1da811d8fd6 0x10b41d286a116b6) (w 0x202454d87490a82 0x25ac434886d0a9a 0x2ecc10e854910ba 0x7443088490c82)) (q (w 0x1ea422d8bb096e7 0x2f745f44bb190d2 0x19a417f84fd034a 0x2ec416c8bdb0f96) (w 0x2dcc1c8839304ae 0x53c5ad88670b6a 0x2a6c3a485410fd6 0x202442f896b10d2))) (q (q (w 0x1a842a4854d10ba 0xe94436842d043a 0x7443088491766 0x7440eb811c843b) (w 0x20c5b18a14823b 0x219c1da811d1012 0x1904436842d126e 0x113c624821d0346)) (q (w 0x120c3d483eb07e6 0x7443088491766 0x160c4968b16823b 0xed458288670db6) (w 0x134c24a85250762 0x8740d1884909a2 0x1d2608c886d09fa 0x25845c98bf70305)))) (q (q (q (w 0x4643a487470e42 0x1a842a688090f96 0x21b442f811d0aea 0x8740d1801d10c2) (w 0x287a08ecc4910d2 0x188a3a4cab7025a 0x61c36e8a35152a 0x16d43a488090106)) (q (w 0x43c252893710ce 0xfac2de87a909ce 0x15d422783f30906 0x21b408e885d0a92) (w 0x212400e88611766 0x3124434821d0346 0x19e45468626823b 0x1c6c38e892d146a))) (q (q (w 0x241422d83530716 0x7540eb87a910ae 0x77c59e496b8346 0x20c3c787a90cf6) (w 0xed45a88a19139e 0x202408c81a30b6a 0x312443484f112d6 0x143442e886d043a)) (q (w 0x21245d9811d0f96 0xfdc218801d10c2 0x21245d9811d07da 0x2f5a08ec01d10c2) (w 0x219a218c5f90c16 0x28d4351890b0c26 0x2a7c22d838b0e3a 0x68c27e843110d2))))) (q (q (q (q (w 0x1ea408e85710ad2 0x75c42b835303aa 0x218410e87cb10da 0x49c3a44431803a) (w 0x2adc218885d1562 0x15bc2b488491766 0x74430811d043a 0x219c3098b5a8863)) (q (w 0x1b6c4e484d3076a 0x1f2c27e8119160a 0xe94436842d0996 0x8740d188491766) (w 0x1fac2188809029e 0x218408e885f0a82 0x182c3254749803a 0x242e1d185f91312))) (q (q (w 0x197c14086b30f15 0xe2c10b830f0966 0xcbc33b867b070e 0x1ad449687190662) (w 0x45c0c186db1226 0x22452b421786a6 0xdec1618111022a 0xe2c0c181850502)) (q (w 0x2263908961070e 0x188c3ba82831205 0x100421783a10c52 0x12542bf8529169e) (w 0x196c25986570caa 0x1e143cb86770cf6 0xc0c044874b0eda 0x218c1a9821710aa)))) (q (q (q (w 0xf64320882510b2 0x53c3e5852b0346 0x10c440485410fd6 0x15a448588690b6a) (w 0x217459a8867043a 0x47442f8bb30e92 0x10b4424801d10c2 0xd14562408990da)) (q (w 0xabc2fa838f0d2e 0x24b451a86290c46 0x2f2422d86db0dba 0x22442b81df0f52) (w 0x219c48588690b6a 0x53c3a4885d166a 0x1fac42f84311012 0x68c08e85410ad2))) (q (q (w 0x21844248bb3043a 0x76216886d003a 0x13b2044c12d0e51 0xd6c1c7411d8792) (w 0x16a401c8232842f 0x17341d7421d8b56 0x144428583ae8507 0x10c62e385a8885f)) (q (w 0x12ce2d483ed173d 0x14a625f84211211 0x1a6a3a4c5fb0c6d 0x5040c3474b8c02) (w 0x19b434c47758192 0xdd407f83089213 0x25ae2ef890b86e2 0xdca50ac3010685))))))))) (q (q (q (q (q (q (q (q (w 0x17245c24a1985f2 0x18e412b868a951b 0x2a6e2fc860b0b9e 0xb9a558cbed16d9) (w 0xe945f54ac58512 0x2cd608f8854962f 0x18045f585d317b5 0x2d3e568874c967b)) (q (w 0x21a25a8c52b0e95 0x2d6e22784570e9a 0x17da3a4cad10e91 0x184c1f684b309b2) (w 0x2eb25b1c9370b06 0x184c2e386630ece 0x198e573855e8b8f 0x60a495c3031255))) (q (q (w 0x43c2774b73822e 0xe8c1d485169727 0x2efe4cf85609763 0x2f7633282ff0cad) (w 0x10bc5f3c5ff0d2d 0x212400e866110ca 0x15fc4a9859a90cb 0x40c26786550e86)) (q (w 0x125425c84a7076a 0xfdc2e385f710ce 0x1984278842d0b66 0xc0c59a45c790ba) (w 0x2dac24a86570f96 0xed4278878d0a3a 0x171c5b18b5b10ce 0x743308861085a)))) (q (q (q (w 0x217c432885d1092 0x188c55886628b8f 0x21845d385f50c02 0x198434285b30d12) (w 0x21242e3886108ae 0x181434b45c7803a 0x198e2fc86968bef 0x21a400e88490cc2)) (q (w 0x21243308b650b8e 0xc0c5c545c7803a 0x219600481328f1b 0x2cf418e8b5f0ca9) (w 0x198434286890d2e 0x744248bb30a2a 0xc741b84ab18b8e 0x1a5c59e85e3166b))) (q (q (w 0x1a2458b85491546 0x2ecc28a86610d0a 0x2ac400e88490b8e 0x171e12d85d6803b) (w 0x16a2558c5fb075d 0x216a58bc619079a 0xeba59ec01d1676 0x256c2764b5b880e)) (q (w 0x26c50f495b879e 0x180434b4b5f8142 0x2dae27d8bf896c7 0x1a6a5d9cae70c4d) (w 0x2fb61d78beb8bfe 0x2fbe1d283c11839 0x10242f9805b0891 0x24f42ae4bf78c2a))))) (q (q (q (q (w 0x2fe61d28546927b 0xafe15f82c30d65 0xe42161c123030d 0xd6c1c846b383b2) (w 0x304e20d8aae981f 0x13a260ac0770891 0x249a60bc4a50252 0x941dd4927880e)) (q (w 0x101c22143bb8b3a 0x11ae2358a649833 0xeba532c4a509d1 0x306e2fc89e715be) (w 0x134a60ec1cf0725 0xe843c44c258762 0x195c5c88b8c8f13 0x2c645c6c4950a4a))) (q (q (w 0x273c3ad89610cc2 0x19e2615c55d0ea2 0x196c42a810f0ec6 0x14945c68b910306) (w 0x154c404854f10ba 0x2c6400e885b10be 0x273c4968c2b10da 0x1d6c3a8875312c2)) (q (w 0x154c404885d0aba 0x216c2a7884910be 0x153c42e8b71003a 0x218459e801d10b6) (w 0x2cf42a988091662 0x1d8e430801d10b6 0x188c58ccae70ac1 0x2cf625c84a89663)))) (q (q (q (w 0x2f0a5b8c54f0d45 0xf342a784ed01fa 0x16a41fb8958971b 0x18641e184309787) (w 0x30ae12782328863 0x2da21ddc3bb0b35 0x2d9442a86690606 0x148457f810f0246)) (q (w 0x154c42e88090a3a 0x217c5a886a30a9e 0x7442d87631092 0x2d963308b648b37) (w 0x21843b18849183e 0x7442d86150b36 0x212657386288b37 0x112a5b4c46515ca))) (q (q (w 0x126c2684c1f878a 0x310e24d84ce985b 0xe4c34c83231871 0x68c5b689b90722) (w 0x1d8c295859b169a 0x1294273459b90c2 0x25fc1b947638782 0x46424d8b3e90c3)) (q (w 0x2d36092819a967f 0x216a5b6c9b717d9 0x18542cd801d1412 0x1a2200ec01d10b6) (w 0x14544db459b8cda 0x1a52504c57b0af2 0x45c5874c398bfe 0x312e3348698988b)))))) (q (q (q (q (q (w 0x18da626c6690d2d 0x2b92627c3af084e 0x17c25d9c4651766 0x278433b4c518c9a) (w 0xd407e81f293c3 0x315609681a098a7 0x315e35586f503d9 0x1f3262cc27106e9)) (q (w 0x13f43e64c5b838a 0xd4c4424c5d910a 0x3186139837898bf 0x17ca631c05f03e9) (w 0x12e44ae4c658b06 0xef61de83cf09da 0xde242aca8110a9 0x1bec14e495d84ee))) (q (q (w 0x31a60538a8098cf 0x5460a881530d5d 0x31ae29f853b075d 0x31b615882b503f9) (w 0x21f400980111055 0x31be29c869a9057 0x30ae01882a51855 0x194a415c00d1055)) (q (w 0x1f32638c4c10972 0x9cc1ba4c738232 0x31de2c18c7098eb 0x285a63cc4b9094d) (w 0x88c2d54a178232 0x56c0e8819c98f7 0x2d42254c7d8a9a 0x320625c8b6e98ff)))) (q (q (q (w 0x102a641c2ff06e1 0x32162f985ed083a 0x30c2506ca0d086d 0x21f441547898f12) (w 0x30c616c83929057 0x2f52643c30706e5 0x167a5eac2bb0b6a 0x1a6a4a6c67b129a)) (q (w 0x95411c4c898522 0x12cc1fb83ae9917 0x32362c1861318ee 0x323e17f86650ca9) (w 0xa9a648c1d30729 0x3fc1b84c938446 0x53c0c24c9586ea 0xf3c050844a992f))) (q (q (w 0x326e109829e9933 0xc2264ec4710885 0x17d43134c9f863e 0x139c62984ec9943) (w 0x16cc10986a698a7 0x7da651c5a90b62 0xa7a652c0fb005e 0xce41bc47038e06)) (q (w 0x27064e0838a994f 0x210a654cb3d09d9 0x3ec0fb4cab825a 0x1df44968676995b) (w 0x32c613d8a56995f 0x158a659c6110551 0x8b41a045638a0e 0x7d40f982ac996b))))) (q (q (q (q (w 0x27061a489c0996f 0x32e60968127107d 0x16a42d882550465 0x32f60e487d69977) (w 0x1f6265fc91b11c5 0x186451f4cc18376 0x330e1e38cba947f 0x331617582570721)) (q (w 0x1f22663c1270335 0x16c2664c7d5024e 0xf1c1d74ccb879a 0x333e2138546999b) (w 0x23ca668c6990d2e 0xd342b14cd3945e 0x335615d89c08ac7 0x163c2c88b1711d1))) (q (q (w 0x335e18f8696962f 0xa6a5e5c2bb1795 0xb6c1c74cd98df6 0xfdc1f784ec99b7) (w 0x1c64385832c99bb 0x3386042829e99bf 0xdcc2ef82110d2d 0xcc2d84ce386ea)) (q (w 0x16cc3124ce58062 0x33a601b85b099cf 0xd0419e812b1959 0x33b610d88e099d7) (w 0x2a4e30783c51525 0x1a6a51fc0b1147d 0x28c45584cef8c12 0x33c60ac819c9563)))) (q (q (q (w 0x196032806714ad 0x18da033c6611655 0x2a8a52bc60f0b9a 0x31c43308be7085e) (w 0x2f9c2c9869697cf 0x2d8c3d34be78cc2 0x2bd4342831d0b22 0x194c0818be70d12)) (q (w 0x17ca5f3c6610caa 0x1cda20ec5ed083a 0xaec4b7473788b6 0x21404987a492df) (w 0x204404087b099e7 0xed421c4cf399e6 0x33de22d862899eb 0x21e2598c4571661))) (q (q (w 0x28342b04ced99da 0x48c2684a0d88ae 0x20340da87ac99f3 0x45c50e4cfb911e) (w 0x33fe12b868699fb 0x340630585fd0bd9 0xdd2681c123161d 0x115c21b4bd197a2)) (q (w 0x115c15d88889a0b 0x2032683c6230c4a 0x1d62684c8890126 0x342e4788011001a) (w 0x342a608c5f51821 0x1e9a686c2cd058e 0xa9a687c2cd058e 0x4400681f503e6))))))) (q (q (q (q (q (q (w 0xa9c02c8bfc9a23 0x154c5354bfd8552 0x2ff664a8bfc94d7 0xdd2688c0131a21) (w 0x344e1348bfd97fa 0x206c00680110e59 0x19c268ac81b0026 0x20ba68bc697098a)) (q (w 0x224c00680110026 0x346e057882e9a33 0x80a68ec611054d 0x346a68fc0a9015e) (w 0x24f433c4d1b8152 0x29ac05a8a26927b 0x58c4174d21833e 0xf4401d4d2382c2))) (q (q (w 0x349e62383d49a4b 0x222a694c5830b61 0x16aa695c895076a 0x9441534d2d8b06) (w 0x345c3a54d2f84ae 0x243c2ce4d178c02 0x34ce25d84a69a63 0x154434c8d358cae)) (q (w 0x19c654b86709a6f 0x9ac54bc6010bd9 0x116423288ba84d7 0x58c0b088429a73) (w 0x237428387d69a77 0x34fe568863c9a7b 0x71c6a0c465127d 0x351650584369a87)))) (q (q (q (w 0x331a6a3c5f90c71 0x5846634d4982ae 0xe46544cc78aa2 0xd840064d4b955a) (w 0x185c6424d4d86be 0x25c04e89fa9a9f 0x184c2d74d51825e 0x32b405c81a09aa7)) (q (w 0x355e02d83749aab 0xdba6acc163033a 0x32941b94d5b863a 0xed44394ca5833a) (w 0x1d063a08c2c9abb 0x2c4a652cd591949 0x2cd2589c4030802 0x10a40394d5f84e6))) (q (q (w 0x353a6b0c16f02e6 0x185c4b24d4f84e6 0x358e13985f292cb 0xe526b2c2731a5d) (w 0x40432b4d6786c2 0x357c1c84d69990e 0x35ae2a484a69abf 0x35b628381c71765)) (q (w 0x2de62748b790265 0x3396672822f0555 0x21414e82650bdd 0x120c1d74d6f9012) (w 0xd41554d7188fa 0x32b43508d73805e 0x151a6bac341067a 0x13145db8421136e))))) (q (q (q (q (w 0x1a241fb85b69aef 0xe8c24845b78d0e 0x17c1b9448f891e 0x157a248c31f1642) (w 0x206c4db4d7988ae 0x35f62da86249af7 0x19342c24d7f8576 0x208434788149b03)) (q (w 0x361625e83ae9b07 0x1a6a6c3c4210a8d 0x18e26bbc6971aee 0x35ba6c4c5c10c1a) (w 0x1d4435d8a0b1882 0x33cc0e5855f0eb6 0xb6c3168809101a 0x205c22782af0596))) (q (q (w 0x1e9423888110902 0x182c6144c41890a 0x1a6c2958c411adf 0x206c3028d770c0a) (w 0x362e33686969883 0x14a43a64d8d8bf2 0x363e2e7881b1536 0xe3a6c8c1c90f89)) (q (w 0x2b442ba4d9386c2 0x363e6c78c489b2b 0x365e6ca86a11a7d 0x363e6c68d8f1a29) (w 0x31e26ccc485075d 0xfdc2ed4c79885e 0x1f126cdc68304be 0x24da6cec7e7037a)))) (q (q (q (w 0x30ba6cfc3f707da 0x2e826d0c4070bfe 0x184c251872d0812 0x2e826d1c583097a) (w 0x2d5a5d0c5830c26 0xf0c6d083af1b46 0x2d5e2c1881b07a2 0x2d5c30987670d35)) (q (w 0x26ac14f4da18bca 0x10745ab8bd09b47 0x2f462c186131b42 0x2e862c18ba10979) (w 0x2f446d0c2770be5 0x2e226d2c5830c26 0x30bc40d83d31742 0x11443c44ba197a2))) (q (q (w 0x28d43c7862308aa 0x13f42678743139e 0x207c32984950f8a 0x2e2425585f90cce) (w 0x2e844098b9f0b66 0x190440c880f1036 0x20441d885830c26 0x30bc2fa882316ae)) (q (w 0x13f41dc44ab97a2 0x196424a87c50773 0x3454113880b060e 0x17cc617828d0cd2) (w 0x2a8c32d85830c26 0x311c4098da50e5a 0x12ac1d283c70796 0x160c309882317a2)))))) (q (q (q (q (q (w 0x12ae2c18be68797 0x160c59743cb8796 0x188c1378d148c47 0x160c30985b104aa) (w 0x18ea311c3cb126e 0x2cbc68a472d9882 0x24dc2d882550c02 0x160c31185ed0796)) (q (w 0x1a8422343cb8c26 0x183c31e4445888a 0x188e1ad833c888f 0x25c23c4c35b0d15) (w 0x13ec473497189f2 0x230a4b8c9710fca 0xd641ca494b9296 0x175c31a8cb296af))) (q (q (w 0x252c4674ba187e6 0x186c50d494b92e2 0x139c1f78b8292e3 0x1f8c27d88e487df) (w 0x2f4600881f29437 0xa9a659c2c7071d 0x185c3514da580b6 0x36966d282aa9b4f)) (q (w 0x36a617082db1a29 0x36ae1b0835f1a29 0x2ac26d6c3cb1041 0x2ac634586870982) (w 0x27ea6d7c11f0f89 0x4bc4c2816302c2 0x27ee0d28b72930b 0x5845b9c2fd06e5)))) (q (q (q (w 0x164428b86849b63 0xe9e1d38595075a 0x205a6d9c61b0d45 0x25f64be87a50396) (w 0x20aa6daca950c4d 0x21ca6dbc2e105b6 0x20aa6dcc88108ae 0x1f326ddc2d905be)) (q (w 0x14242344dbd835a 0x2ad42bd4dbf8af2 0x370e04988729b83 0x1582639cc7310e9) (w 0x36f44054dc588ae 0x136e26d8c809b7b 0x28025afc0a716bd 0x183449d4a018c2e))) (q (q (w 0x25f64be8cfa9277 0x213251fc553147d 0x185460c484d839e 0x32062a78c989833) (w 0x295a3d3c0130f4d 0x186c6494a5788e2 0x32663058d469927 0x1e7a665c6191995)) (q (w 0x153c4ad479f87e2 0x2f860d28be092b7 0x345a5f7c54f17dd 0x71c2b14cfb8416) (w 0x345e2a98d208ac7 0x1d222dbca2f0b6d 0x184435147498c16 0x2ec00480bc9a43))))) (q (q (q (q (w 0x4dc005813a8177 0x4de2a78762817b 0x35a209dc51117dd 0x15444c24511860e) (w 0x26160ec8bf08ec7 0x2bb23b3c6130ecd 0x153c1de4aed8746 0x11640428438877b)) (q (w 0xda41c74bef876a 0x30260178c0897e3 0x3c08581571ac1 0x351e1aa838e8217) (w 0xd5c19f4d619a22 0x167e1da859e9ad3 0x18a6e3c4190815 0x372e1d58dc98b26))) (q (q (w 0xd545ed4dcd8b1e 0x164c31c4bdb86b2 0xf5c2764dcf8b22 0x374e01783409ba3) (w 0x1fba5a6c1571699 0x311c2ed4dd5837a 0x77c3d24dd78b56 0x376622b845b102e)) (q (w 0xe426edca371545 0x2c45494ddd839e 0x1edc22d88b29bbf 0x28e05189829bc3) (w 0x23fa4c1c1c70f89 0x32da6f1c8f70b6a 0x4c3bc4cb78026 0x3796479800d0022)))) (q (q (q (w 0xe42693cd270b61 0x9cc5fe4de783ae 0x37ae32d89409bd3 0x592396c6050e59) (w 0x3e40994ded81f2 0x10ae21580749bdf 0xcea6f8c0f906e5 0x289e00580f9144e)) (q (w 0x361a6f9c2e11521 0x28a26c3c63b0cce 0x181434d4a298ad6 0x37de27e87c49beb) (w 0x37e630286710bed 0x2dda6fdc28d06e1 0x7e23c6c78d049e 0x163c00680110026))) (q (q (w 0x37fe17c87a69bfb 0x22f2700c01303e5 0x1c52701c7bf08b6 0x1840b246e58dca) (w 0x21d238acc9506ea 0x16d433b4e0598ba 0x9cc30b8bfc9c0f 0x5340a586b09c13)) (q (w 0x38364b885849c17 0x17ba707c09f0559 0xb7c6ff4abd957a 0xd419f4e1185b2) (w 0xcfa709c30316ee 0x385601a82251bfe 0x1a5a70bc3230ca9 0x157440b4e198ce2)))))))) (q (q (q (q (q (q (q (w 0x13bc1f68aae9c37 0x2d4c67d4aaf89d2 0x13f46164e1d84de 0x19ac25f86889c3f) (w 0x374e0188dd29c43 0x388e1f983f10d15 0xcfa712c3c50889 0x185c2f94e2781f2)) (q (w 0x259430b8a729c53 0x38b614885ec9c57 0xcfa717c2bd0f49 0x8b419e4e318252) (w 0xd041138dfe9c67 0x89c6934e35867e 0x38e623a863c9c6f 0x1a9a71dc3b51021))) (q (q (w 0x1a9e1a684fd023e 0x38f659a8d2f1bf9 0x38fe1ab835d1bf9 0x3326265812d1991) (w 0x1f7400880130f91 0x3392720c7dd001a 0x340fa4ce58d42 0x153c4584e438026)) (q (w 0x4400688369c8b 0x21ca41bc8b70026 0x1a1a723c8b90436 0x18c61c786970c62) (w 0x4400681f514f5 0x16543368dfd0026 0xe3c16d8b7f0c62 0x39260fa83708c63)))) (q (q (q (w 0x392e0098011001a 0x1a1c3368e4d8f4e 0xb6c318862b19a6 0x18ae3398b7f071e) (w 0x2df2318c6610d0d 0x16442e6c67f0b9a 0x18dc2b386a296fb 0xe34316857a96ff)) (q (w 0x15c431f462d8d42 0x1a6c5bf862d0726 0x18ac5be86970d02 0x365c1c6857c8c5b) (w 0x1a14335869315a2 0x18b42c986031572 0x18b42c985cd0c56 0x182c53d45cd8c56))) (q (q (w 0xd846fe81f50c5b 0x3253dc62b06be 0xd841af8a7b13d2 0x4253dc5f90c56) (w 0xd842fc8a7b13d2 0x4a53dc62b06be 0xd7c2fc8a7b13d2 0x17da4f4c62b06c2)) (q (w 0xb6c31586390cfe 0x7253dc5f913d2 0x21d253dca7b0c22 0x2cfa5bec7d5188a) (w 0x21dc43c87cd09f6 0x340c4414b3f9a06 0x1e7c1798b7d167e 0x122c1b98cf31882))))) (q (q (q (q (w 0x151c0ec816b039e 0x2e9c2e6835b068a 0x24640d1866b14f6 0x108431c860f0d42) (w 0x18ac34b867f0c7e 0x122e2fc89e905b6 0x1f522e6c0851179 0xbba31fc123022e)) (q (w 0x122c34d42ef8436 0x34421448b8bf2 0x1e823cfc0110026 0x1ca0e0c1c1037a) (w 0x27a60bc817300ae 0x1f7a31fc63f18e5 0x1eda53dc21b022e 0x5259fc1ad0362))) (q (q (w 0x237c3cf4b7d8022 0x237e4fa829c8f3f 0x342a5bfc34d0fbd 0x86c5124c418026) (w 0xa744d5843698e7 0x1ae635c8c969357 0x342e442821b11f1 0x2522223c479088d)) (q (w 0x10ea727cd790126 0x48c1984e518126 0x39560e983929ca7 0x1dfe15d877f1afd) (w 0x261c2ce865b15a9 0x24b435a8aab0cee 0x2a5e1378a9695ab 0x66a72bc26f16a5)))) (q (q (q (w 0xaec1c44e59805e 0x39760d787d89cb7 0x397e1a481af070d 0x7ca730ce150681) (w 0xcfc01a84911be2 0x124618f8323067a 0x223a731c0931449 0x20450e4e659cba)) (q (w 0x1c243c54e678572 0x16542c886848e13 0x2a8448288969cd3 0x39ae12b82e89543) (w 0x39b61b88335054d 0x26fe1a489bf1795 0x2aea737c0fb09d1 0x244c3674abb8416))) (q (q (w 0x39c604088128d9f 0x56c652cca50335 0x1e2a73ac8131ce7 0x13c0f642bf857e) (w 0x39de40384a68f17 0x39e616482cf0dbd 0x1e2e14d878b053d 0xa6c14e801f043d)) (q (w 0x39ee31f8812803f 0x329273ec15d1339 0x1f5273fc15b03a2 0x1bbc00f4e81835e) (w 0x2944461401f8d56 0x258e20a89628ddf 0x2b4a04cc0991445 0x73c652415982b2)))))) (q (q (q (q (q (w 0xb2c36f4a2382b6 0x7143ea4a5185a2 0x3a160dd87d49d07 0x12f42534e878fea) (w 0x6b43ea4e898cb2 0x19941af86889d17 0x3a361af8ddc8ccb 0x3a3e3d981c70fa9)) (q (w 0x157a748c5c51931 0x28d44cf86271822 0x2962749c71d0e3e 0xc46454a598cb6) (w 0x3a5626181789917 0x15dc2bc8d7101a2 0x3a6623286269d2f 0x279274dc6610d31))) (q (q (w 0xc8c34c49e58c3a 0x3a7e22b893e9d3b 0x15d434a844f17f5 0x22ba5fdc4f10cb6) (w 0x109c1d74ea18aa6 0x111a751c63b1462 0x5f4199444785ca 0x152c4cd417d8542)) (q (w 0x140e281855a9337 0x3382752c35f0721 0x19ac2354ce18436 0x3aa672a87b29d4f) (w 0x1aba755c2af053d 0x1a62756c08d010e 0x37743fa4eaf8cce 0x17e4305863a9d63)))) (q (q (q (w 0x3a8e25f8ea29d67 0xa7275ac9b70aed 0x160c6934eb792f2 0xa2414885ee9a4f) (w 0x18f430382829d73 0x11fc6cc42838c76 0xd02141c28308ff 0x35cc65646079936)) (q (w 0x8b465a833d1b4a 0x32d619186969937 0x195c19f84bb16dd 0x35d25b7c2fb0cd2) (w 0x30a46bb4d759b4a 0xfdc2e34c298c76 0x2eda2e3c9ed0c62 0x27b43188e9b07ee))) (q (q (w 0x369617d8c349b33 0x17441d74ebb8b06 0x16d43cc8d7c9d7b 0x84c08783408f33) (w 0x3a044094ebf830e 0x222a761c54d1d83 0x2ac431c4e839d06 0x20ce41982669563)) (q (w 0x158253bc2b914ed 0x9c43b049499292 0x3b161d885ae8ec3 0x3400881f30685) (w 0x5da763cdff0026 0x1b5c0aa4ec98516 0x25e41504155800e 0xa341ba46d7830e))))) (q (q (q (q (w 0xe5c1cd84d49d97 0xa64155801c9d9b 0xa6615780770426 0x3b60f780ed1065) (w 0xe2a419c0810f69 0x2e42160c3470582 0xdd21a3c12313a6 0x1b941bf49d39d92)) (q (w 0x1b9628e8afe86ff 0x2ac2764c3b514d1 0x9cc7074ecf8b9e 0x3b463288be69c1f) (w 0x3b3a769c0b30559 0x115c3de4ecf85c2 0xdd269ccd390f62 0x2c0a76ac38f0512))) (q (q (w 0x5ac1b94b03829e 0x12fc1fb85169daf 0xaa276cc6890d0e 0x26fa76dc2690592) (w 0x370c4054edd823e 0x298c62f87cc9b87 0x298c55287ce98bf 0x2a961098ec494c7)) (q (w 0x36ba762c83d02a9 0x34026d7c4cb0c7e 0x840aa4d0184de 0x134426980ef009a) (w 0x25844e78b05030e 0x8608c875b0ea2 0x464077c093030d 0xb3c11082aa82ab)))) (q (q (q (w 0x390e0088e42960b 0x59276fc6611545 0x17aa770c0130022 0x1a3c4104b5b96b6) (w 0x180438a85ee9dc7 0x3b962a986a104de 0x23f2773c37d03f9 0x3b9c1c44ee98bf2)) (q (w 0x3bae24886969dcf 0x24f2581c5311605 0x3102776c65b0a56 0x390c2f64c4191e2) (w 0x2982777c6a11bfa 0x1b72778c2b9010a 0xaec5c34b119622 0x3bce0f9833c970f))) (q (q (w 0x386277ac00d0022 0xdcc3d383031d96 0x151c4e34ecb93d6 0x35e277bc3ab075a) (w 0x3be65c38ae795ce 0x212622b88491af1 0x59277dc52b02ed 0x53c46c4efd80b2)) (q (w 0x26844ba4eff8ffe 0x9041bf4f019af2 0x14da781c31504f6 0x3b841bc453791a6) (w 0x10542024ee19c86 0x3c165c38d051af2 0x14ce29a85330e55 0x226229ac52b0abd))))))) (q (q (q (q (q (q (w 0x258434781851256 0x368c67a4f078eb6 0x3acc45d4da38436 0x16342c486749e13) (w 0x3c361a283409e17 0x3c3e14f838b0426 0x7e22e0c5c10d15 0x384c7448f1193e6)) (q (w 0x48c43b4f138606 0x37ec7214f159182 0xb747774f1786e2 0x1b92777c5f91d66) (w 0x1b86370855d0a42 0x3a22372c4791d65 0x3c661818e1303f2 0x2e2a78dc26d06e9))) (q (q (w 0x57c73e4f1d9bfe 0x3c7e03781749cfb 0x3c86004800b02c9 0x2304791c68f1199) (w 0x3c9e6ff83729e4b 0x25fa770c7a71dc1 0x2df2794c3731596 0x1e9a5bec00d0026)) (q (w 0x15146774f2b863e 0x3bd63d38ef499df 0x1a62779c1f71de5 0x2f340fa4f2b9e56) (w 0x210a796c37113e6 0xcca797c15f02ba 0x160c71b4a5394a6 0x102c2f74e378d42)))) (q (q (q (w 0x1a84677826f0c02 0x9442d54f318a9e 0x2052799c6a104be 0x3cde4588f358aa6) (w 0x376a642c6a11909 0x3ce634b86990bc6 0x140a66bccd71c31 0x86c2cf445388a6)) (q (w 0x446fe8c848a07 0x22fa2cfc5531c86 0x379279dc8730696 0x1d7a415c82b0696) (w 0x3cf6008800d0026 0x212c47588a91365 0x1e1e3c383709367 0x1eb279fc6a1152d))) (q (q (w 0x113c22c863b05ba 0xbcc1994f418d42 0x10727a2c3711e87 0x126452a4f4796ea) (w 0x225c3028f409e93 0x3cfc68c4f4188ae 0x390a75dc5831d76 0x3d3612d8f4b8512)) (q (w 0x3d3e29889ad192d 0x3d4612d824f0b55 0x3a22717ce2f103d 0x4c77a4f538f4e) (w 0x19a45b786989deb 0x81c10582ea96df 0x14d629a869a9eab 0x1ec27abc24f0681))))) (q (q (q (q (w 0x3d3a7acc8bb057a 0x372c7704f5b88ae 0x390a7aecdfd0d42 0x37f43508c851b96) (w 0x208c27c8b689b97 0x38bc40f87a51026 0x154c7718f349ebf 0xdcc4f981649dc7)) (q (w 0x3d8e76c86989ec3 0x72444b4f658cda 0x6c43e74f678fc2 0x37d47954f69836e) (w 0x6dc6c84f6b93d6 0x3db60ad8a4e9b23 0x3dbe3308ed91d35 0x3dc63eb868f0fc5))) (q (q (w 0x3dce08c84fb0dc1 0x20343e78f691116 0x25ea7bac54f111a 0x1ed446c8187128e) (w 0x3c9427d8f731066 0x46479249478a9e 0x155c2a78f6f128e 0xe447b781d91ee2)) (q (w 0x153c2ab835b0c56 0x19a46f986de928f 0x232c34d86990c0a 0x3dde2ae897b0a56) (w 0x1d6c4b0892b0309 0x24ae3d980811eee 0x3d4e0098dfd1ea5 0xe4416c82df06aa)))) (q (q (q (w 0x14da7bbc1d90726 0x15742318411095a 0x61c48987510ac2 0x46441987b51616) (w 0x3441f44119142 0xd54231c0130022 0xe4c1c882d905be 0x235446e841103b2)) (q (w 0x24aa208c1671ee6 0x230479188c71eee 0x10462ab894b0822 0xcfc33482511d8d) (w 0x2d4c70e8f390686 0x252c370810f0606 0x155c3ea87d70fba 0x153c4a384111ee2))) (q (q (w 0xd6c7b78ee28823 0x2072256c5570a9e 0x3d7c29bc5b50796 0x1b86411854f103e) (w 0x24ae1c78b6f1b51 0xd646d4872d1a29 0x3ddc370892b06aa 0x12b42a7881b0d42)) (q (w 0x10462088ee30822 0x6c43d082d91c81 0x387468a44ad836a 0xd541ad84ad0dc3) (w 0x68c1c9839104ae 0x3d9477a44118822 0xe440f182df05b2 0x37b419f472d842e)))))) (q (q (q (q (q (w 0x78c708837313e6 0x3b82495c38f0722 0x24ac1aa83591c3a 0x1cb2495c5571dee) (w 0x3bdc2a7892b06b6 0x1f0a208c5570822 0x1cb66ce81b10356 0x78a4a3c1191191)) (q (w 0x2dbe1c8838f05ca 0x2c8a208c4111ee9 0x23d2591c15508ae 0x155c2aa4d9d876a) (w 0x1f4c28388be9ebf 0x3dd64bb855c9ecb 0x333a7adc0931eb5 0x2f4c34c86970a16))) (q (q (w 0xb6416f8ef50cda 0x3bdc1c8838f03c6 0x155c7af892b06b6 0xd6c1ac86e09257) (w 0xaf431346e186aa 0x333e70e883697a7 0x3dac4dc81d91a71 0x14ac34d8f171bfe)) (q (w 0x244c3a8855d0ac2 0x27ac6678093030a 0x13aa667cecb0292 0x1a6478b83370422) (w 0x10e429583b10d36 0x3c5e4f584571af2 0x39346fa816b1231 0x26943a88f171246)))) (q (q (q (w 0x24c0c286dd1226 0x52466784f11eca 0xd542ab89eb1d96 0x30c2667c35906b6) (w 0x23542314df583b2 0x181416d8a7088c7 0x29c63508cef1bea 0x333e4958ccf1ebd)) (q (w 0x3b54677c16b0d35 0xe444f58ef50522 0x3afc14f4f17871e 0x14d275fc6bb12c2) (w 0x29c47afc2911a72 0x141c3d04f6b8aae 0x157c7b284590f82 0x14ac6244f778aba))) (q (q (w 0xa5c175848b1eee 0xe440ec875b1ed6 0x32844914f79871e 0x13c4295868b0d36) (w 0x96c69c85610abe 0x1d6c3c28f7905c2 0x7641578cf31d7e 0x155c6678391071e)) (q (w 0xd642564ccf9256 0x68c1c8839306aa 0xf2c33844ad999e 0x24fc2fa881d0d2e) (w 0x38bc40f8d391766 0x37d453885070f4a 0xd6c1ac8d151046 0x1f14495834506aa))))) (q (q (q (q (w 0x2da2667c4ad0aae 0x20742838ebf8b6a 0x139434585af1046 0x15541a086a109be) (w 0x207c78b824f04b6 0xabc2ab87c51b52 0xe440ec87a5071e 0x1ac36181fc9e2f)) (q (w 0x14c13e8243081e 0xa7406480c7086e 0x1aec3658a0b053e 0x141c2b0875b0ea2) (w 0xc2c7aa848b1046 0x33cc3d284591e2e 0xe441c781d9055e 0x1f144958167199e))) (q (q (w 0x204440c8805052e 0xb6468a406b895a 0xe4c3d2835506b2 0x1ac0d181c70722) (w 0x1dd2035c4ad0f8a 0x1dda121c9610d96 0x1d6c4b081850292 0x9f45a8855e84fb)) (q (w 0x3da468c827d9e82 0x22640878ad68617 0x1d6c4b0868f030e 0x113c22b8a9c881f) (w 0x103c44644ad8d42 0x226c28384ad0ac2 0xd7412b825104be 0x2232207cf690f9e)))) (q (q (q (w 0x14ac283855d1e0e 0xc8c1ab86991136 0x1f3c444840f0616 0x1ac4068f691a12) (w 0x9f4444430b8822 0x1ac4068f691a12 0x52450c427d8822 0x124434c440f830a)) (q (w 0x226a361c55d0a56 0x1b0c27885070b36 0x1f3c20789130ea2 0x1ac4068f691a12) (w 0xa82207c30b0822 0x5241a0821312d2 0x25840c38185021e 0xb8c75946c38d76))) (q (q (w 0x115c22c88970f5a 0x3da44448561089e 0x1a3c4464775901a 0x27b440cc899100b) (w 0x1dd427885071136 0x103c68c86c30eb6 0x34243e7830b04fa 0x1044035880d1ed2)) (q (w 0x1a5c5a9867080d7 0xabc14e82650522 0x321213ec75b0d76 0x99413e8dfd1596) (w 0xabc3ad86bb053a 0x34e46f5869684fb 0x37d453882910f82 0x2b2c6e5430b8aae)))))))))) (q (q (q (q (q (w 0x252c13e80850616 0x37741c9834506b6 0x154c2a88557039e 0x37e46c3869a84fb) (w 0x1a8430285f705b6 0x103e1ad8e1c8617 0x181a208c2d91ca9 0xe441c78191055e)) (q (w 0x103e3ad86bb081e 0xd6c7b7868f0f7d 0x104404287b51c3a 0x9f477b859f081e) (w 0xe4a13ec5510aae 0x10442a981cf1ed6 0xc2c69c8560881f 0x85a185c5571296))) (q (q (w 0xc2c1ad862b1ebe 0x154c2a88411081e 0x14ac4e3859e8617 0x390436f84fb0aba) (w 0x9f62a8827d0616 0x3dbc185c68f1179 0x20dc79b8e1d06b6 0x15440bd855704fa)) (q (w 0xbe419f427d8aa6 0x9f41aa83910322 0x103e6ff8e4a84fb 0x6447ab460793d6) (w 0x6461ac8391071e 0x9f2315c1d31695 0x1ee45be41918322 0xd540ad8eca84fb)))) (q (q (q (w 0x71c3d146c386b6 0x3cf20e0c1c10f86 0x10443bace41037a 0xd543618ef70382) (w 0x68c1c881910aae 0x18ac0e046c38322 0x64436183591bba 0x18ae34788988323)) (q (w 0x282c5f788951d76 0x222422c85610ea2 0x1f3c27d888d0aa6 0x1ac2a881911116) (w 0x24ae07b810c8d87 0x3c7c0b783730a86 0x73468c806f02b6 0x64436187ad1eda))) (q (q (w 0x26445a946c380d6 0x18ac68c836b0cc2 0x28660358191111a 0x195c21384a30a8d) (w 0x32d418e86991a6e 0x1b0c3158a190646 0x1ac0c8888d0aae 0x1fbc7b68a188947)) (q (w 0x6443e784a3037a 0x2f9478944a380d6 0x1b0e2a8888d0c56 0x128e03581910946) (w 0x196c3158f3916a5 0x2eea315c88d1282 0x1fbc34788990606 0x13ec446862b037a))))) (q (q (q (q (w 0x226c25685511116 0xd141ae825704be 0x6443e785531112 0x64436184a300d6) (w 0x16d444a406b80d6 0x128e04081868323 0x12b616f81d91acd 0x248a315c093192d)) (q (w 0x15742af8f6508ae 0x6d44c146c38aae 0x1e940d887a09307 0xd644d349839306) (w 0x22c404287b4934f 0x286415e829e9433 0x1ffa538c8d90f6a 0xdd254ec7e1037a))) (q (q (w 0x6f43fd4b4b82b6 0x22e23bac7751c82 0x22fc3d888bb1a86 0x131c0864b518fa6) (w 0x2232263c16f02ea 0x2c8c46c4b7d9ee6 0x33cc69c89489647 0x28163d38a04999f)) (q (w 0xcfc09a80f915d5 0x37e268cc3031c26 0xbc56b4d378416 0x12542f38b069b0f) (w 0x2d4c1b9814917d2 0x13ec0d883030d46 0x37e67088b8a9bd7 0x31241c8816b16dd)))) (q (q (q (w 0xdc41b98e4306aa 0x27ac2458d371bfe 0x3dcc59188b096df 0x2dbc59d84fb0362) (w 0xe0403585571bd6 0x23640108ae49647 0x3dcc3da883d1142 0xb7c17081e302ce)) (q (w 0x2c8c1ac838f0722 0x860d8855709f6 0x2c8e094813103f1 0x37ae45e84590f7d) (w 0x2562506c0931419 0xf3458b8bc3129e 0x115c4a4494f8b2e 0x252646588af0126))) (w 0x2f4258bce11071d 0x2c5e58b833d13e2 0x1d6c35d8eab071d 0x2f0e6798d390ac2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,1425454),(15,411078048925814595148352666896638757109794),(16,477900169350012179683788185625),(36,954875282531164297),(49,1071986468854546636),(50,16616688715103144019930474951534026758),(51,136905506963639),(53,1004403328727646255),(63,12322888955985366491143),(68,8523395679932774604935),(76,1071953480082661515),(81,8302034728504513446033),(93,927837191354318991),(94,117659959279767),(118,34456821063449881121734662),(119,10551893420373096783894),(122,8117522254519990460556),(133,54710239738186688332193936),(142,8191327264457543041159),(155,8966090515553747280019),(157,1121529362552316105),(168,122407096840658888262115334),(170,86441406191725022686732313),(172,8191075032089131884683),(184,67103500276667713489895563),(190,6288294709540321106910483858055195),(191,299598114081900267279946555406),(200,8486367031562886520896),(224,85771571437601),(246,163830185680906),(248,23757471843),(249,91819019944070),(250,94018043199622),(251,98416089710726),(252,124804368777350),(254,14905419600110310195234),(255,92918531571846),(256,95117554827398),(257,99515601338502),(264,136355885244595),(267,136902151168176),(270,71939646596776408078729384),(271,10847144912192706764806),(281,819750800968704134),(282,1035927981531660455),(283,69520355895311878990446726),(284,1035927981128999046),(285,1035927981531652230),(289,8782503735888453515113983645982734),(307,1378164161628233746),(309,130857051742381),(318,810742502202146832),(321,616566986126428274668372074641),(332,130845172359183),(347,13577348635934796931113),(351,112736502093620529255030818),(352,11806208971389213605905),(353,10551929453568162258958),(374,1080969475564880016),(375,31435871654542306642878486),(379,12027736546106405347334),(388,1089971177462849682),(389,133054732132430),(395,8892357587952868188320),(419,26296202859679909463449626),(434,136352328261814),(436,136351858475181),(447,30225396227354094496661532),(463,12618036865563303231567),(464,14942313105852063088706),(467,136904567423190),(475,2028466291749552967052931537059858),(476,4464634531228745654297),(477,886463599420017561080559157320),(478,71939498950755776856178823),(479,12027736550504451858438),(485,133606166216734),(503,70428415494743934782554318),(506,63174011941252126548869255),(514,1486237360156401674),(519,1026921332435419304),(520,106114483216529),(526,130857051988138),(533,1067447680156934282),(535,1121521666105204940),(536,1121523315976560841),(546,936862535504150670),(547,1085495067438227601),(553,12987052816778924777545),(561,98967590600794),(564,1026944424327389391),(565,1085492868750647503),(566,1026937277300465809),(575,1085492868750647441),(581,16712081601),(583,1080987069898670224),(584,16443170997),(590,1349335297463611990350640413746811213680492578),(593,10551749296938616537105),(597,16712098023),(598,1121502421430018193),(601,71939646596776410427867342),(606,133605831123122),(611,6641548528797816602764),(621,14564352151),(641,108202698242195238399959087),(648,16376553619),(660,125359158403281),(665,123314123386407213708361757),(666,1585396817716707360),(667,8965829255092004266014),(689,299615645461932318729022152721),(704,1013428127551529110),(706,16242229475),(707,526949196901974034),(717,136903694680245),(719,8412719699296049758367),(731,9187577558973266985127),(734,999917328803635350),(735,2271889873848535090615370251567138),(736,1121528813870317752),(737,1090003616613032137),(739,9187573055373639614641),(742,8929151935873978343439),(746,1117024664621465768),(747,1080992019110232232),(748,1117020816129196200),(749,1117024664621220008),(763,16376537261),(771,100617394946216),(785,1121502422369714342),(789,86441553765677612363145245),(790,16175087786),(791,9187577559523492823249),(792,136905507012792),(799,117659958239255),(805,8966189606290689999052),(815,1675403390463148084),(817,1999089),(818,1121529912375124149),(824,1117027414004564148),(840,27381350490),(850,14351864145614343323654),(851,4464580488031405129753),(852,14499438098204019736582),(853,14315123789751604543522),(854,282280554021248159845097685010),(855,14942159955973048975366),(856,15089733908562725388294),(857,106115221397649),(858,3449143),(859,3023169),(860,225319595993939682890541670414),(861,3547439),(863,3285257),(864,3350793),(865,106394622792125094088638496),(867,3481873),(868,3514641),(869,3547409),(871,2351385),(872,3449113),(873,3514649),(874,3547417),(875,14206428078128464511811598),(876,3023135),(879,963869287847886934),(880,869296445190291486),(881,8191075032088662122631),(882,132505044123793),(883,32946918275615548856664098),(884,3187043),(885,3187015),(886,122607291908235),(887,1008923970047057953),(889,3350823),(890,3186987),(891,3219755),(893,2629935),(895,3481903),(897,34155991687194967395319822),(900,3055923),(901,3383607),(902,2548015),(905,3547447),(906,111611840020636),(907,80273610948675),(912,3547457),(913,3252579),(914,1855518784363036704),(915,14647165200672710262850),(916,8523395679932774531207),(917,15052993570294320398402),(918,86871888371745),(921,24181431311140196295327758),(923,34155069304946488477171729),(924,3514703),(927,11437373169657520209951),(928,284755528881373903497283764246),(930,3514711),(932,8892375604000980631757),(933,1802413),(934,16175136976),(935,1035908187906162790),(939,74962293209726508034818248),(940,1089951383434608754),(942,1080944184179867760),(943,702641815480746012),(944,11745337483),(945,968374535870070918),(946,3579082724901046706193),(947,1094504467327066318),(948,75264635363109006095352008),(951,2089306092920087586909012038434833),(952,136354476007629),(954,6641602578040792817697),(955,1417370),(956,1116972981198831736),(959,299615645646426766220542205984),(960,130857722667147),(963,133606502326442),(964,1121523865061171383),(965,11143175519600959127590),(966,8966153548904489427118),(968,871610736541923756916582121486),(969,109412615340170),(972,7627097171416228316220263823319101),(973,1035941177416278159),(974,824256598411174023),(975,1008905284121591904),(979,1026919683100868776),(996,80273610948632),(1012,8892402621749313249456),(1026,12885844032),(1027,1035943925054292115),(1036,16241918016),(1043,15906660530),(1045,74960116241692341310070841),(1047,864771402066083904),(1049,648567827518971919),(1051,927840490828922958),(1053,14315123807345938333762),(1055,80273610948698),(1057,1008886590141939808),(1058,7822338331537795268742),(1060,34155991763780352463994912),(1062,990898031565185172),(1064,1896081970556502072),(1065,86441553801710807428620317),(1066,8781469930984481144878),(1072,133600998670470),(1074,819742003734659211),(1135,1589797059895312398),(1152,8264925050529462878257),(1153,200118431744044),(1154,864786795631353905),(1155,12322934001327489499206),(1156,16711909557),(1157,133053122248874),(1158,11142049619144025038865),(1159,3383655),(1160,2941249),(1161,3383583),(1162,19647258394216945615552526),(1163,1445673074652561430),(1164,132504104575136),(1165,9150621011627119288416),(1166,1117019166458298457),(1167,8486047271590759768153),(1168,3088695),(1169,1117024664016519257),(1170,6420237140058287759494),(1171,8781650092016234799246),(1172,1292568830941724704),(1173,116560313606293),(1174,3449209),(1175,1445722007819452472),(1176,36574286156377732283760672),(1177,3088753),(1178,1117015867454554321),(1179,133606233923782),(1180,3383599),(1181,1121528814205984976),(1182,36574286124867380446691360),(1183,299615645461932312132019552281),(1184,36574286124865180886564896),(1185,12986944725439260139551),(1186,13872496542763753201752),(1187,8486466100303824625687),(1188,39881180819263273528301556917617287190),(1189,136354475982937),(1190,36573843430029008950460454),(1191,5030636817228959256704579360448719),(1192,8855473062466563088465),(1193,3481959),(1194,824256599686439062),(1195,100617260703894),(1196,614090803816416130059610947782),(1197,8781623074816718921863),(1198,11946639499),(1199,3023183),(1200,3547423),(1201,32946918352194336587268140),(1202,11745411214),(1203,11142297321521979711530),(1204,1261611),(1205,1090002517369471156),(1206,1094507215367856330),(1207,34156139369243293977493518),(1208,1040432130981970062),(1209,1392667),(1210,11806425149669892284448),(1211,1080949679992873053),(1212,2482463),(1213,12987016787981636935697),(1214,1008911880251637793),(1215,133602676392070),(1216,932354531118497878),(1217,86871083065377),(1218,8117508750867732578449),(1219,11437526296992653131814),(1220,1085489570417098953),(1221,36574175493949131160223792),(1222,1364608281359892494),(1223,10551974489564368805902),(1224,16375980203),(1225,1013416029701980302),(1226,1117015867454554311),(1227,2028478670243140771177216585777168),(1228,136905506832562),(1229,1085491219751624864),(1230,963850593868234838),(1231,3514721),(1232,2892097),(1233,1445708812874547232),(1234,3481935),(1235,1085473625350676640),(1236,8892344075504450085024),(1237,24181431311148993462222862),(1238,1292586425543950368),(1239,1013416029567746188),(1240,86322065752154),(1241,594245071879327059109264850984),(1242,1040449725382910154),(1243,125359426871496),(1244,120959232483488),(1245,5866722219609308217422),(1246,1445681871819423758),(1247,279794095952431733781381193750),(1248,19647073926779507122053142),(1249,1544765462205054998),(1250,1292563883072208918),(1251,1876188),(1252,3449175),(1253,2810143),(1254,26599578080260235488083990),(1255,3383639),(1256,614091106047866530116069335240),(1257,990887036314665108),(1258,69519986937908557633470598),(1259,1292563332980850710),(1260,1891538234929102862),(1261,9150548936445525671993),(1262,2892119),(1263,3514655),(1264,7626800096939443895885715120914528),(1265,1932097572630560800),(1266,932341891634380959),(1267,16175014089),(1268,66498447125093785481150608),(1269,229),(1270,136905506881720),(1271,15973753047),(1272,106115221569709),(1273,1458315),(1274,2892079),(1275,1589797059895279630),(1276,7084265876919165763648),(1277,10551785325185745502233),(1278,87421577379930),(1279,130853696299174),(1280,15839346863),(1281,14899863727),(1282,75264598415575460902961320),(1283,133606502359210),(1284,9187505493132355174560),(1285,3383631),(1286,279803768576604378913216659487),(1287,1589814654229069838),(1288,136905507012824),(1289,2744607),(1290,100616455241875),(1291,26599578080260235488075790),(1292,927820694115704847),(1293,1089994262777110615),(1294,19647110820264355939139598),(1295,783706608773414958),(1296,16309330130),(1297,122058743996573),(1298,14508844000472858901004302),(1299,569508035411287266775788642451),(1300,596759038323859595591840751777),(1301,614091106047893552814687125672),(1302,12282405034),(1303,16711983288),(1304,1085498366644265136),(1305,4868367632043137972941084997845134),(1306,3481969),(1307,133605831188693),(1308,1950157048700657686),(1309,1080987070167130256),(1310,106115288604832),(1311,1040445877024710791),(1312,11806208971939372072977),(1313,7084382987553988771984),(1314,1035929631336022183),(1315,1035927975893524519),(1316,1392691),(1317,417835),(1318,299616551934913576221182001177),(1319,12416622746),(1320,8892294512816187367510),(1321,16624574905800796888285198),(1322,2028448957264014187361744988487686),(1323,1121528814205788361),(1324,1693488165703065656),(1325,716157562500366352),(1326,13872496542762679066649),(1327,963817603619823671),(1328,19647258394225192691040270),(1329,136352327213111),(1330,8966117537701803770003),(1331,13872496542762075086873),(1332,13208332681418425950255),(1333,932333094467453063),(1334,1933429),(1335,130857051578507),(1336,91282754745880577390796838),(1337,130857051480203),(1338,299601136617913825975664427040),(1339,96718529974000387191210001),(1340,13872496541113814548536),(1341,8485749997727039873047),(1342,5030607101831722761243814952288456),(1343,1103505068840812700),(1344,130853696299150),(1345,1802357),(1346,16376537308),(1347,963836846482595895),(1348,7084261359569871495198),(1349,1117027414004408500),(1350,1121523315305275561),(1351,1071952929991499918),(1352,106115154444457),(1353,8892330556458223648903),(1354,1802349),(1355,15973761197),(1356,1008859098928046103),(1357,136905372663977),(1358,1080949679992872993),(1359,1080959577744744497),(1360,8855301942176215605295),(1361,1099011914909532372),(1362,1071984270165729319),(1363,69521425950599287017750662),(1364,1013397337668722827),(1365,3449191),(1366,999917328870465671),(1367,68916963067816319242567830),(1368,75264524673638464094666928),(1369,1103507267595632840),(1370,1026944424662982860),(1371,1302667),(1372,1121521666642092236),(1373,136352328261805),(1374,133056746307754),(1375,1085491220154228896),(1376,13872496542762007986201),(1377,1121515066820534441),(1378,7084346957107501006992),(1379,8486326530506415587462),(1380,8855306449626147848336),(1381,1286283),(1382,1116994424628740273),(1383,1116998822675251360),(1384,1085492869623087313),(1385,8191075032088930558091),(1386,8539496118570289373311757392994342),(1387,133602945056918),(1388,9150598492536249622688),(1389,133602944958603),(1390,1013431976714641568),(1391,15839469781),(1392,72543851211628798608523421),(1393,977398780709625990),(1394,12987016787981636993041),(1395,13614206086488030568480),(1396,8966185097194175643860),(1397,16308953242),(1398,1090003614935138505),(1399,1261707),(1400,12986944727638752886809),(1401,1121530462063894697),(1402,136905573990569),(1403,999917328870744214),(1404,6715398548333900587023),(1405,1022417731398590602),(1406,8154384215269987958920),(1407,26599578134303431016529942),(1408,18112759891526742782501742838389424141),(1409,29319808829410534100279318),(1410,8781474434036165386382),(1411,133605831098551),(1412,8302034753246612430993),(1413,36573216146123571549315086),(1414,134156727935186),(1415,16926990841650492131688462),(1416,1292595222710714416),(1417,2028466291749516073564784185065478),(1418,1693488165703065688),(1419,4624867290105085034790305790042246),(1420,1661881594719895584),(1421,9187564047074940551344),(1422,29319698144468883111936022),(1423,29319661219450040407744537),(1424,16443154602),(1425,1022435325195247754),(1426,29319698112917294823981070),(1427,702640708921843736),(1428,8781650092566124912779),(1429,134156727894199),(1430,130857051701387),(1431,16309305525),(1432,34156139369260888915304480),(1433,29319698112943136233275424),(1434,12416622762),(1435,16926990841650492131721238),(1436,133606569296055),(1437,1818831),(1438,133055471313042),(1439,1008885483583037465),(1440,29319698112917294823981078),(1441,13577312604388730871887),(1442,26599578080272879938953242),(1443,134156727763127),(1444,12987052816778924392473),(1445,11409809565),(1446,8191178615430451536019),(1447,1085495068847775956),(1448,614090803521155588701427449912),(1449,16308953258),(1450,133602944966795),(1451,869295345208991904),(1452,130307363061914),(1453,71939794157218200886567112),(1454,569517707998579937309006938246),(1455,932325396946477102),(1456,16376340693),(1457,1999021),(1458,16712097885),(1459,1697919189174255696),(1460,34155991763778151360233489),(1461,12618009843415447429145),(1462,125359426797768),(1463,73148904426241024758972574),(1464,15973671119),(1465,12147966099),(1466,133602676662406),(1467,133603012305062),(1468,67103352950441142543171730),(1469,34156139369260889183813712),(1470,58032018401700854139969561),(1471,1035894441594265655),(1472,1950088878576943126),(1473,69521425955105635693084872),(1474,1121523865061089449),(1475,111225344855148633803726895),(1476,130307430449352),(1477,8486331036855090659496),(1478,1040450275608486035),(1479,1974494),(1480,10551929453568162258970),(1481,999917328870719511),(1482,289712427268365160154757873716),(1483,13208413754460270772294),(1484,869295345343209638),(1485,9187550532427432263849),(1486,1892574),(1487,71939646596776410226475208),(1488,70428415436174596618125454),(1489,1121530463808970968),(1490,1121502422369616022),(1491,16712098028),(1492,133606502310101),(1493,97867944616083),(1494,136905507045596),(1495,100949475338882491699814470),(1496,123159866687693),(1497,34156139337730741036646417),(1498,1657439569421598768),(1499,125359158263965),(1500,1013431976244936864),(1501,11946680477),(1502,1099008066753142984),(1503,1932097572362125344),(1504,1585381974309797920),(1505,326705303779953049705679281897908350533664),(1506,1612380482799722594),(1507,1013431975707648145),(1508,10551893412126692425745),(1509,96718234826095207838384153),(1510,101167352135815),(1511,15973605535),(1513,13577312604387119849489),(1514,299615645461891771489036132384),(1515,4888650045273050160963861810184224),(1516,16175128798),(1517,7121276478999942758446),(1518,136905506832565),(1519,34155069322960886986653713),(1520,10551947485558790660121),(1521,34155069322960336895287313),(1522,1094475876803010707),(1523,16712098018),(1524,26599578134303431016529945),(1525,1802445),(1526,125359091253448),(1527,100949106403997718168330257),(1528,1116998822675218605),(1529,12654610566797003505678),(1530,1843407),(1531,1017935575536754827),(1532,1008927826257715356),(1533,911191879182738430190909456473),(1534,130853696299178),(1535,1085498367248285900),(1536,1693474414291255352),(1537,1544855626588028984),(1538,34155991687204313848217632),(1539,594269556353898501132059508880),(1540,999917328870269063),(1541,1071986468854669517),(1542,1071986468854669518),(1543,136902151168160),(1544,893021),(1545,1026942225639629000),(1546,8781650092566125297679),(1547,8966117537701804040339),(1548,999913480378753222),(1549,132506453745868),(1550,106114684543133),(1551,71939277558301698372518023),(1552,16443154586),(1553,132504104468625),(1554,1540340479873966102),(1555,1085498367919333575),(1556,1085498367919554736),(1557,100067437764751),(1558,12618090910408166268950),(1559,133606502359242),(1560,106114483224721),(1561,133605831139541),(1562,133605830860978),(1563,106114684526737),(1564,16376365261),(1565,41210997049530320405625330495590383763),(1566,1445708812874612768),(1567,113643491673817066601381971),(1568,1089970077414260850),(1569,12618090910408166268998),(1570,16926990841650492131713038),(1571,1071983720075436198),(1572,1974492),(1573,16309256373),(1574,16309387445),(1575,596759038582136555363808968904),(1576,9039999100583060857002),(1577,8191327264457341853834),(1578,8191322730068435910791),(1579,30225064149931420949954570),(1580,11745312907),(1581,819690869933482001),(1582,1116992769119412278),(1583,136351656190009),(1584,11946811546),(1585,94018647244934),(1586,1094505566838538410),(1587,1445681871819456526),(1588,1071970522580246673),(1589,1026944424931295389),(1590,122105197422654854925770786),(1591,15839535317),(1592,133605831155925),(1593,255032272593907155633241767950),(1594,1433754),(1595,133606166700245),(1596,9187505488733570433170),(1597,8781695141208057569449),(1598,123705729720462),(1599,71939277558301698171461791),(1600,8781618567368733237383),(1601,16308936874),(1602,1017936125158047882),(1603,16308715667),(1604,14765400237),(1605,1049465169229701263),(1606,73450766964290802591318220),(1607,136905506963637),(1608,869295894964723857),(1609,1040428282691272873),(1610,1392787),(1611,10551947455322220896270),(1612,16175136944),(1613,8781690611767021273263),(1614,72846562281873423809978566),(1615,1103514961828012178),(1616,1657454962584191024),(1617,4827785482278861670450123736801302),(1618,122056529404058),(1619,824252201505603735),(1620,73148203409443723760812178),(1621,67707778714526292569571424),(1622,98416425255046),(1623,1661894790738673720),(1624,16616688737389691836617105506075492358),(1625,106115221545133),(1626,15839207605),(1627,4827778040735130712100415426609286),(1628,968361341193633882),(1629,71939609680754869359984774),(1630,53332354277409),(1631,9150666050929376960608),(1632,1008859097451470877),(1633,589329282504820461436558229638),(1634,72542670417323005469524112),(1635,118208238706835),(1636,968361341193633816),(1637,1040455773166624934),(1638,8523422700980582056135),(1639,39881018441158405753972531368120541206),(1640,134155452711068),(1641,15369437304),(1642,279794095952418218034696757270),(1643,136355684122803),(1644,1445681871819456550),(1645,132504104665261),(1646,1049460773398061206),(1647,1445686270402904102),(1648,91277699765998297211592721),(1649,136355482591386),(1650,8523413698176957669511),(1651,1657452763561164848),(1652,8781690634855624401031),(1653,828762947891486858),(1654,8486511180284925698087),(1655,129753177890971),(1656,8191075032089131860107),(1657,927828394320977935),(1658,12322888959833724805134),(1659,13577312602188029493265),(1660,12617969311018801094687),(1661,16644980909),(1662,160949132097932079029763121166),(1663,1121530463204548777),(1664,16175087789),(1665,26296202859679909463449614),(1666,12322934001327489499150),(1667,911186135677808726171221499951),(1668,7600923336362504347663),(1669,9150620988537844391975),(1670,73147133340642768407642226),(1671,68915892971992665942253714),(1672,71939498793112749145948328),(1673,130853696299181),(1674,810742502202261534),(1675,69520872336584250657857686),(1676,1094492369544732830),(1677,7084337941660231131200),(1678,1085464278964977830),(1679,815247750492995727),(1680,16175055023),(1681,864778550032515136),(1682,69823103782471361639809159),(1683,73451025232216983602512006),(1684,1094505566838505638),(1685,8486466149785069477952),(1686,1094505566905884838),(1687,1071958427885191337),(1688,1860043827621675046),(1689,121510397894802),(1690,9003105604190109843602),(1691,136355684163757),(1692,1080977169931051089),(1693,1008893738108371040),(1694,136345952141401),(1695,72846562326920966499369136),(1696,299615645461932298936269348881),(1697,36574175471427282584936465),(1698,1860030631871332366),(1699,106115154485424),(1700,8191322730618527391891),(1701,73148203409419531283742855),(1702,9187505475537685807239),(1703,124258639798410),(1704,7932924197847889485967),(1705,127558852591782),(1706,4503205017412707021638867528794246),(1707,10335936651),(1708,122056529404043),(1709,101716973666458),(1710,7600878270131204579382),(1711,106115020218528),(1712,589328374592826512667405811880),(1713,130857051963567),(1714,130854300278953),(1715,1121502421899878560),(1716,1121496924677357718),(1717,1013432525933666450),(1718,36574175493945280184918033),(1719,132506990485680),(1720,1026944424327389329),(1721,1071953480082710663),(1722,71939314343690258917744806),(1723,129757674610888),(1724,12987016787981905813536),(1725,1013431425616298014),(1726,13577348635934797389872),(1727,111225640025577860217970735),(1728,134705611301043),(1729,16241639454),(1730,8966144564796388343986),(1731,1094475325906215047),(1732,1121528814205984944),(1733,16712040629),(1734,16712081589),(1735,1121528809910419486),(1736,86867928686625),(1737,136902151110825),(1738,72846193360510996046348500),(1739,596757225045819669482001039536),(1740,1121529913180356765),(1741,131957033476281),(1742,8855473044873370263623),(1743,133606166700233),(1744,130857051963531),(1745,255041945181199821217651351566),(1746,133605830877365),(1747,1818799),(1748,8892199937224012447774),(1749,9187347845151808798750),(1750,127004197142558),(1751,819741999438946327),(1752,12148007059),(1753,15503966383),(1754,1657445616735354928),(1755,8892199938323725557814),(1756,8855364996965891448886),(1757,7121262966551994310710),(1758,819741997224173585),(1759,564568668182832008201582010528),(1760,68917073752784360993030304),(1761,7600878300365559554063),(1762,12987016787981637378080),(1763,114912791191690),(1764,1071982620563849420),(1765,8228175697365288943754),(1766,15973785806),(1767,132507124932784),(1768,569519521424225365398324953222),(1769,101167351849095),(1770,7084252339176946802713),(1771,74962256325246109491724454),(1772,58336611359628461123166238),(1773,1099011914909589718),(1774,106115221414045),(1775,8892330556458223788167),(1776,8265069165717538734161),(1777,9150675058121249792105),(1778,1116991675178483832),(1779,123708011643039),(1780,15973351599),(1781,8929151952371149709393),(1782,711654513434615946),(1783,819742004003135622),(1784,11946614931),(1785,132504104657065),(1786,106114483200145),(1787,711635267551420446),(1788,4665518767835258353394254857175185),(1789,15906259117),(1790,124806650757288),(1791,1026921332368310440),(1792,68915413320611904489603206),(1793,8929151952371149840465),(1794,1117010367546597430),(1795,13872496542763753201720),(1796,1441967),(1797,123615100178952994481725446),(1798,8929246549407895470222),(1799,1071952929722867847),(1800,8412584592956965920913),(1801,133603012305031),(1802,8412544060559849742471),(1803,1094498966681591986),(1804,136355684122804),(1805,106393736979051713818525726),(1806,16644497581),(1807,103367622207080622914215958),(1808,136904030462136),(1809,136903225057464),(1810,7674777890850203615367),(1811,828762948696760467),(1812,124258371362986),(1813,124256559349899),(1814,1071980968007803050),(1815,8855148803289835233310),(1816,968375087236792467),(1817,1040432681274720431),(1818,8523422683936205406358),(1819,601708682786989298892510929030),(1820,8892402627797768069296),(1821,7600770183740147687454),(1822,8781672597917730701482),(1823,1121521114201645228),(1824,98967590600728),(1825,1026919682631098536),(1826,122609975640142),(1827,8486430115490425069607),(1828,97866333896838),(1829,1026919683033759912),(1830,125356406571176),(1831,279803768724178316658479456278),(1832,12322780866295170981919),(1833,11437373169657520111647),(1834,106114684543121),(1835,16308953261),(1836,8191075032088930541703),(1837,11806425149670160719904),(1838,1008859097451470879),(1839,11806208974138932191257),(1840,8412544060559849603207),(1841,23878056036510077672480790),(1842,1008911876089978911),(1843,19647110815760756311769105),(1844,16711983320),(1845,8855301948225745174700),(1846,8781483445633936646314),(1847,8191327264458147258515),(1848,7895918079570966880271),(1849,122056529404061),(1850,8191318227018765221918),(1851,8486466160789045043374),(1852,7896017208799139078230),(1853,963870386419318807),(1854,963856642323038294),(1855,123709957595293),(1856,963817603619627039),(1857,963875879145185297),(1858,963817603619627037),(1859,963856087936147489),(1860,1094498968627724434),(1861,963817601472126993),(1862,1121502422235340957),(1863,963849491604750369),(1864,132506654736553),(1865,11843318655411108053024),(1866,8117544790660069171340),(1867,564568668182831986207658057873),(1868,13577312604388260708369),(1869,16712098012),(1870,14765465781),(1871,299615645461932311582263738393),(1872,1004420375318806606),(1873,72846562308902719162286256),(1874,136902151151776),(1875,9187582063122516156623),(1876,7896075755043464855568),(1877,1360184397399375886),(1878,122406174417886809864421391),(1879,16309256405),(1880,7896075759441511366684),(1881,16174940336),(1882,8412728729588001734816),(1883,1292559484488859662),(1884,130855441146029),(1886,8892380107599735521449),(1887,299615645461932316529529192465),(1888,963857187447775265),(1889,8302039253539717914657),(1890,27203266037662520273092614),(1891,8412539555310954938518),(1892,108202661326189092844003375),(1894,188022327369750),(1895,75264524673636262722601129),(1896,136905506840755),(1897,8781582520427289559175),(1898,106115221528730),(1899,121507981566109),(1900,9187577550176570228920),(1901,1071952930192629902),(1902,279800745413397015364444094489),(1903,1121529913046384852),(1904,8412526040113757798556),(1905,133055873933342),(1906,122609439449244),(1907,67132504405819074936500290808904417309),(1908,136355347628144),(1909,15839191221),(1910,74054860457265503704383520),(1911,72846193351496097525465233),(1912,23878683284360327426474001),(1913,828762946549137542),(1914,8412544060560386654376),(1915,15369765020),(1916,279807093454708262015361998880),(1917,707149813825765469),(1918,711654513434574991),(1919,1080949679992332315),(1920,279803768724178326555694850080),(1921,30225396249871542810591260),(1922,33618463044437783661710049189722194465779211157514),(1924,936861984002801742),(1925,206716307021912),(1926,100616455241785),(1927,6491118844266153468700924303376398),(1928,124806516326534),(1930,963870381855465495),(1932,8966081491310451245194),(1933,11611095179),(1934,69521647171901737529606312),(1936,86871888846983),(1937,133055269003350),(1938,16242098262),(1939,1026921331898515610),(1940,133601200128134),(1941,1026941673333424296),(1942,101167352135826),(1943,1008892638596743264),(1944,1004420926014726282),(1945,1040455773703315625),(1946,122609438769182),(1947,122601586933790),(1948,134156727795883),(1949,9150512902143969075257),(1951,15168430253),(1953,1396214294466838550),(1954,1396209346664513558),(1955,8966189600792728985734),(1956,156546505898354161178027518096747805097990),(1957,1026919682966642856),(1958,1049464069583937707),(1959,29319808793381737081315342),(1960,1071983720075239593),(1961,8966144558197707735208),(1962,1080963428250927248),(1964,8855364976073895190575),(1965,279803768687284828511060353053),(1966,67405215312816447027396764),(1968,97867139350674),(1969,1121530462667980984),(1970,1117005963795832910),(1971,1080969471202172961),(1972,105559626096671),(1974,101716973576349),(1975,1121529912912167096),(1976,1982488),(1977,3579078225696647274521),(1978,106394327265865868990152736),(1979,106394622638968621897580576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546039,get4 s2546039 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546039 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f463a884591a89 0x2b1a6a2c3cd09d9 0x2e3a75dc7a7001a 0x3802765c38100d6) (w 0x2dba700c011001a 0x2c0c46b4b6f9be6 0x3d6c4014df38ffa 0x3c1e45f88fd11ba)) (q (w 0x2656274899509dd 0xe3a789c6610b6d 0x3c5e19e8b8b049e 0x3c7e1c0806b1739) (w 0x201c1ac8e1303e9 0x179c6d28b071c86 0xdcc02f89eb1cae 0x3c7c6d2cb530606))) (q (q (w 0xe0403586a3052e 0x33be67783749e7b 0xd0470882131785 0x8dc58b4bc3867e) (w 0x4c409482df1c22 0x2f0c0878949199e 0x27ac14b835b042e 0x252616f8df8846f)) (q (w 0xe3c5e1810f199e 0x103a58bc9eb052e 0x33ec58b835506b2 0x8de78f823713d6) (w 0x78c3a5816b0eed 0x96c5c58e111bfe 0xd6c10b8c0f0f12 0x1a3c69e421793d6)))) (q (q (q (w 0xd041278dfe881f 0x2c5e4f5838f067e 0x23fa5c5c3591d75 0x13c42838217081e) (w 0x155c14b8f1f046e 0x3cf476580210362 0xe040358b3a8043 0x3e463140218042)) (q (w 0x384c1b98371067e 0x59210bcd830606 0x8410b4237944e 0xbaa010c0210dc2) (w 0xaf431442178522 0x2da2207c5b508ca 0x1a3c46c46e1857a 0x96c2d54a2791f6))) (q (q (w 0x26364c6829c96d3 0x169461a89f11c85 0xc0c5bb8b530f1a 0x2f0e1c789eb0d46) (w 0xbac10b828919dd 0x78c1c78bc316de 0x847b84b6f8722 0xa5c5b7824f16ee)) (q (w 0xe3c1c0806b0aae 0x9dc5ce823696df 0xb7c708837106e6 0xa5c1c78b6f0d66) (w 0x8de4f5838100d6 0xd6c1ac8e1d1c81 0x86010823706aa 0x8de3f084fb1195))))) (q (q (q (q (w 0x2dbe6a8812f033d 0x2f0e3e08085117d 0x10aa2e6c5cd0f7d 0x154c6ef442b8526) (w 0x2a8614b8aa0986b 0x36ba632c61318c9 0x57c78d4ccf864a 0x31fe2a98c7e99df)) (q (w 0x3b4a493c615124d 0x7340ac4d518c3a 0x1d261d5874882b3 0x42a6d7c0fb1be1) (w 0x185c71e410b8416 0x326e30d8c9a9bbf 0x3cc26bac6a11ae9 0x15445b74cef99de))) (q (q (w 0x28ae6e78a2a96df 0x3b122c5c58b12c5 0x6cc73349639142 0xa0e10682829be3) (w 0x2ac2121c1ad0485 0x153c4a74ab19b9e 0x31fe30e8c7e929f 0x42a051c54d0145)) (q (w 0x185c707410b839e 0x373e6e78ea29bf3 0x2c0a141c2dd0505 0x6ac7a74b038356) (w 0x383e1048ece8357 0x38f6095812503e9 0x4bc0c68d4b0ec5 0x30240198ca88ec7)))) (q (q (q (w 0x1de46b6875c9953 0x1a8a6a5c7c9002a 0xbe470c8e678bbe 0xe04035837506e6) (w 0x23646be88dc9d47 0x387458b4ebb91ae 0x3a8e0108ea30316 0x390c127827719d5)) (q (w 0xe3c4f583751daa 0x3b2e20d8abc9d8b 0xa2434d8e210a8e 0x3b140c58b170522) (w 0xe3c751848b1eaa 0x74c0e78557052e 0xa3472140218042 0xdc467d8dfe9d47))) (q (q (w 0xd6c762ce191d46 0x27ac010835906aa 0xd5470e8e4c8043 0x841c88c0f06b2) (w 0x3d546a3402193d6 0x5842f38e889c3b 0x1a8c1818b5306e6 0x2d5e16f8b569d9f)) (q (w 0x3692769c3550721 0x1a8c14b8f1b973a 0x861c0806b0042 0x2e2e4f58b8b162d) (w 0x2c5c18087631da9 0x1d8e0978341067e 0x84472868f11a1 0x33d278fc1d71dab)))))) (q (q (q (q (q (w 0x3b3c78f4f3192be 0x38ee71d881c9d9f 0x33da78fcecf1b05 0x33cc2da8dd91e62) (w 0x2074717881f1022 0x3c7c1e58b8f17ea 0x205c41181df0f4a 0x3b3e76780211026)) (q (w 0x1f043dd8c3f0f79 0xabc1c74c3f8f7e 0x994751829d06b2 0x190c33a4f1f93d6) (w 0x190e31288fd11f6 0x189c379845f0e55 0x23dc47a821f0932 0x190c2c483dd0b32))) (q (q (w 0x285c2688c3f004a 0x3b3436e8a35125a 0x4640c386db1392 0x23fc34788dc804b) (w 0xabc14f802509fa 0x37fc11e8359071e 0x1b7437f8f1f06e2 0x27ac1928119030e)) (q (w 0xa5c70e8e190bea 0x1efc34787b4804b 0x3c947b880250102 0x3b3c0d18b9d171e) (w 0x9676a81df19f6 0x941eecf1b0d45 0x3dbc76a4025852e 0x360a22fc02506b6)))) (q (q (q (w 0x3c841ba449983ae 0xc0413281350c87 0x1bfc3118341053a 0x61c51286dd0426) (w 0xe3c1578f710232 0x2fd46798f2506b6 0x75c0ef81dd0346 0x1266012845f0932)) (q (w 0x9424c835b1a31 0x210a012c45f03ae 0x2ee428c445f82b2 0x2b6424684998af6) (w 0x17b430a840a8de7 0x4ac5354ad9957a 0x14ec74a85768257 0x1ed40d687d68a77))) (q (q (w 0x6b43d14bb9902a 0x2040d38c96987f 0x20843df88db1002 0x2c9e59387c49a33) (w 0x30fe59381a5187d 0xdc274ac0250721 0x27ac7624ecf9bfe 0x3b4c74a8ec586b2)) (q (w 0x1a3c2314e95804a 0x303c74a4ed59882 0x116c67a4e95804a 0x3b36766889e99eb) (w 0x9478dc3590721 0xe4c14486069e3f 0x3a5478f8ed316a6 0xeb45514025804a))))) (q (q (q (q (w 0x24cc4a243ad8b2a 0x53c5f949339afa 0x88430b89fe97e7 0x326e64d801c9d2b) (w 0x17b2012c0250039 0x24044714f1f8c2e 0x19ea480c1d303ae 0x24b40c380c9027e)) (q (w 0x1df44b086cb0486 0x22f422d8cf70f0a 0x1f8c41087bf1bc6 0x90e0d287f8827f) (w 0x32433b81430ce9 0x1e143be86cb125a 0x1eea0a1c45b19ee 0x50a798c8f5057a))) (q (q (w 0x52c0324f3d8b6a 0x282c0c080c700fe 0x1dec32e89610d96 0x116c31481430f0a) (w 0x243c5e240658106 0x50e30c894e80ff 0x52e3f181a51001 0x78c5658d4b1085)) (q (w 0x23fc09f88fa8303 0x1a3c75d413f99e6 0x61c36e8a35027e 0x4fe0d18cf31b06) (w 0x1fac3d485b500c9 0x21ac3e5885b1012 0x218c412885910ce 0x8f409f886910da)))) (q (q (q (w 0x17d40c082eb03ba 0x4a44a48e1d1c32 0x1d8c58b810f0262 0x68c4f582af071a) (w 0x94351861519f6 0x351c1ac8606804b 0x9667d8025071e 0x947698ec50721)) (q (w 0x946d286a2804b 0x16d45984025971e 0x4fe1668e9480cb 0x2042012cda70049) (w 0x20743e287a51e7a 0x19520c0c81f1046 0x1a5c6fe85930f4e 0x38bc0c0460796c6))) (q (q (w 0x6e43d2418199e6 0x197661f8b270fce 0x1e9203cc0790d61 0x1d8e41188171d7e) (w 0x196c34d85f51265 0x20265f98e1e8fd7 0x1e2412c3591a21 0x9203cc1150222)) (q (w 0xc047184025973a 0xcf4151837090c7 0x25261348e4290cf 0x1f92433cdff10cd) (w 0xc1461d494f8362 0x2f52593c4a5182e 0x1d743e48bc586a6 0x20323a7c74f105e))))))) (q (q (q (q (q (q (w 0x7925f9cf691b22 0x79606e80d900da 0x19ea60bc1c70f59 0x1c8449689750322) (w 0x6462b0875b0ea6 0x30ee18189d515ad 0x30fe1808129158d 0x275618089d51429)) (q (w 0x2d4a688c5310e81 0x34444464d4b84e2 0x1fbc56d888b1132 0x494097882f02b2) (w 0x2262092c10f1a46 0x2232402c80515b6 0x20140af87ef1606 0x43c3e78507105e))) (q (q (w 0x2df44454805901a 0x49440688050252 0x22542da86e10f5a 0x49600e87cf0a0e) (w 0x4960928c3b1031 0x68c5f98d231949 0x9b47934125824a 0x94092426d86ea)) (q (w 0x1b841a987a0824b 0x642370c5b517aa 0x1b843ef895106a6 0x1f8c68887d6900b) (w 0x2f541a987c30faa 0x1ff468888d692a3 0x2b6c4a888f71192 0x43c097880502b2)))) (q (q (q (w 0x25c4024951804a 0x7401289510342 0xd4c6f84805824a 0x1b843ef87bb103a) (w 0xd4c5758f708dc3 0x41477d495197aa 0x37cc0a2855d00da 0x1c6c38f86d1133e)) (q (w 0x1f7c40e835312ea 0x41608786e112a2 0x1b865ea83531ee1 0x113c22b8bf71171) (w 0x1b843ef83530322 0x20140828c3b0b0a 0x416092801d004a 0x4143a7830106e5))) (q (q (w 0x1f5a082c01d004a 0x6463e287c31606 0xd4c5ea8df31039 0x1a3c47b41918322) (w 0x3dc41a98bd511ae 0x57c0c8810f1876 0x2072370c01d02c6 0x3dc41a98bd5128e)) (q (w 0x5740b08c3b0322 0x1b843a78c3f01f2 0x49400e8025020a 0x141c56d8f70820b) (w 0x17c5a98f708323 0x30fc3e485070322 0x155c08285071296 0x2fcc73987c2820b))))) (q (q (q (q (w 0x4140d181c30392 0x7d2082c125004a 0x4961ba83730602 0x64645e868f1161) (w 0x1b860b1815f0fcd 0x1d3e0b0815b0ebd 0x289a402cadb144d 0x41440249479876)) (q (w 0x254666c8388900b 0x2c0a402c8050249 0x289c61d810f1246 0x57c40f87ff11b2) (w 0x251a513c55702c6 0x2014513875d01f2 0xd4c3f14105820a 0x102430a8448900b))) (q (q (w 0x305c3e7409b8136 0x289e0de87ce928f 0x17b4110859304d9 0x161413886171c56) (w 0x41413883790606 0x2fde250865696fb 0x1846a585851c51 0x4145be8c1780be)) (q (w 0x7fc101836a96fb 0x9cc64a4cd99de6 0x945be8cd91a23 0x6dc4084105820a) (w 0x6dc40e4b7d9112 0x7243e14d4b912a 0xfac1eb4da58386 0x37ce7b987e49be3)))) (q (q (q (w 0x23743478adb11fd 0x1de256dc105024a 0x233a70fc16102c6 0x2b6c70f88231be6) (w 0x3c1a6f9c10511ba 0x305c0af886d1676 0x1de46888c3e90db 0x387c4118df310da)) (q (w 0x1de2436c10515b6 0x1f044118b4d02b2 0x70c0e581b71006 0x41444d886d0346) (w 0xed445e4105804a 0xe9425c8dd08ef3 0x1de447b44a98952 0x2a9a3bccc2d09a6))) (q (q (w 0x27441d744a98952 0x274662c812490db 0x222256dc31f0d31 0x1241fe4b4d9a56) (w 0x79c4f44c598ba2 0x3fc080865883cf 0x344621e840a93d3 0x1e82082cb8f0209)) (q (w 0x3d226e8c1cb0392 0x1fac34c4df3893e 0x207c5e287c48fd7 0xab412b89489c3f) (w 0xe427649498556 0x32a60058ca89c57 0x38c61d185ff1779 0x2fda5c2c5d31709)))))) (q (q (q (q (q (w 0x129432c4bf78cce 0xb9a182c3051d7f 0x164c31b4ec584e6 0xaec4de4ef38b22) (w 0x7e466549bd92ea 0x2e361e68b8d18a6 0x2db2665c2af054d 0x333c73d4efb8a1a)) (q (w 0x26d42048b8c999f 0x390a4adc61512b6 0x1c542f94b8d85b6 0x39ee10d89868be7) (w 0x1b8a783c1bf0f41 0x6ec3ee46e3825a 0x3d0627e87d29e4f 0x3d260dd81c50f45))) (q (q (w 0x39ee4408e7b11e9 0x1f0a532c12714c9 0x7fc6eb4f079e0e 0x28fc0fc8a3f03e6) (w 0x3d3e1478074947f 0x52434ce7b10d1 0x18c27abc7c9038a 0xa247624f5b8b66)) (q (w 0x18ec2f6863704b6 0x3d7e47683ae9d8b 0x3c1a7b5c1631551 0x298c4374f079e92) (w 0xcc01784ec9edf 0x6cc0d487a29ef3 0x1f6459f88169ef7 0x2df445949839306)))) (q (q (q (w 0x2df60db888c967f 0x22cc44481cb0f61 0x2df65be88148397 0x3df640a81a90fed) (w 0x1fbc3e781a51019 0x3e060d787c29eff 0x263a65eccbd1119 0x4b46564f838106)) (q (w 0x3e161a987d2995b 0x245a7c3c1df0725 0x372248bce5f022e 0x32f44684dc98b1e) (w 0x2145e8855e9cbf 0x7143db4bd188b2 0x23426e8cdd10fb2 0x26b45e44f8996fa))) (q (q (w 0xb7423149ad88b2 0x10843f44f8b85c6 0x108421387568fd3 0x106c75c87e89f1b) (w 0x3e3e0d787a08fd3 0x208a7c8c4830af5 0x39a43b4494f929e 0x2262a880888ed3)) (q (w 0x393e0d881171c9d 0x2b0e1b08ac31acd 0x1ec27c0c1a91f01 0x3e4e44488110366) (w 0x223c72ece5d102d 0x27140c14f9597e6 0x288427085a89f2f 0x1646350858f0b22))))) (q (q (q (q (w 0x151a510c5f91add 0x1d9c2c184271866 0x21b6305886c9adf 0x207a5fcc3a317f1) (w 0x4727ccc81108ae 0x19a46fe411d8262 0x1d4469e855c9f37 0x32d27cec1831226)) (q (w 0x2f9c1b186a30bba 0x251c4474f9f825e 0x1adc68349479ba2 0xd465d46b792ea) (w 0x160c1e38c4709da 0x77c7c84d078c26 0x192c4c483ae9f23 0x192e2fc860b1b92))) (q (q (w 0x3e6a4c4c1171f2d 0x18c34b82e105b6 0x37245db85f91442 0x14344db4dc98a8a) (w 0x2fe46b78f8c9f37 0x3e8662f838a9f1b 0x359a7d1c4571ecd 0x3dac3d04fa585be)) (q (w 0x3e9e0dd81bf0f92 0x1d7c3708aa91e91 0x1b860bd8fa70f86 0x1d7e3e281bb0fcd) (w 0x4b40cf809d1e0d 0x1b8666385490dc2 0x1d7e7bf8f810ebd 0x38ae56b8e2b1875)))) (q (q (q (w 0x27ea7a4c45b1809 0xd344c44f7f829e 0x3e062a48b8e9313 0x3e9e3dd821b0f55) (w 0x2182737ce6f16f1 0x4c456b4fa98ec2 0x5740fa4fab8462 0x17e5a98aeb00be)) (q (w 0x7e27d6ca13131d 0x8bc2d841f982ba 0x39227d7c61b07a6 0x3ea47d8c97f02ba) (w 0x30f45e54fa98ec2 0x22ec43987d30392 0x7e261ec8b31112 0x3eac02f41f982be))) (q (q (w 0x3ec60af8fb09f57 0x3ba7d9c2bb1091 0x207c3f08fb5822e 0x15445114fb79102) (w 0x31560ad8c549f73 0x5f6723817d10e5 0x2ff27ddce6f0cb1 0x185c4f74fbd855e)) (q (w 0x109c20d8a009f7f 0x3f0e08b87e09f83 0x2b527e2c7191f41 0x2b245664ad58696) (w 0x2e0a564c3930722 0x3112566c4bb097e 0x393c3e74fc78126 0x33cc14e4e4f901a)))))))) (q (q (q (q (q (q (q (w 0x3f2e2f38b529f93 0x3f3625d84c5168d 0x6847e7cdaf03e9 0x22027e8c15b18aa) (w 0xaec7e9c8f50436 0x1fa630587e89fab 0x1df27ebc9f51af1 0x16d415d862915aa)) (q (w 0x341e6cf8d069fb3 0x1d940da85271359 0x27164e280ee8ecb 0x3f6e24181d50af5) (w 0x3f7604182c51439 0x2c0a7efc6d10e35 0x1f4c7b28fe1822e 0x3ac27f8a549fc7))) (q (q (w 0x16e42ae80910116 0x267c14f89870662 0x1c7c49c870b15aa 0x86c1c587190e36) (w 0x341c1d7408b8696 0x152429e85931b66 0x160c6b787671866 0x14f42a4864a8123)) (q (w 0x2b5438d4a558a72 0x21cc72389751fcb 0x15ea7f3c8b90b6a 0x2b540d1877d176a) (w 0x16d415d8e471fce 0x21cc45d88b91f36 0x22dc44488bf1e76 0x3f941c54bb58a92)))) (q (q (q (w 0xaec415821b0b6a 0x82410688e911e6 0x14f44db8f5f041e 0x33843de482b8a72) (w 0x1bdc39748e991ea 0x86420183bf03da 0x10dc21c829d04fe 0x116c0428627053e)) (q (w 0x16d456a43bf8f76 0x1bdc5e1829e8def 0x28d447483bf0436 0x1c6c38e89391416) (w 0x298c54f838b0e32 0x742a484cb1fb6 0x2712397c50d07b2 0xd2c479c21b1f86))) (q (q (w 0x7447e88f5103e 0x1ff4315881c99c3 0x18ac10d86f68c57 0x25d438c871b1226) (w 0x24c35c462b8696 0x18ac40188231a16 0x743978ce10576 0x1ae637b871a8c57)) (q (w 0x23641a5821b12ea 0x20ac31588dd11ae 0x15246d3801d176a 0x1c0a315c09114aa) (w 0x1eb4550845b010a 0x45c4e2472f912e 0x298c3e7880d1057 0x86c2da872f1fb6))))) (q (q (q (q (w 0x226c44b89b71f36 0x2ed43158893112a 0x29542a48da7003a 0x3d243d5462b8122) (w 0x33862a48fdb18be 0x24c64b89131f89 0x16d415d8ce11016 0x21bc44089b71f36)) (q (w 0x221443e87ed10fe 0x745da862b10ee 0x24452a85491b4e 0x1fee79387fa8c57) (w 0x1e92370c1a30dc1 0x3dec37087e7037e 0x1fec7cd857b1ae2 0x1f9e0d185390a92))) (q (q (w 0x35c4437821b0e5d 0x225c7cd85b50af6 0x1f9c44988951136 0x745da862b0346) (w 0x369c0488a550a72 0x3f9c45d462b8a92 0x26ca3f3c8bf1e76 0x1574229837b09fe)) (q (w 0x114e38d8753070e 0xf5c0168f7915f9 0x161c33c402d89da 0x43c075802d09e2) (w 0x24b435a8e7b0662 0x2a8415a82b108a6 0xd2c10d808b055e 0x22a43ff88f511c6)))) (q (q (q (w 0x14ac47e88eb1096 0x2b52016c7e7081a 0x238448d871b0436 0x22e1a58f0112ea) (w 0x22c4738a631e01 0x1f9c5fc852b005a 0x22042da8fb2805b 0x2214075c87910fe)) (q (w 0xeac7c687e7005a 0x2b346d38547003a 0x18ac5fc80910a56 0x21cc7f18810805b) (w 0x154445988b10fe6 0x17e46bb8756856b 0x114e77b8bf907af 0x13aa2c3cfbd0715))) (q (q (w 0x84c08789650f36 0x1c643858987065e 0x1d5e139834b0b0e 0x3b6c15482cf1eb9) (w 0x6ac4d680770f82 0x208c4738457029e 0x1d5c46e880311fa 0x2fdc25f82f305fe)) (q (w 0x9cc7e085470976 0x15443508bf90a56 0x248c7f087e08eaf 0x23643ff88e3103e) (w 0x22c78088e68f37 0x1d5c00e8a630f36 0x21523abc5510a56 0x212403b8093055e)))))) (q (q (q (q (q (w 0x202c22b85b50356 0x1fb443c887f1102 0x114c3ab8877110a 0xb43508551056a) (w 0xb631580910a56 0xad63ff81c311c5 0xb46d28cc10ff1 0x1c8c3b9402d8c56)) (q (w 0x16745a181f11206 0x1d54159890f146a 0x16d46bc88490ea2 0x10347c6821b112e) (w 0x2b346d38547003a 0x224c5fc86410a56 0x223c44d88951112 0x24c54088568567))) (q (q (w 0x21240d582af00ee 0x203444b85b508ae 0xacc350855108a6 0x1fbc444888d0a56) (w 0x289c447889b112a 0xb43f7886f111e 0x3f42016c62b0122 0x1a8c5ba8ce31812)) (q (w 0x56c1ba83731596 0x23d4479881e8567 0x114e295834b0116 0xaec6bc809313ed) (w 0x23f44738d0b1046 0x18ac22980ea8c57 0x7468387e70566 0x1514295864b1b4e)))) (q (q (q (w 0x27ac5db85410a86 0x6dc41140eb805a 0x6dc405445391ce 0x1bdc4ec472390f2) (w 0x205c10d82bb0126 0x3f6237bc8e111c6 0x352c7cc881f0436 0x7468386f7036e)) (q (w 0x114c391864b1b4e 0x3ac0d18e73167e 0x150c2a289eb176e 0x225a075c02d0a82) (w 0x14ac32582b31c9e 0x223c44485430a8a 0x21bc6d3801d0a82 0x3eda075c02d01d6))) (q (q (w 0x3972159c75b12c2 0x61470d44539b22 0x1c6438f8913133e 0xff403b84f11f42) (w 0x964247897d055a 0x1e9c167824f04b6 0x17e4157814905fe 0x2ff41ba83710792)) (q (w 0x192e1398fa91402 0x24dc59785cb1b95 0x2702391c3c70b06 0x1f4c5108117055e) (w 0x21cc3f38e471022 0xb8c49c8fc88eaf 0x9947d08dcb0e32 0x1a5c2f782af0cd2))))) (q (q (q (q (w 0x1dce35085f91442 0x1bdc04582b30d85 0x3c04440408b8c56 0x1d5c3b9808b10f2) (w 0x74391845318be 0x2b2c677840b0c96 0x1a842a085450a56 0x3ac4f58bb70aa2)) (q (w 0x1d943d6408b805a 0xdc417f87a7059e 0x20aa159c27317fa 0x86c7b787cf17e6) (w 0x1c8c44a82b3003a 0x223c4068acb19de 0x22c446888910de 0x1a842a889eb176e))) (q (q (w 0xb42a0852b01d6 0x22e5a888b2805b 0x2b22075cd3d1281 0x53c4c442b383ae) (w 0x21cc72388110fa6 0x114e45888bf0fe6 0x18ae08b834d1389 0x192e2f385dd0f0d)) (q (w 0x86c2da8dd90e05 0x208c40e881f1c5e 0x2c3c53d832c8def 0x23a410d83be8e47) (w 0xd141c782af053e 0x28d437f89a50e46 0x61436d86dd0d6a 0x1cdc3d543bf8dee)))) (q (q (q (w 0x1f5a391c80b1102 0x1bdc1df88dd02fe 0x4cc27683b10e46 0x3d840a48f2105e6) (w 0x3eec56784a519c6 0x2e3c265865d08a6 0x33cc351864b165e 0x3e441598da7003a)) (q (w 0x27ac4db8f9b07b2 0xb45c78da70122 0x1f4c2b187b082ff 0x22fc43988b91176) (w 0x3cf43db42b39166 0x238447187d91202 0x283a1dfc1d30346 0x239a229c6c31a72))) (q (q (w 0x74c0d18453077e 0x34e452687aa877f 0x2145e187b70f42 0x13b41d882b3077e) (w 0x74c5c18ce30316 0x369c567851b0346 0x193c7b043bf971e 0x196c1df8a7d094a)) (q (w 0x5fc6198bf919a2 0x369c00e864b165e 0xb4351852b0122 0x19d47bb8cbe82ff) (w 0x1b6c489892d0ea2 0x60436b80ef1a16 0x2abc278865b021e 0x33cc1328e6f0ca6))))))) (q (q (q (q (q (q (w 0xdd41b98ce30566 0x2b3c0d1816b03b2 0x2e3c325801d165e 0x15047dc86131b4e) (w 0x14ac351817f0a8a 0x2e320bfc02d13d6 0x27ac1eb42b385c2 0x12946d78b5c877f)) (q (w 0xdcc7b0851b1e42 0xb6477043d797ee 0x122406c445385be 0x15c2f78059084e) (w 0x2fe41ba871502ca 0x19342f186968ac7 0x106c21385ea8c97 0x158a37bcc330a8e))) (q (q (w 0x181c229838f04ba 0x2b3c326864b03c6 0x27ac1eb82ff060e 0x152437b8bf90aa2) (w 0x2fe404883bf0d42 0xefe0bf8549005a 0x2ff417f82cd0f4d 0xf5e4f5827306e2)) (q (w 0x114e59785e31969 0xdc476b8391159e 0xff412a803a8ac7 0x1a4c32984d709c6) (w 0x123c05d864b00c6 0x11c0b581d906ea 0x25fc3d38acf0792 0x15442a4856305fe)))) (q (q (q (w 0x37244f58bb70a8a 0xefc67783d71596 0xb6016817f0d42 0x2812023c2570b8d) (w 0x3c841bb417f9bfa 0x3e7c5d381330bc6 0xfbc66e84a51da2 0x26dc4f6868515ea)) (q (w 0x163c04886610a1e 0x33421dfc02d17ce 0x19841df8bf9159a 0x33421dfc02d0122) (w 0x3b821f7c5490cc2 0x2f7457a87690bee 0x2fe41f784bb097e 0x163c1df85490aa2))) (q (q (w 0xb4330809117ce 0x2bd41af86068123 0x27ac213842f13da 0xb433080910d2e) (w 0x178c59a8dfc8123 0x36645798be70c02 0x2e9c4f58bb70cc2 0x318a016c02d0122)) (q (w 0x3e6c5758b53023a 0xc145958595136e 0x4765aa8aea8123 0x3f2c4f7430599b2) (w 0xc12048c02d0122 0x2c9c28d8e2b0262 0x2fe46b785471f82 0x2460168fcd0122))))) (q (q (q (q (w 0x263440e8763103d 0x3544be8cf31542 0x39ac015803109e2 0x99400e8ad71c56) (w 0x5ac0b681311c26 0x17c5a9814902b6 0x15046d38fab15d6 0xb472b8b8f0122)) (q (w 0x2b5c1128c3a8057 0x3bac13b8ee11646 0x109c20d8fc10bde 0x3bdc37b8d6f0a8e) (w 0x1a840168e571f9a 0xdaa048c5510a92 0x384c56b822508a6 0x24402f8b530262))) (q (q (w 0xf72015c02d0056 0x356181837104e6 0x17c76981311715 0x3540488ed71f56) (w 0xc0c1b88e5704e6 0xcfa015c02d0056 0x395c71f89ed09b6 0x19840338303168e)) (q (w 0xcfa015c02d0056 0xb67638dff166a 0xce40fb802f0559 0x95c62040918602) (w 0xc164a4801c81ab 0x202a1dfc54d0d45 0x294a1eec63f199e 0x24c50b43ef8436)))) (q (q (q (w 0x17f475c863a884f 0x136e4e584d488a7 0x9e019802707f9 0x232440e8d0310fd) (w 0x158e10d89c48a8b 0xaa22fec0310471 0x21da303cd1d1916 0x31cc464463f988a)) (q (w 0x1eca325c81310ea 0xd7c48546859ce2 0x20c0c346f7871e 0x9cc38a8e288e47) (w 0x1404282872a8e6f 0x14164d085608a03 0x1d5e15782bd1935 0x30123b1c1af0fc5))) (q (q (w 0x168e2d985a31e1a 0x23323b2cdcf0af5 0x105431347739436 0x11743a8877b0abe) (w 0x1e1e28387e2882b 0x3223cdc0930871 0x3a4c1c547e788ca 0x20ae14480d48ff7)) (q (w 0x204424ceb7030d 0x24007813490ab 0x23ce0e487e291d3 0xa1400f490191ca) (w 0xe2c1c4831506a2 0x51200fc7210d76 0x2122481c9751fbe 0x31b40fe891504f6)))))) (q (q (q (q (q (w 0x32c24c4c34f06a2 0x3a402880230482 0x61c0c2829f053a 0x268618a89610d76) (w 0x1ac24d9c60d1635 0xa74074802300a2 0x24e40778185053e 0x2e8a011c0931226)) (q (w 0xa444d940e98cd6 0x201c55349b39276 0x7340cd48078016 0x153c6a249cb82b6) (w 0xe2c4d0838893b3 0x1aec78749a18e42 0x25c3ac49f78e42 0x56c0ce4a05813a))) (q (q (w 0x71c3df81a3140a 0x32c72a4a0f8fc6 0x3cc07c819d02de 0x1f8c0e387bf141e) (w 0x3ce47988990346 0x3cc40081bd0fc5 0x20840d887e281e7 0x28140cf40f381e6)) (q (w 0x1efc400819b02ae 0x6c40e381bd1042 0x3ce0d180f30fc6 0x31aa0abc0cb02dd) (w 0x35a479c5771f22 0x15b62b68a0f82da 0x15e4068c0d102f1 0x31ac1fc856c944f)))) (q (q (q (w 0x130c51383928adb 0x239447985791ae2 0x15b447881a301e6 0x68c07988e511e6) (w 0x26142bc456d91e2 0x23ce07988e50346 0x23ca513c15301d9 0x3cc472856d0a82)) (q (w 0x68c2a085788adb 0x14ea479c0f311ca 0x15b44798d71019a 0x68c07988e511e2) (w 0x10940ad8174819b 0x23940d18ab5084b 0x1f8c0d6882101e6 0x1efc47888f30a52))) (q (q (w 0x130c426453b819a 0x1f8c0d688210a32 0x23cc1f888f10a52 0x130e29d80cd0f7e) (w 0x23940d184251571 0x1f8c0d6882101e6 0x1efc47888f30a52 0x2392066c4c3019a)) (q (w 0x92212c0f30a82 0x10942bb44c38f12 0x3cc47281a3019a 0x10962608698819b) (w 0x23c46b885390aee 0x1efc07988e50346 0x3343f188010372 0x1d450280d68a77))))) (q (q (q (q (w 0xfe46528d5902c2 0x15ec2bc89b70a7a 0x68c47884110a76 0x52c41080f311ca) (w 0x33440081b90f7e 0x58c4ae40cd8fc6 0x14ee2a08e968297 0x15b62bb8fdb18d5)) (q (w 0x1f8c0dd85411001 0x3cc47280cd1132 0x15e42128d70909b 0x1efc400856d109a) (w 0x6bc0e281bb1042 0x239406688990fc6 0x33647881a301e6 0x3ce30b8273151d))) (q (q (w 0x15b603b8425803a 0x1f8a282c4570a09 0x2a0c560484d9ee6 0x23ce1a986db125a) (w 0x257636d892d1801 0xe22526ce6706e9 0x1c6414f838b1e06 0x263436e89130dfe)) (q (w 0x294e15d8093030a 0x25ac28a802111c9 0x177c4358b211516 0x236a52ac6a30c2e) (w 0x1c7c4cf855d0a62 0x20043f1835312ea 0x294066819f039a 0xc6c22e8b9494f7)))) (q (q (q (w 0x15842ae85bb096a 0x24b44cf867b0cf2 0x25d4481871b0e3e 0x43c3f184b586a6) (w 0x33445588ef14f6 0x20144ba4a7b90d6 0x115c2b0875b0e42 0x23fc0668a7b117a)) (q (w 0x29ee47f878710d6 0x59c0ad8a531041 0x29f60a4884f11de 0x9944c6852711b5) (w 0x17d41ff80cd157a 0x61429386909503 0x1e143bd89610046 0x213c4558a810c4e))) (q (q (w 0x3bea348c437019a 0x2d82540c50911e2 0x1c2413344c18982 0x2e7447b47098cbe) (w 0x2a2e066835317aa 0x3442279c4f31199 0x3a442c24aaf8832 0x3acc5108d76959b)) (q (w 0x23ec57ec5f915e7 0x2c6e47882af0576 0x2c8e47884851aed 0x362c2958b4911fd) (w 0xb8c16e8c411892 0xb8e2fc8b231d66 0x13c42ab895b0ee5 0x13e44ad88cc8ee7))))))))) (q (q (q (q (q (q (q (q (w 0x26d428b495b89e2 0x154c0d888209647 0x1ad47294b27819a 0x3dcc4104b3f8db6) (w 0x23945ce8b270aa6 0x10bc46687e31572 0x35dc5914b4391e2 0xe8c1d485ff11e2)) (q (w 0x236c5a184070aae 0x2c8c5fa88e49647 0x243615e890c9647 0x23341ee8a1b09a5) (w 0xec41e283c1024a 0x153c42688cc9687 0x5ec5a1484d91ca 0xaec61b88989687))) (q (q (w 0x112c03b829d055e 0x1d444e786151686 0x1aec48687bf08e6 0x994139886b0eb6) (w 0x1d6403b8c1e9687 0x2d0c0a4815d030a 0x258448687bf08e6 0x99430a875b0d76)) (q (w 0x1efa5a1c27310d6 0x113c232844b0142 0x18544728b430abe 0x2d261e280cd04ee) (w 0x28465a83911d89 0x295c2358a931c32 0x1d645a488fb0bf2 0x1504295815d02d6)))) (q (q (q (w 0x18542a188f1176e 0x308470c4a9384ee 0x2d462fc8a570d2e 0x86c36b81170fc5) (w 0x21ac066877311ee 0xf04279883a8ee7 0x21c046844b0d4a 0x384441877300ee)) (q (w 0x7d4092844f08ba 0x2d0c5a4855d0abe 0x23bc5498b5111f6 0x994295884f1156) (w 0x2edc1ec854111ca 0x21ac13b861511e2 0x24321e0c0cd04e6 0x157c3df875b0d76))) (q (q (w 0x110c47d844f08e6 0x16142f483c3193a 0x99429580cd0782 0x150447288f1176e) (w 0xf06139886b0c2a 0xf043f18b271099 0xf062a088e511b6 0x88419e80910681)) (q (w 0x3b3a1e1c61704e6 0x1e04205444391e2 0x1d2c3bb8a011f82 0xf0a239c6a10c02) (w 0x110c1108d2f0dda 0x25c2279c2730d42 0x11cc50085850882 0x13cc13986011e7e))))) (q (q (q (q (w 0x2e1c4d0878488e7 0x23bc42688bd0126 0x724435884f1156 0x2c62279c5570fc6) (w 0x233422b8b871436 0x20847718551117a 0x2c6c3f181c909e6 0x11cc435855700d6)) (q (w 0x2a943bc44f391b6 0x24c08c8a171cc6 0x22f435087e30d4b 0x23342a688210a96) (w 0x2622376c5b30a92 0x46427b8a1d0742 0x114422a86ed0fc6 0x1d1c3c286270c4a))) (q (q (w 0x22ac4778b1b1342 0x152446688db109e 0x20842a588bd0126 0x23ec27988e50a9a) (w 0x11cc43585f50bf2 0x28d467387888743 0x55427e86dd11fe 0x339c352445589e2)) (q (w 0x1b6c4e486a108aa 0x21ac0aa86dd146a 0x310222ac8bd08e6 0xabc1c78d4706b2) (w 0xe8444c87e308aa 0x20842a5860111b6 0x23942a488cd0a9a 0x17d42fc88fb09e6)))) (q (q (q (w 0xe4406a83928743 0x1d8c44c40d59da6 0x20841d081a301aa 0x23ec27988e50a9a) (w 0xe862fa86010bf2 0x11562b28b85136d 0x310413787151579 0x386434d854108aa)) (q (w 0xe84775854d11e2 0x13ce3ce8ac688e7 0x7da27bc22b12c9 0x2eaa056cd51015a) (w 0x1a96180833f0602 0xcfc115830103e5 0x257c21b46ed8682 0x1dce1ae833e8ec7))) (q (q (w 0x112a035c06b111d 0x14f434d47798c2a 0x1e262a586a100c6 0x15346a787610e6d) (w 0x3ec479447378a96 0x1dc04983048ec3 0x33fc31e43058d42 0x21b23cec6a10b9e)) (q (w 0xea423d87490b8a 0x3af45a7447b8746 0x21b66c788228e93 0x61244cc41b0815) (w 0x3465b495f92c2 0x2ca40b249718022 0x32d47214989992a 0x11ac335868d04ae)))))) (q (q (q (q (q (w 0x18ce14486350c66 0x112a31acb351215 0x183c31d8c27019e 0x1f3c08f886e9527) (w 0x2c6662f8f6e954b 0x15da593c1af02a9 0x3ad25a1c54103b6 0x3ad25a4c1d51fb6)) (q (w 0x165456849a99352 0x15c45764b519276 0x5240c24b55936e 0x78616e81e096bb) (w 0x2d465d180e916a1 0x290438f899f0a69 0x22cc0e582cb10b6 0x2d446c4844f0f62))) (q (q (w 0x20dc30289b30506 0x2a6c30680e91112 0x17041a28ba30cda 0x180c21888448397) (w 0x37f40098011001a 0x72c23589b31276 0x3a454d85950cda 0x390c31640e99746)) (q (w 0x1d342e78ef31bfa 0x58c13641cb8c1e 0x2e9c2c2862c8507 0x17e40e5863b0512) (w 0x72e0748d8d0c1e 0x11ac335862f1aed 0x3932218c4711cd2 0x10c40e5453593d6)))) (q (q (q (w 0x10c62ca8ea68397 0x35da2e0c60f179d 0x1064031462f8bf2 0xb2c68944198bd6) (w 0x2f9c0c848458c22 0x26cc5d385849367 0x3a607481cb0bf2 0x72e08b81af1381)) (q (w 0x38fc3bd8e471a61 0x22e42fa86010c4a 0x222415d8ba70afe 0x377a520c5b30b0a) (w 0x216c5d386010bc6 0x16144f68a111482 0x26ce07488bb1366 0x29063368b350d11))) (q (q (w 0x13525a8c4ab0321 0x2d444d94b618c92 0x2d462a68b489367 0x22f248bc1af122d) (w 0x159c5c1c68f1d5e 0x30125c2c54b1162 0x2e0c4584b8b8576 0x2e7c1f585a89707)) (q (w 0x22c42c1830a971b 0x3cec6024b9f8a96 0x24147c988890b46 0x35c41ca8ce5006e) (w 0x2e1412d8f3307aa 0x16cc1f985db12b2 0x15243508b9f171a 0x152c45d88b70a9a))))) (q (q (q (q (w 0x26822d1c56b089e 0xe4467988891f26 0x19dc39b8345003a 0x2e146b88aa30cb6) (w 0x1df4496868f117a 0x227445a86290f0a 0x204445888b7106a 0x15ac22785490a9a)) (q (w 0x22ec2d188b90b6a 0x222239bc54b117e 0x15ac15d89058726 0x1cdc157854b1176) (w 0x1a8404c8d4e92b3 0x256442d8737055e 0xb1448240998a96 0x1cdc15780990f62))) (q (q (w 0x2662a588bb0ad6 0xe4a39bc6a11ac9 0x1fc6ba49058ad6 0x18a41a28f3b0ef6) (w 0x22247c982c5180a 0x16d4227854d120a 0x22fc45d85a31172 0x152c3d880990afe)) (q (w 0x3e4c79d838a80ff 0x377c1eb8b771112 0x167410982730e96 0x1e143bd8721121e) (w 0x1a8403f82af0c52 0x16d42b3844f0a9a 0x152c45f88bb1172 0x168c04c85850afe)))) (q (q (q (w 0x2434132837080ff 0x1e1472386bb0606 0x3d6467986290e06 0x20443d8807f003a) (w 0x22e42da844f0a9a 0x16142a588bf1176 0x35c203fc5a30132 0x22dc2b3807f1706)) (q (w 0x37a442d407f8a96 0x2667c388890576 0x168e157854b0d42 0x15f41d1854100e9) (w 0xcc571805507aa 0x9742d780dd01be 0x1fc350825f04a2 0x22f206fc54b0a92))) (q (q (w 0xc8c3478b351e72 0x244c5f043d59162 0xe2c3e987f30e32 0x20da2d7c1a303b6) (w 0x22242d780df07aa 0x22ec2d183451f0e 0x1524457854d1022 0x3e1c55d854b1162)) (q (w 0xf560ef839481bf 0x152c3b3853915d1 0x1e223b3c5830a92 0x1d9c2be8c8d0bfe) (w 0x152434788bd0b06 0x22e403f88b1116e 0x3e142d747898a96 0xf5444487890b5f))))))) (q (q (q (q (q (q (w 0x152445788b101be 0x168c45f854d1022 0x37e2a588b91176 0xf560ef85af1111) (w 0x22f449b89cf1849 0xe2c34785b30e32 0x4641a981af180a 0x12ca2d7c8b109fa)) (q (w 0x1d9c41b857d04b6 0x15243508583165e 0x22c4185807f0a96 0xf542a588b90a96) (w 0x204445f88bb0b46 0x22c42a488af0a9a 0x1f4a3c4c0df0a96 0x1e2416c88890b5e))) (q (q (w 0x204445f88bb0b46 0x22e42a488af0a9a 0x226206fc0df0a96 0x3ae43a5877700c2) (w 0x2f843e940618d42 0x22bc45885410fe6 0x15342a588110a92 0x15f427887ea8b5f)) (q (w 0x1e144b085af0f13 0xf5406f85b50c52 0x22bc45888bb0b46 0x152445f854d1022) (w 0x251203fc07f0a96 0x1cf439384f514da 0x35f42fa841308ce 0x26206fc89d116a)))) (q (q (q (w 0x24b451a80df055e 0xf642d786db0dba 0x22dc3508557136e 0x152445f88af1176) (w 0x26603f80bf0a96 0x22e434787671179 0x2662a588b10132 0x222206fc1190fa5)) (q (w 0x2a0c33a43d59e76 0x37c26989cf0f1e 0x20441f083e307b6 0x152445788bf0a9a) (w 0xa642ce43db8a96 0x1e3c4b0890f0312 0x16d44a289330f2e 0x196c2bf85831172))) (q (q (w 0x222214ccb47160e 0x60c0d181af159e 0x19a4560879712c2 0x21cc1a681190cb6) (w 0x1a64233c8bf0fa6 0x13f408c85250532 0xf6c4cb84130fa6 0x125424d8497117a)) (q (w 0x227445a86a10aae 0x153440888af1162 0x2fc2a58549117e 0xd346018cf887b7) (w 0x22bc43987d309fa 0x152445f854d1022 0x57474444138a96 0x2bac34d85e302bb))))) (q (q (q (q (w 0x25845f087f316a6 0x1f4c27e84d10e8e 0x22f406f84130606 0x204445788b10d1e) (w 0x152c2a488bf0a9a 0x22ec03f809907b6 0xb14313407f8a96 0x37e2a587d28133)) (q (w 0x196c2c189451171 0xd1a1edcb47160e 0x119c1a6865705e6 0x24b445e83db10e6) (w 0x2fa436d84950936 0x13f4458814f17c2 0xa6423343db917e 0x43425381770292))) (q (q (w 0x17d42ff800b00e6 0x2b2c3b086690cce 0x15043a586990d36 0x22c4350868f117a) (w 0x22fc2a68811115e 0xf6c3f9854b0a92 0x37c0d684fd0232 0x22bc45d807f0f62)) (q (w 0x152445f854d1022 0x38c455c40738a96 0x22dc3308a1100ff 0x22c418580730a96) (w 0x152c0c840df8a96 0x198403f89ec8533 0x644039854b116e 0x30e455c407f8a96)))) (q (q (q (w 0x26ca185c6890aca 0x152c5b1883706be 0x1fc33f868304be 0x3c6203fc0df00e6) (w 0x10ea06fc3031c4e 0xf6e39c8189099a 0x9cc59083d71215 0x104e34c86a10e96)) (q (w 0x32cc09f8867071d 0x1c8a107c20f027f 0x77c3d187c30232 0x1a437344678346) (w 0x189c18a837d0482 0x25d41c4829f018e 0x1c8435d86cb0ef6 0x1a60df873b1416))) (q (q (w 0xa1c1c583150dcd 0x11e4307863a850f 0x13360dc87d4892f 0x13d60d18e811ce9) (w 0x222a2d1c1a31845 0x222c27a85a31d86 0x168c44586ef0b46 0x13d62d1888b1d0e)) (q (w 0x30c45ab8ed30dbd 0x27406b45a38346 0x58421583f9133a 0xdcc6ac8529136e) (w 0x231c34b8b490d32 0x15341c88323063a 0x56c0ab45af8346 0xc841c985af18fa)))))) (q (q (q (q (q (w 0x14ea0abc1a30722 0x25e40c4453b918e 0x14ec03f8093053a 0x293c0a48b3504ca) (w 0x204c1ee81a50fea 0xb4c42e82af02ae 0xe443ea84f50726 0x204a0abc5a30346)) (q (w 0x6f40d887f51eda 0xe443ea81571186 0xb7c1c941578346 0x68c61881570dbe) (w 0x55c742888a82af 0x2746d7899c89eb 0x153463e8aa91396 0x222c76084f50fea))) (q (q (w 0x56c760453b82ae 0x1fd40ab888b0a76 0x55c44586ef09ea 0x55c74788c282af) (w 0x56c72c8c7c89eb 0x303c012453b8a9a 0x6b429d88128b47 0x6e43fa81a309ea)) (q (w 0x16be0ab87b30faa 0x168a341ce8b1025 0x2d2c40945a38346 0x3d2c0dc81ad0fea) (w 0x1ecc463835f0faa 0xe4c1c8825702ae 0x168c56746cb8346 0x4e2365c6cb0346)))) (q (q (q (w 0x39f4409819b0216 0x13343ea87f5035a 0x55c3d981a30d96 0x1a0a085c5a30b5e) (w 0x55c3d9810b0a9a 0x55c3d98e8309ea 0x4e649481848217 0x55e2e2860d0c79)) (q (w 0x19ec1c586210ac1 0x244c49687190ea2 0x82c17444cd8db6 0x153473f44f5840e) (w 0x9a41638bfc8b47 0x25d40498c668b5f 0x28dc34c46218576 0x115c4a0865b1546))) (q (q (w 0x153445788c31296 0x1a0e467810b0aa6 0x1b7c7998f51071d 0x184c2c18f3f165e) (w 0x1bbe08084a68d97 0x12f61b98659097a 0x1b2c5ce472385fe 0x1f541ee84b48d97)) (q (w 0x227c46288c31296 0x1c9e085885d119e 0x61439ec26512e5 0x1c9c03980930c42) (w 0x222c4ba87191226 0x42c34188130d96 0x2e74255861f0c82 0x21d4543885d0b06))))) (q (q (q (q (w 0x3822341c4ab119e 0x2da464946cb8522 0x281c36586df0446 0x184c391868304e6) (w 0x332c6be42238b06 0x1c7456a8a350426 0x276c2da85870e36 0x2f9c1eb88cf1116)) (q (w 0x42c13985ed0bea 0x1a8411188c910ea 0x119403988c28bdb 0x276c2da8c0508b6) (w 0x222c30f810b119e 0x17b2039c88b058a 0x17f415345ed840a 0x9a471685fd8552))) (q (q (w 0x88c39185ed0dbe 0x36045b145ed8d42 0x320a341c27306e2 0x1a0c36f472784e6) (w 0x1a1c32683708d07 0x34bc166825b00e6 0x1c9c73c87b30d06 0x17b413986a11192)) (q (w 0x1ae42c340738446 0x3c4c44589db119e 0x187c43a810b07ae 0xa9c12882131192) (w 0x9cc03985fd040a 0x8ea039c2230d42 0xaec0e5423b8062 0xf5c1c7888a87af)))) (q (q (q (w 0x217443a88130faa 0x24fc5b288ce8bdb 0x115c08583491e02 0x1a0e0e983908bfb) (w 0x1f543d985fd1116 0x153445788c3010a 0xa6a2fec85d0aa6 0x524132818312f2)) (q (w 0x1b7c17f837306e2 0x72c44582df05b2 0xf742f6810b055e 0x17f440986850faa) (w 0x3c9442e88750436 0x1b1478080948bdb 0x230405f80070a62 0x56c0f4804f0fea))) (q (q (w 0x24e40d0819f0536 0x1c64087811b0226 0x1f545e583491382 0x1dc085889f1072) (w 0xaec1c0817b0aae 0x17b442e88750436 0x157c2988eb0800f 0x233a027c4650216)) (q (w 0x103c31488cd1eb6 0x13c3aa8a350d1e 0x1eca027c2bd08ca 0x222c460804f0d06) (w 0x2332003c85d000e 0x13c44a5868f0cca 0x7643fa83dd1606 0xb7c16c86df0722)))))))) (q (q (q (q (q (q (w 0x13e1c788130aae 0x1e2c19681fb04cd 0x25d438c89390e16 0xf5c3ea40958576) (w 0x86c027888b0237 0x1c409868510ea 0xe42003c8c110ba 0x379c34241fb83be)) (q (w 0x1f522fec85d03f6 0x252341c10f1382 0x1a3c35786f90e0e 0x1f541a489c10226) (w 0x1ecc03d807d1182 0xaec085889f1072 0x1a0c0cf407b9116 0x204a03ec10b03aa))) (q (q (w 0xaec03d807d0236 0x1c46185fd1116 0x21d410d80770bda 0x297c4de400790ba) (w 0x21d410d810b1116 0x13c460407b90ba 0x7ec1c888c303a6 0x10a027c00700f6)) (q (w 0x1f9c381824d07d2 0xa7c38086c908ca 0xf743254043857a 0x1ecc15e85970216) (w 0x1ee003885d009e 0x1f545e58de71115 0x25642e807d8216 0x12c402186c10e55)))) (q (q (q (w 0x157c00c83e90282 0x10543f38ae50e06 0x231404a88c308ca 0x267c364810b113e) (w 0xa7c49c87190e02 0x217410d87b3057a 0xfa42588b008033 0x189c2af80c7049a)) (q (w 0x10543f38ae50e06 0x1c044cf86c908ca 0xaf414f89390ef6 0x10c03e88c28087) (w 0x641988333061a 0x24e435a871900f6 0x1ecc15e829f0dfa 0x231410d8007009e))) (q (q (w 0x21d4085889f1072 0x88c792400790ba 0x1e00380199192 0xcb2021c4650abd) (w 0x86c14d804f9496 0x24e415d88750032 0xd144ba87190e16 0x66085885d000e)) (q (w 0x1fd472181d91479 0x53c1ba8a4f0eee 0x86c7cb88c70292 0x21d408582231192) (w 0x222c1ee834510ba 0x3c8c0bd80070032 0x88c132863480f7 0x1c085864b1092))))) (q (q (q (q (w 0x1ecc15e817b0d0a 0x5ec03d83dd10ba 0x35043d9407b9182 0x42c0eb81d31186) (w 0xc8c2f1865480fb 0x2b3c18e8cb5166a 0xd1411188c900fa 0x3aa203ec8cf0faa)) (q (w 0x3c9204ac2af057a 0x1ec409800700fa 0x18d203ec0191116 0x44e1448291174e) (w 0x1b7c5d3826f0c69 0x1da208dc36106be 0x88c74d866117f2 0xa345d986f709e2))) (q (q (w 0x75c461811b0bea 0x1ecc0898393183a 0xd841af86df0822 0x1ec409809500fa) (w 0x187c08580191116 0x1ab2003c00710ba 0x185c2c34019861e 0x8bc6a8407b84e6)) (q (w 0x10c608862680fb 0x17d434b409588ca 0x196c2fa87988237 0x1a8c0398f248283) (w 0x1a5a003c0070c2e 0x32d470c40739642 0x88e12485be83f7 0x18dc15785b31261)))) (q (q (q (w 0x14a454d42498c76 0x81c2fc869b1c32 0x9362c285c50e9a 0x112a1f4c66b0d31) (w 0x1a5a20ac5ad1856 0x17e465a45ad8cde 0x17b612f8c988b7f 0x232c36f82e1071e)) (q (w 0xda466d45fd800e 0x1c46583698916 0x195c2888d328c97 0xbfc334866f8d32) (w 0x3c9432585fd0d07 0x144417f8d348bfb 0x113c4a589408c97 0x17446cb863d1186))) (q (q (w 0x180c34983af1462 0x196c46788c70216 0x18443348a510cce 0x19a436f8a511852) (w 0x3c9446389db0cc6 0x1c46586110bfa 0x2bd4294879c8ba3 0x1b7c6998bdc8d0b)) (q (w 0x3a6c69085110d0a 0x232c46385d10cc2 0x29da288cf25000e 0x2b443d988c31346) (w 0x924295844f08fe 0x1746463810b0d36 0x199c46789db0bf2 0x232c43a865b0cc2)))))) (q (q (q (q (q (w 0x17f44458f25000e 0x232a288c51110ba 0x182c28880070cc6 0x1742288c0071196) (w 0x217446789db0c16 0x21145d3865b0cce 0x21d428886050bee 0x222c79280071196)) (q (w 0x12ec37740078bfa 0x160c1f58d848977 0x29e443f43eb926e 0x95c7a54511910a) (w 0x15822e8c3930722 0x2a3c11c45f789f6 0x373c2bc4239855a 0x1a161a88ee68bfb))) (q (q (w 0x2d8a343c5831909 0x1d7235cc60118a2 0x27441168c95182e 0x2742360c2730456) (w 0x2430b82ad00b2 0x2092138c6c104e2 0x1b163508d750b5e 0xbe41808d0f004a)) (q (w 0x1b045d288ed0d82 0x1bb613886ec8dbf 0x1c6448989731791 0xd1415382af0716) (w 0x207c0d980b31176 0x252404f87bd015e 0x23b437682f90d82 0x225c13883010eba)))) (q (q (q (w 0xd0c30b82730dbe 0x164048409f8d82 0xdd430b8339055a 0x246139809f06e2) (w 0x27e09481310eb9 0x2232138c9130305 0x3c5440a42a79efa 0x223a19ccc4309a6)) (q (w 0xaec14d46c19ed2 0x1e841a687c08dbf 0x19e432384d08ddb 0x27ec36d892d1392) (w 0x191e27e8117068e 0x3582123c2470081 0x88436246ef8d42 0x1ee42d786ef040e))) (q (q (w 0xd5410745af8d42 0xb1c1348e6c841f 0x16ba362c6a11966 0x83c362827d059a) (w 0xe4c6af8f548b5f 0x18d412b8ea28ddf 0xe4c1c886ef03f6 0x1bde60d80e88ddf)) (q (w 0x256c47b8de30775 0x13e4466854f03e2 0x13fc41d86eb0dd2 0x11741f088ef1156) (w 0x113c47f8457117a 0x1241f880d883e3 0x2d5455f43bb875e 0x189a1f0c8f1136e))))) (q (q (q (q (w 0xb8462044ff8ec6 0xc8c62046e985b6 0x1c1e1c9839104ae 0x1d32395cae10911) (w 0x2b723a6ceb304b6 0x293c2e841d183a2 0x56c1ba81cf1bba 0x1d8e0ad8a4c8ebb)) (q (w 0x38f41ae82250681 0x2bc23b4c1f5193e 0x2a7c792829d13ea 0x68452b813b00ee) (w 0x1da40058daf1aaa 0x31d400e8265176e 0x390c34d86710a56 0x20641ba826f063e))) (q (q (w 0x7340d185950eba 0x56c1b987631ee2 0x56c3b18ca50d2e 0x7360108c9e8277) (w 0x37ac3c847638d2e 0x1f8a3b4c68f0322 0x1cec3ad876905c6 0x22ac4278b1b1342)) (q (w 0x644049868f11de 0xdcc0a4898c85c7 0x1cc18f82af04ca 0x122c0fd8e19071e) (w 0x17e417188190d2e 0x3412171c1910126 0x258450581850a4e 0x23ec6bc875b0ea2)))) (w 0x644049868f05c6 0x1c1c0ef87be85c7 0x2af4132826f121a 0x31f8d2e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14362787926),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,282280554353289553171869614098),(14,1425454),(15,4828259715543542787479122960686501842062147609),(16,106115153797167),(17,8377647825138995449960361045000223),(18,136354341593271),(19,8560262142083443318919),(21,133605495595214),(22,8412539550912774209686),(33,12987016787981905428497),(35,9187573055373639557289),(36,954875282531164297),(39,1396146674501771302),(47,133602944983174),(48,122609372373165),(49,1071986468854546636),(50,299615645646426783814875996192),(51,136905506963639),(52,455997149047937053395895111328681188007950),(53,8265145753304180457519),(57,15839174826),(60,1012654900665982928595003252751),(61,1441248092388524064),(62,1040445325121503367),(63,131956496654414),(68,1040450275608092807),(69,614090803521236687582734696504),(72,131953677688944),(74,111234162421333863025606673),(76,13577312604387119996945),(77,999913480378261643),(79,8855405529915917942896),(81,1013406134097330321),(86,62568515887658852229988495),(93,927837191354318991),(94,117659959279767),(102,133055806062625),(104,66498631615052520713519249),(106,8929093427020363464818),(111,8966081491310451318922),(116,1121528812863488078),(117,614054833771673482630363807776),(118,34456821063449881121734662),(119,10551893420373096783894),(121,11745435790),(122,8117522254519990460556),(130,9150621010532305518689),(133,14362001441),(137,1121498024256086189),(141,1998957),(142,16308953227),(146,100615649837190),(149,932345738918355079),(155,8966090515553747280019),(156,19647110820264355939172366),(157,8929224018214410862689),(159,1026926830262083759),(160,7627097208897392872371151748735037),(161,74962330121229603585056975),(165,11946680459),(168,122407096840658888262115334),(170,86441406191725022686732313),(171,1085494517749383337),(172,999886538987937931),(174,8966135550998318653595),(184,67103500276667713489895563),(190,422000318004268870413859115859993249964059),(191,9187573048773214306472),(192,41210936217151952041724555478482288670),(200,16242032718),(213,3579078221848289452046),(224,85771571437601),(229,2398324453952576544793),(230,74055635544820856545615919),(232,8302034753246343717021),(240,72844864978737964850069660),(242,4543774792309250200223153719959688),(243,4543804506497560867061540144185488),(246,163830185680906),(248,886440030457885987998465204305),(249,91819019944070),(250,94018043199622),(251,98416089710726),(252,124805107114118),(253,136355684122809),(254,14905419600110310195234),(255,92918531571846),(256,95117554827398),(257,99515601338502),(263,106115154485423),(264,136355885244595),(267,8855504605810728960144),(270,71939646596776408078729384),(271,10847144912192706764806),(273,2271889873848535090615370587144226),(281,819750800968704134),(282,1035927981531660455),(283,1080981565830078553),(284,71939572589095693147291782),(285,1035927981531652239),(289,8264843959342521901081),(291,9740205157030922625030),(292,4888650045273050160979254972973088),(294,1090003616277487785),(307,1378164161628233746),(309,130857051742381),(310,1026921331629965451),(312,1860004240370647062),(318,810742502202146832),(321,1026921331630006411),(323,435579542418672949610321519789860708417549),(332,133056008282190),(339,864778000343449633),(345,8892357570357997478059),(346,8855446047466539458593),(347,13577348635934796931113),(351,112736502093620529255030818),(352,11806208971389213605905),(353,10551929453568162258958),(369,599225242272916937949978034207),(374,1080969475564880016),(375,31435871654542306642878486),(379,12027736546106405347334),(386,564568062354682967400718262287),(388,1089971177462849682),(389,9187577552375861993656),(395,8892357587952868188320),(399,50183265768380365979767987590345908255),(412,846815671117875965491073966150),(419,26296202859679909463449626),(434,136352328261814),(436,132504104648877),(447,30225396227354094496661532),(463,12618036865563303231567),(464,1090001416918327410),(467,136904567423190),(470,133606032556246),(475,2028466291749552967052931537059858),(476,4464634531228745654297),(477,4624926719690226215583152151314572),(478,71939498950755776856178823),(479,15973752991),(480,73148166479904786338431007),(481,828762948495548554),(485,133606166216734),(490,9150512907648506642489),(491,34154552728566677006180377),(493,8701861847966236941350088009269262),(494,117659959279639),(496,73148904430760569855393906),(500,16711909589),(501,73450803871295795870924978),(503,31131869222130632009891854),(506,63174011941252126548869255),(514,1486237360156401674),(519,111225640025575111036100625),(520,106114483216529),(521,1004423676136177839),(522,39549238965625905056371760619681398961),(524,1071986468854571214),(526,130857051988138),(530,11342561326),(531,217903743965704388027491803161),(533,130302598029450),(535,1121521666105204940),(536,1121531013564604623),(545,8929048384976641654898),(546,936862535504150670),(547,1085495067438227601),(553,1085498366040293549),(554,75264044999740804218413225),(559,554664238849610735929219137632),(561,98967590600794),(563,5801326277998667512979586556354588),(564,1026944424327389391),(565,1085492868750647503),(566,1026937277300465809),(569,1089994819848560754),(573,9150670553429560631465),(575,1085492868750647441),(581,16712081601),(583,1080987069898670224),(584,16443170997),(587,1085497266461343889),(588,74961702850856957110714528),(590,1349335297463611990350640413746811213680492578),(593,10551749296938616537105),(596,599232500440074650135412490374),(597,16712098023),(598,1121502421430018193),(601,71939646596776410427867342),(602,1349350272047792569611518550783156927389179926),(605,121510397894811),(606,133605831131314),(608,1777877),(609,1044957173837734071),(611,6641548528797816602764),(614,710614156725252678529719926816),(621,1292580927314640918),(633,8486326530506415587471),(634,1080969475833340078),(635,100617059156103),(639,34156139261164601313984526),(640,123314123386405014953541657),(641,108202698242195238399959087),(642,11843318655411645177888),(648,931005871429744064899861381174),(660,125359158403281),(665,123314123386407213708361757),(666,12081004712),(667,8965829255092004266014),(669,1013397887760179335),(674,4665484102188652763256395961466894),(689,255039526444008785631066185750),(694,11341774863),(704,1013428127551529110),(706,16242229475),(707,96722847007572817363796000),(709,4021809089018348453932),(712,1094501718413795543),(717,136903694680245),(719,8412719699296049758367),(721,15100797085),(726,15839436981),(727,8228117152219601698832),(731,9187577558973266985127),(734,999917328803635350),(735,16174751925),(736,16174932127),(737,1090003616613032137),(739,9187573055373639614641),(742,8929151952371149299727),(744,1026926829993549984),(746,1117024664621465768),(747,1080992019110232232),(748,1117020816129196200),(749,1117024664621220008),(758,132503567728809),(761,1071980967537918108),(763,12986944724889504055321),(766,596759038323855114534819070112),(771,596759038619039029267589882026),(784,279798327561762288056119066655),(785,1121502422369714342),(789,299605367821352953635194265625),(790,16175087786),(791,132506453680328),(792,136905507012792),(793,616566985757439348351465562283),(794,133053323591850),(799,450637377197080283050817036302),(801,93469092839559),(803,20106906128769766346185588702034739225),(805,1099011914573988021),(814,86871888756769),(815,1675403390463148084),(817,1999089),(818,1121529912375124149),(823,134156727795890),(824,1117027414004564148),(833,16309207221),(834,549949476092469863391115266806218150354969),(835,8966158073946136985738),(840,454657455856223497386957955487212306161678),(850,101167352070291),(851,4464580488031405129753),(852,14499438098204019736582),(853,14315123789751604543522),(854,282280554021248159845097685010),(855,14942159955973048975366),(856,15089733908562725388294),(857,106115221397649),(858,3449143),(859,34231515393912578560979619022712987680),(860,1094485772139339946),(861,3547439),(863,3285257),(864,1008911873942495263),(865,106394622792125094088638496),(866,1004408832058056877),(867,3481873),(868,3514641),(869,15906234541),(871,2351385),(872,3449113),(873,3514649),(874,3547417),(875,14206428078128464511811598),(876,3023135),(879,11142342363015744405542),(880,8302003194510826807329),(881,8191322730618527293575),(882,132505044123793),(883,32946918275615548856664098),(884,8929309605300572397682),(885,3187015),(886,1116971876250738704),(887,614091408353099383625747792016),(889,5030631860934739919246071394730128),(890,3186987),(891,9187564041575570341966),(893,2629935),(895,3481903),(897,34155991687194967395319822),(899,9039994573341920067698),(900,4317051569788533760018),(901,3383607),(902,2548015),(905,3547447),(906,111611840020636),(907,80273610948675),(912,3547457),(913,133605831131317),(914,1855518784363036704),(915,16308936879),(916,8523395679932774531207),(917,4868328015543697124120356732862621),(918,86871888371745),(919,594269252609454745176567570470),(921,24181431311140196295327758),(923,122607963070633),(924,3514703),(926,352283),(927,11437373169657520209951),(928,284755528881373903497283764246),(930,3514711),(932,8892357587952331227305),(933,1802413),(934,16174940329),(935,716157562165182492),(939,8523224524998146662417),(940,1089951383434608754),(942,125357278879901),(943,105563720744993),(944,16308740230),(945,73148719819181000149966895),(946,596759038323855116733842325664),(947,1094501718145360093),(951,2089306092920087586909012038434833),(952,136354476007629),(953,1121496924475957398),(954,6641602578040792817697),(955,1417370),(956,999913480378695822),(959,299615645646426766220542205984),(960,130857722667147),(963,1089937637928345689),(964,557139516273066105440805118000),(966,8966153548904489427118),(969,109412615340170),(973,12322785372643577421855),(975,1008905284121591904),(979,1026919683100868776),(996,80273610948632),(1012,132505983885485),(1013,8117112390116434444336),(1021,34155733432787281914495008),(1026,1089937637928083513),(1027,569519521387291332208130965651),(1028,20106906138682654987015912187284865038),(1036,16241918016),(1043,15906660530),(1045,8929057396574412693618),(1047,864771402066083904),(1049,648567827518971919),(1051,927840490828922958),(1055,80273610948698),(1057,1008886590141939808),(1060,14508844018487257410486286),(1062,599230687088202636960555335711),(1064,1896081970556502072),(1065,86441553801710807428620317),(1066,14508844018487257410486289),(1072,133600998670470),(1073,118209849516179),(1074,819742003734659211),(1076,6288141257870824840332470433357874),(1078,1085462078800461854),(1100,121509860958346),(1135,1589797059895312398),(1140,117658348609675),(1145,10589421956753596620825),(1152,1089994262776913953),(1153,2292130182306663800595177550299156),(1155,12322934001327489499206),(1156,16711909557),(1157,133053122248874),(1158,11142342353119804121105),(1159,3383655),(1160,2941249),(1161,3383583),(1162,19647258394216945615552526),(1163,2398346975798534291481),(1164,132504104575136),(1165,9150621011627119288416),(1166,1117019166458298457),(1167,8486047271590759768153),(1168,3088695),(1169,1117024664016519257),(1170,6420237140058287759494),(1171,999912930488230030),(1173,116560313606293),(1174,3449209),(1175,1445722007819452472),(1178,1117015867454554321),(1179,133606233923782),(1180,3383599),(1181,1121528814205984976),(1182,36574286124867380446691360),(1183,299615645461932312132019552281),(1184,36574286124865180886564896),(1185,12986944725439260139551),(1186,13872496542763753201752),(1187,123158188392481),(1189,136354475982937),(1190,36573843430029008950460454),(1191,1116979577060335649),(1192,19647258394225192691089440),(1193,3481959),(1194,824256599686439062),(1195,100617260703894),(1198,1292654047455281208),(1199,1950076232918056974),(1200,3547423),(1201,3320540048901900681222),(1202,11745411214),(1203,11142297321521979711530),(1204,1261611),(1205,1090002517369471156),(1206,1094507215367856330),(1207,34156139369243293977493518),(1208,71939498793112199188775054),(1210,11806425149669892284448),(1211,1080949679992873053),(1212,2482463),(1213,12987016787981636935697),(1214,1008911880251637793),(1215,133602676392070),(1216,932354531118497878),(1217,123155906691105),(1218,8117508750867732578449),(1219,11437526296992653131814),(1220,589326561757607496026311327899),(1221,36574175493949131160223792),(1222,14508844018487257410519054),(1223,10551974489564368805902),(1224,16375980203),(1225,1013416029701980302),(1226,74961665957369359715942550),(1228,136905506832562),(1229,1085491219751624864),(1231,3514721),(1232,71946493676246668789299004826024402958),(1234,3481935),(1235,1085473625350676640),(1236,8892357587953002414240),(1237,24181431311148993462222862),(1238,29319845682366284873023505),(1239,1013416029567746188),(1240,86322065752154),(1242,1040449725382910154),(1243,125359426871496),(1244,120959232483488),(1245,5866722219609308217422),(1246,34154552733070276633559054),(1247,279794095952431733781381193750),(1248,19647073926779507122053142),(1249,1544765462205054998),(1250,195611453197918226425913270294),(1251,1876188),(1252,3449175),(1254,26599578080260235488083990),(1255,3383639),(1257,990887036314665108),(1258,8486326528305781694598),(1259,1292563332980850710),(1260,1040450275608486038),(1262,2892119),(1263,3514655),(1264,7626800096939443895885715120914528),(1265,1932097572630560800),(1266,932341891634380959),(1267,16175014089),(1268,133605830647955),(1269,229),(1270,136905506881720),(1271,15973753047),(1272,106115221569709),(1273,1458315),(1275,1072111387911702669827462397966),(1276,7084265876919165763648),(1278,87421577379930),(1279,130853696299174),(1280,15839346863),(1281,14899863727),(1282,8928940284290255675506),(1283,133606502359210),(1284,9187505493132355174560),(1285,3383631),(1286,279803768576604378913216659487),(1287,547232367410423296172934414472),(1288,136905507012824),(1289,2744607),(1290,100616455241875),(1291,26599578080260235488075790),(1292,927820694115704847),(1293,1089994262777110615),(1294,19647110820264355939139598),(1295,783706608773414958),(1296,16174882992),(1297,122058743996573),(1298,14508844000472858901004302),(1299,282277834454667368440636071942),(1300,596759038323859595591840751777),(1301,74962293218737005958398120),(1302,12282405034),(1303,16711983288),(1304,1085498366644265136),(1305,4868367632043137972941084997845134),(1306,3481969),(1308,1950157048700657686),(1309,1080987070167130256),(1311,5030631864864080847365892224467082),(1312,136903694655658),(1313,7084382987553988771984),(1314,1035929631336022183),(1315,1035927975893524519),(1316,1392691),(1317,417835),(1319,12416622746),(1321,18777373877036474857614573520034168858),(1322,606663768006679629131746386034),(1324,1693488165703065656),(1325,716157562500366352),(1326,13872496542762679066649),(1328,19647258394225192691040270),(1329,136352327213111),(1330,8966117537701803843731),(1331,13872496542762075086873),(1332,13208332681418425950255),(1333,932333094467453063),(1335,130857051578507),(1336,91282754745880577390796838),(1337,130857051480203),(1338,299601136617913825975664427040),(1341,41210976762154447346840392593165787201),(1342,4908731884106121728667432398479392),(1343,1103505068840812700),(1344,1089994819446169714),(1345,1802357),(1346,16376537308),(1348,7084261359569871495198),(1349,4908892806035359361383769101951001),(1350,1121523315305275561),(1352,106115154444457),(1353,596758433750201786885163196561),(1354,1802349),(1355,15973761197),(1356,1008859098928046103),(1358,1080949679992872993),(1359,1080959577744744497),(1360,1080969473349263407),(1362,864791189852258327),(1363,69521425950599287017750662),(1365,3449191),(1366,999917328870465671),(1367,114912589373578),(1368,9187564047075007463600),(1369,1103507267595632840),(1370,1026944424662982860),(1371,1302667),(1372,1121521666642092236),(1373,136352328261805),(1374,133056746307754),(1376,13872496542762007986201),(1377,1121515067424448672),(1378,7084346957107501006992),(1379,8486326530506415587462),(1380,74962256122557184735445136),(1381,1286283),(1382,1090003616209961129),(1383,1116998822675251360),(1384,1085492869623087313),(1385,8191075032088930558091),(1386,1042418959786412277015595376678),(1387,133602945056918),(1388,8929287105445987958922),(1389,14765433011),(1390,1013431976714641568),(1391,15839469781),(1395,13614206086488030568480),(1397,16308953242),(1398,1090003614935138505),(1399,1261707),(1400,12986944727638752886809),(1401,132506990706864),(1402,136905573990569),(1403,999917328870744214),(1404,6715398548333900587023),(1405,1022417731398590602),(1406,16175104176),(1407,26599578134303431016529942),(1409,3579078226246335963158),(1410,8781474434036165386382),(1411,133605831098551),(1412,8302034753246612430993),(1413,36573216146123571549315086),(1414,134156727935186),(1415,16926990841650492131688462),(1416,1292595222710714416),(1417,2028466291749516073564784185065478),(1418,1693488165703065688),(1419,869295895434592406),(1420,136352328237113),(1421,1089933786348920879),(1422,29319698144468883111936022),(1423,29319661219450040407744537),(1424,16443154602),(1425,9187568546825337692274),(1426,29319698112917294823981070),(1427,86441406191734919298015257),(1428,8781650092566124912779),(1429,134156727894199),(1430,130857051701387),(1431,16309305525),(1432,34156139369260888915304480),(1433,29319698112943136233275424),(1434,12416622762),(1435,16926990841650492131721238),(1436,133606569296055),(1437,1818831),(1438,133055471313042),(1439,10588822942266880737311),(1440,29319698112917294823981078),(1441,1013431976445845649),(1442,26599578080272879938953242),(1443,134156727763127),(1444,8412728729588001398929),(1445,11409809565),(1446,8486466157489234174016),(1447,1085495068847775956),(1448,1026944424595415185),(1449,16308953258),(1452,130307363061914),(1453,71939794157218200886567112),(1454,1288114707726852110),(1455,932325396946477102),(1456,12618090908207934758934),(1457,1999021),(1459,1697919189174255696),(1461,12618009843415447429145),(1462,125359426797768),(1463,7932924198398517723281),(1464,15973671119),(1465,12147966099),(1466,133602676662406),(1467,133603012305062),(1468,67103352950441142543171730),(1469,34156139369260889183813712),(1470,864777996384026657),(1471,1035894441594265655),(1472,1950088878576943126),(1475,111225344855148633803726895),(1476,130307430449352),(1477,34155991687204313848209440),(1478,71939646596776410226499790),(1479,1974494),(1480,10551929453568162258970),(1481,999917328870719511),(1482,289712427268365160154757873716),(1483,13208413754460270772294),(1484,869295345343209638),(1485,9187550532427432263849),(1486,1892574),(1488,70428415436174596618125454),(1491,16712098028),(1492,133606502310101),(1494,136905507045596),(1495,100949475338882491699814470),(1496,123159866687693),(1497,34156139337730741036646417),(1499,125359158263965),(1500,86871083008033),(1501,11946680477),(1502,1099008066753142984),(1503,1932097572362125344),(1504,1585381974309797920),(1506,299615645461891771488432029721),(1507,1013431975707648145),(1508,10551893412126692425745),(1509,96718234826095207838384153),(1510,101167352135815),(1511,15973605535),(1512,29319845682389375690997777),(1513,13577312604387119849489),(1514,299615645461891771489036132384),(1515,4888650045273050160963861810184224),(1516,16175128798),(1517,7121276478999942758446),(1518,136905506832565),(1519,34155069322960886986653713),(1520,10551947485558790660121),(1521,34155069322960336895287313),(1522,1094475876803010707),(1523,16712098018),(1525,1802445),(1526,125359091253448),(1527,100949106403997718168330257),(1528,1116998822675218605),(1529,105563720261665),(1530,1843407),(1531,133605092925618),(1532,123160135016604),(1533,911191879182738430190909456473),(1535,1085498367248285900),(1537,1544855626588028984),(1538,34155991687204313848217632),(1539,594269556353898501132059508880),(1540,999917328870269063),(1541,1071986468854669517),(1542,1071986468854669518),(1543,136902151168160),(1545,1026942225639629000),(1546,8781650092566125297679),(1548,999913480378753222),(1549,132506453745868),(1550,106114684543133),(1558,12618090910408166268950),(1559,133606502359242),(1561,133605831139541),(1562,1085481323139948679),(1565,8966153548354129412230),(1566,4868332964280764831693917704011823),(1567,8486470648443270488198),(1568,1089970077414260850),(1570,16926990841650492131713038),(1571,1071983720075436198),(1572,1974492),(1573,16309256373),(1574,16309387445),(1575,596759038582136555363808968904),(1577,8191327264457341853834),(1578,8191322730068637237383),(1579,30225064149931420949954570),(1580,4888595568657767060404891605606545),(1581,819690869933482001),(1582,1116992769119412278),(1583,136351656190009),(1584,11946811546),(1586,133606166577322),(1588,1071970522580246673),(1589,1026944424931295389),(1591,15839535317),(1592,133605831155925),(1594,1433754),(1595,133606166700245),(1596,9187505488733570433170),(1597,8781695141208057569449),(1598,123705729720462),(1599,936862535235526815),(1600,8781618567368733237383),(1601,16308936874),(1602,1017936125158047882),(1603,16308715667),(1604,14765400237),(1607,136905506963637),(1608,869295894964723857),(1609,1040428282691272873),(1610,1392787),(1611,10551947455322220896270),(1612,16175136944),(1615,1103514961828012178),(1616,1657454962584191024),(1617,4827785482278861670450123736801302),(1619,824252201505603735),(1620,8929224049000266719367),(1621,67707778714526292569571424),(1622,968372336846889098),(1623,1661894790738673720),(1626,15839207605),(1628,968361341193633882),(1629,71939609680754869359984774),(1630,105559626563617),(1633,589329282504820461436558229638),(1634,72542670417323005469524112),(1635,118208238706835),(1636,968361341193633816),(1638,8523422700980582056135),(1640,134155452711068),(1641,15369437304),(1642,279794095952418218034696757270),(1643,136355684122803),(1644,9150449852303505703046),(1645,132504104665261),(1647,1445686270402904102),(1652,8781690634855624401031),(1653,828762947891486858),(1654,8486511180284925698087),(1656,8191075032089131860107),(1657,927828394320977935),(1658,100949475365900790123339790),(1659,13577312602188029493265),(1660,12617969311018801094687),(1661,16644980909),(1662,160949132097932079029763121166),(1664,16175087789),(1665,26296202859679909463449614),(1668,7600923336362504347663),(1669,9150620988537844391975),(1670,73147133340642768407642226),(1671,68915892971992665942253714),(1674,810742502202261534),(1675,69520872336584250657857686),(1676,86447125038232174110588975),(1677,7084337941660231131200),(1679,815247750492995727),(1680,16175055023),(1681,864778550032515136),(1682,69823103782471361639809159),(1683,73451025232216983602512006),(1684,1094505566838505638),(1685,8486466149785069477952),(1686,1094505566905884838),(1687,1071958427885191337),(1689,121510397894802),(1691,136355684163757),(1692,1080977169931051089),(1693,1008893738108371040),(1694,136345952141401),(1695,72846562326920966499369136),(1697,36574175471427282584936465),(1699,106115154485424),(1700,8191322730618527391891),(1702,9187505475537685807239),(1703,124258639798410),(1705,127558852591782),(1707,10335936651),(1708,122056529404043),(1709,101716973666458),(1710,7600878270131204579382),(1711,106115020218528),(1713,130857051963567),(1715,1121502421899878560),(1716,1121496924677357718),(1717,1013432525933666450),(1718,36574175493945280184918033),(1720,1026944424327389329),(1721,1071953480082710663),(1723,129757674610888),(1724,12987016787981905813536),(1725,1013431425616298014),(1726,13577348635934797389872),(1727,111225640025577860217970735),(1728,134705611301043),(1729,16241639454),(1731,1094475325906215047),(1732,1121528814205984944),(1733,16712040629),(1736,86867928686625),(1737,136902151110825),(1738,72846193360510996046348500),(1741,131957033476281),(1742,8855473044873370263623),(1743,133606166700233),(1744,130857051963531),(1745,255041945181199821217651351566),(1747,1818799),(1748,8892199937224012447774),(1749,9187347845151808798750),(1750,127004197142558),(1751,1237139),(1752,12148007059),(1753,15503966383),(1754,1657445616735354928),(1755,8892199938323725557814),(1756,8855364996965891448886),(1757,7121262966551994310710),(1758,819741997224173585),(1759,564568668182832008201582010528),(1760,68917073752784360993030304),(1761,7600878300365559554063),(1762,12987016787981637378080),(1763,114912791191690),(1765,8228175697365288943754),(1766,15973785806),(1768,123154966519841),(1769,101167351849095),(1770,7084252339176946802713),(1771,74962256325246109491724454),(1773,1099011914909589718),(1774,106115221414045),(1776,8265069165717538734161),(1777,9150675058121249792105),(1778,1116991675178483832),(1779,123708011643039),(1780,15973351599),(1782,711654513434615946),(1783,819742004003135622),(1784,1035942827086372998),(1785,19109680895795185690677187267669344262),(1786,106114483200145),(1787,711635267551420446),(1788,96218408689799),(1789,15906259117),(1790,124806650757288),(1791,1026921332368310440),(1792,1026919682631073959),(1793,8929151952371149840465),(1794,1117010367546597430),(1795,13872496542763753201720),(1796,1441967),(1797,123615100178952994481725446),(1798,8929246549407895470222),(1799,9187564047072390217897),(1800,8412584592956965920913),(1801,133603012305031),(1802,8412544060559849742471),(1803,1094498966681591986),(1804,136355684122804),(1806,8855306450726129352848),(1807,4868169530502621550888429625278494),(1808,136904030462136),(1809,136903225057464),(1810,7674777890850203615367),(1815,8855148803289835233310),(1816,134155721253069),(1817,1040432681274720431),(1818,8523422683936205406358),(1819,601708682786989298892510929030),(1820,8892402627797768069296),(1821,8486430102296889712670),(1822,824252750724522122),(1823,1121521114201645228),(1824,98967590600728),(1825,1026919682631098536),(1826,122609975640142),(1827,8486430115490425069607),(1828,97866333896838),(1829,1026919683033759912),(1832,12322780866295170981919),(1833,11437373169657520111647),(1834,106114684543121),(1835,16308953261),(1837,11806425149670160719904),(1839,123158187950113),(1840,8412544060559849603207),(1842,1008911876089978911),(1843,15906619563),(1845,8855301948225745174700),(1847,67103352950441142543343774),(1849,122056529404061),(1851,8486466160789045043374),(1860,1094498968627724434),(1862,1121502422235340957),(1865,11843318655411108053024),(1866,100617126535337),(1868,13577312604388260708369),(1869,16712098012),(1870,14765465781),(1871,299615645461932311582263738393),(1872,1004420375318806606),(1873,1067478468093370536),(1874,136902151151776),(1877,1360184397399375886),(1878,122406174417886809864421391),(1879,16309256405),(1881,16174940336),(1882,8412728729588001734816),(1884,130855441146029),(1885,111230326070596805665177648),(1886,8892380107599735521449),(1887,1094498968694833299),(1891,8412539555310954938518),(1892,108202661326189092844003375),(1893,1090000867028476074),(1894,188030850195478),(1896,136905506840755),(1897,106115154485408),(1898,133052987965608),(1900,9187577550176570228920),(1901,1071952930192629902),(1902,279800745413397015364444094489),(1903,1121529913046384852),(1905,133055873933342),(1906,122609439449244),(1908,136355347628144),(1909,15839191221),(1910,74054860457265503704383520),(1911,72846193351496097525465233),(1912,23878683284360327426474001),(1914,8412544060560386654376),(1916,279807093454708262015361998880),(1918,711654513434574991),(1919,1080949679992332315),(1920,279803768724178326555694850080),(1922,33618463044437783661710049189722194465779211157514),(1923,85771571175457),(1924,936861984002801742),(1925,206716307021912),(1928,124806516326534),(1930,963870381855465495),(1931,8486371569801828384942),(1932,8966081491310451245194),(1933,106115154387104),(1934,69521647171901737529606312),(1935,129757540114602),(1936,86871888846983),(1941,1026941673333424296),(1942,101167352135826),(1943,1008892638596743264),(1944,8855473062466562695215),(1945,1040455773703315625),(1946,122609438769182),(1947,122601586933790),(1948,134156727795883),(1952,927808049665204302),(1953,1396214294466838550),(1954,1396209346664513558),(1955,8966189600792728985734),(1957,1026919682966642856),(1958,1049464069583937707),(1959,918831641232777354),(1961,8966144558197707735208),(1962,1080963428250927248),(1963,5387097863744825860129),(1964,8855364976073895190575),(1968,97867139350674),(1969,1121530462667980984),(1970,1117005963795832910),(1971,1080969471202172961),(1973,123705729622155),(1976,1982488),(1977,3579078225696647274521),(1978,106394327265865868990152736),(1980,999917878961627271),(1982,711654509071835169),(1983,10551947467966604615705),(1984,16175079639),(1985,86441775126610894857117713),(1987,123708011577489),(1988,1008911880251195425),(1989,1085466478122246234),(1991,648554082684100624),(1992,8302034751047320739985),(1994,123158188507169),(1995,16926990787607296603275286),(1997,1026944424931434711),(1998,614047579331280522230739714070),(2000,11807033199941621514272),(2001,8855301899840790323233),(2002,1121502421430042769),(2003,8486322008206566809616),(2006,12359755408787904864270),(2007,1040455773166362759),(2010,86441110935733452277014553),(2015,15101255855),(2019,195611453197931742172597706777),(2023,94018378743942),(2025,8855473083357954695207),(2026,72544035498842526474166311),(2027,11179235868758369755168),(2029,8302034751047320461457),(2030,279798327561762279809043578897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546039 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24341578f870f7d 0x384431a4769853a 0x77c6b880db0722 0x380c5e940db91e2) (w 0x15c02c80db0f7e 0xdd41b88c9502ca 0xc7c2fa876904ca 0x28d40c8809302f6)) (q (w 0x36e29c85410dfe 0xdec13d824118ad 0xe241c5829d053e 0x100c06d88191636) (w 0x24c477884f07fe 0x1c6436e86ff0322 0x1a3c2a088011226 0x32540b28374863f))) (q (q (w 0x1aac37a81ed0096 0xe2c1bd827b0482 0xa7c48987190712 0x994477884f192e) (w 0x20040d4817b1636 0x32543ac44038d1e 0x1854225809b078a 0x1efc03f81911ae2)) (q (w 0x99403b80810126 0x26e47889b70a72 0x26c64b89790805 0x1a3c2a088010352) (w 0x2d3c2e1862c8137 0xf1647889b70a72 0x67406b81631e9d 0x75463e83f901ba)))) (q (q (q (w 0x24c2e688211fb6 0x33f2201c3a300ee 0x13045f645c38692 0x26dc2ba88f10ed3) (w 0x13c4545478b91e2 0x23ec7b8851511fe 0x369c435451593ce 0x263228ac5150f23)) (q (w 0xa1a3ccc801029e 0x26ac06386270802 0x3bc4477884f1c06 0x1c6438086c90f7e) (w 0x173414e89390ef6 0x173403484368803 0x380c3df88ef109e 0x64455e83ff0f22))) (q (q (w 0x1e2e28a878a8f3b 0x1a6c34c8a550ed1 0x23c42ba878b1032 0x20840b08a048ed3) (w 0x47c424807501ae 0x99413b82eb149e 0x18d412b882b1106 0xe4467d8025055e)) (q (w 0x2ae41fc88cd0726 0x14f40668a810ade 0x64420183e1052e 0x1cca2b7c8f1136e) (w 0x360c68c814f063e 0x3e442bd8e0303ae 0x200406688db0ade 0x23c44db81910806))))) (q (q (q (q (w 0x263218fc3e111f6 0x1c9204dc14f0136 0xa74200893906a2 0x2f2c4fb888286a3) (w 0xdd43c2818b0e42 0x9943ce85f50c4e 0x20840ea8e0306a2 0x145458d857b0136)) (q (w 0x100c47d831f1032 0x33446d819107c2 0xc7e47889b71002 0xf143a68ac51d65) (w 0x3dc45fa831e878b 0x1e2c2ba84018a82 0x1a2c47f44039032 0x1c844ba834506a6))) (q (q (w 0x1e742fa86270f0a 0x33446d835104ca 0x14562e681911636 0x35c423483f30fc6) (w 0x14e44db85291002 0x23ec40c88f10a82 0xdd22b7c403089e 0x1454132880114fa)) (q (w 0xfcc24185cd06a2 0x2c6c06688db07e2 0x12321a8c191089e 0x1cec348448397d6) (w 0x22ac42780931342 0x2082246c0cd11de 0x35c424684c11692 0x6447b883510906)))) (q (q (q (w 0x113c47d8b1b11e2 0x2064201856f17ea 0x23c4240862e86a3 0xf8454983c48807) (w 0x1e2c2ba857b136e 0x20641a885f90806 0x10521a8c29711e2 0x18d46f186150bc6)) (q (w 0x23fc012898b063e 0x15044db84f107da 0x282415783451b36 0xe4c1c885790af6) (w 0x23ec47881df1ee2 0xf162fa8351171e 0xe445048c070ddd 0xdd21f0c8f10726))) (q (q (w 0x53c4c682651312 0x185406688db1002 0x2040ee83ed9b06 0x18041f081d71b06) (w 0x23ec1e287bf057a 0xf8614b8351171e 0x288c7b8831f0ed1 0x149c4b081851042)) (q (w 0x173431384ff0f0a 0xaf41f081911c06 0x236c2fa83c50f7e 0xd445c788fb019a) (w 0xc7c200869a863f 0x130c08981fa863f 0xfcc1c983910e0e 0x1a6c6bb85290ae2)))))) (q (q (q (q (q (w 0xc7c1a888f10d2e 0x35c466283928227 0x34621e2c5390ae2 0xaf431381dd0db2) (w 0x1c1c0ef81d70f7e 0x17d430083c50d32 0x23ec18f844f0226 0x23c414b8351171e)) (q (w 0xaec04d41138f22 0x3dc204dc1a90126 0x9cc2c3831f8692 0x244c38c809b10d6) (w 0x11cc0d4888310a6 0x360c0c886a111b6 0x20042a488cd0a9a 0x26dc57688fb0a82))) (q (q (w 0x44c2a5856711e2 0x1b7406d801c8137 0x18d45f08d5f0bca 0x3547b88ed50d2e) (w 0xe4403082570e0e 0x23ec04d88190726 0x15a42b3880115da 0x236c4788541136e)) (q (w 0x23342a68d830a96 0x2c4204dc1130a92 0x1efc70180ef057a 0x68c0ef8123003a) (w 0x23ec38388830826 0x312434c85f50742 0x360c2a581910d36 0x44c2a488cd0a9a)))) (q (q (q (w 0x242a06ac09b0e96 0x99406dc6991642 0x26c36e86ff053a 0x152c0c8809308e6) (w 0x2c6c089854d1b06 0x1f8a0d4c0d51032 0x233406a8819164e 0x360c2a581910a92)) (q (w 0x23ea06ac1130a9a 0x6a406a43519892 0x21ac13980da81ab 0x44c04d847301aa) (w 0x2b2c1e1890a8137 0x1efc23281ab1002 0x34bc16882cf11f6 0x26c47288db1882))) (q (q (w 0x382464482730c2e 0xabc1a5813881ab 0x37a447f88830292 0x82c484844306ea) (w 0x9cc30b80d5040e 0x35604d88e5036e 0xbcc06dc34b14e9 0x110c1b888ff1106)) (q (w 0x23940db820b1212 0xaa415780f30136 0x2594109861704e6 0x242a089c0d500ee) (w 0x44c4b8826b1c1a 0x23c406a807701e6 0x7fa06ac2730c2e 0x3cc05480af192a))))) (q (q (q (q (w 0x1d2c76a411384e6 0x8bc6f1898a8273 0x17d41a587871bf2 0x58c3ac82af05e2) (w 0x23ec34e88ff1106 0x110c1ba8c951bd2 0x82c6248b211212 0x35441081130272)) (q (w 0x26c472861704e6 0x28d46da40d58702 0x286c22b85610eaa 0x154c48088cd0322) (w 0x2c6c04d88e50aa2 0x3be2089c0d5003a 0x2cec0c84139952a 0x200429881390353))) (q (q (w 0x236c08980cd0276 0x35400e809b11ca 0x3361a882771042 0x64430a8ee30d45) (w 0x28d46da811388ae 0x2c6c04d88e50eaa 0x312447d80d5003a 0x26c08988e48273)) (q (w 0x4e42af8c4911f6 0x2d2c40085310386 0x239446d8821019a 0x189c47d40cd8136) (w 0x2cea089c5f50bf2 0x6dc46d8139909a 0x64404d88e5019a 0x26c47288fb08ae)))) (q (q (q (w 0xd46402838a85e3 0x1a6a178cc4905e1 0x7458d87850226 0x1a8a178c2f101aa) (w 0x4e40c843a1909a 0x6dc17889a10126 0x35400e8b1b019a 0x236c47788ab109e)) (q (w 0x1402066c09b11ca 0x1efc0c2818300f2 0x1d740ec8d831ee2 0x148429785311002) (w 0x1e0c4cf855f0ac2 0x23bc455884f0226 0x26c47288db11e2 0x1a6438381a30d36))) (q (q (w 0x1e606688190e96 0x153c012835b162d 0x3dfc08788cd1106 0x3dc40a781831ee6) (w 0x7640e988011b06 0x119422b87bf0322 0x26c47288db00f2 0x1c1c0d18c4911f6)) (q (w 0x33440c874b0d32 0x3dcc5b888cc80f3 0x74c30a8d831ee2 0x119422b87bf0322) (w 0x1e436e8a350c4e 0x17d404d88e511b6 0x68c62488fb0d36 0x20643a586990e0e))))))) (q (q (q (q (q (q (w 0x7643df4079819a 0x250429884651002 0x364c47f8507127a 0xd141918f711882) (w 0x68c03c82af071e 0x1d2c47d865b0e0e 0x33440c8c490d32 0x1e604d88e511b6)) (q (w 0x236c72a83a11b05 0x64430a84650f7e 0x113c75988fb08ae 0x21aa066c09b11ca) (w 0x33440c8b1b18d2 0x115c3df81910c2a 0x113c75988fb08ca 0x356157809b11ca))) (q (q (w 0x23ec5bd85ab1bc5 0x326428385f50bc6 0x97c12888ff1c32 0x35429582071b26) (w 0x239401086351ee2 0x2c6c40c838f0136 0xabc03c8e09003a 0x3dfc72a8820836f)) (q (w 0x5ac15e88010f7e 0xe3c2df8a4f11f6 0x3862178c2af0726 0x31046c981b70bbe) (w 0x18d41378f7105e2 0x20641c780211106 0x2584704801d1636 0xabc06a855f0eb6)))) (q (q (q (w 0x14ac04d88e511b6 0x28d408940d580f2 0x157c70c81138eaa 0x26c47280cd1b26) (w 0x81c06a80790a56 0x2394089855e836f 0x35403c852b0136 0xbc64268ee28227)) (q (w 0x2946c183c10f31 0x1efc178844900ee 0x644089844f08ca 0x17942ef88fb1df2) (w 0x239446d85f50bf2 0x35403c852b0136 0x26321d0c265003a 0x53c6bb841b182a))) (q (q (w 0x21344008bf90a8e 0x236c47882e30782 0x354295809b11ca 0x1a5c2628265003a) (w 0xbc459d43e180f2 0x100604d88db07e7 0x3dc43ad8349003d 0x23ec77c8f011af2)) (q (w 0x17ac2c2824d0b2e 0x213c20081911132 0x26c47288f111de 0x99400e80d50a56) (w 0x7e03c83a104ee 0xdec1be840d0dcd 0x4ec1c488010a8e 0x3be422b88211d26))))) (q (q (q (q (w 0x185447d819105c6 0x131400f86a10c16 0x236c477884f0d2e 0x1e4295809b11ca) (w 0x8f413b801d01aa 0x6dc40c801f8742 0x20143fd413b9c12 0x23fc06a809b11ca)) (q (w 0xf8453d8820836f 0x1efc0c8861505e2 0x236c0db846508ae 0x6de1d0809b11ca) (w 0x362c0db8af311f5 0x4ec7218e090742 0x32d20dbc8f104de 0x20641c780cd0226))) (q (q (w 0x23c409d8e43036e 0x7c42ae40cd84de 0x1c6438f890f133e 0x115c1f981908277) (w 0x236c2278eb311f6 0xdfa0dbc09b11ca 0x189c31482850496 0xc540b38a2111f6)) (q (w 0xe241c58547075e 0x1c8451a841b098a 0x1d6c3aa8abd0d2e 0x213c0db855f0226) (w 0x26c47288f111de 0x33406a80790a56 0xe3c0108634836f 0x7406681b71032)))) (q (q (q (w 0x33604d88e51c12 0x185417887150891 0x1efc0c881d3019e 0x23ec227846508ae) (w 0xe442fc811302d6 0x236c485863500e6 0x33403c809b11ca 0x21aa0dbc81906ea)) (q (w 0x6dc0108a2d1a1a 0x33404d88e5192a 0xbc45ce41b79032 0xa744b385cd11ee) (w 0x1efc021875b0d76 0x1ba472188fb05be 0x1e429588db11e2 0x9bc13280cd01aa))) (q (q (w 0x9cc00e80211106 0x206404d88e5036e 0xd34283893c8087 0x7c632d88ff1ee2) (w 0x1e429586971b16 0x9cc00e80211106 0x206404d88e5036e 0xf046c1424b8086)) (q (w 0x112403b80a507da 0x113c22b819105e2 0x92c2f285df0226 0x239446d861f05d6) (w 0x33406a80790136 0x6dc139801d04de 0x1a5a021c043040e 0x23ec2fc848b03e2)))))) (q (q (q (q (q (w 0x7401088830086 0x239440c81b704e6 0x10e03c852b0136 0x11fc47f88050491) (w 0x390c32d84c50cda 0x23c400f869705ce 0x10c1c080cd00f2 0x37f20dbc5f90c16)) (q (w 0x6dc3168073049a 0x2f420dbc5f911e2 0x3ae43df86f707fe 0x6dc16e8d370fd2) (w 0x26c47288f10c16 0xe0406680790a56 0xb8a0dbc01d0086 0x2d2c6c181398272))) (q (q (w 0x2af4262841b0a8e 0x236c13786010d2e 0x1e4295809b11ca 0x4e446d41f1803a) (w 0x1e4295809b11ca 0x58c6754139803a 0x4e441083751216 0x93c73584f5003e)) (q (w 0xe040db81f105d2 0x278a00fc0cd0086 0x23941a8871f0276 0x35403c852b0136) (w 0x3862021c8ff0086 0x10c47d85f900e6 0x3b52021c01f04e6 0x17e416882cb00e6)))) (q (q (q (w 0x1f43ac40d584e6 0x28043c085851132 0x1f613986171e3e 0x2cd42db8b231481) (w 0xb3c5af8ed512ca 0x119422b87bf0322 0x1f430086930226 0x31d464a80d511f6)) (q (w 0x7c14b82730086 0x33403c809b11ca 0x20843ae8800803f 0x20647b881b1037a) (w 0x26c47288f11202 0x2d2c3fb401f803e 0x10e0d981bf102a 0x1e630b82af1bd1))) (q (q (w 0x185c1398d2f0785 0x3cc63a80591216 0x36ca03ec273040e 0x161443b8dff00c2) (w 0x360c5dc8d4f0b86 0x20fc0578df90166 0x235403b82a500b2 0x185c6f480791ee2)) (q (w 0xdc463a801f0d1e 0x26e139807d192a 0x37fc116858504d5 0x6ec1c540cd8c2e) (w 0x1c2c5a587190fee 0xd240e5832d102a 0x259410980cd10ee 0x1f41b882f30136))))) (q (q (q (q (w 0x9cc00f868f11aa 0x34f203ec0791ee2 0x175c5d984bf0d1a 0x8bc4688cd117f2) (w 0x68c46c89fd03ae 0x15a4351409b82d6 0x1ed4166809b03c6 0x5ac5908b3505a6)) (q (w 0xb546af837515b6 0x325468780730bea 0x185c6f4837111aa 0x347c0b2409b84e6) (w 0x5ac04d82ad00b2 0x32546878d5f15b6 0x20641ba83711bd2 0x185c139807900fa))) (q (q (w 0x1e600f868f11aa 0xd0203ec0ff1df9 0x45c43b8dff06b2 0x26e46a81a51092) (w 0x842fc8f550611 0x26c7b840cd8ec6 0x1a3c0fa802f0137 0x1dc03c801d003e)) (q (w 0x26a06ac27704ca 0xdd413280d51b5e 0x1a3c3fb807d0eee 0x1dc03c801d003e) (w 0x8443b409b9b06 0x77442488d1022e 0xc742e840d58346 0x3dc406a81138722)))) (q (q (q (w 0x1a3c46a837504ca 0x35603c801d003e 0xd6c1ac8cfb0059 0x7c34788d50c6a) (w 0x23440e686988273 0x4e41c881dd02d6 0x3fc1b689b1005e 0x1a3c6c1809b01aa)) (q (w 0x1dc03c801d003e 0xacc04a88d88137 0x267c3bd80cd05fa 0x99414e87011272) (w 0x75c3da837511a2 0xe440d181d3031a 0x7c34788d5071e 0x25603b8079003a))) (q (q (w 0x32642fa8d6d11b1 0xd8412f88dd1c32 0x3dc43bb88d11daa 0x6341c681d70f6a) (w 0x35600f868f03a6 0x17441ba81930271 0x26c04a831d01aa 0x26e00f868f11aa)) (q (w 0xaf476a85ed11b1 0x39540c687b50eee 0x1e400e801f0d1e 0x356157838f0726) (w 0x3b547b883590c7d 0x4ee1a2801f0d1e 0x1ddc3a5816b00f9 0xc7406a8d830276)))))))) (q (q (q (q (q (q (q (w 0xabc1c9838f0346 0x26e03b82f30136 0x178c46b8f331739 0xd8443b8e190436) (w 0x1a3c46a8e4306b2 0x9bc03c801d003e 0x29740ef88d081ab 0x311415e86450f6a)) (q (w 0xd7c43b88d911ba 0xa8406a8d470b7e 0x1b6c36e892d0dfe 0x68c1c6898d030a) (w 0x1e400e801f0d1e 0xd141b9814904ca 0x1fda06ac3711ee2 0x69406588d1135e))) (q (q (w 0xc844c682eb0362 0x174415782570b7e 0x1a3c46a80d50726 0x1dc03c801d003e) (w 0x3dc41b9814904ca 0xbaa0dbc37104de 0x174405f82570b7e 0x20540c68a5b0726)) (q (w 0x7c34788d5036e 0xdc4137837300f2 0x6344c68d82836f 0xe3c1c882af0346) (w 0xdcc1328149036e 0x1dc03c801d06e2 0xdd40af807c836f 0x33c04a8925016e)))) (q (q (q (w 0x1e41c78391055e 0x2560db809b0062 0x2de12883350465 0x6dc04d8031012a) (w 0xc405b409580f2 0x2de3bb8ed48137 0x3dc40afc1af1889 0x25440c80771b06)) (q (w 0x6de00f868f10ee 0x68c0cd854d1cbd 0x2e742a888c0837f 0x1a3c43b8f71023e) (w 0x1c2c46b832f003e 0xe2c4de87190436 0xaec43b8077037e 0x6dc00e80951032))) (q (q (w 0x95c12f8c9911b2 0x1a3c03c80ff016e 0xc7418480fb003e 0x1a6a05bc2f3068a) (w 0x2af405880ff9132 0xa0c13786010402 0x7c34788d51daa 0x6de05b8301063a)) (q (w 0x116c46b85b51809 0x1ed40c88d53038a 0x1a3c04e80b10066 0x25440c82bb003e) (w 0x189a0e5c079003a 0x27dc22d85f50f0a 0x1740df87b5157a 0x26ec4fe8277012e))))) (q (q (q (q (w 0x7415d81cb19b2 0x25440c807700f2 0x72e00f868f11ba 0x3dc40e58c9911b1) (w 0x6dc1ae825704be 0x26c1a2801f0d1e 0x2dc19b830100f2 0x7b413f8d7e8137)) (q (w 0x1abc37886f9043e 0x24e40c2829d00a2 0x1e1408a81111226 0x26f44fb8a1d0e32) (w 0x326446c82bb12ea 0xd7412b825f11ba 0xd1441e88a1047a 0x2eda0dbc1af064a))) (q (q (w 0x226421e8201004e 0x16403e867f0d02 0xdd434d8697157a 0x3b541b5826f0c02) (w 0x1a3c46a8f71036e 0x1dc03c801d003e 0xc0418e80951032 0x26c6c180b7066e)) (q (w 0x9dc6e981f4804f 0x1641ba407d8602 0xc0403e8dd3107e 0x9e00f868f004e) (w 0x3dc203ec5c31ee1 0xd240af409b835e 0x57e6c18f71016f 0xbcc04a881900ee)))) (q (q (q (w 0x7c347802710ee 0x7362a88b9c8397 0x10c4608edd1ee1 0x65c0c988d91952) (w 0xdd433189fd14b6 0x740e58c95193e 0xbcc04a881900f2 0x7c347802710ee)) (q (w 0x189c20b82868087 0x1c643bd80c70582 0x116c38089390d92 0x6440df8a61053a) (w 0xbc46c87b51542 0x7d4331809d0162 0x7441e88d3193e 0x25440c807700f2))) (q (q (w 0x7c347802710ee 0x10c1b6827704ca 0x1c645e58f70818f 0x7415d829d1272) (w 0x9c43b881900ee 0x31c07d81bf04ca 0x1e404a804306da 0x106207dc01f0d1e)) (q (w 0x1d343318e190862 0x236430585f9049a 0x31c17e801301f6 0x9bc00f868f11aa) (w 0x9c43b815f0086 0x1dc00f868f05e6 0x2062013c0951032 0x10e6c180950136)))))) (q (q (q (q (q (w 0xdc40a482651319 0x9c03b80c786e6 0x25440c82bb1b06 0x3ee0218079003a) (w 0x2ea0afc05d155d 0x31a0dfc47f08d6 0x13140df8eb3055e 0x7446a869b0cc6)) (q (w 0x360c013807700f2 0x1a3c07d88d90bf2 0x31a021c043003e 0xcec43b40fb8576) (w 0x23442d187f6837f 0x6fa0e5ccbd0376 0x1c641c583450692 0xc415c829d1272))) (q (q (w 0x27f452d819304ca 0x72c03b837306e2 0x206401380431ee2 0x7400f868f012a) (w 0x3cdc59d402780f2 0x7c347817b0322 0x17e431388d88087 0x10dc1ff8abd0bea)) (q (w 0x18b204ac01f0d1e 0xabc15d88d9159a 0x86c5ce88d6837f 0x38d403c8f1c83e3) (w 0x23541378ab71c7a 0x27f2100c01f0d1e 0x87e1b9833b044a 0x494116c22519d5)))) (q (q (q (w 0x38f4100821f06da 0x80655b801f0d1e 0x80464a822d107d 0x87e55b801f0d1e) (w 0x161456c841b0e95 0x180455e8ceb0462 0xbe441f821f08c6 0x1a3c1008371192a)) (q (w 0x2f2a100cab7003e 0xe040e5834919be 0xe440e982ea843f 0x2cf45c9422d871e) (w 0x235c2a8808907a6 0x87c08f821b1182 0x8b440c81cb137e 0x81c105866311b2))) (q (q (w 0x242c1798c9f13fa 0x741b88375192a 0x80443b8f7100f2 0x1fea044c01f0d1e) (w 0x8ce22b821f8576 0x151c46e84211275 0x327c262893d1776 0x1a6c331852b0cb6)) (q (w 0xd2411988d90bf2 0x1e400e83810396 0x13ec0bd8f3710ee 0x23047b8854d11a2) (w 0x92e00f868f0aa2 0x63c135c0cd06e5 0x20641c7839103a6 0x1a3c2a688d10496))))) (q (q (q (q (w 0x80403c801d003e 0x312477686628497 0x191432483b88507 0x92e1258b9c850b) (w 0xa1e5e586fb0dbd 0x131444c8c3516b5 0x17e434d86630bd6 0x1a6a159cab70c16)) (q (w 0x20644c9869714fe 0x6840d1815b050e 0x747718a6b080e 0x3dc40bd802700f2) (w 0x7c347820110ee 0x2adc07f808904ca 0x21dc03c801d0436 0x3fe00f868f0402))) (q (q (w 0x74c4688fd714e1 0x14ac14388191326 0x67c34d81910346 0x3fc2f586a10c2a) (w 0x2241328f71004e 0x21dc03c801d0436 0x235415988d90402 0x234207fc01f0d1e)) (q (w 0x56c2a687f7037a 0xb060d18199033e 0x1ed449c877b1d31 0x234415782df0536) (w 0x20644c9838f045a 0x3fc2fa82c1050e 0x235c10d82b311b2 0x7446a824b0b0a)))) (q (q (q (w 0x21dc7b8802700f2 0x22413782650402 0x2adc00f868f107e 0x19244e78b6a81ff) (w 0xb065e589bf0e32 0xe4416f818b04d5 0xb0440c838f045a 0x3dc403c801d11b2)) (q (w 0x224137820110ee 0x3fc65c88c1021e 0x3fe00f868f156e 0x3fc159824b0b09) (w 0x1a3c41f88d511a2 0x2e3a07fcab7003e 0x7c4143422d8a9a 0x379c40c41f18d1e))) (q (q (w 0x153411688d903e2 0x3dc403c801d01fe 0x224132820110ee 0x206207fc01f0d1e) (w 0x3dc400f868f0396 0x7c60d183910397 0x286446c88df12f5 0xb7c15782e10f6a)) (q (w 0x388c317422d871e 0x23642fc874d19ae 0x47c1168819137e 0x4c46888c109f6) (w 0xbcc2a68f350aa2 0x36bc1b981a11b62 0x9bc0f880ff02c2 0x80443b808904ca))))))) (q (q (q (q (q (q (w 0x7400f868f11aa 0x3dc40bd802700f2 0x326411988d88113 0x3cdc12f825711a2) (w 0x68413780130a9a 0x5846d78c95149e 0x4e1a2817b11aa 0x6a207fc2331e6d)) (q (w 0x20640e580ff0466 0x740bd8089068a 0x236400f868f00f2 0x3ae207fc01f0d1e) (w 0x3624231842d1b8e 0x161412680e91276 0xacc65a81fb0d02 0x235430585f90cc6))) (q (q (w 0x286414e40e9956e 0x31bc55e8d7104ca 0x113c6e386270bea 0x3fc46882bb11aa) (w 0x1c7451a87191272 0x20fc07488d912ea 0x1a3c55b80270026 0x740e58819003e)) (q (w 0x5ee044834500f2 0x116c67b85990871 0x7543da8a1914e2 0x23545ce88d71412) (w 0x6a6216854d11b2 0x2e742fa8d7d11ad 0x6a20f8c8dd03f6 0x282c49c842d02f6)))) (q (q (q (w 0x1c7451a81f10e32 0x23442a6834512ea 0x3a446c82bb01fe 0x20640e58013107e) (w 0x2adc03c801d004e 0x5ee00f868f0112 0x5ec0c88615077d 0x20fc07480ff11a2)) (q (w 0x1a3c40c81cb0026 0x9c03c801d003e 0x2372009c089156e 0xc8c76a836101d6) (w 0x68c04483450cb6 0x23440e987b508b2 0x7c347801303ae 0x2b9c31340e98086))) (q (q (w 0x23642fa852b057a 0x3a433186970d32 0x74c46887b508b2 0x7c34781a303ae) (w 0x10c0098079003a 0xf145fc848881d3 0x17fc215869901ae 0x32d41918f550052)) (q (w 0xe4c2e889fd0b7e 0x9bc074819f033a 0x22455b802700f2 0x1a3c46a80130eba) (w 0x3ae021842d003e 0xdc431a83370271 0x4e6009808901ff 0x16cc2da821d11ad))))) (q (q (q (q (w 0x17d42f188dd1662 0xd7c0de8d3d11b2 0x95c2df8cb506aa 0x15341c985d111a2) (w 0x9bc07580e90d42 0x1d743fb80430272 0x23547b880890026 0x4e03c801f0d1e)) (q (w 0x340a021c1b11f39 0x24c3fb8285034a 0x27bc03f85411182 0x2374295804311a2) (w 0x293c1af86990292 0x7434785bf0646 0x22608b86a1068a 0x27143538e451181))) (q (q (w 0x3ccc46b85b50436 0x23740fd88d90bc6 0xd8412b81a31932 0x22476a85d104be) (w 0x7c34788d5022e 0x4c6c18079003a 0x2261378f71068a 0x3a61ac835508c5)) (q (w 0xce2075c5b505dd 0x50c27e82851386 0xec407588d71302 0x9c03c801d089a) (w 0x4c6c18877022e 0x7c34788d911ba 0x354179813a8273 0x177c09c81910126)))) (q (q (q (w 0x32640fd85e50bc6 0x97c1b082570346 0x7446a8ed50ba2 0xd140098d8300f2) (w 0x3a443b80891ee2 0x4ee00f868f04de 0x15ec1fc842b01ad 0xf144db85410dde)) (q (w 0x10c04988d101aa 0x52409c852b0322 0x17942f185df0d32 0x32d41918a4f06be) (w 0x22409d831d0b7e 0x3dc40748877022e 0x7c34788d5068a 0x360c0138079003a))) (q (q (w 0x22613782770026 0x179434d85ad0a8d 0x35630a8449124e 0x267c56d852b15e1) (w 0xcbc0a4871106e6 0x391446082850c8e 0x1fdc23188d101aa 0xb7c0ef80d30322)) (q (w 0x21243da80930d66 0x1a3c08b834d10aa 0x9c03c801d003e 0x9bc13280131b06) (w 0xe440d1838f055e 0x1a3c43b8f710112 0x45c7b840d5803e 0xb7c3da88550273)))))) (q (q (q (q (q (w 0x4c6c18079003a 0x68c1c782af04ca 0x1a3c43b80890722 0x3884668413b803e) (w 0x19b448486b303be 0x122c09d846305d6 0x7c34780d511ba 0xe441c7826f00f2)) (q (w 0x43c58b40d58112 0x23440ef87b510aa 0xabc0d180d50042 0x9bc044838f0722) (w 0x7400f868f04ca 0x2260098d8300f2 0x64403f86151651 0x2364313844f08b6))) (q (q (w 0x59455e85f50bf2 0x4c00f868f0e2a 0x3560448c9506ea 0x15041c8874b01d1) (w 0x257c3c240e983ba 0x1a3c3fb80d5034e 0x2241ba8149003e 0x740098d830102)) (q (w 0x18d41c840d580f2 0x234406a81dd01d2 0x1e400e82af019a 0x1ed40448c9506e2) (w 0x3fa066c01f0d1e 0x166c02140d58112 0x2b6c668852b097e 0x21dc4858c9f022e)))) (q (q (q (w 0x77c70888d11ee2 0xe3c1c880cd0d66 0xdd464a814901aa 0x1a3c46a808906e2) (w 0x10e0098d83003e 0x327c044c66309e9 0x3361b88c951216 0x22664f80890611)) (q (w 0x3dc406ac117137d 0x1a3c33180e991b2 0x26c03c801d003e 0x10c40c80131b06) (w 0x1e4074801c81ff 0x26c00f868f10ee 0x10c40c80131b06 0x1064294863281d3))) (q (q (w 0x1a6c3a6824d1c32 0x3d2c074860b0bf2 0x2354179808905fa 0x10c066801f0d1e) (w 0xd2c124408980f2 0x3e2c23c8d8b11ba 0x20404987b50322 0x7400f868f018e)) (q (w 0x20640098d8300f2 0x17e430582af0086 0x234209dc6630cb6 0x50e1538b7d0a82) (w 0x1a3c2fc869b0276 0x4ee0218013003e 0x3dc20bdc16b141d 0xbd40fe837d122e))))) (q (q (q (q (w 0x59407080e91d5a 0x644236817b0fee 0x13140a180c70126 0x234c46a86970d36) (w 0x9c00e883d1142 0xabc40c80131b06 0xbb41b9814904ee 0x4ec1748259047a)) (q (w 0x7c34788770112 0x10c03c80cd04de 0x1c6419482708353 0x7f41be838912a2) (w 0x3fc0e5cead05ea 0x234c3fb816501c2 0x7c347883d1142 0x4c6c18079003a))) (q (q (w 0x99415780431032 0x5ea07fc14904ee 0x64407f854308da 0x1a4c0a180c70126) (w 0x7400f868f11aa 0xabc0098d83004e 0x96411e82ed06e6 0x9bc03c813b05d2)) (q (w 0x34c06840ff8086 0x2d143358d3c81a3 0xec446083af11a2 0x11146408e250a96) (w 0x3420a1c8d50892 0x3e220bdc46d0992 0x5ec22481430a96 0x26c529414391aa)))) (q (q (q (w 0x59c4d881430322 0x1e400e883d11a6 0x20640098d83004e 0x7c34788770086) (w 0x3a20a1c6990292 0x59406380e10396 0x3fc0a187f71efa 0x6a42ff85e50bbe)) (q (w 0x236417682e9047a 0x2241b981490276 0x7441e88a111a6 0x21dc40c80131b06) (w 0x994157801f0d1e 0x10c066826f04ee 0x1e1404a408980f2 0x24c22b89a10e76))) (q (q (w 0x1a3c41e88a111a6 0x360c03c801d003e 0x25602188190026 0x188439880530809) (w 0x8e0118e5108a2 0x45c029c3490661 0x20640098d831ee2 0x1e400e821b0086)) (q (w 0x31e00f868f10ee 0x21dc00981391b05 0x128a066c01f0d1e 0x1b940c840e18366) (w 0x6bc1eb80ef11b2 0x33407087b51ee2 0x360c063871113be 0x22402188190026))))))))) (q (q (q (q (q (q (q (q (w 0x21dc03c801d0436 0x87a063c01f0d1e 0x206403c801d063e 0x1a3c021801316fa) (w 0x3c5416040cd803e 0x112c7228f711182 0x7422784570322 0x20646c1802700f2)) (q (w 0x31c46b861310ee 0x1a3c021801316fa 0x1a3c43b80cd003e 0x1fc22540cd803e) (w 0x360a070c0270322 0x10c40c80130136 0x64423b80e08137 0x1a3c04080930f6a))) (q (q (w 0x360c03c801d003e 0x234404d807d0026 0x7430f82bb019a 0x20640098d8300f2) (w 0x235c30988770086 0x1f600f868f018e 0x235403e8afd11b1 0x1f6044801f0d1e)) (q (w 0x7c34788d515f9 0x31c46b40898112 0x1e6a063c01f0d1e 0xe2c38c8a0b0046) (w 0x2d8439f40238576 0x6441e689811e2a 0x1c6438589cf0046 0x360c41e88a10716)))) (q (q (q (w 0x1f41d888770026 0x1a3c04488d90576 0x740218819003e 0xc7c063859700f2) (w 0x7c34788770136 0x315a011c0431032 0x2874120827b062a 0x1f64248a25122a)) (q (w 0xdd41bf816702c9 0x90413d83150096 0x245450e807d04ca 0x3982025c849144a) (w 0xdd4310826f068a 0x59c529814900a2 0x5344b4898c80a3 0x235402887f71e42))) (q (q (w 0x3ec180804b021e 0x234c41e82bb0126 0x8940db834080a3 0x1d2c7658ad880fb) (w 0x1f46ff826f0c02 0x23444f786130b0a 0x14435887311e0a 0x1d6c39d88d5107e)) (q (w 0x43c45089a10f0a 0x4644608111022a 0x24c07d83010096 0x10c40c81af0576) (w 0x234c41e8079003a 0x1a3c7b880131b06 0x12a2028c023003e 0x23444f785490c26))))) (q (q (q (q (w 0x1440048277012a 0x12c08781191182 0x10b404980fb0602 0x7c347883d11a6) (w 0x360c7b881af0046 0x10c40c82bb0026 0x792028c079003a 0x97c6a98833087e)) (q (w 0x89c12b81b704ba 0x18042c2802d1c6a 0x2af46d08b3b17ea 0x1a3c46a82770812) (w 0x9c03c801d003e 0x4c6c18f710046 0x1f630a80431032 0x285412e8d25107d))) (q (q (w 0x235410282271c6a 0xfd402280d68113 0x2af45db816b0462 0x1d2c772816d107e) (w 0xb41ba8c950c02 0x7c34788d50112 0x8c59d807d004e 0x256112883e808b)) (q (w 0x23741ae83410d4a 0x235c54b8bc5005a 0x7446a80450b0a 0x4c6c181af00f2) (w 0x1f430a80431032 0x2cec72288c109f6 0x1440c88bf511a2 0x3dc400f868f0046)))) (q (q (q (w 0xd041808094805b 0x3b1a022c35d0ee6 0x23540228dff1ad2 0x5245278ec6808b) (w 0x235c0c180891c6a 0x23741a98bc5099a 0x1160d788d5008a 0x325401688330095)) (q (w 0x46427d804504de 0x2fd472288d11182 0x1a3c41e88d31676 0x6bc0118027003e) (w 0xaec0098d831ee2 0x1e400e80431032 0xb6028819100fa 0x258c4cf816915e1))) (q (q (w 0xe2c481871f01c6 0x1112022c4fb0576 0x49434d80370bca 0x1584295844f06ea) (w 0x258a03ec4fb15e2 0x134424f8ead0d0a 0x1d6c3a88721139e 0x524022834f00fa)) (q (w 0xaec41e88a111a6 0x2fd446884fb021e 0x234043868f035e 0x118422e8df2808b) (w 0x2340228b4115fe 0x20f445088d3010e 0x2fd446884fb021e 0x12a022c68f035e)))))) (q (q (q (q (q (w 0x23a402280fb0602 0xb4722810f1182 0xaec02881911676 0x7c347883d11a6) (w 0x8c0138079003a 0x4c6c18f71035e 0x3b52013c0431032 0x14ac227874b0e9a)) (q (w 0x6bc27d8af10ac2 0x20640098d831ee2 0x1a3c01388d90086 0x184231402d803e) (w 0x2372022c74d1d66 0x2b442b383e911e6 0xb44688bf5008a 0x8c46a8b8f1dd6))) (q (q (w 0x17e402188191ee2 0x7c347802711b2 0x6bc0c389130ea2 0x20640098d831ee2) (w 0x3bac7c5402d8086 0x24c3da8191092e 0x360c03c801d0102 0x23642fc80230026)) (q (w 0x14600f868f004e 0x9dc0df878104d9 0x4c4094883f0096 0x2354087802d1182) (w 0x1e400e883d11a6 0x360c7b881af0046 0x182c02188190026 0x1a3c01388d90bf2)))) (q (q (q (w 0x3622025c051003e 0x34f455e8a8d1e96 0x10dc4a183ff09e2 0x1b7448989a50ea2) (w 0x20640098d8311aa 0x27bc46880510086 0x10642c2844f1c8a 0x2e3c2a78eeb008a)) (q (w 0x23642fc860b0046 0x1f600f868f004e 0x1ddc76381b71c69 0x161403e81850292) (w 0x153c77580450832 0x1e400e88d5171e 0x360c7b881af0046 0x182c02188190026))) (q (q (w 0x1a3c01388d90bf2 0x8e0258051003e 0x8c46081190059 0x7c3478f7100a2) (w 0xb0a009c0131b06 0x205a00fc12309b6 0x185c6b140239662 0xb61818012804f)) (q (w 0x10e1da81b1084d 0x207447081b10fbd 0x12e0d786c0808b 0x23244708f730fbd) (w 0x28ca028c8d7103a 0x238a03cc44b0ae6 0x8c40f407d846e 0x1ffc58188d88047))))) (q (q (q (q (w 0x3784471408791c6 0x21543dd40899a72 0x9dc5964095903a 0x9cc78f409b8d42) (w 0x83c1108ef4818f 0x9dc6d78202819b 0x19cc6698ef5145a 0x89c78b40d786b6)) (q (w 0x33419f8bcd01ae 0x188c3398cd313e2 0x287a06bc35b005a 0x27cc6d788430042) (w 0x3340168bcd067e 0x27ac016833d13e2 0xd543628e4a819b 0x845ed40e186b2))) (q (q (w 0x38e1ac83550f3e 0x384071826f06e1 0x336066802d13d6 0x3863508b710055) (w 0x3a82071c2fb0025 0x33cc51240e98aa2 0x4460ea8b6e81ff 0x3b6a08ac45b0871)) (q (w 0x20c00e87ab0c36 0x134a09cc0770126 0x50e27d813b823e 0xdd456d816b0e29) (w 0x3fc408414d86e2 0x68c4598f5903ae 0x3b4c2b48c4881ff 0x3346d34165819a)))) (q (q (q (w 0x8430a88b282d3 0x5a400e80cd0d46 0xd6c517813e8043 0x5a6010807f004a) (w 0x5b6010807f0049 0x3fa0bdc02d0c45 0xb419f810f1676 0x5a400e807f0aae)) (q (w 0x8460781df06b6 0x860b6817b0426 0x5a601280ff8916 0xd5419f8daf1e59) (w 0x152c45b88371bfe 0xa64066416d819a 0x28a45cc416982d2 0x5ee35082e1134e))) (q (q (w 0x15ac5a9828d0c75 0x5ec0b6891905b6 0xc0c01086a1019a 0x8607f802502d2) (w 0x3fe01c803715ad 0x2d4a0b4c0311b0d 0x169461d416d9f9e 0xd0c57589e90c2e)) (q (w 0x5ee181800b1b5e 0x179c59a8e571bf9 0xd0c19f82510d46 0x395c00641918606) (w 0xc8c2ca834304a2 0x6a6181833f0caa 0x5ec0d4811d03e5 0xc0c0c883430d46))))))) (q (q (q (q (q (q (w 0xc0c2f384bc8323 0x179c70b41a996a6 0x4c40d441b786d6 0x1a8c0c8811d02da) (w 0x6a6105890a8323 0x25120dfcebd1a7d 0x24c07d41cb89f2 0x79666f897481f7)) (q (w 0xcf20f8c6110c79 0x173c0f841f3805a 0x8941ae81f283e3 0x5b608e816c83f7) (w 0x88a0fec5931d45 0xc6425b865f057e 0xe1c1c581450502 0x80e4ba801c8403))) (q (q (w 0x2992107c1630e9d 0x184c696421f8aa2 0x8ce0708dda845b 0x3f6a11bc00b187d) (w 0x183c71c423d8a9a 0x9260eb853a8483 0x31ea0e8c54d03a1 0x163c1d6424b8c36)) (q (w 0x9ae1d58e30849b 0x114a136c00b13a9 0x1b2c06342718c16 0xa161b08e0e818f) (w 0x26b2143c74d1ddd 0x1844303428d836a 0xa9e10487488533 0x11ea159c20908a9)))) (q (q (q (w 0x15246e042bf8756 0x88e2c482228583 0x2022165c1b11ee5 0xe9462c42dd8232) (w 0xba61c086b685c7 0x1caa104c2090775 0x186451f42eb874a 0x116022805085df)) (q (w 0xaa2028c5070969 0x3152154c2730c2e 0x6cc7ee42f18aa2 0xbe63058bfe85eb) (w 0xb8a16ec1a505b9 0x4a440342e3890a 0xbae1d482ea8253 0x1c2217dc5e70d45))) (q (q (w 0xcbc18984b701ca 0x47c1a68a67028a 0x1d1c38986d509fa 0x134217ec9cf0f1e) (w 0x16d435343019806 0x24f218ac21b0613 0x2ec01d431f89f2 0xcd6544880a8653)) (q (w 0xe1c1f3830f0445 0x24b438c86770cf2 0x244c0f582b10576 0x271450e8d030db6) (w 0x7ae091809301de 0x88e22b8a831281 0xc3c140823f06fd 0x1c641c3823f8716))))) (q (q (q (q (w 0xd1c7cb8b911226 0x18745b842818246 0xa3628f828c8563 0x1ad438c823f065d) (w 0x60c7cb86db1226 0x15da11fc117122e 0x334012430f83ba 0x5946d48eb2819b)) (q (w 0x9406681d70ad6 0x18045488d14866f 0x942b4869b1a8e 0x4a19cc0cd03ae) (w 0xabc3f5881d0796 0x13f42b4881f0672 0xcdc01285491026 0x3340eb87c51046))) (q (q (w 0x77423387f4866f 0xce60d18c970a92 0x2e3c19dc5690d35 0x1a521a7c8cb0bf2) (w 0x16542c988f10056 0xd541ac8de486a3 0xd7e774869a86b7 0x1d2c1ad87571b69)) (q (w 0xd7c22d8cf511f2 0x325c36e8a35134a 0x200c3e088dd119e 0x77c0ee81a30042) (w 0x3342b48549066e 0xcec066435b804a 0x4fc78b433b804a 0x942b489c70606)))) (q (q (q (w 0x33a41a0413f819a 0x4fc1138e370b06 0x842168f5306b2 0x15a44e385490d42) (w 0xcec3008025019a 0x1614642413f8026 0x38cc33488e90546 0x2b6c34c833f067a)) (q (w 0x4fc1aa8e1d1a8e 0x75c010842d0c3e 0x942b4854903be 0xb7447d413f819a) (w 0x23643f087ff1196 0x2a142fc86708547 0xcdc0ee82a302ca 0x33401285690a92))) (q (q (w 0x3d4a151c13f06b6 0xb6e759874d05b6 0x23d45868b15126d 0x1dbc24a892d0762) (w 0x46458586db142e 0x1f843de833909fa 0x7740d188d91dfe 0x59416d411983be)) (q (w 0x4fc151834f0232 0x152419b802106b6 0x3342b489c70ad6 0x16bc0124119804a) (w 0x46404180930f52 0x3340ef83370042 0x372c6e680108043 0x15602a84c6804b)))))) (q (q (q (q (q (w 0x1744066cb530025 0x4660108ed3041a 0x3b4c08c8f1b0a69 0x1a8401240218042) (w 0x28d465085ee804b 0x263436e83ff04ca 0xaf422d818517be 0x4fe016836e8233)) (q (w 0x2cca010c0d70041 0x90c3ec40d789f6 0x14dc01141658e5a 0x17e440f88231022) (w 0x208c283869b0bea 0x1cb407088171d36 0x1f142a488170a9e 0x29cc07940238aa2))) (q (q (w 0x3d3431b42439a9e 0x10742fd84190c76 0x26e04d8c848547 0xb6e0d181730ebd) (w 0xb760d18acf17e5 0x88a19bc6a11e8d 0x90c66142238a0e 0x2a5c19b8025075e)) (q (w 0x1644619854f0d42 0x96c64943378606 0x37d4025424b8496 0x3dfc07787f91306) (w 0x12e40b87d9022e 0xd24157838f111d 0x1bfc195829f068a 0x12c36d86dd0d6a)))) (q (q (q (w 0x21e43ec8093022e 0x12e40b88d11166 0x6c417989d701dd 0x1bc0bb432b822e) (w 0x60c67987f30292 0x1c444ef898f1efe 0x45c19588b11e86 0x84c07085510a9e)) (q (w 0xcae0d886a10b62 0x1bfc15082650d0d 0x5244e943398dba 0xce464b81850fda) (w 0xcac43988770272 0xc0c070854f0362 0x4e635085b10426 0xa2c4c18b5d06e9))) (q (q (w 0x68c0c2406f80de 0x1bc0bb81790292 0x1cb464b87c280df 0x1f4c049833900de) (w 0x2407081390fae 0x12c1838c33021a 0x84c2c882290f4e 0x7435083d30b62)) (q (w 0xbcc18183371f5e 0xf2c2a785510a92 0x37ec34d404b8aa2 0x29bc137868680df) (w 0x95470083730d42 0x196427085a90b62 0x16442a786a10096 0x129418386588097))))) (q (q (q (q (w 0x43407b8ebe8273 0x5de0a787ec81ef 0x2782076c30d01d9 0xa2e47188e71236) (w 0x23f2195c3351045 0xcd644088970696 0xcde40e8e071045 0x192151c2a305f1)) (q (w 0x19645888d91a7a 0x1f9219cc0e11d35 0x221447e889b01aa 0xcee070869881ab) (w 0xcf609c85511ec1 0x226c3e78e9f112d 0xd3e4478889112a 0x61447e892312b9))) (q (q (w 0x1f4a1aac0930c42 0x22d441a8873047e 0x8fe58c834f06aa 0x721aac2dd1cc9) (w 0x79a1acc23f0486 0x81430183af05c6 0x1f14111881e85c7 0xd6440888171046)) (q (w 0xd5440b42239632 0x59c171822305ba 0x9941b981490d36 0xd346a1422386e2) (w 0x208c3e2881f0f4a 0xb8e40b881d1016 0x247448f8b671c0d 0xa345f143559282)))) (q (q (q (w 0xd5446e87e50f82 0x248c4a0428d85c6 0x34e4045828d11fa 0x93c12c83288117) (w 0xff45c44259859a 0x97464c828d891e 0x76412c838f04be 0x27cc0ff8223159e)) (q (w 0x1a8407b833d0d36 0x30cc07085490aa2 0x153c32083510096 0x138427183390272) (w 0x2b5a111c33b0c9e 0xcec327822312aa 0x9dc04d422389c6 0x25fc1e48b8884b3))) (q (q (w 0x19041a88c3304b2 0xca632c82598a9e 0x33cc0458b0f10f1 0x5246f681d905c6) (w 0x311219dc1a3021e 0x22cc43c87d9060a 0x6ac3f6433d868a 0x1f4a0d5cb0f10ee)) (q (w 0x22e445d88bf127e 0x8c19e81ab060a 0xff4227848f130a 0x154419d85ff075e) (w 0xd4461980e10a92 0xd14025854f0c82 0x68c00e810f0bea 0xa8c19c8365159e)))))))) (q (w 0x19041a886a11ae6 0x196c32c82f30a9e 0xca42758653160e 0x2c1c09c85510266) (w 0x13ac432832909d6 0x97c12e869b0652 0x3842a8825704a2 0x6ae1118b070272))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,14362787926),(6,1026919682631073927),(8,1026919682631073931),(9,242),(10,657604719695413264),(12,282280554353289553171869614098),(14,1425454),(15,26297162157928485549760526),(16,1581239),(17,1094497319427211294),(18,1004415978682286248),(19,15168258223),(21,133605495595214),(22,1499315),(33,255044967790932804961032200217),(34,1035951073960116326),(35,9187573055373639557289),(36,954875282531164297),(37,8966158075596545646772),(39,1396146674501771302),(40,164715609380834053906844411840907626881046),(41,11437274089914821189654),(42,54407565547911713609867403),(47,133602944983174),(48,122609372373165),(49,1071986468854546636),(50,5030631855188615556335501222559776),(51,136905506963639),(52,455997149047937053395895111328681188007950),(53,8265145753304180457519),(55,14765408429),(57,15839174826),(60,4868367631438490550652086755917966),(61,1441248092388524064),(62,1080987070233444441),(63,131956496654414),(67,72543814020845892788281366),(68,1080987069696835665),(69,185597556991179317548699643973370637059497877880176666),(72,131953677688944),(74,4665345441417391235791046412861462),(76,13577312604387119996945),(77,124259780903082),(79,8855405529915917942896),(81,1013406134097330321),(86,62568515887658852229988495),(91,2398324455051618361358),(93,927837191354318991),(94,117659959279767),(99,15168037037),(102,1499306),(104,8117508742071639507089),(106,5030631850959625744475346790776863),(107,240186664709775268365698596889),(109,36572404367797585294180384),(111,8966081491310451318922),(112,133605629862103),(113,12282405043),(116,122606217510990),(117,299615645461810701747874029590),(118,34456821085967879258587142),(119,10551893420373096783894),(121,11745435790),(122,8117522254519990460556),(123,8966135551550356357269),(125,53801368292831764477640735),(127,133604018937991),(130,9150621010532305518689),(133,14362001441),(136,8302003207705168330897),(137,1026926829926441120),(138,12322933991431280402446),(140,4827493283995995132305660157501454),(141,1998957),(142,16308953227),(146,100615649837190),(148,69521425950597086451187859),(149,932345738918355079),(155,8966090515553747280019),(156,133605831139475),(157,12617969311017995788313),(159,12282314906),(160,7627097208897392872371151748735037),(161,12618009843414642122777),(165,11946680459),(166,914330241568350366),(168,122407096840658888262115334),(170,86441406191725022686732313),(171,1085494517749383337),(172,999886538987937931),(174,8966135550998318653595),(175,14027415695),(178,1008893188418838559),(180,133602944868487),(182,133602944934022),(184,67103500276667713489895563),(187,6715317454403549782043),(189,133606703292563),(190,422000318004268870413859115859993249964059),(191,9187573048773214306472),(192,41210936217151952041724555478482288670),(200,16309272759),(212,133053122191530),(213,601707171629723792753233920169),(219,614091710547498665150722171048),(223,596759038434549087026910986409),(224,85771571437601),(229,113643491678320666228826199),(230,15503909023),(232,1013430875927601309),(240,72844864978737964850069660),(242,279794095989347741577211330592),(243,4543804506497560867061540144185488),(245,164715941464694302614419720960129257177119),(246,163830185680906),(248,9187564030578574876841),(249,12349530278),(250,94018043199622),(251,98416089710726),(252,124805107114118),(253,136901479964807),(254,130304208887976),(255,92918531571846),(256,1961803823871567505335125502092798743686254486373181628438),(257,11806699895636045004832),(260,537330057645358923178858102924),(263,87421577379868),(264,136355885244595),(267,8855504605810728960144),(270,71939646596776408078729384),(271,1094493471136538771),(273,601707171629723792754978750633),(278,133606233923750),(281,1099011914909606109),(282,1035927981531660455),(283,1035946124077547667),(284,71939572589095693147291782),(285,1035927981531652239),(286,1013428676904345745),(287,185597556991179319875335498618865975475577154571567130),(288,1085495068646301872),(289,1071980969953976489),(291,9740205157030922625030),(292,1013416029702037639),(293,1040455770481967273),(294,16309330134),(300,73450988316215786453131443),(307,1378164161628233746),(309,16376406221),(310,1035928531287326867),(312,132505111445677),(318,810742502202146832),(320,16617114677896098204493500299346149402),(321,8891875632415135694880),(322,1121528814339891369),(323,8892357586852550967441),(325,7626800101776549316084055187292256),(326,326710455329559649470491916915234885992584),(332,72846377850447738093035690),(337,8892402625598811914420),(339,1085491219483164841),(340,11812593806),(344,14430101679),(345,9187491981233894121641),(346,8855446047466539458593),(347,13577348635934796931113),(351,1117025213840203945),(352,8412728725739174199456),(353,10551929453568162258958),(357,436899197472727065),(365,8117432170432412418081),(366,9150404814658769526817),(369,614090803521236674389535227934),(372,4178456185445957092522482012119072),(373,72543740504141109051113629),(374,1080969475564880016),(375,614090803558058118686878875786),(376,968361341596319879),(378,34155069282441684479819793),(379,12027736546106405347334),(380,132506319438028),(381,15235530923),(382,103669853657478479409840153),(384,66495384587235043788128278),(388,36574175471421784959795225),(389,9187577552375861993656),(391,8302034753247350628509),(394,36574175471421784959868953),(395,8892357587952868188320),(399,36574286124867380379582496),(405,9150449851754554531870),(410,9150666030035837517881),(411,931005871429635980159749652510),(412,136905506939095),(414,2542589882689661215974044569989811208699772959),(419,26296202859679909463449626),(423,5030631862445970944704149973303328),(424,125908511473778),(434,136352328261814),(436,132504104648877),(463,12618036865563303231567),(467,136904567423190),(475,2028466291749552967052931537059858),(476,4464634531228745654297),(478,71939498950755776856178823),(482,594280135930730809413403525292),(485,133606166216734),(490,9150512907648506642489),(491,34154552728566677006180377),(493,8701861847966236941350088009269262),(494,117659959279639),(501,73450803871295795870924978),(503,31131869222130632009891854),(519,111225640025575111036100625),(520,106114483216529),(521,1004423676136177839),(526,130857051988138),(530,11342561326),(535,1121521666105204940),(546,936862535504150670),(547,1085495067438227601),(559,554664238849610735929219137632),(564,1026944424327389391),(581,16712081601),(584,16443170997),(588,74961702850856957110714528),(590,1349335297463611990350640413746811213680492578),(597,16712098023),(598,1121502421430018193),(601,71939646596776410427867342),(605,121510397894811),(608,1777877),(611,6641548528797816602764),(614,710614156725252678529719926816),(633,8486326530506415587471),(635,100617059156103),(641,108202698242195238399959087),(642,11843318655411645177888),(648,931005871429744064899861381174),(660,125359158403281),(665,123314123386407213708361757),(666,12081004712),(674,4665484102188652763256395961466894),(689,255039526444008785631066185750),(694,11341774863),(704,1013428127551529110),(706,16242229475),(707,96722847007572817363796000),(709,4021809089018348453932),(719,8412719699296049758367),(734,999917328803635350),(735,16174751925),(736,16174932127),(739,9187573055373639614641),(744,1026926829993549984),(746,1117024664621465768),(748,1117020816129196200),(749,1117024664621220008),(761,1071980967537918108),(763,12986944724889504055321),(766,596759038323855114534819070112),(784,279798327561762288056119066655),(789,299605367821352953635194265625),(790,16175087786),(791,132506453680328),(792,136905507012792),(794,133053323591850),(801,93469092839559),(805,1099011914573988021),(814,86871888756769),(818,1121529912375124149),(823,134156727795890),(833,16309207221),(851,4464580488031405129753),(852,14499438098204019736582),(853,14315123789751604543522),(854,282280554021248159845097685010),(858,3449143),(860,1094485772139339946),(861,3547439),(863,3285257),(865,106394622792125094088638496),(867,3481873),(871,2351385),(872,3449113),(873,3514649),(874,3547417),(875,14206428078128464511811598),(879,11142342363015744405542),(880,8302003194510826807329),(881,8191322730618527293575),(885,3187015),(886,1116971876250738704),(889,5030631860934739919246071394730128),(890,3186987),(895,3481903),(897,34155991687194967395319822),(901,3383607),(902,2548015),(905,3547447),(906,111611840020636),(907,80273610948675),(912,3547457),(913,133605831131317),(915,16308936879),(916,8523395679932774531207),(918,86871888371745),(919,594269252609454745176567570470),(923,122607963070633),(924,3514703),(926,352283),(927,11437373169657520209951),(928,284755528881373903497283764246),(930,3514711),(933,1802413),(934,16174940329),(942,125357278879901),(943,105563720744993),(944,16308740230),(946,596759038323855116733842325664),(947,1094501718145360093),(952,136354476007629),(954,6641602578040792817697),(955,1417370),(956,999913480378695822),(959,299615645646426766220542205984),(964,557139516273066105440805118000),(966,8966153548904489427118),(969,109412615340170),(975,1008905284121591904),(979,1026919683100868776),(996,80273610948632),(1021,34155733432787281914495008),(1043,15906660530),(1047,864771402066083904),(1057,1008886590141939808),(1060,14508844018487257410486286),(1064,1896081970556502072),(1065,86441553801710807428620317),(1066,14508844018487257410486289),(1072,133600998670470),(1073,118209849516179),(1076,6288141257870824840332470433357874),(1078,1085462078800461854),(1100,121509860958346),(1153,2292130182306663800595177550299156),(1155,12322934001327489499206),(1156,16711909557),(1157,133053122248874),(1159,3383655),(1160,2941249),(1161,3383583),(1165,9150621011627119288416),(1166,1117019166458298457),(1167,8486047271590759768153),(1168,3088695),(1169,1117024664016519257),(1173,116560313606293),(1174,3449209),(1175,1445722007819452472),(1178,1117015867454554321),(1179,133606233923782),(1180,3383599),(1182,36574286124867380446691360),(1184,36574286124865180886564896),(1187,123158188392481),(1189,136354475982937),(1190,36573843430029008950460454),(1191,1116979577060335649),(1193,3481959),(1195,100617260703894),(1200,3547423),(1202,11745411214),(1203,11142297321521979711530),(1205,1090002517369471156),(1206,1094507215367856330),(1207,34156139369243293977493518),(1210,11806425149669892284448),(1211,1080949679992873053),(1214,1008911880251637793),(1215,133602676392070),(1217,123155906691105),(1219,11437526296992653131814),(1224,16375980203),(1226,74961665957369359715942550),(1228,136905506832562),(1229,1085491219751624864),(1231,3514721),(1234,3481935),(1236,8892357587953002414240),(1242,1040449725382910154),(1243,125359426871496),(1244,120959232483488),(1246,34154552733070276633559054),(1247,279794095952431733781381193750),(1248,19647073926779507122053142),(1250,195611453197918226425913270294),(1251,1876188),(1252,3449175),(1254,26599578080260235488083990),(1255,3383639),(1259,1292563332980850710),(1260,1040450275608486038),(1262,2892119),(1263,3514655),(1266,932341891634380959),(1267,16175014089),(1269,229),(1270,136905506881720),(1276,7084265876919165763648),(1278,87421577379930),(1279,130853696299174),(1281,14899863727),(1283,133606502359210),(1284,9187505493132355174560),(1285,3383631),(1286,279803768576604378913216659487),(1288,136905507012824),(1289,2744607),(1291,26599578080260235488075790),(1294,19647110820264355939139598),(1298,14508844000472858901004302),(1299,282277834454667368440636071942),(1301,74962293218737005958398120),(1304,1085498366644265136),(1306,3481969),(1308,1950157048700657686),(1309,1080987070167130256),(1312,136903694655658),(1313,7084382987553988771984),(1314,1035929631336022183),(1315,1035927975893524519),(1316,1392691),(1317,417835),(1319,12416622746),(1324,1693488165703065656),(1329,136352327213111),(1331,13872496542762075086873),(1332,13208332681418425950255),(1333,932333094467453063),(1335,130857051578507),(1345,1802357),(1354,1802349),(1355,15973761197),(1356,1008859098928046103),(1358,1080949679992872993),(1359,1080959577744744497),(1360,1080969473349263407),(1362,864791189852258327),(1363,69521425950599287017750662),(1365,3449191),(1366,999917328870465671),(1368,9187564047075007463600),(1369,1103507267595632840),(1370,1026944424662982860),(1371,1302667),(1372,1121521666642092236),(1373,136352328261805),(1376,13872496542762007986201),(1377,1121515067424448672),(1378,7084346957107501006992),(1379,8486326530506415587462),(1380,74962256122557184735445136),(1381,1286283),(1383,1116998822675251360),(1385,8191075032088930558091),(1386,1042418959786412277015595376678),(1387,133602945056918),(1390,1013431976714641568),(1391,15839469781),(1397,16308953242),(1399,1261707),(1400,12986944727638752886809),(1402,136905573990569),(1403,999917328870744214),(1404,6715398548333900587023),(1405,1022417731398590602),(1406,16175104176),(1407,26599578134303431016529942),(1409,3579078226246335963158),(1410,8781474434036165386382),(1411,133605831098551),(1412,8302034753246612430993),(1413,36573216146123571549315086),(1414,134156727935186),(1415,16926990841650492131688462),(1417,2028466291749516073564784185065478),(1420,136352328237113),(1422,29319698144468883111936022),(1423,29319661219450040407744537),(1424,16443154602),(1426,29319698112917294823981070),(1429,134156727894199),(1431,16309305525),(1433,29319698112943136233275424),(1434,12416622762),(1435,16926990841650492131721238),(1436,133606569296055),(1437,1818831),(1439,10588822942266880737311),(1440,29319698112917294823981078),(1441,1013431976445845649),(1443,134156727763127),(1445,11409809565),(1446,8486466157489234174016),(1448,1026944424595415185),(1449,16308953258),(1452,130307363061914),(1457,1999021),(1461,12618009843415447429145),(1462,125359426797768),(1465,12147966099),(1466,133602676662406),(1467,133603012305062),(1468,67103352950441142543171730),(1471,1035894441594265655),(1472,1950088878576943126),(1475,111225344855148633803726895),(1477,34155991687204313848209440),(1478,71939646596776410226499790),(1479,1974494),(1480,10551929453568162258970),(1482,289712427268365160154757873716),(1483,13208413754460270772294),(1485,9187550532427432263849),(1486,1892574),(1488,70428415436174596618125454),(1491,16712098028),(1492,133606502310101),(1494,136905507045596),(1495,100949475338882491699814470),(1496,123159866687693),(1499,125359158263965),(1500,86871083008033),(1501,11946680477),(1502,1099008066753142984),(1503,1932097572362125344),(1504,1585381974309797920),(1506,299615645461891771488432029721),(1507,1013431975707648145),(1508,10551893412126692425745),(1509,96718234826095207838384153),(1511,15973605535),(1514,299615645461891771489036132384),(1515,4888650045273050160963861810184224),(1516,16175128798),(1518,136905506832565),(1522,1094475876803010707),(1523,16712098018),(1527,100949106403997718168330257),(1528,1116998822675218605),(1530,1843407),(1531,133605092925618),(1532,123160135016604),(1533,911191879182738430190909456473),(1538,34155991687204313848217632),(1540,999917328870269063),(1541,1071986468854669517),(1542,1071986468854669518),(1545,1026942225639629000),(1548,999913480378753222),(1549,132506453745868),(1550,106114684543133),(1558,12618090910408166268950),(1559,133606502359242),(1561,133605831139541),(1565,8966153548354129412230),(1566,4868332964280764831693917704011823),(1570,16926990841650492131713038),(1571,1071983720075436198),(1572,1974492),(1573,16309256373),(1574,16309387445),(1575,596759038582136555363808968904),(1577,8191327264457341853834),(1581,819690869933482001),(1582,1116992769119412278),(1583,136351656190009),(1584,11946811546),(1586,133606166577322),(1589,1026944424931295389),(1591,15839535317),(1592,133605831155925),(1594,1433754),(1595,133606166700245),(1596,9187505488733570433170),(1598,123705729720462),(1599,936862535235526815),(1601,16308936874),(1603,16308715667),(1607,136905506963637),(1608,869295894964723857),(1610,1392787),(1617,4827785482278861670450123736801302),(1619,824252201505603735),(1621,67707778714526292569571424),(1622,968372336846889098),(1623,1661894790738673720),(1626,15839207605),(1629,71939609680754869359984774),(1630,105559626563617),(1635,118208238706835),(1636,968361341193633816),(1638,8523422700980582056135),(1640,134155452711068),(1642,279794095952418218034696757270),(1645,132504104665261),(1654,8486511180284925698087),(1656,8191075032089131860107),(1657,927828394320977935),(1659,13577312602188029493265),(1660,12617969311018801094687),(1664,16175087789),(1668,7600923336362504347663),(1669,9150620988537844391975),(1674,810742502202261534),(1675,69520872336584250657857686),(1677,7084337941660231131200),(1680,16175055023),(1681,864778550032515136),(1683,73451025232216983602512006),(1684,1094505566838505638),(1685,8486466149785069477952),(1689,121510397894802),(1693,1008893738108371040),(1700,8191322730618527391891),(1702,9187505475537685807239),(1703,124258639798410),(1707,10335936651),(1708,122056529404043),(1709,101716973666458),(1710,7600878270131204579382),(1711,106115020218528),(1715,1121502421899878560),(1717,1013432525933666450),(1720,1026944424327389329),(1725,1013431425616298014),(1726,13577348635934797389872),(1727,111225640025577860217970735),(1728,134705611301043),(1736,86867928686625),(1737,136902151110825),(1738,72846193360510996046348500),(1742,8855473044873370263623),(1743,133606166700233),(1745,255041945181199821217651351566),(1747,1818799),(1749,9187347845151808798750),(1750,127004197142558),(1751,1237139),(1755,8892199938323725557814),(1756,8855364996965891448886),(1757,7121262966551994310710),(1758,819741997224173585),(1759,564568668182832008201582010528),(1761,7600878300365559554063),(1762,12987016787981637378080),(1768,123154966519841),(1770,7084252339176946802713),(1771,74962256325246109491724454),(1774,106115221414045),(1783,819742004003135622),(1784,1035942827086372998),(1786,106114483200145),(1787,711635267551420446),(1788,96218408689799),(1790,124806650757288),(1791,1026921332368310440),(1792,1026919682631073959),(1794,1117010367546597430),(1795,13872496542763753201720),(1796,1441967),(1797,123615100178952994481725446),(1801,133603012305031),(1802,8412544060559849742471),(1807,4868169530502621550888429625278494),(1810,7674777890850203615367),(1815,8855148803289835233310),(1821,8486430102296889712670),(1823,1121521114201645228),(1824,98967590600728),(1825,1026919682631098536),(1827,8486430115490425069607),(1828,97866333896838),(1829,1026919683033759912),(1832,12322780866295170981919),(1833,11437373169657520111647),(1834,106114684543121),(1835,16308953261),(1837,11806425149670160719904),(1843,15906619563),(1845,8855301948225745174700),(1847,67103352950441142543343774),(1849,122056529404061),(1851,8486466160789045043374),(1860,1094498968627724434),(1862,1121502422235340957),(1866,100617126535337),(1869,16712098012),(1870,14765465781),(1871,299615645461932311582263738393),(1874,136902151151776),(1877,1360184397399375886),(1879,16309256405),(1881,16174940336),(1882,8412728729588001734816),(1885,111230326070596805665177648),(1892,108202661326189092844003375),(1894,188030850195478),(1896,136905506840755),(1900,9187577550176570228920),(1903,1121529913046384852),(1908,136355347628144),(1909,15839191221),(1916,279807093454708262015361998880),(1919,1080949679992332315),(1923,85771571175457),(1924,936861984002801742),(1925,206716307021912),(1928,124806516326534),(1930,963870381855465495),(1932,8966081491310451245194),(1936,86871888846983),(1941,1026941673333424296),(1943,1008892638596743264),(1944,8855473062466562695215),(1945,1040455773703315625),(1948,134156727795883),(1952,927808049665204302),(1953,1396214294466838550),(1954,1396209346664513558),(1957,1026919682966642856),(1961,8966144558197707735208),(1963,5387097863744825860129),(1968,97867139350674),(1969,1121530462667980984),(1970,1117005963795832910),(1971,1080969471202172961),(1973,123705729622155),(1978,106394327265865868990152736),(1980,999917878961627271),(1984,16175079639),(1985,86441775126610894857117713),(1987,123708011577489),(1991,648554082684100624),(1992,8302034751047320739985),(1994,123158188507169),(1995,16926990787607296603275286),(1997,1026944424931434711),(2000,11807033199941621514272),(2001,8855301899840790323233),(2002,1121502421430042769),(2003,8486322008206566809616),(2006,12359755408787904864270),(2010,86441110935733452277014553),(2015,15101255855),(2019,195611453197931742172597706777),(2025,8855473083357954695207),(2026,72544035498842526474166311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546039 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c459862111c5 0x22047e387e084bb 0x974174881f1176 0x9941b682db069e) (w 0x1a6c2fa82a30136 0x98c58c801d0b66 0x1524350838f0556 0x153c320835101c2)) (q (w 0x12c19c865905e6 0xd461980f70356 0x2c1c0998029005e 0x6ae2a881390446) (w 0x1fec0118923010d 0xd3c22780d104ba 0xdb41d782db07fa 0x26c2ff82ed04ca))) (q (q (w 0x12c2a486a10546 0x3dc2a7864106a2 0x154400e82af1866 0xce458c80e10d36) (w 0xb8416f828c810f 0x3842a4869b010e 0x153c32083511866 0x4cc01484e5021e)) (q (w 0x6ac12d8139160e 0x90c2a882230cb2 0x90a014c54f0d42 0x1a6a043c54f0d42) (w 0x13ac32c80e104b2 0x3bfa014c2230052 0x33cc0f3808b137a 0x22e58c834f05c6)))) (q (q (q (w 0x24f4290806511ad 0x19658c80d5047e 0x2074068ce1f1045 0x36403a816700ca) (w 0x84c11d825d0116 0x2c6416d8263069e 0x1a6c2fa820506ca 0x5f40c24065803a)) (q (w 0x1aec4b0871308ae 0x250449e879712ee 0x45c1f7408b8cf2 0x22c44288f90fca) (w 0x2ec0ec8023067a 0xd14128803b00ee 0x194567838f0346 0x9945ba836d04ee))) (q (q (w 0xd443508a310136 0x137c278854f0c82 0x194c32d82f309ba 0x74070804b160e) (w 0x3dc2a884d70cb2 0xfe41fb83a3126a 0xce461980870a36 0xd3a011c0290a92)) (q (w 0x2c6416d87191f42 0x2ec14e82df1272 0x2dd41b6803b00ee 0xabc00e809b04ca) (w 0xfe40118c1b049e 0x21c07b851b0746 0x137c26e8659160e 0x15242a8802909ae))))) (q (q (q (q (w 0xd440258c3301c2 0x8e19c854f0c82 0x92014c74b0f4d 0xd44011802900de) (w 0x8e070854f0c82 0x15c2f7841f0815 0x1a844ff40258526 0x1a6c32688268053)) (q (w 0x8e01180e10d32 0x88474a825716ed 0x22fc7b28bc48097 0x15e45c88bb0fa6) (w 0x19640f80931175 0x8a037c56d030d 0xab2011c0e11896 0x95c3d34087815a))) (q (q (w 0x22e4dc83910726 0x15f2056c8990bd5 0x3562bd86a1181a 0x3864b281610f25) (w 0x22ea07bca3b094d 0x48c40e417d9b3a 0x14a462741ab90fe 0x3e8c2ad41e7897e)) (q (w 0x115c44442218aba 0xb440f84223912e 0x33e46ae81aa83e3 0x133c71d84d1099e) (w 0x22e46be88be8477 0xe7a11fc62708ae 0x3aa12ccdc513ba 0x225c5a6886f154a)))) (q (q (q (w 0x97658c889b112a 0x1c0a146ce131875 0x35c42348e2f19e6 0xa4e40f881b089e) (w 0xa8e16482cf1a29 0x5cc1b984c91255 0xaae17f801282e7 0x121c17542c986e2)) (q (w 0x2b7455942cf9ae2 0xb3a16dc5411686 0x2f1c1608ab508ee 0x21415e8da2859f) (w 0xbae5d3801285d3 0x35c43d043058522 0xce601580128653 0x3d82031c69300c5))) (q (q (w 0xc14567433b9b5e 0xc16010820b0726 0x4a19ecac3159d 0xd4618e83230cde) (w 0xd562a485690722 0x84126833d1ea5 0x15a42b2830506aa 0x207219ec0130a92)) (q (w 0x12c3b3801d1c3e 0x13f429e8539054e 0x1f1440682b31046 0xcf42a488130ebe) (w 0x134a159c54d0a82 0x1f1440984fd05fa 0x28421aac80b07ba 0x38ec1aa43598ba6)))))) (q (q (q (q (q (w 0xd6441182b30ece 0x150419e875f0aca 0x152c2a488130c82 0xa52159c54d1af6) (w 0x1ddc1378061004a 0x962a586a10c02 0x93415980619ea6 0x18214ac5490026)) (q (w 0x1860098549049a 0x2b5a126c66115e9 0x2d1c11384a701fa 0x3d842c1826c81fb) (w 0x153434980d50676 0x15a42b385410a96 0x184009804b0aca 0x2d1c07e8e7681ab))) (q (q (w 0x14e42a4804b01aa 0x4a06ac0610026 0xc0c06a40fd8ece 0x211c10040d58026) (w 0x19ec1da8d2b0766 0x13f47858ac1139a 0x72100c7950e3e 0x23f4442807b1796)) (q (w 0x1c7c00382011136 0x1f8403d82028403 0x1b3c100407b8f9e 0x55403742018306) (w 0x744ba825c80df 0x8040a48eff18ea 0x2c64003871f00f6 0x52463a801c82ab)))) (q (q (q (w 0x5544ef818301de 0x1fc06a83dd01fa 0xa54030824d0e9a 0x15242a580130c82) (w 0xcf43af85650ace 0x4a030c5410a9a 0x19a432540d58d06 0x18603085490026)) (q (w 0xf6a07ec6410025 0x2c1400e415593be 0x1dc4378d090f5a 0x80e0108ace8403) (w 0x89e2fc8ba9054d 0x9763eb83491119 0x5fa14ac3230405 0x3cac72542a7849a))) (q (q (w 0xa9c00942b3938e 0x18448489c7054f 0x18434086988647 0x271c330830a867b) (w 0xc8c19e801300c2 0x8065e482008617 0x48c78a81770309 0x5de049800701de)) (q (w 0xc8e1c38e5b0669 0x556291852502a9 0x203442982010309 0x10ec291801e8403) (w 0x1dc6848424867b 0xf2c6bf881c86ab 0x28d40bb8823103e 0xc8c38c871d1226))))) (q (q (q (q (w 0x2d342e589368647 0x14940c443598762 0x1cd44b089c909aa 0xee43e7435b8e76) (w 0x48c1ad843b1626 0x5c6b58b3910de 0x20342a4888b0016 0x20b4448888d0a9a)) (q (w 0xebc1ec854b1112 0xc0c0b6895686b7 0x1b744d2833d10de 0x1fbc3af814f0402) (w 0xebc1ac835b0ec2 0x1a6c35085ff06aa 0x19a415986670cb6 0x22342a6880d0d32))) (q (q (w 0x222c009854b1112 0x226c2a48061138e 0xb7c7c3416d8616 0x180c17081be8403) (w 0x1a6c4e386a100fe 0x1a6433482b30cce 0x80a0dfc0610026 0x1a64334830b03ba)) (q (w 0x46219ec0610026 0x1fb4440814f034e 0x17ca08cc8770f56 0x3cc20d3c3710c9a) (w 0xabc10d838f1e66 0x46409188490dae 0x60208cc0210d42 0x17440d181190796)))) (q (q (q (w 0x33cc0d382650bc6 0xcf46248413003a 0x840038201037e 0x271c2a4854b0d42) (w 0xacc32d869b0616 0x18400986990cd2 0x37c57541198a9a 0x20743bf83450656)) (q (w 0x37e41183cb103e 0x606181833b12ad 0x23f4440821b03d5 0xa7415083830576) (w 0xc8c0bb86dd0dfe 0x37c0498181000e 0x1fc2a685490ebe 0xa04292801e82ef))) (q (q (w 0x23ac42583351102 0x6061da809311b2 0x21242da81231109 0x24c0c082bb12de) (w 0x16ac01c87608303 0x21242d981ab126e 0x69e35082bb12de 0x23f419a81eb1101)) (q (w 0x24c0b38181034e 0x8ec0aa8eba8303 0x113c2be84f10966 0x24e44e4877b0c4e) (w 0xa742d986fd0e02 0x6bc3f082bb12de 0x1a8404981810346 0x1c03f854d0a96))))))) (q (q (q (q (q (q (w 0x16d414941558a92 0xaec0d1821b0f12 0x207c06f880b103a 0x15240aa88230796) (w 0x9cc00e81770bc6 0x5b42fc826504ee 0x153433482b30232 0x17d434c865b0cce)) (q (w 0x18418580130d36 0xc0c0ae8aea81bf 0x178c00e817701be 0x1524132827704e6) (w 0xacc32d85f50616 0x5b400986990cd2 0x18434d85f90232 0xdc4326809a81bf))) (q (q (w 0x18434c854b01be 0x116c04c40618026 0x9601280608133 0x208a030c2bb0c4d) (w 0x1bac366409b9bee 0xc4401f810905ee 0x1b440a28147095e 0x61c58586db01e2)) (q (w 0x1b440a3403f89fa 0x61c01f86db0036 0xd3427e8117188a 0x37e0dd87e4807f) (w 0xf1c6cf8c53188d 0x3c630985830046 0x1f3a084c5431d5d 0x4663e187d90386)))) (q (q (q (w 0x18b20aac1bb0ff1 0x3b241328aa10afe 0x1aec55582a1053e 0x57610d873b0e6a) (w 0x9c4759874d05cd 0x10e41ff8897089e 0xa5c0ae843b022a 0x34a20aec3b5017e)) (q (w 0x5743d6416d8c26 0x31e42ff8bac82bb 0x116c38185b51136 0x21bc44b8aa10436) (w 0x224c03b8169171e 0x27e4018816d112a 0x1eb4057801d0016 0x13b4058802b013a))) (q (q (w 0x15446048033005e 0x25b40af8eb282ef 0x60656b886e82bf 0x740bb888b02ba) (w 0x1dc057809d13f2 0x5b444a802f0016 0x1f3a0aec0310066 0x2034012888f0596)) (q (w 0x5de445888d02ba 0x1ab437a800103d9 0xc3412282790d56 0x1bfc1998331053e) (w 0x62436d86dd0d6a 0x6241868a268003 0x1c0435a89df0662 0x86c15083ef0dfa))))) (q (q (q (q (w 0x69c39e8000834f 0x5a443781230436 0x221c448864100ee 0x5744068017105a) (w 0x5b444a888b111a 0x369c00e80310066 0x8c6d3400182ee 0x1cf40c441778002)) (q (w 0xcc438889df034e 0x221c10d8a63022e 0x740c087cf111a 0x5c320807702ee) (w 0x143c0ae880d112a 0x4011802f09da 0x606018803302da 0x69e0af8b19069d))) (q (q (w 0x57405d8c090196 0x4011802b02ee 0xc4019816d0302 0x5d406781a68197) (w 0x1fbc7ca8e9b0196 0x22344068149029e 0x2ec0c080231812 0x4015817702ba)) (q (w 0xc4019816d02d2 0x1bfc755815e8177 0x61459286dd0446 0x30240ae880d00ee) (w 0x8c01784ed09e2 0x40158181111e 0x22540b4886f0436 0x74018803302da)))) (q (q (q (w 0x6047ca80bb02ee 0x306c44b40bb82ba 0x224c22784651832 0xa7c13c81ec8197) (w 0x1d6c37c86bb0542 0x2c942b0815302a2 0x5a4437821b0196 0x2ec05087ad12fa)) (q (w 0x6044478177003a 0x401184ed09e2 0x20b44438077111a 0x203444a802f002e) (w 0xc4019816d02ba 0x5e4bf8c608003 0x182c2fc8c0b05f1 0xc60118012805f))) (q (q (w 0x320c3d380471b25 0x3b62019c6610cde 0x2ee33089ed1572 0x32e63b8d9f075d) (w 0x840d1812b1f29 0x842a5806a819f 0x53e0c8801280d7 0x13da035c01d00d6)) (q (w 0x20bc03580b38166 0xfdc4cd406b8042 0x25f20a8c5d50bb2 0x4ae01081a30256) (w 0x54e3de8081103d 0x1e943d082cb0f6d 0x4a0aec7b30f6a 0x8c41e8815f82da)))))) (q (q (q (q (q (w 0x5de72b801282eb 0x7ec0f98357001a 0xd5c72b8e008303 0x60400981fb1c26) (w 0x3420c2c3a70303 0x2a7c04a815d10aa 0x7413285e30c72 0x255c0878b531296)) (q (w 0xc0c74486a106d6 0x61455d8a430016 0x111204ace130042 0x17a45a3863901ee) (w 0x25459a84910bc6 0x3fc55d8e891486 0x840b48e130606 0x2cc0ba81850d42))) (q (q (w 0x53c2a9854b0256 0x256004800b00d6 0x28ac23885e11c49 0x290c74485d90baa) (w 0xc0c04a8abb04be 0x61400981691c26 0x1a842a580b302ea 0x2560058021029e)) (q (w 0x28422285e916a5 0x2f5447140a181fe 0xb2c46c40b391ce 0x25d403d881f1196) (w 0x2cc2b0875b0e42 0x2842278479008a 0xd1474480cf1296 0x384c18185530a96)))) (q (q (q (w 0x2c03580210322 0x4c00e80950012 0x8ac6fc406b82ea 0x4a035c09500d6) (w 0x604035407b9c26 0x1654595801280d7 0x2cea035c06b0b1e 0x28603580958a9e)) (q (w 0x2ce38f844f177d 0xd4c27e892f12e9 0x3a240808aea819f 0xdc2068c303160e) (w 0xc0c07c826d04e6 0x3de01180d10b06 0x3e646e82cb1045 0x3fe46788e70fca))) (q (q (w 0x3c440c880f715d5 0x644181802301a2 0x176a050c0130142 0x25d207bc3fb04c2) (w 0x8c35141018a0a 0x33240e380148257 0x5e20bac127025a 0x33c2038c1cf00e2)) (q (w 0x15446a44179839e 0x1f6435388e68303 0x76c167418590f2 0x6ae75285d0834f) (w 0x15e20dfc5fd1335 0x13e426941c38eca 0x5346af41cf876a 0x8413980271216))))) (q (q (q (q (w 0x7ae1a68330829b 0x2c8209dc4fd0275 0x2584037420184e6 0x51c062856080df) (w 0x8ae0eb814c818b 0x672118c6131a4d 0x1f745b6405580aa 0x4a11dc5090a1a)) (q (w 0x1a408a421f843e 0xf3c3e9845b010a 0xaec3ed87c70762 0x1f842a484ed0f9e) (w 0x3efc3e5823b1f02 0x5843e4815b0f86 0x8ec10f40699992 0x4547bc87c8822b))) (q (q (w 0x8ec2a480690342 0x331c3e440699992 0x1a43d081d50dc6 0x1ad47a140698a92) (w 0x45614f86fd06f2 0x15da034cab700d1 0x6860d1875f0a82 0x87e0098bf50055)) (q (w 0x6445fb84a11cdd 0x15d403487dd08d2 0x64611d8549043e 0x43c5fb82f50651) (w 0x1f843ee84e91cde 0x1a43e287cf1f02 0x6443e985490aea 0x8ec10f8e9b1632)))) (q (q (q (w 0x17fc1f587de8323 0x1a6c10885b30b6a 0x1e841628699180a 0x2c640c884a11ae2) (w 0x1a40d087cf0fba 0x3e043f08575089e 0x87c74d87e50a92 0x177c34d40698476)) (q (w 0x87c03486a316a6 0x1c0a034c0130a92 0x16d4041845b057a 0x1f7c3e987cb0436) (w 0x15245ce8bf51b4e 0x1f8403480210f9a 0x3ad20c8c7e51f02 0x15243ee81df1f22))) (q (q (w 0xf120d0c0690476 0x15ec1828acf1abe 0x6443e281d70aee 0x15243ee81a10f42) (w 0x1a40108f810476 0xc1452085348323 0x25aa0d0c1ab1586 0x8434d8e9b1212)) (q (w 0x19940fe83748357 0x4dc2c081331e42 0x840158ba7049a 0x75c0d589b70026) (w 0x1f7435181a103ba 0x644034823b0a92 0x279c56f85188057 0x56c0cc41378bf2)))))))) (q (q (q (q (q (q (q (w 0x360434980ac8323 0x3ce40b682ff02e6 0x1a840098bbb1696 0x240d185530aa2) (w 0x364401b8035032a 0x6441c087d90232 0x68c6e88119013a 0xde1c087d91b22)) (q (w 0xdc08c87610025 0x6043e440378702 0x39ca056c1590dc6 0x4643ec8d910346) (w 0x4a01bc0370702 0x12b4720411997ce 0x25c0b1819c82db 0x1cb466386e30f92))) (q (q (w 0x14d20c8c7d90346 0x382416682c70e4e 0x28ec0708778832b 0x22640c6818f19a2) (w 0x29bc1158027029a 0x1a6463a816b0c2e 0x2fd45fc849281c3 0x21c15285a7088a)) (q (w 0x21e2c282730c2e 0x369c0a6c0250aa9 0x190a0b1cc7502c6 0x7dc1178965031a) (w 0x16142f0808702c6 0x5ac1b88c9501c2 0x1a642ff8c7504e6 0x357c16981950d2e)))) (q (q (q (w 0x80416a82cd0a6a 0x18d2043c2cd0a6a 0x21c1c7802104e6 0x9a40d44087832a) (w 0x21e0108195010e 0x386010826f0351 0x2644144866117e1 0x85c5f841638042)) (q (w 0x814010869b1d36 0x5ac38a86b8831b 0xdc418281df031a 0x384043816306ea) (w 0xc120c7c02106d2 0x17c20c7c18f03ae 0x199c32685470836 0xa440c6869702d6))) (q (q (w 0x21c1c78cdb05b2 0xdc41ba8305031e 0x2d8a0b1c0e102c6 0x3840b183670cc2) (w 0x386010820b040a 0x12ac5f385e30065 0x122c07089eb174e 0x2b220b1c0130067)) (q (w 0x292c587416b8042 0xc243dd418d9092 0x2043d087c11f4e 0x86c5bf415382a6) (w 0x54c512818d1a16 0x208c18a881c831b 0x63e3e2880b103e 0x86c35a83451ca5))))) (q (q (q (q (w 0xabc79886db071e 0x63c0a9818d030e 0x196c08d41538042 0x28d433a86250237) (w 0xaf436d86dd125a 0x220443f81870b6a 0x317457c88850f56 0x741ee818f02a6)) (q (w 0x1c0b581a303ae 0x6360108163010e 0x1b6c13286b51e89 0x65610d81870dae) (w 0x6340ccc025171d 0x32d47338b34831b 0x6340ef8391159e 0x6360b18021004a))) (q (q (w 0x841c88351159d 0x391c18441a982c6 0x21cc45c88bf0fa6 0x16d40c241ab9176) (w 0x239c67688e111c6 0x8061658876830b 0x1494523833310ed 0x1c4c4e7818309a2)) (q (w 0x15743ad875112c2 0x2372108c18f030a 0x1c2c290878f0cf2 0xe3c1a2873f068e) (w 0x840c7815305be 0x54c10087cc82a7 0x84429586990cb6 0x6a40d1894b05e6)))) (q (q (q (w 0x61407080d50a6a 0x740c783dd031a 0x840038163010e 0x3fc0e588d882a7) (w 0x147434c865b008a 0x24b43a8855d0a56 0x60c57f86db1226 0x63c0a983730292)) (q (w 0x6a40d1894b07ba 0x634043801d030a 0x3fe010800702c6 0x3fc0a9c5531675) (w 0x1f8408f88808397 0x1e8420787de8423 0x103c3d542178fca 0x85c08f888510fe))) (q (q (w 0x46c11f421f8422 0x21fc47c8f3114ce 0x2c740be83b5042e 0x1d4c51a892d043e) (w 0x6ac04485610eaa 0x61407f81d30396 0x252c0108007003a 0x6340b181a90346)) (q (w 0x17043e940ff810e 0x1d445058bef0237 0x74c3d081a30ac2 0x3fc00e87df07ba) (w 0x6340b1894b0352 0x6ae0438021000e 0x1e840d584590235 0x841ee81d301fe)))))) (q (q (q (q (q (w 0x36dc57e41ab8352 0x6ac08f80130d06 0x8400380ff13d6 0x6ac54c88788357) (w 0x6ae0c68021000e 0x99435e824712cd 0x13404083750d52 0x205c7cb81950292)) (q (w 0x6c1da88b30b82 0x134c26880e707be 0x1b4c3a28145028e 0xcc438787110dfe) (w 0x228c43c87d9069a 0x239c67688e11082 0x6a407f801d0346 0x1c0c681631296))) (q (q (w 0x6e0d580870042 0x1a9c2d9844702b9 0x63407f801d0436 0x39e0438021000e) (w 0xe3c12f85bf0a69 0x1eea0aec2e5088e 0x3840ae87c101ce 0x1572073c0ff02c6)) (q (w 0x1c44705899f0a66 0x1fcc2dc83311f2e 0x764353834d011a 0x227441a88b5032a) (w 0x391c3d888b9117e 0x740d180e71022 0x6340b1894b0352 0x6ac0438021000e)))) (q (q (q (w 0x31414f408d8036 0x1c4437f86d3133e 0x21b41a683310e1e 0x1582062c21b032a) (w 0x1b4c4cf81470182 0x21b41a683310e22 0x30610d80c50102 0x23e4040803f142d)) (q (w 0x78c0b380c1103a 0x68c070808d017e 0x252c0d480ff003a 0x84003818d02c6) (w 0xfe00d81ab010e 0x23647c834d0505 0x3ed4198834d10d9 0x134c3a389610e26))) (q (q (w 0xfc046821b076a 0x3fc00e81a301c2 0x6340b1894b0352 0x6ac0438021000e) (w 0x2fbc376403f8036 0x1d0c38989a50662 0x86c1da84d30e8e 0xd342e088be8183)) (q (w 0x19e42958a82818b 0x1e3c2e088bf0aba 0xcc4388870b133e 0x68c10d80c1018a) (w 0x58c4a580ff003a 0x21c0108007031a 0xfc0e9801b0356 0x3fc0d1808d0352))))) (q (q (q (q (w 0x6340b1894b0352 0x30408d403f8036 0x1f7c00d81ab03a6 0x6a407f801d007e) (w 0x1c0c681631296 0x1e82046c0870042 0x24c04087d302ba 0x1f7c04687c5032a)) (q (w 0x740d180e1007e 0x6ac04381a901fe 0x206100880a807f 0x8400d80070f9a) (w 0x116458e4087807e 0x1704439408d876a 0x21c0e987ab011a 0x6ac00d803f10fe))) (q (q (w 0x252c0d481a301fe 0x840b18007031a 0xfe11680128037 0x8b2043c0251739) (w 0x3ccc1c7824f04b6 0x1a0c29a8b9d0b06 0x6e00d80e10026 0x3061ee81170055)) (q (w 0x3162a58475037d 0x4a070c0250d45 0xbcc5c040e79332 0xb9464840ff8eda) (w 0x57625585c68237 0xab20b1c45b05d1 0x17147a94167955a 0x160c01187231a02)))) (q (q (q (w 0x6a61278156831b 0x1a5c30483630175 0xcc2c78dfd0d32 0xdc3e740238046) (w 0x2ee0e387c88067 0x1e9207ac28f01e9 0x6cc3e241ab9f1e 0x10da0d5c1ab038a)) (q (w 0x281c00941bf876e 0x3a408f87d2838b 0x72e334801281d3 0x4a0e9c6550025) (w 0x160c00941e38cae 0x85e4bf80128403 0x4a10fc64d0025 0x1984009422b8ca2))) (q (q (w 0x8be3338012845b 0x4a11dc4a10025 0x193c0094245894a 0x97e1838012848f) (w 0x4a130cbad0025 0x30cc009426995ae 0x9c649b801284db 0x4a13ccbe50025)) (q (w 0x31c40094281985e 0x19e03380128507 0x4a144cc8f0025 0x1e340094291990e) (w 0xa9631880128527 0x4a156cbdd0025 0x3a6c00942b3965e 0xb164f68012857b))))))) (q (q (q (q (q (q (w 0x4a163c4ab0025 0x3c6400942cd98ca 0xb4e79c8012859f 0x4a172cb0d0025) (w 0x47400942e79876 0x17e02f8012823b 0x4a174cad50025 0x218400942f59da2)) (q (w 0x11e023801285ef 0x4a17ccf530025 0x284400942ff9dbe 0xc1639180128607) (w 0x4a183caeb0025 0x6dc00942338466 0x5ee0bd8012836f 0x4a0b4c1690025))) (q (q (w 0x89c009417f82fe 0xc266258012844f 0x4a126c24d0025 0xa3400941398272) (w 0x12e0258012851b 0x4a095c12b0025 0x3c400941098212 0x32e065801281e3)) (q (w 0x4a000c0010025 0x3440094017802e 0x8c6118801281a3 0x4a185cc4d0025) (w 0x634009415d82ba 0x4e0118012831b 0x1a8a011c27f12cd 0xfe401d427f8aa2)))) (q (q (q (w 0xee4ca851b09b2 0x8e213fc61704fd 0x185c00480a904ea 0x6264eb81888153) (w 0x117a13ac1c9006d 0x115c599430d8dc6 0x1fb40de8878862b 0xc8e43e8bb7136e)) (q (w 0x202c437875d0fd9 0x21f40d881c9037a 0x8f47cd801a8653 0x69443787ab1016) (w 0x15043f681bb0372 0x1f34191832910f2 0x2ad400d423d90fa 0x21e40128b511612))) (q (q (w 0x6940de886f1016 0x8f443e87ed0376 0x3a746dd41a58f9a 0x39ca191cddd1caa) (w 0x21bc0e48879004a 0x1f3411e81a30646 0xb6c34c4323834a 0x6c443c8025178e)) (q (w 0x1f340d283231016 0x69611e81a310fa 0xb6e0d28dbd0f55 0xc3c34c86810529) (w 0x1f340e38879004a 0x6943d5823d0346 0x21ba11ec2db1bba 0x6943d5823d18b6))))) (q (q (q (q (w 0x1fb40dc87cc847b 0x6960d287ab047a 0x8f60ee8dbf061d 0x31ac29f846f0581) (w 0x2b3a11ec1dd047a 0x37c40141dd83ba 0x72401940df9136 0x18b410f8370852b)) (q (w 0x8141058afd1e96 0x8363028697041a 0x5960b2872d102d 0xb6e0188b3b0671) (w 0xc3e0048ccd1975 0xe4412b83210021 0x1b8c41740118726 0x5662a8818102b2))) (q (q (w 0x552093c1271955 0x375444741558392 0x642190c03302aa 0x348c09f41918aa2) (w 0x16c02e82cc827f 0x226a02ec001105e 0x43c1bc8aa705ea 0x1cbc08a85510b6a)) (q (w 0x22540b1821b1116 0x2a8409f886f00ba 0x348c04b805b0f5a 0x215c2168001105e) (w 0x1dc30f8d1b13f2 0x1762a9880a8003 0x7a208ac5510dc5 0x16d44a640d981b2)))) (q (q (q (w 0x28a09fc21b076a 0x28405e40a3821e 0x2f630a8bcf012a 0x69a055c0ab02f1) (w 0x27ac1d7417993d6 0xb364f589b6834f 0x2ae217ac9eb1569 0x27ac006432393d6)) (q (w 0xca64f58bbc801b 0x306a195c9eb085d 0x27ac18b433593d6 0xcee4f58a08862f) (w 0x1e9a19ec9eb0779 0x27ac6b8434793d6 0xd564f58d9486a3 0x304a1acc9eb18f1))) (q (q (w 0x27ac6a6435b93d6 0xd9e4f58dfe86bf 0xa1a1b4c9eb1c29 0x27ac721428793d6) (w 0xdbe4f5859e86db 0xbe21bcc9eb1f35 0x27ac31742f993d6 0xdf64f58b5086f7)) (q (w 0xb021bfc9eb1351 0x27ac2e842c193d6 0xe0e4f58e008703 0xa9a0bfc9eb02fd) (w 0x27ac0f342a793d6 0x22e4f5808a83cf 0x44a065c9eb0195 0x27ac0d0411393d6)))))) (q (q (q (q (q (w 0x6364f5818c8343 0x8f21c4c9eb15f9 0x27ac187423d93d6 0x464f58010861f) (w 0x10e20f5c11f03d5 0xda40f941bf837e 0x3b321c6c20b06ae 0x27621cfc89f0246)) (q (w 0x47c3e843a1817a 0xea644f8ecd074f 0x227c45082cb0fa1 0x284c21a43ab8a9e) (w 0xe5c04184591f06 0xb5c70440838732 0xeac44e80830f5e 0x1f42041c8a30fa2))) (q (q (w 0x21640498e511f5a 0x228c1d5889d0106 0x20e0128399072e 0xe2c16bc2af0711) (w 0x20c5ec43898696 0x20c0a9880e8107 0x2e340d4803e82a7 0x2f64182818d06de)) (q (w 0x20c407860d02a6 0x203c0e682011a02 0x1dc4b240838106 0xe6c1cb801f02a7) (w 0x228c16a80c4831b 0x1ebc0d981b5110e 0x6340d18965014e 0x1d1c3898e530426)))) (q (q (q (w 0x170440781231d9a 0x54a062c89f0c16 0xcc421d81538426 0x1d1c3a18713134a) (w 0x6a61cc83971d9a 0x254c21d81530b41 0xe641cb8743134a 0xe9c0d44153873a)) (q (w 0x31644f80c5113a 0x3120d4c0311a41 0xcb2062c60b0256 0x16843b687131492) (w 0x216410d8397073a 0x6ce04188a7018a 0x6cc13282d70535 0x86c2d0876d0d76))) (q (q (w 0xe741cb80c510b2 0x227a062c083114e 0x203c4c1801f0562 0x279403b80a70482) (w 0xe6c1cb82a90532 0x7e1398083064a 0xb5444383490fa1 0x18f200fc01f0367)) (q (w 0x736062860b0366 0x20c19281b30531 0x6a476641b384e6 0x1cd455585a1064e) (w 0x6cc0e6844f0866 0xe741cc839702a6 0x54e04188a7018a 0x221a0d4c0310751))))) (q (q (q (q (w 0x1ebc3e883490236 0x10ec7288085101e 0x1dac39c83450732 0xe7442c821b0b42) (w 0x46e04188a7072e 0x154c01883dd1d99 0x1d1408d889d171e 0x216410d85a10ed6)) (q (w 0x229c192839d072e 0x2272041c0c50106 0x3140418153003e 0xe741cb8a68803f) (w 0x31652489868107 0x39441cf83a11139 0x273c5058399072e 0x46e4878083114e))) (q (q (w 0x1dac3a281a90d45 0x229a0a9c8590106 0x3120a9c153058e 0x1aec389896704ca) (w 0xe5c10d8b970eda 0x7c45482bb073a 0xc6465786248353 0x85401f86ab0b66)) (q (w 0x22a441888a50426 0x94c06e41b3803e 0x1ebc01f821d049e 0x189422780c30b66) (w 0x1c3c03b8a350c4e 0xaec19280c5053e 0x68c100801f1152 0x6a445381c50bea)))) (q (q (q (w 0xadc00c40c590b2 0x24e435a877b065a 0x1bd40d980c50dfa 0x9ec0e281ed0bea) (w 0xc41888a504ca 0x7c45482bb000a 0x21640d488a70696 0x1609e87d08007)) (q (w 0xbcc0e9865b0cf2 0x24b41008331065a 0xca445140198d6a 0x19ec2fa85590cb6) (w 0x16cc31286290cee 0x64109803f188e 0x1bf449c892d0ef6 0x316100801f1152))) (q (q (w 0x74c1798005065d 0x1ad433b867b0cb6 0x1eba002c201125a 0x18a422780c301ba) (w 0x3dc12d80050efa 0x1dc01f8dd70b66 0x31414d829d0426 0x7c45482bb0006)) (q (w 0x6a445382010696 0xe0d18859115a 0x84c01f85b30009 0xc1c2871b0032) (w 0xd2c00f88a90576 0x216445681a9114e 0x9dc17788988007 0xa04081869f101e))))))))) (q (q (q (q (q (q (q (q (w 0xb940e9811b038a 0x196c27885f5089e 0x19dc33d86250c52 0x804456801f1152) (w 0x84c02786de800b 0x28d400285b3007e 0x1c7449c870b125a 0xc1c587190e36)) (q (w 0x22b41a581a9114e 0x22a444382bb02a6 0xe07e8859003e 0x1f443f881bb1795) (w 0x1dc40788a318fa 0x1ce414f8e51120e 0x1db43b587210d76 0x229c44e821b0106))) (q (q (w 0xe641cb86130c2a 0x22a442c88870576 0x15e2001c003003e 0x1ebc0ef837d06f2) (w 0x10cc04288a3089e 0x3944407843b120e 0x229a002c399072e 0x1cd455580830c26)) (q (w 0x7c45486a1000a 0x1430a889c800b 0x4ac00d40058036 0xc42c80050033) (w 0x22b2002c2b10007 0x18a403c83030b6a 0x113c0698ba10ef6 0xe42d08c7f121e)))) (q (q (q (w 0xabc10980351a2e 0xaa44b280f30472 0xc941ce839704e6 0x187400f88a9114e) (w 0xe62a98003016a 0x1eba027ca030005 0x6344b281b5014e 0x84c027854b1146)) (q (w 0xe7c3a189530b42 0x1444f8039101e 0x229c001839d072e 0x3b34051880e800b) (w 0xa01cc003073e 0x1eba027c0311b4e 0x10cc451845b0072 0xe5c39c8745120e))) (q (q (w 0x227400f88a90732 0x5a01cc04f000a 0x2a4057871702c2 0x1cd44e4839f101e) (w 0xe644b280770876 0x1444e8003064a 0x1dac2d08213009e 0x229c1cb839d0072)) (q (w 0x5e0188b9c800b 0x2a5c12583831bad 0x186c13982c70566 0xc00f80398402) (w 0xcd41814003800a 0x52c57d8956800b 0x3442aa8eeb1bfa 0x17e401681770d46))))) (q (q (q (q (w 0xc43880a10c16 0xc45c7401f8332 0x35a00fc01f009f 0xe5c451845704ea) (w 0x21c401088870732 0x1f4400f88a90006 0x21c4350814e803f 0x20e09580798006)) (q (w 0x227c03c80e1003d 0x28444e401f8106 0xe0018871003e 0x369a00fcacb0249) (w 0x6c44740798062 0xe340fd836c8107 0x2a62a481788147 0x1552057c1fb0019))) (q (q (w 0xbec06840b58062 0x1a8a061c0a1016a 0x4c41a18225036e 0x28405a80c3018b) (w 0x7d4051807b005a 0x312061c02104de 0x28c03d802d0062 0x38203dc02104de)) (q (w 0x30c03d80d10bce 0xd244e2407b83ea 0xda40fa40a3835e 0xd02061c27704de) (w 0x218c13b80c3013e 0x178c13681a6818b 0x8dc03d40d38bfe 0xc417d813880f7)))) (q (q (q (w 0x68c184838081af 0xce405186d7112e 0x1f8413288bb00ca 0x3f4c05e80a3903e) (w 0x43c098812d1102 0x7d40788273003a 0xcf205ec27701ae 0x28c36b861500ee)) (q (w 0x99440f81170362 0x13b417a88e30fc2 0x7d41e48031017a 0x3f4c44083a301ae) (w 0x9dc0788273003a 0x1854058833c8147 0x1c040e38bbe81c3 0x27415087bd0112))) (q (q (w 0x7a203bc8e300ee 0x1d4127838f0412 0x67c1788a45046a 0x28c07080770076) (w 0x7413782651fa6 0x1f8407883a504e6 0x13b41ac82f509e2 0x7d41e480bd09de)) (q (w 0xe8c06b803104ee 0x67c03a80d88077 0x1ec0b48e6b1776 0xec01080c5005a) (w 0x16f427682f507f2 0x35c0fa83c9017a 0x9dc01883a301e2 0x1a6a01dc26f04e6)))))) (q (q (q (q (q (w 0x25401d80d30672 0x9e40618ca68077 0xd740f9833f13fa 0x814103802d015e) (w 0x1d407d881480eb 0x12c44688b1003a 0x12e01080a1005a 0x134c3a3806f0fad)) (q (w 0x1be27888c1076a 0xccc729804d01d9 0x25843898b910586 0x954152404d8006) (w 0x172401f407584a2 0x2054060806e80ef 0x1be43b854d00fe 0x7443b8a4719a9))) (q (q (w 0x21dc3eb811f0e6e 0xa941b0835d111a 0xc4460807500ee 0x47c07f81e280f7) (w 0x291c3eb84b90b3a 0xc4460801d0a2e 0x4642bf887711ae 0x235c30f806f0cfa)) (q (w 0x16cc01880770096 0x1ec12d80290ba6 0x81410382a700ea 0x267c5e0863c8053) (w 0xcc44e08711055e 0x21dc523825d023e 0x1f5c27d888d0d42 0xd741498ab08097)))) (q (q (q (w 0x173c01888c10096 0x1a8401488d9050a 0x10fc0ab404b90be 0x9c41278b9b0966) (w 0xc4350803f0402 0x12c468406f8b9e 0xa446c806f004a 0x18e421180048097)) (q (w 0x173c02582d103e2 0x16350802911b2 0x6bc468854d1029 0xa644687d7197a) (w 0x2ee40e3854d11a1 0xd841ca82df0f6a 0x140d187d70052 0x68c1b08390800b))) (q (q (w 0x1eb40d6880c8053 0xbda025c1ab0f9e 0x37404e8097032e 0xfc40d18bb10092) (w 0x3e540188517128e 0xa9c2608029004a 0xa92014c205040e 0xa6014825704b6)) (q (w 0xe3a024c6a10509 0x126024836102ba 0x1be018828305fd 0x1d612684bf0579) (w 0x154c4a98ec91e11 0xb2c198881f0e1e 0x23d47e988810422 0x39a03bc7e111c6))))) (q (q (q (q (w 0x1344197849505e6 0x3a203dc9cf0e16 0x47c2a987df1d92 0xc4003807b07ba) (w 0x174439407f921e 0x21e43e68b870596 0x1c6438e8a3500fe 0x1c17585f512ea)) (q (w 0x88c2b0405d8062 0x1ec40687510aa6 0x1f3c552886f0596 0x15fc03b805d111e) (w 0x7202ec031000e 0xd141ae805d0e6e 0x145c1f883f7054a 0xcd4065804700ea))) (q (q (w 0x9342788bb100de 0x9401480050062 0x148c18a40058092 0x52c167402984b2) (w 0x11e13c8031005a 0x2e52024c2fd0275 0x176001852f0a5a 0xbe407984410485)) (q (w 0xc143508027018e 0x2c2417a40278062 0xfc52c81d280df 0xcc417982130402) (w 0x1d635a892d065e 0x9bc1b682890ee1 0x32c20e815f0452 0x21c30982010e52)))) (q (q (q (w 0x3a7203bc03107a6 0x38c19f81e30976 0xbc624407b8396 0x1fe1c680ae805f) (w 0x25e5c8814918e9 0x27a04ec36706e1 0x5dc04e409f823a 0x9a456382250076)) (q (w 0x27c00b802d0122 0x24601d8370802f 0xc3a04ec3d302bd 0x71410085ff04da) (w 0x1f8204fc6130072 0x2a9a051c065016e 0x62434c810f048e 0x207c03283750292))) (q (q (w 0x3f4c17988810062 0x185c00e8ab7002e 0x5c0fb809f0256 0x24412f83390076) (w 0x3dd4471409f812a 0x2a7c37181d51246 0x5c440803101b6 0x1b8415a40af91fa)) (q (w 0x21a4388899f015e 0x747e9803b1696 0x2be47e801704fe 0x91c11781d71329) (w 0x2bc44b86990116 0xce40188cad057a 0x25404882ab05e6 0x1f82057c09f0012))))))) (q (q (q (q (q (q (w 0x740d18fd30c56 0x207c4408da70116 0x2204051801c8117 0x207c04882f3002e) (w 0x8ac60481668147 0x2600486171a9e 0x23f404580a3112d 0xce445d8017057a)) (q (w 0x24404f80090556 0x2bc018803b012a 0x1dc01a809c8013 0x2604f8009002f) (w 0xd63ff81bb0fc1 0x157201dc9210cf1 0x238c03e8977153a 0x1f610d81ea80ef))) (q (q (w 0x15e2045c17b0d45 0x24601282c10a7a 0x157418983e300b9 0x24b43a886790cf6) (w 0x2d0459b86db1226 0xc24e409d8306 0x28e001858a813f 0xa42001c00300a1)) (q (w 0x9456e405182c2 0x2de012833a815f 0x8f205ec02506fd 0x82c07a40c18a92) (w 0x10e27d80428187 0xb4a062c19102c9 0x3c02a40c78062 0xae4042829c801f)))) (q (q (q (w 0x2eec089837480ab 0x18040bf40cb82b6 0x377412b8e8d05d6 0x2ee05d801481a7) (w 0x35e3f0817d0275 0x68c19c83090405 0x377474e820281b3 0x540ba8a6a81b7)) (q (w 0x25604a80d8802b 0xe444c18df51b55 0x155c0d180d98e5a 0x5206ec0950362) (w 0xc40e081810156 0x83c0ce40158346 0x37400a80a5022a 0x6f40e381a30062))) (q (q (w 0x10447528774802b 0x2d2a052c1a31f4a 0x2947468df506da 0x2960d180951f4a) (w 0xc40cf8cf102e9 0x64c27440dd8346 0x30c263823b0a16 0xc413e8c1d051e)) (q (w 0x359a061c1811d1a 0x37419c80c301a6 0x25405281c1002a 0x25406c81a3038e) (w 0x562ab81a30362 0x260c0b681a31d49 0x37d42ab80150e5a 0x25639685571306))))) (q (q (q (q (w 0x2cec16e83390611 0x25604a80210062 0x2962ab80c50381 0x3de405d8059001d) (w 0xc405680dd0302 0x2540528e8d0346 0x2c405d4059802a 0xd7c1c840ab8156)) (q (w 0x4340b880710176 0x3a3402c850b0656 0x60406e80ab0672 0x68c01880a5015a) (w 0xce406d8015012a 0x60405680dd0156 0xc400a8095014a 0xac3ec40158346))) (q (q (w 0x604018830c80b3 0x6746ab812680e3 0x68c018815b0336 0x2b4c4214095802a) (w 0x4540188cc71a76 0x2543fc81b90f6e 0x25600a80590346 0x29608a8cc71c91)) (q (w 0xe4416f831d068d 0x68c20880a51caa 0x542052c0951ed6 0x79c1ad82e1136a) (w 0xc5c0e1850d0a1e 0xc423a899b0c1e 0x1ef40dc87fe8157 0x19cc0d1816a815b)))) (q (q (q (w 0xc5a058c0a5052e 0x25405880ab0672 0x6e43e040ab8346 0x143c0d040b19006) (w 0x29400a80590162 0x2ae05581a3012a 0x2e402d8d5b001d 0x56c12480c10722)) (q (w 0x68c01880ab18fa 0x3e0528297012a 0x3e007827f0039 0x5ba02dc1a30725) (w 0x210a008c06d0022 0x1e7c797801116e6 0xcc2008c2d905be 0x238467689670e1a))) (q (q (w 0x441648265002e 0x8475288e7069a 0x1e7c40b8117055e 0xb7c02c801d0152) (w 0x6940d1805b05b2 0x1e400780150042 0xc42868f908023 0xc40378576802b)) (q (w 0x59400a81a3059a 0xce2008c00f0022 0x444c1865d0182 0xc240ee4015801e) (w 0x15dc287802100b3 0x4432e8983002a 0x3e0d18031001e 0xc5c37080010159)))))) (q (q (q (q (q (w 0x251c19c815b0056 0x454535819f0336 0x2c00781a30062 0x2a40254011825a) (w 0x4400780158ebe 0x46008800f1f2a 0x5600780151f29 0x69a015c00f0641)) (q (w 0xbd202dc03115ee 0x444b406d88fa 0x68c0188d588003 0x3d5c417406f802a) (w 0x3c0d18015198e 0x2a437040798022 0x68c00a8cc7105e 0x1bc03c8011001e))) (q (q (w 0x562015c02b0023 0xcc4a380710392 0x3c00a80110056 0x267c2fb400f8346) (w 0x8b44a54011889e 0x7f406640158062 0x12ec156402b86ae 0x1a5c0158013149e)) (q (w 0x1a64009c2330062 0x54278868915ea 0x5601280311296 0x126c3a0852b0601) (w 0x2f5c008871e8057 0x4635085f90712 0x2d2019c07b06d5 0x147c599406f8142)))) (q (q (q (w 0xca038c44f013e 0x2bec023830712ae 0x34401680210296 0x11e03780338062) (w 0x17e45eb847106f5 0x328a037c3530d42 0x80401740798402 0x1e6350807880f7)) (q (w 0x2b0418d83e500b9 0x5140a3855d1e16 0x273c36a87510f1e 0x47c0a18b1d0e8e) (w 0x29c15182a880bb 0x2560c782e3003a 0x13345ea80970039 0x11404a82cb11b2))) (q (q (w 0x50c06a83b100f2 0x3e404082fd00de 0x3f400a80b507ba 0x11c62f8031000e) (w 0x7408088fc808b 0x1be45f8027005e 0x23f4774830b050d 0x2c7c01487c1089e)) (q (w 0x80447c83b5011a 0x221445f811f00de 0x1be018800711ba 0xbc00e81011101) (w 0x2f5a013c873004e 0x3a7c44085f900e2 0x15fc100887f076a 0x20a443d8873004e))))) (q (q (q (q (w 0x9e01880070d42 0x1c8406385870039 0x1d6c2c6865b0006 0x1e4578831f01ae) (w 0x2dac00883b10a3a 0x9c08f82fd00ba 0x5401880070d42 0xec403c88d68007)) (q (w 0x47c17e8143039e 0x1bc00188b110ee 0x3f400a80450aa6 0x11c62f8031000e) (w 0x4600d880c8007 0xb2c013c01b1119 0xc402380070022 0x6c44d40118006))) (q (q (w 0x1be00d886e808b 0xec403c801b1699 0x1bc08f834d00ba 0x154c0138031000e) (w 0xc02280fd0022 0xe0188015008e 0x3e5c36d859910a1 0x22cc2a988171722)) (q (w 0x149403c88e1076a 0xbf409d84d10762 0x21e408f834d11a2 0x3f400a800311ce) (w 0xe0188047000e 0x253c40180cb1135 0xc0e481bd0346 0x9e00d8f948023)))) (q (q (q (w 0x3d9c4468baf0441 0x1d4c39a801b0762 0x80403a8079005e 0xd3401385530392) (w 0x1c0d28011023e 0xc40018015008e 0x2eec51c8746808b 0x6c5a683210286)) (q (w 0x222202ec1c9023e 0x154c00d805d008a 0x694008834d004e 0x7240188047000e) (w 0x10a403140118006 0x31c263821f02e6 0x154c5a580510556 0x5547ca8bbb02b6))) (q (q (w 0xc435080830036 0x9400180110346 0x524035801e8007 0x317c3a389610306) (w 0x1f543f2802b185a 0x5458187c30062 0x1ac02f40118006 0xcbc32d803a803f)) (q (w 0xdcc1ba82f3018e 0x1f3458c809d0292 0x1f943ed8011003e 0x2c0c3e187cf0062) (w 0x4600180150fae 0x155400880a107b9 0x1f3c01887d9006e 0x4601280030f8a)))))))) (q (q (q (q (q (q (w 0xe400e401f8066 0x80401787e10202 0x153401b87d9002a 0x442a987d30f9e) (w 0x9600f8b190006 0x17e41c480b317ad 0x1f7c1da80290fc2 0x1f9400a86a1004a)) (q (w 0xdc3ec80310faa 0x154c3e987cf0a9a 0xc3e680110fae 0xc400d801f1632) (w 0xaf40098ed88007 0x460018031045a 0x42009c0310299 0xc00280130a9a))) (q (q (w 0x142a580108027 0xb0a001c0130006 0xc6d34005967e 0x4e0018b9c8023) (w 0x1f3a00ac003171d 0x4400e401f8276 0x7609081868023 0x28d47038bfb0cf5)) (q (w 0xe1c38d871d125a 0x89a012c0030b6a 0x50434c4027857e 0x2bc24c40298d36) (w 0x150405481db06a2 0xc351402b8006 0x76047801c8063 0x13b427382450265)))) (q (q (q (w 0x3d0445f40338006 0x842a08058806f 0x1d1c389807c8073 0x11600184ee8077) (w 0x67a023c0030ae9 0xc0ce40598006 0x17e0018b3a80bb 0xd52031c00316f1)) (q (w 0xc379406b8006 0x1c6001810480df 0x53a03ac0030251 0xc73940798006) (w 0xe001808a80fb 0x32ea040c29705d9 0xa5c1734083852e 0x23614b8ac48117))) (q (q (w 0x1d2047c29709e5 0xa5c1464075852e 0x25e007810a812b 0xaf200fcb4d003d) (w 0x1b4048409d8672 0x3be2036c1d506fa 0xaf4175852b0bea 0x203440b881f1022)) (q (w 0x1bc2a081d08123 0x1be00781a31e0e 0x225a04fcd330579 0x144c1a84035806a) (w 0x11a050c37d016e 0x1f419040a58672 0x13400e83d4814f 0x7609187131ca6))))) (q (q (q (q (w 0x1200fc01f1135 0x1cc6fe404d8696 0x2872054c62d0bf2 0x1c444740ab85ae) (w 0x13ec58e40718042 0x2d343e78aa50446 0x1f4a056c4cb111e 0x225a029ce4700a6)) (q (w 0x222444a87ad02c6 0x2d6434b40af90de 0x2bbc1168119042e 0x25d41a28f628163) (w 0x244c38c875100ee 0x2c40a481f90306 0x4640088091045a 0xf747ca8007015a))) (q (q (w 0x1f3203bc2c7013a 0x2c3c2a288790086 0x9342788c3d0126 0x1a641a283630a56) (w 0x44048822d1ec6 0xab47ca800707ba 0xb1c04e80e705e6 0x27403b800b013e)) (q (w 0x1fc09a808a8017 0x4c0bb8003013a 0x12ec1bb40038022 0x1a5c15582ad0bc6) (w 0xb1412682bd06c6 0xcd203bc119045a 0x27403b800b1762 0x9ac191400b8006)))) (q (q (q (w 0x27403b800b00ff 0x20a001c22d0006 0x443098201078e 0x22e11f828a8017) (w 0x1c6c38e892d146a 0x2c1a782bb12ea 0x8bc2fa85ff034e 0x4434c869b0cb6)) (q (w 0xc19c80091632 0x17d4045400b9f2a 0xaec34c869b0cb6 0x1c7451a871b125a) (w 0x3e5458c834f12ea 0x2c00b83390022 0x61a005c0090006 0x1d1c4b0801d1b86))) (q (q (w 0x20c10983b109a6 0x184c1008dad0462 0x5e00380fd0022 0x1944408fd30009) (w 0x61402b8101103e 0x167ca8b19069e 0x1e3c077867b117d 0x134c3a389cf12c2)) (q (w 0xfc0af85b30762 0xacc54b800d0452 0x184c1008dad002e 0x1c1ee894b000a) (w 0x2c6407e80110016 0x2252002cf950006 0x223c44487cf0086 0x24c055400b901a)))))) (q (q (q (q (w 0x22c416588b2801b 0x50a006c00d0fa6 0x202c71d882305fa 0x2c00687c5102e) (w 0x13c00383dd00f6 0x3f40088f95000a 0x158a002c0031632 0x21bc4448895022e)) (q (w 0x37c4019400b901a 0x391c1eb400d808e 0x9ac32d83371f6a 0x21c27882f50a22) (w 0x1c6c49687191226 0x5e008800f12ea 0x11c2278a9500c1 0x25d438e8a35002e))) (q (q (w 0x3c034800b0672 0xc58c8005010e 0x312400440178022 0x1f3a00bc339002e) (w 0x3f5450e400b8016 0xdc62e8093138a 0x24c029401d8136 0x1c6450e870b1b86)) (q (w 0x132019c9750576 0x19447e88811fa6 0x2f5441140338066 0x74019881f103a) (w 0xaa005cb190016 0x763af804b0212 0xc2c2a081e11bf9 0x31bc51580bd00d6)))) (q (q (w 0x17e4013802f026e 0xf7400e800b0c16 0x140438017000e 0xe03c80030022) (w 0x1f3c44a803b003d 0x54009834e800b 0x27458c800b801e 0x1c00980ac802f)) (w 0xbc015002e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8855301933930013384768),(1,13825999006),(2,41210733353441835522163145488239878191),(3,14362787926),(4,16107888752),(5,74961665925839213178650680),(6,4665511348356452659263201334247558),(7,1761313),(8,46),(9,231),(10,241),(11,8265069192110448050208),(12,1949889),(13,1753281),(16,1581239),(17,91277921235013572783104045),(18,4564086891013086884118777821593632),(19,136355616923817),(20,931042138835122902724648640573),(22,1499315),(24,238),(26,1080969474155085857),(28,136354542919837),(34,118211594469526),(36,36574212292842992492085273),(40,1302675),(42,11142189240628413808657),(43,5030631862445306370962464950312992),(44,87971601760398),(45,968390482211733654),(46,87971601793166),(47,207),(49,7969961829223346978962),(51,16711958711),(54,123709487833233),(55,614090803336688156213823152161),(56,9150621011631817146432),(57,15839174826),(58,8486470661088258187311),(59,1121515068833923254),(60,183),(62,10738720925),(63,136905574064345),(64,1080969475564634159),(67,1892577),(68,1080987069696835665),(70,7084346955458032042031),(71,8486326530504804917295),(74,1035929081647120431),(75,704545),(76,13577312604387052888081),(78,16711868622),(80,1121520013012099217),(81,490943492311810092),(82,1013428677844271310),(83,1008911880385978401),(84,132502695264424),(87,4868347819561236256285803728601135),(103,299615645498780756036223762457),(104,15168356535),(111,1116998271174115361),(117,299615645461810701747874029590),(126,115),(128,279803768576604373966018437152),(136,8302003207705168330897),(138,968361891486376071),(140,2040034),(155,136355616858326),(159,2454451367623817491130020786528303),(165,11946680459),(187,1499309),(190,8855473096552094556231),(194,614090803521236674385374011439),(202,31131869208611586052374542),(210,12214255649),(211,14228750536),(223,55497297290311987246705503494408912910),(242,279794095989347741577211330592),(255,92918531571846),(256,1892579),(257,136352395329696),(262,1974445),(278,2040053),(279,2007253),(287,911198830801286066893874798640),(291,16443400371),(304,16712040668),(307,1378164161628233746),(308,12282282134),(330,1008911876157349921),(365,1810647),(369,614090803521236674389535227934),(372,127243907094936548807204902),(378,123709622509772),(387,1499290),(388,1802421),(400,123158188490785),(412,14832820430),(423,5030631862445970944704149973303328),(434,136352328261814),(446,123709554942097),(641,108202698242195238399959087),(666,12081004712),(735,16174751925),(863,3285257),(865,106394622792125094088638496),(867,3481873),(872,3449113),(919,594269252609454745176567570470),(933,1802413),(1153,2292130182306663800595177550299156),(1160,2941249),(1165,9150621011627119288416),(1166,1117019166458298457),(1167,8486047271590759768153),(1174,3449209),(1180,3383599),(1210,11806425149669892284448),(1231,3514721),(1247,279794095952431733781381193750),(1248,19647073926779507122053142),(1285,3383631),(1286,279803768576604378913216659487),(1301,74962293218737005958398120),(1306,3481969),(1315,1035927975893524519),(1317,417835),(1371,1302667),(1376,13872496542762007986201),(1391,15839469781),(1405,1022417731398590602),(1420,136352328237113),(1426,29319698112917294823981070),(1445,11409809565),(1477,34155991687204313848209440),(1496,123159866687693),(1501,11946680477),(1506,299615645461891771488432029721),(1538,34155991687204313848217632),(1610,1392787),(1635,118208238706835),(1654,8486511180284925698087),(1657,927828394320977935),(1659,13577312602188029493265),(1669,9150620988537844391975),(1681,864778550032515136),(1756,8855364996965891448886),(1761,7600878300365559554063),(1783,819742004003135622),(1790,124806650757288),(1794,1117010367546597430),(1823,1121521114201645228),(1827,8486430115490425069607),(1925,206716307021912),(1936,86871888846983),(2003,8486322008206566809616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546039 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xc00b81a3014d 0x2bc0ea80a0802f 0x54009809d000e 0x7600b80030022) (w 0x4540008d2300b9 0x16d439781d5198e 0x4404388950436 0x4c0024001912e)) (q (w 0xc0088001000e 0x226c00b886f1112 0x252000c015003a 0x19c0098e3f15f6) (w 0xb40a5801102ee 0x5e0008003000b 0x4bc19f83450015 0x5c000802d0006))) (q (q (w 0xc842df834e8017 0x8940ad834506d6 0x1c41348307067e 0x2c068820115f6) (w 0x401680030296 0x84c397400b802e 0x4bc03a82690222 0x22542da88890022)) (q (w 0x226c00a8897010e 0x7543974017800a 0x9a404780590426 0x16d400b80d115f6) (w 0x52c44b8087112a 0xb44448011002a 0x400580051136 0x2d2c2a340018006)))) (q (q (q (w 0x179c5d88adf04c2 0xc408c80770bba 0x2212002c003013a 0xf9c48f80a30046) (w 0x8fc602891d0962 0xaec36184570202 0x1c7451a87191272 0x2e4ba871f133e)) (q (w 0x2384473891b05d1 0x5e008887919da 0x4c00b800b00ad 0x2400789750e36) (w 0x1458c80010022 0x5f402488fc802f 0x2c44087e1003b 0x440c280fd00ae))) (q (q (w 0x1c0098185052a 0x40028b19002e 0x1da002c0150022 0x1404e822d00fe) (w 0x98c6fe85f08017 0x17d401e83ff00e6 0x32421b82650b66 0x21402a8cf70132)) (q (w 0xaec1098fa708b6 0x292c0f240178022 0x24e415d80170536 0x1b1c51a87191416) (w 0x1d2c00889750e3a 0x22fc0148024802f 0x1b404080171172 0x1c7451a871b125a))))) (q (q (q (q (w 0x21c008800912ea 0x400180150672 0x2c1b28b19000a 0x1c1435f8040802f) (w 0xc440728267028e 0x2fc1be84f11206 0x25d438d86d101fa 0x41c0df401f8022)) (q (w 0x51425b845b010a 0x2eec27e8f0b0ffa 0x2b042dd801f1f4e 0x282c49686d1019e) (w 0x342c52382150436 0x7bc1798e470432 0x26fc4e087190e36 0x47c00e82bb12ea))) (q (q (w 0x140a00ec01101fa 0x1f7c2da89751222 0x743e987e50fc2 0xdf4046401d8022) (w 0x4dc10680a91456 0x182c00885f9004e 0x5c003801d003f 0x2c640028001010e)) (q (w 0x3aa003c00b0006 0x47c3fe87f3076a 0x1f7a00bc0970376 0x13c400b87d3027e) (w 0x1f41be803501be 0x68c000800300de 0x2c640028011012e 0x1c0078087003e)))) (q (q (q (w 0xe00580050006 0x13c4702844f0149 0x442da8bc51716 0x1e44287cd034a) (w 0x21fc00380151101 0x2c58c80030026 0x17c03c80050002 0x2c940ca88e08003)) (q (w 0x7641718cf30112 0x13c40878def1e42 0x524123806300b6 0x80c1ba8371192a) (w 0xc242ff85df045e 0x4419c869b0d32 0x184c00d809d002a 0xe00080210032))) (q (q (w 0x141c50685271649 0x221443c88771b72 0x202c6e188730f9a 0x2401080110006) (w 0x400d809d002a 0xdd4790800c8007 0x1a6c2ff85df05ea 0x27401080390672)) (q (w 0x400d80190c26 0x272001c05f0006 0x400d80310c2a 0x62c1238044800b) (w 0xdd41b881ff0792 0x8bc1018535034e 0xc243a585ff0bbe 0x14434d8ab70d32)))))) (w 0x14000801905b6 0xe000801b0006 0x4001800f0035 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h61 h76 h93 h94 h95 h97 h109 h117 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546039 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3958,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z902 82),Z1854,(R u126 (R u117 Z2788 117) 126)⟩,⟨⟨Z308,Z4046,Z308,Z308⟩,(R u18 Z1087 18),Z2054,Z3113⟩,⟨(R u65 Z450 65),(R u93 Z1273 93),Z2236,Z3542⟩,⟨(R Z746 u47 47),Z1606,(R Z2513 u53 53),Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3978,(R u1 Z101 1),(R u1 Z101 1)⟩,Z948,(R u98 Z1942 98),Z2878⟩,⟨⟨Z333,(R Z4083 u109 109),Z333,Z333⟩,(R (R Z1155 u31 31) u55 55),Z2093,(R u127 Z3260 127)⟩,⟨Z529,(R u82 Z1328 82),(R u61 Z2286 61),Z3619⟩,⟨(R Z776 u95 95),(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3999,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z972 18),Z1999,Z2912⟩,⟨⟨Z360,(R Z4114 u109 109),Z360,Z360⟩,Z1199,(R u98 Z2157 98),Z3359⟩,⟨Z574,(R (R Z1392 u95 95) u123 123),(R u126 Z2371 126),Z3719⟩,⟨Z792,Z1777,Z2678,Z3916⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4025,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1012 82),Z2028,(R u126 Z2992 126)⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,Z1226,Z2207,Z3467⟩,⟨(R u93 Z656 93),Z1438,(R (R Z2460 u47 47) u64 64),Z3773⟩,⟨(R Z824 u76 76),(R u34 Z1810 34),(R u117 Z2732 117),(R Z3936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3963,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z909 82),(R u117 Z1894 117),(R u126 Z2799 126)⟩,⟨⟨Z315,Z4067,Z315,Z315⟩,(R u82 Z1103 82),Z2058,(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z484 u2 2),Z1285,Z2250,Z3561⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3983,(R u65 Z116 65),(R u65 Z116 65)⟩,Z953,(R u98 Z1949 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z340,Z4095,Z340,Z340⟩,(R Z1179 u95 95),(R (R Z2115 u97 97) u109 109),Z3319⟩,⟨Z554,Z1355,(R Z2298 u47 47),Z3639⟩,⟨Z780,(R u98 Z1739 98),(R Z2641 u123 123),Z3900⟩⟩,⟨⟨⟨Z186,Z4006,Z186,Z186⟩,(R u18 Z983 18),Z2008,(R u61 Z2931 61)⟩,⟨⟨Z378,Z4118,Z378,Z378⟩,Z1211,(R u98 Z2163 98),Z3397⟩,⟨Z618,Z1400,(R u127 Z2414 127),Z3733⟩,⟨Z796,Z1781,Z2682,(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z262,Z4030,Z262,Z262⟩,(R u93 Z1051 93),Z2039,(R u126 Z2998 126)⟩,⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1230,(R Z2219 u123 123),Z3493⟩,⟨Z678,(R Z1445 u76 76),Z2465,Z3789⟩,⟨(R Z829 u76 76),(R u34 Z1815 34),(R u117 Z2745 117),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3969,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),(R u127 Z2841 127)⟩,⟨⟨Z319,Z4071,Z319,Z319⟩,(R u82 Z1115 82),Z2062,(R (R u61 (R (R Z3149 u29 29) u53 53) 61) u62 62)⟩,⟨Z513,(R u18 Z1296 18),Z2257,Z3578⟩,⟨Z757,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3989,(R u65 Z126 65),(R u65 Z126 65)⟩,Z963,Z1971,Z2898⟩,⟨⟨Z344,(R Z4104 u109 109),Z344,Z344⟩,Z1184,(R u34 Z2128 34),Z3327⟩,⟨Z558,(R (R Z1366 u31 31) u59 59),Z2333,Z3670⟩,⟨Z784,Z1746,(R Z2646 u123 123),Z3906⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4012,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z998 82),Z2014,Z2958⟩,⟨⟨Z395,(R Z4124 u109 109),Z395,Z395⟩,Z1215,(R (R Z2193 u47 47) u59 59),Z3434⟩,⟨Z631,Z1411,(R u127 Z2427 127),Z3758⟩,⟨Z807,Z1791,Z2692,(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z293,Z4036,Z293,Z293⟩,(R u93 Z1063 93),Z2043,Z3015⟩,⟨⟨(R u1 Z426 1),Z4148,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1234,Z2223,Z3505⟩,⟨Z719,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2476,Z3810⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),(R (R u117 Z2751 117) u125 125),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3973,(R u1 Z90 1),(R u1 Z90 1)⟩,Z934,(R u98 Z1932 98),(R u127 Z2849 127)⟩,⟨⟨Z329,Z4076,Z329,Z329⟩,Z1135,Z2067,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z519,(R u18 Z1306 18),(R Z2273 u76 76),Z3614⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1666 1) 34),Z2604,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3995,(R u65 Z130 65),(R u65 Z130 65)⟩,Z967,(R (R Z1983 u47 47) u55 55),(R Z2907 u128 128)⟩,⟨⟨Z349,Z4108,Z349,Z349⟩,Z1190,(R u98 Z2145 98),Z3337⟩,⟨(R Z562 u76 76),Z1381,(R u126 Z2367 126),Z3686⟩,⟨Z788,Z1765,Z2655,Z3911⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4020,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1008 82),Z2020,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z402,(R Z4129 u109 109),Z402,Z402⟩,Z1222,Z2198,Z3460⟩,⟨Z646,Z1425,Z2453,Z3763⟩,⟨Z817,Z1799,Z2697,(R Z3931 u76 76)⟩⟩,⟨⟨⟨Z302,Z4041,Z302,Z302⟩,(R u18 Z1077 18),Z2047,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u93 Z1262 93),Z2229,Z3524⟩,⟨(R Z723 u94 94),(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z2485 u128 128),Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),(R u126 (R u117 Z2781 117) 126),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3959,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z903 82),Z1867,(R u126 Z2793 126)⟩,⟨⟨Z309,Z4047,Z309,Z309⟩,(R u18 Z1089 18),Z2055,Z3117⟩,⟨(R u65 Z452 65),(R u93 Z1274 93),Z2240,Z3543⟩,⟨(R (R Z747 u31 31) u47 47),Z1617,(R u117 Z2525 117),Z3831⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3979,(R u1 Z102 1),(R u1 Z102 1)⟩,Z950,(R u98 Z1943 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z334,Z4085,Z334,Z334⟩,Z1156,Z2100,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z531,(R u82 Z1329 82),(R u61 Z2293 61),Z3620⟩,⟨Z777,(R u98 Z1735 98),Z2630,Z3896⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4000,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z973 18),Z2005,(R u61 Z2918 61)⟩,⟨⟨Z362,Z4115,Z362,Z362⟩,Z1200,(R u98 Z2158 98),Z3378⟩,⟨Z585,(R (R Z1393 u95 95) u123 123),(R u126 Z2374 126),Z3721⟩,⟨Z793,Z1778,Z2679,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4026,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1021,Z2029,Z2994⟩,⟨⟨(R u1 Z411 1),Z4137,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,Z2209,Z3488⟩,⟨(R u93 Z658 93),(R Z1441 u76 76),(R Z2461 u64 64),Z3774⟩,⟨(R Z825 u76 76),(R u34 Z1811 34),(R u117 Z2733 117),(R Z3937 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z910 82),(R (R Z1900 u97 97) u109 109),(R u127 (R u117 Z2834 117) 127)⟩,⟨⟨Z316,Z4068,Z316,Z316⟩,(R u82 Z1108 82),Z2059,(R (R Z3122 u123 123) u128 128)⟩,⟨Z491,Z1288,Z2252,Z3572⟩,⟨Z751,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3849⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3984,(R u65 Z117 65),(R u65 Z117 65)⟩,Z960,(R u98 Z1950 98),Z2892⟩,⟨⟨Z341,Z4097,Z341,Z341⟩,(R Z1180 u95 95),Z2117,Z3321⟩,⟨Z555,(R Z1362 u31 31),Z2329,Z3641⟩,⟨Z781,(R u98 Z1740 98),(R Z2642 u123 123),Z3901⟩⟩,⟨⟨⟨Z194,Z4009,Z194,Z194⟩,(R u18 Z985 18),Z2009,Z2946⟩,⟨⟨Z382,Z4120,Z382,Z382⟩,Z1212,Z2170,Z3399⟩,⟨Z619,Z1401,(R u127 Z2416 127),Z3741⟩,⟨Z797,Z1782,Z2683,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4031,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u117 Z1053 117),Z2040,(R u126 Z3003 126)⟩,⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1231,(R Z2220 u123 123),Z3495⟩,⟨Z701,(R Z1446 u76 76),Z2470,Z3791⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),(R (R u117 Z2747 117) u125 125),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u34 Z1917 34),(R u127 (R u117 Z2843 117) 127)⟩,⟨⟨Z320,Z4072,Z320,Z320⟩,(R u82 Z1121 82),Z2063,(R u126 Z3220 126)⟩,⟨Z515,(R u18 Z1297 18),Z2261,Z3579⟩,⟨Z761,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,Z964,(R (R Z1979 u47 47) u55 55),Z2901⟩,⟨⟨Z345,Z4105,Z345,Z345⟩,Z1186,(R u34 Z2131 34),Z3328⟩,⟨(R Z559 u76 76),(R (R Z1367 u31 31) u59 59),Z2342,Z3680⟩,⟨Z785,Z1751,Z2647,Z3907⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4014,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z999 82),Z2016,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z399,(R Z4125 u109 109),Z399,Z399⟩,Z1216,(R (R Z2195 u47 47) u59 59),Z3437⟩,⟨Z633,Z1413,(R u127 Z2428 127),Z3760⟩,⟨Z811,Z1792,Z2693,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4038,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u117 (R u93 Z1064 93) 117),Z2044,Z3071⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2224,Z3506⟩,⟨(R Z720 u94 94),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2479,Z3813⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),(R (R u117 Z2752 117) u125 125),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3974,(R u1 Z92 1),(R u1 Z92 1)⟩,Z935,(R u98 Z1936 98),(R u127 Z2850 127)⟩,⟨⟨Z330,Z4077,Z330,Z330⟩,(R (R Z1151 u31 31) u55 55),Z2076,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z520,(R u18 Z1308 18),(R Z2275 u76 76),Z3616⟩,⟨(R Z773 u95 95),(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3868⟩⟩,⟨⟨⟨Z139,Z3996,Z139,Z139⟩,Z969,(R (R Z1984 u47 47) u55 55),(R Z2909 u128 128)⟩,⟨⟨Z350,Z4110,Z350,Z350⟩,Z1191,(R u98 Z2148 98),Z3339⟩,⟨(R Z563 u76 76),(R Z1388 u95 95),Z2368,Z3688⟩,⟨Z789,Z1768,Z2664,Z3912⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4022,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1009 82),Z2021,Z2965⟩,⟨⟨Z403,(R Z4130 u109 109),Z403,Z403⟩,Z1223,Z2200,Z3463⟩,⟨(R u93 Z647 93),Z1427,(R (R Z2456 u47 47) u64 64),Z3764⟩,⟨Z818,(R u34 Z1800 34),Z2699,(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z303,Z4042,Z303,Z303⟩,(R u18 Z1081 18),Z2051,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4162,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1265,Z2230,Z3536⟩,⟨Z724,Z1512,(R Z2486 u128 128),Z3826⟩,⟨(R u18 Z894 18),(R u98 Z1841 98),(R u117 Z2782 117),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3961,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z906 82),(R Z1877 u53 53),(R u126 Z2794 126)⟩,⟨⟨Z310,Z4048,Z310,Z310⟩,(R u18 Z1094 18),Z2056,(R (R Z3118 u123 123) u128 128)⟩,⟨Z459,Z1277,Z2241,Z3559⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R Z2538 u97 97),Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3981,(R u1 Z104 1),(R u1 Z104 1)⟩,Z951,(R u98 Z1944 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z335,Z4087,Z335,Z335⟩,Z1161,Z2106,Z3317⟩,⟨Z550,Z1341,(R u61 Z2295 61),Z3632⟩,⟨Z778,(R u98 Z1736 98),Z2633,Z3897⟩⟩,⟨⟨⟨Z174,Z4004,Z174,Z174⟩,(R u18 Z981 18),Z2006,(R u61 Z2919 61)⟩,⟨⟨Z372,Z4116,Z372,Z372⟩,Z1202,(R u98 Z2160 98),Z3385⟩,⟨Z588,Z1394,(R u126 Z2375 126),Z3722⟩,⟨Z794,Z1779,Z2680,(R Z3919 u76 76)⟩⟩,⟨⟨⟨Z249,Z4027,Z249,Z249⟩,Z1023,Z2031,Z2995⟩,⟨⟨(R u1 Z414 1),Z4138,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1228,Z2214,Z3489⟩,⟨(R Z666 u109 109),(R Z1443 u76 76),Z2462,Z3784⟩,⟨(R Z826 u76 76),(R u34 Z1812 34),(R u117 Z2736 117),(R Z3938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z912 82),Z1905,(R u127 Z2837 127)⟩,⟨⟨Z317,(R Z4069 u109 109),Z317,Z317⟩,(R u82 Z1109 82),Z2060,(R Z3123 u128 128)⟩,⟨(R (R Z509 u66 66) u76 76),(R u18 Z1290 18),Z2254,Z3575⟩,⟨Z752,Z1649,(R u34 (R u18 Z2561 18) 34),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,Z961,Z1958,Z2895⟩,⟨⟨Z342,Z4099,Z342,Z342⟩,(R Z1181 u95 95),(R u34 Z2122 34),Z3324⟩,⟨Z556,(R (R Z1363 u31 31) u59 59),Z2330,Z3642⟩,⟨Z782,(R u98 Z1742 98),Z2643,Z3903⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4010,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z986 18),Z2010,Z2947⟩,⟨⟨Z383,Z4121,Z383,Z383⟩,Z1213,Z2185,Z3412⟩,⟨Z620,Z1404,(R u127 Z2418 127),Z3745⟩,⟨Z805,Z1789,Z2690,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z275,Z4032,Z275,Z275⟩,(R u93 Z1057 93),Z2041,(R u126 Z3004 126)⟩,⟨⟨(R u1 Z423 1),Z4146,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1232,(R Z2221 u123 123),Z3496⟩,⟨Z706,(R u93 Z1490 93),Z2472,Z3792⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R (R u117 Z2748 117) u125 125),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3971 u109 109),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z922,(R u34 Z1922 34),(R u127 (R u117 Z2846 117) 127)⟩,⟨⟨Z322,Z4073,Z322,Z322⟩,(R Z1126 u94 94),Z2064,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z517,(R u18 Z1299 18),Z2266,Z3602⟩,⟨Z763,(R (R Z1657 u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3993,(R u65 Z128 65),(R u65 Z128 65)⟩,Z965,(R Z1980 u47 47),Z2904⟩,⟨⟨Z346,Z4106,Z346,Z346⟩,Z1187,(R u34 Z2134 34),Z3333⟩,⟨(R Z560 u76 76),Z1369,Z2344,Z3683⟩,⟨Z786,Z1763,Z2652,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4017,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1000 82),Z2017,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z400,(R Z4126 u109 109),Z400,Z400⟩,Z1217,(R (R Z2196 u47 47) u59 59),Z3439⟩,⟨(R Z643 u29 29),Z1421,(R Z2430 u109 109),Z3761⟩,⟨Z812,(R Z1794 u97 97),Z2695,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4039,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u117 Z1065 117),Z2045,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1239,Z2226,Z3517⟩,⟨(R Z721 u94 94),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R Z2482 u128 128),Z3816⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1838 98),Z2753,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3975,(R u1 Z99 1),(R u1 Z99 1)⟩,Z938,(R u98 Z1937 98),(R u127 Z2852 127)⟩,⟨⟨Z331,Z4079,Z331,Z331⟩,(R (R Z1153 u31 31) u55 55),Z2077,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨Z521,(R u82 Z1316 82),(R u61 Z2282 61),Z3617⟩,⟨(R Z774 u95 95),(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3872⟩⟩,⟨⟨⟨Z141,(R Z3997 u109 109),Z141,Z141⟩,Z970,Z1988,(R Z2910 u128 128)⟩,⟨⟨Z351,Z4111,Z351,Z351⟩,Z1192,(R u98 Z2151 98),Z3352⟩,⟨Z572,(R (R Z1389 u95 95) u123 123),(R u126 Z2369 126),Z3691⟩,⟨Z790,Z1769,Z2665,Z3914⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4023,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1010 82),Z2025,Z2969⟩,⟨⟨Z404,(R Z4131 u109 109),Z404,Z404⟩,Z1224,Z2201,Z3464⟩,⟨(R u93 Z650 93),Z1429,(R (R Z2458 u47 47) u64 64),Z3765⟩,⟨Z819,(R u34 Z1802 34),(R u117 Z2727 117),(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z306,Z4043,Z306,Z306⟩,(R u18 Z1082 18),Z2052,Z3111⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1267 93),Z2233,Z3539⟩,⟨Z735,Z1514,(R Z2487 u128 128),Z3828⟩,⟨(R u18 (R Z900 u2 2) 18),Z1850,(R u117 Z2783 117),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3962,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z907 82),(R u117 Z1881 117),Z2795⟩,⟨⟨Z314,Z4065,Z314,Z314⟩,(R u18 Z1095 18),Z2057,(R (R Z3119 u123 123) u128 128)⟩,⟨Z460,(R u93 Z1280 93),Z2242,Z3560⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3982,(R u65 Z115 65),(R u65 Z115 65)⟩,Z952,(R u98 Z1948 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z336,Z4091,Z336,Z336⟩,(R Z1177 u95 95),(R (R Z2112 u97 97) u109 109),Z3318⟩,⟨Z551,Z1349,(R u61 Z2296 61),Z3635⟩,⟨Z779,(R u98 Z1737 98),Z2636,Z3899⟩⟩,⟨⟨⟨Z177,Z4005,Z177,Z177⟩,(R u18 Z982 18),Z2007,Z2922⟩,⟨⟨Z377,Z4117,Z377,Z377⟩,Z1210,(R u98 Z2161 98),Z3395⟩,⟨Z590,Z1399,(R Z2377 u109 109),Z3724⟩,⟨Z795,Z1780,Z2681,(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z261,Z4028,Z261,Z261⟩,(R (R Z1048 u29 29) u53 53),Z2033,(R u126 Z2997 126)⟩,⟨⟨(R u1 Z415 1),Z4139,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1229,(R Z2217 u123 123),Z3491⟩,⟨Z671,(R Z1444 u76 76),Z2463,Z3787⟩,⟨(R Z828 u76 76),(R u34 Z1813 34),(R u117 Z2739 117),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3967,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z914 82),(R u34 Z1912 34),(R u127 Z2840 127)⟩,⟨⟨Z318,Z4070,Z318,Z318⟩,(R u82 Z1114 82),Z2061,(R u63 (R u61 Z3136 61) 63)⟩,⟨Z512,(R u18 Z1293 18),Z2255,Z3577⟩,⟨Z754,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),Z3858⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3988,(R u65 Z125 65),(R u65 Z125 65)⟩,Z962,Z1959,Z2897⟩,⟨⟨Z343,Z4103,Z343,Z343⟩,Z1182,(R u34 Z2126 34),Z3325⟩,⟨Z557,(R (R Z1364 u31 31) u59 59),Z2331,Z3644⟩,⟨Z783,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2645 u123 123),Z3904⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4011,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z997 82),Z2011,Z2948⟩,⟨⟨Z387,Z4122,Z387,Z387⟩,Z1214,(R (R Z2191 u47 47) u59 59),Z3432⟩,⟨Z622,Z1406,(R u127 Z2425 127),Z3756⟩,⟨Z806,Z1790,Z2691,(R Z3925 u76 76)⟩⟩,⟨⟨⟨Z287,Z4035,Z287,Z287⟩,(R u117 (R u93 Z1058 93) 117),Z2042,(R u126 Z3010 126)⟩,⟨⟨(R u1 Z424 1),Z4147,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1233,(R Z2222 u123 123),Z3498⟩,⟨(R Z718 u94 94),(R (R (R u93 Z1494 93) u94 94) u95 95),Z2474,Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R (R u117 Z2750 117) u125 125),Z3946⟩⟩⟩,⟨⟨⟨⟨Z88,Z3972,Z88,Z88⟩,Z926,(R u34 Z1924 34),(R u127 (R u117 Z2847 117) 127)⟩,⟨⟨Z328,Z4075,Z328,Z328⟩,Z1129,Z2065,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z518,(R u18 Z1303 18),(R Z2271 u76 76),Z3613⟩,⟨Z765,(R u34 (R u1 Z1663 1) 34),Z2594,Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,(R u65 Z129 65),(R u65 Z129 65)⟩,Z966,(R (R Z1982 u47 47) u55 55),(R Z2906 u128 128)⟩,⟨⟨Z347,Z4107,Z347,Z347⟩,Z1189,(R u34 Z2137 34),Z3335⟩,⟨(R Z561 u76 76),Z1370,(R Z2354 u62 62),Z3684⟩,⟨Z787,Z1764,Z2653,Z3909⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4019,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1007 82),Z2019,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z401,(R Z4127 u109 109),Z401,Z401⟩,Z1218,Z2197,Z3445⟩,⟨Z645,Z1424,Z2435,Z3762⟩,⟨Z813,(R Z1795 u97 97),Z2696,(R (R Z3930 u76 76) u109 109)⟩⟩,⟨⟨⟨Z300,(R Z4040 u109 109),Z300,Z300⟩,(R u117 (R u93 Z1069 93) 117),Z2046,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1260 u29 29),Z2227,Z3519⟩,⟨(R Z722 u94 94),(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z2484 u128 128),Z3817⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),(R (R Z2778 u53 53) u62 62),(R Z3951 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3977,(R u1 Z100 1),(R u1 Z100 1)⟩,Z941,(R u98 Z1938 98),Z2859⟩,⟨⟨Z332,Z4081,Z332,Z332⟩,(R (R Z1154 u31 31) u55 55),Z2080,(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨Z522,(R u82 Z1323 82),(R u61 Z2284 61),Z3618⟩,⟨(R Z775 u95 95),(R u34 Z1723 34),(R (R Z2619 u55 55) u59 59),Z3881⟩⟩,⟨⟨⟨Z159,(R Z3998 u109 109),Z159,Z159⟩,(R u18 Z971 18),Z1989,(R Z2911 u128 128)⟩,⟨⟨Z353,Z4112,Z353,Z353⟩,Z1197,(R u98 Z2154 98),Z3355⟩,⟨Z573,(R (R Z1390 u95 95) u123 123),Z2370,Z3716⟩,⟨Z791,Z1770,Z2670,Z3915⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4024 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1011 82),Z2027,(R Z2990 u62 62)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,Z1225,Z2203,Z3465⟩,⟨(R u93 Z652 93),Z1433,(R (R Z2459 u47 47) u64 64),Z3769⟩,⟨Z823,(R u34 Z1803 34),(R u117 Z2730 117),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z307,Z4044,Z307,Z307⟩,(R u18 Z1083 18),Z2053,Z3112⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u93 Z1268 93),Z2235,Z3540⟩,⟨(R Z745 u31 31),(R (R Z1525 u29 29) u62 62),Z2488,Z3829⟩,⟨(R u82 Z901 82),Z1852,(R u126 (R u117 Z2787 117) 126),Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
