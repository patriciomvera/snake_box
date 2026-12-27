import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2577915 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9664503824) (lf 155659) (lf 155659)) (lf 335911) (lf 129206509478091) (lf 139104396091627)) (node (node (lf 25839664226311) (lf 15033172003) (lf 25839664226311) (lf 25839664226311)) (lf 1433647) (lf 114912858284177) (lf 14020102025498824900700)) (node (node (lf 10182981059645553156114) (lf 128657491050586) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12685058197) (lf 1794139) (lf 3260715)) (node (lf 51131384569877) (lf 1548465) (lf 53332555800657) (lf 3359079))) (node (node (node (lf 1543626759) (lf 123155503644696) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 7315529805) (lf 62129454063665)) (node (node (lf 113809185431687) (lf 113261375242286) (lf 113809185431687) (lf 113809185431687)) (lf 96768768655502) (lf 63228026183699) (lf 1056881)) (node (node (lf 10268893319) (lf 16912449637) (lf 10268893319) (lf 10268893319)) (lf 466969) (lf 990912328639266970) (lf 3506487)) (node (lf 10551960965571011592206) (lf 1679561) (lf 893029) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 123155772080156) (lf 92918464454791) (lf 92918464454791)) (lf 58827831894059) (lf 43435743043599) (lf 64329148424243)) (node (node (lf 26939175854093) (lf 128655343566906) (lf 26939175854093) (lf 26939175854093)) (lf 132503030833297) (lf 14564368595) (lf 3514795)) (node (lf 50029859676187) (lf 103916399583387) (lf 53332555702301) (lf 3293509)) (node (lf 15100780697) (lf 1646665) (lf 7584161833) (lf 3408249))) (node (node (node (lf 13624254603) (lf 10604027934) (lf 13624254603) (lf 13624254603)) (lf 8633913991695749628042) (lf 53331750412365) (lf 1135041811574325428)) (node (node (lf 3422740499) (lf 16107724912) (lf 3422740499) (lf 3422740499)) (lf 102266662445218) (lf 1630359) (lf 3375389)) (node (lf 120407060603027) (lf 11658900734476825231388) (lf 123709890863261) (lf 3162451)) (node (lf 1859747) (lf 15638143177) (lf 129758144512202) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 9664610320) (lf 1335431) (lf 1335431)) (lf 319495) (lf 120410416439435) (lf 139104127639725)) (node (node (lf 43433863553039) (lf 1876131) (lf 43433863553039) (lf 43433863553039)) (lf 25841409253391) (lf 132506252353741) (lf 139104664527069)) (node (node (lf 954862087519248530) (lf 15033213024) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825623063) (lf 51133398212635) (lf 3408175)) (node (lf 12684861595) (lf 614467) (lf 12987084341976450662480) (lf 3506535))) (node (node (node (lf 4765048839) (lf 131951596797976) (lf 4765048839) (lf 4765048839)) (lf 12416589993) (lf 14832738507) (lf 13577380161131920359472)) (node (node (lf 96217938911371) (lf 15369355310) (lf 96217938911371) (lf 96217938911371)) (lf 26941189333009) (lf 14295916691) (lf 3187075)) (node (node (lf 1253401) (lf 138554169589866) (lf 1253401) (lf 1253401)) (lf 12416524441) (lf 120410617757850) (lf 3440955)) (node (lf 87421510402190) (lf 1876173) (lf 1941733) (lf 3482023))) (node (node (node (lf 900812294652502150) (lf 131951865233436) (lf 900812294652502150) (lf 900812294652502150)) (lf 90068884478223274941366282) (lf 12322848423588720590862) (lf 1666395641519685682)) (node (node (lf 82209907429028706310520840) (lf 13825065027) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 16174686353) (lf 16443449557) (lf 3391755)) (node (lf 50031738724379) (lf 103366643826842) (lf 123709890978005) (lf 3260743)) (node (lf 15100747921) (lf 5973352521) (lf 7584161833) (lf 3506553))) (node (node (node (lf 11476885643) (lf 10604134430) (lf 11476885643) (lf 11476885643)) (lf 3020251149) (lf 62127843434513) (lf 7852597305)) (node (node (lf 5570453523) (lf 16913031292) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 53332287332377) (lf 3408159)) (node (lf 102815008776339) (lf 16980091067) (lf 8265136760400524181660) (lf 3391835)) (node (lf 1417379) (lf 1663051) (lf 1941613) (lf 3539327)))) (node (node (node (node (lf 1597579) (lf 10200834072) (lf 1597579) (lf 1597579)) (lf 1384489) (lf 8634004080183119200394) (lf 139104127393965)) (node (node (lf 25840603750407) (lf 16107462768) (lf 25840603750407) (lf 25840603750407)) (lf 1360112928808026126) (lf 132506252353681) (lf 139104597409980)) (node (node (lf 1677910035) (lf 15033319520) (lf 1677910035) (lf 1677910035)) (lf 170428060811286) (lf 12765570287955624935450) (lf 3522863)) (node (lf 1302559) (lf 1663171) (lf 15101272273) (lf 3441003))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 15906513101) (lf 132507057660081)) (node (node (lf 113810124955783) (lf 138550143057966) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849709) (lf 5973385299) (lf 3260675)) (node (lf 10330573028832560988168) (lf 33539064422427) (lf 68725987057755) (lf 3178813)) (node (lf 15100797085) (lf 5302198343) (lf 6644359207) (lf 3391859))) (node (node (node (lf 2885787659) (lf 10940039198) (lf 2885787659) (lf 2885787659)) (lf 129205167038635) (lf 114912858267791) (lf 7852679253)) (node (node (lf 14026940559) (lf 15033172035) (lf 14026940559) (lf 14026940559)) (lf 7717953587) (lf 14564352199) (lf 3178773)) (node (lf 50029859659787) (lf 1548349) (lf 139103053766869) (lf 3342667)) (node (lf 1335331) (lf 7047028745) (lf 1925227) (lf 3375485))) (node (node (node (lf 24740957921293) (lf 12482723875) (lf 24740957921293) (lf 24740957921293)) (lf 7315365933) (lf 53331750363153) (lf 1693423836420964440)) (node (node (lf 12013723795) (lf 15369617486) (lf 12013723795) (lf 12013723795)) (lf 7852171285) (lf 6510288921) (lf 3522847)) (node (lf 120409073901723) (lf 139100906021021) (lf 6510338127) (lf 3244381)) (node (lf 1876137) (lf 58829979639883) (lf 68726792478797) (lf 9663963152)))) (node (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 6241755211) (lf 9298240007367613317292)) (node (node (lf 81605370723237347941498886) (lf 16912769148) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 792729753094504590) (lf 8855446076609772716176) (lf 25636634718)) (node (node (lf 2080563207) (lf 16107044965) (lf 2080563207) (lf 2080563207)) (lf 3825639449) (lf 121510733439131) (lf 3359031)) (node (lf 10551960965571011592206) (lf 11953940565911115726914) (lf 125359560868002) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32438747504683) (lf 44535523139655) (lf 132506722107568)) (node (node (lf 7600770206283894702214) (lf 119859250413626) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11879702673) (lf 7852466261) (lf 3350935)) (node (lf 1269787) (lf 1414163272302936090) (lf 68725718605853) (lf 3178821)) (node (lf 15100797073) (lf 113812943986823) (lf 196819158614054) (lf 3539315))) (node (node (node (lf 2885902347) (lf 13087522846) (lf 2885902347) (lf 2885902347)) (lf 129205167022219) (lf 114363102478478) (lf 139104664330421)) (node (node (lf 1543675923) (lf 1876163) (lf 1543675923) (lf 1543675923)) (lf 7718002739) (lf 1777815) (lf 3424537)) (node (lf 87421711769747) (lf 68723570860077) (lf 139103053766813) (lf 3490127)) (node (lf 811043) (lf 13490512009) (lf 1630362445917470762) (lf 3473789))) (node (node (node (lf 17043571204107) (lf 13825064995) (lf 17043571204107) (lf 17043571204107)) (lf 12685025453) (lf 132505178595533) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 138552290541646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 15101272265) (lf 3326245)) (node (lf 8043492070650799079562) (lf 139100905906333) (lf 6375989279) (lf 3473761)) (node (lf 1026919682631073954) (lf 99739700883462732043010058) (lf 68727060930605) (lf 13087408144))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369109520) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3154436103) (lf 113813212455051) (lf 132507057873101)) (node (node (lf 43431850270727) (lf 15033720928) (lf 43431850270727) (lf 43431850270727)) (lf 26941189349415) (lf 132506252353743) (lf 14020102025498824900668)) (node (node (lf 86321931657363) (lf 131956025983066) (lf 86321931657363) (lf 86321931657363)) (lf 16443220149) (lf 52233044189259) (lf 3309867)) (node (lf 10478020865789331144716) (lf 1515697) (lf 106390194929471084095537232) (lf 3408231))) (node (node (node (lf 2617368583) (lf 10201374744) (lf 2617368583) (lf 2617368583)) (lf 12416524455) (lf 5436448781) (lf 13577380161132188991568)) (node (node (lf 96217938927759) (lf 119858445107246) (lf 96217938927759) (lf 96217938927759)) (lf 96218677297294) (lf 12470404363979179180050) (lf 1056865)) (node (node (lf 10671546515) (lf 16913309820) (lf 10671546515) (lf 10671546515)) (lf 3825639449) (lf 120960977617050) (lf 3522871)) (node (lf 10671579287) (lf 1745097) (lf 958565) (lf 3375473))) (node (node (node (lf 110510650499207) (lf 10469810204) (lf 110510650499207) (lf 110510650499207)) (lf 58827026554891) (lf 12322848423588720623686) (lf 63228563054643)) (node (node (lf 44533509398543) (lf 131953878499386) (lf 44533509398543) (lf 44533509398543)) (lf 11879653521) (lf 14832804051) (lf 3547567)) (node (lf 32437539397651) (lf 102816351084699) (lf 68725987057693) (lf 3342661)) (node (lf 1286289) (lf 5436416071) (lf 860233) (lf 3424633))) (node (node (node (lf 10403045515) (lf 15369224222) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 53331750412361) (lf 8658002025)) (node (node (lf 5570224147) (lf 933955) (lf 5570224147) (lf 5570224147)) (lf 98968060313746) (lf 118761350283414) (lf 3391773)) (node (lf 102814874558603) (lf 12685107381) (lf 139103322218653) (lf 3277139)) (node (lf 434221) (lf 14564270217) (lf 129758144512170) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 138548129792016) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 129206509461643) (lf 130307900154029)) (node (node (lf 25840603750411) (lf 15704342563) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899417126) (lf 123709085556881) (lf 139104664395965)) (node (node (lf 954862087519273109) (lf 15369764960) (lf 954862087519273109) (lf 954862087519273109)) (lf 3825524759) (lf 50033349713947) (lf 3440943)) (node (lf 14832345243) (lf 680003) (lf 12987084341976316444752) (lf 3539303))) (node (node (node (lf 9597689991) (lf 10201481240) (lf 9597689991) (lf 9597689991)) (lf 11879653513) (lf 15906480331) (lf 111225898279994892218925104)) (node (node (lf 113810124955787) (lf 128654538260526) (lf 113810124955787) (lf 113810124955787)) (lf 62125695688721) (lf 14698569875) (lf 3195139)) (node (node (lf 48929945346069) (lf 16107061360) (lf 48929945346069) (lf 48929945346069)) (lf 101716906541208) (lf 1810525) (lf 3473723)) (node (lf 10671595673) (lf 1876181) (lf 2007269) (lf 3506545))) (node (node (node (lf 900812294652559497) (lf 10469916700) (lf 900812294652559497) (lf 900812294652559497)) (lf 90068884532266470469812234) (lf 12322848423038629232654) (lf 1666395090623021106)) (node (node (lf 10035389090457605750796) (lf 13826023502) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8855234388183685070992) (lf 16443482325) (lf 3244303)) (node (lf 32437673615379) (lf 103366643761306) (lf 123709890977997) (lf 3342663)) (node (lf 1843353) (lf 7047094345) (lf 132506789159081) (lf 3539321))) (node (node (node (lf 13624369291) (lf 138549069316126) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 62128917192781) (lf 7852466233)) (node (node (lf 10403094675) (lf 119860592590926) (lf 10403094675) (lf 10403094675)) (lf 4094107701) (lf 5973385241) (lf 3440927)) (node (lf 120407194820755) (lf 103916399665309) (lf 9298154428528259072156) (lf 3473755)) (node (lf 1482915) (lf 50033081294923) (lf 68727060930667) (lf 83572547584016)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 3825541159) (lf 8634058123378647646346) (lf 9298240007368016167116)) (node (node (lf 43432789794823) (lf 933923) (lf 43432789794823) (lf 43432789794823)) (lf 97318524510375) (lf 8265082710607389065360) (lf 139104597278908)) (node (node (lf 2080579607) (lf 138553498501216) (lf 2080579607) (lf 2080579607)) (lf 170428060712982) (lf 12765561280206010400794) (lf 3178801)) (node (lf 17044242358287) (lf 1728707) (lf 123709823844560) (lf 3457387))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 15906611405) (lf 132506990739664)) (node (node (lf 113811198697607) (lf 12482797626) (lf 113811198697607) (lf 113811198697607)) (lf 11879702697) (lf 6241820755) (lf 3285391)) (node (lf 10268893333) (lf 32439015923739) (lf 53332555816989) (lf 3326269)) (node (lf 10671562897) (lf 5302181895) (lf 196819561496646) (lf 3424627))) (node (node (node (lf 1812062219) (lf 95668115193886) (lf 1812062219) (lf 1812062219)) (lf 102816082649227) (lf 113813078204559) (lf 7852679221)) (node (node (lf 14027202705) (lf 15033983072) (lf 14027202705) (lf 14027202705)) (lf 63225878454323) (lf 1777875) (lf 3277077)) (node (lf 50031738740763) (lf 33539064504349) (lf 121510733455517) (lf 3359055)) (node (lf 319523) (lf 14027399367) (lf 59930565173323) (lf 3391869))) (node (node (node (lf 42333143965709) (lf 12483584058) (lf 42333143965709) (lf 42333143965709)) (lf 11879686315) (lf 62128917192721) (lf 1693423836420964408)) (node (node (lf 12013756563) (lf 128656685744206) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 5973286937) (lf 3178789)) (node (lf 120409073868947) (lf 16980091061) (lf 6510338079) (lf 3318163)) (node (lf 1482925) (lf 50033081278475) (lf 68726792478765) (lf 10939924496)))) (node (node (node (node (lf 1006706695) (lf 13087473688) (lf 1006706695) (lf 1006706695)) (lf 7046897705) (lf 7315497035) (lf 1974385)) (node (node (lf 113809185431691) (lf 102266258800686) (lf 113809185431691) (lf 113809185431691)) (lf 96768768688294) (lf 1728595) (lf 1056893)) (node (node (lf 10256524826167014998022) (lf 16108003440) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 466997) (lf 121510733373595) (lf 3408183)) (node (lf 1288081172555055126) (lf 1646787) (lf 1876069) (lf 3244397))) (node (node (node (lf 13745036271623) (lf 13087506460) (lf 13745036271623) (lf 13745036271623)) (lf 58827026571307) (lf 44535523139599) (lf 1085497268139327664)) (node (node (lf 7600842263877932630150) (lf 123157785346106) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16174686383) (lf 7852499029) (lf 3416479)) (node (lf 17044376608787) (lf 1414162721943142426) (lf 68725987057749) (lf 3195205)) (node (lf 1843359) (lf 13490512007) (lf 1908841) (lf 3309941))) (node (node (node (lf 5033385995) (lf 113260301500446) (lf 5033385995) (lf 5033385995)) (lf 6862972516324592599178) (lf 114363102445710) (lf 138554908639444)) (node (node (lf 1812111379) (lf 15704342595) (lf 1812111379) (lf 1812111379)) (lf 7717937171) (lf 1728711) (lf 3490073)) (node (lf 102815008792731) (lf 68723570860061) (lf 139103322218709) (lf 3539279)) (node (lf 1368227) (lf 14564335817) (lf 1630362445917274154) (lf 3539325))) (node (node (node (lf 25839664226315) (lf 13825761358) (lf 25839664226315) (lf 25839664226315)) (lf 15906250925) (lf 114912858316945) (lf 68727329366109)) (node (node (lf 1220629) (lf 123159932829786) (lf 1220629) (lf 1220629)) (lf 12685090997) (lf 15101272217) (lf 3375401)) (node (lf 8043618171440365453450) (lf 9298010295745849426076) (lf 1843297) (lf 3490145)) (node (lf 1368103) (lf 99740291179273090748661770) (lf 110016382146554406048989228) (lf 113259361976336))))) (node (node (node (node (node (lf 1138823) (lf 128652524994576) (lf 1138823) (lf 1138823)) (lf 385063) (lf 129207314784459) (lf 132507057873069)) (node (node (lf 25840603766799) (lf 1876003) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349391) (lf 123709085573265) (lf 14020102025498824769596)) (node (node (lf 117108525670547) (lf 14630666330) (lf 117108525670547) (lf 117108525670547)) (lf 9002857885867424759956) (lf 52233044189211) (lf 3326251)) (node (lf 10478164998020038606868) (lf 12617973936) (lf 12987084341976450695256) (lf 3424615))) (node (node (node (lf 4764852231) (lf 15369175064) (lf 4764852231) (lf 4764852231)) (lf 11342766217) (lf 7315628109) (lf 13577380161132188991536)) (node (node (lf 113810124972175) (lf 123156980039726) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 12470512450370236071954) (lf 8657969249)) (node (node (lf 10671546503) (lf 131957099724906) (lf 10671546503) (lf 10671546503)) (lf 3825541145) (lf 120960977551514) (lf 3359035)) (node (lf 10671579279) (lf 1876169) (lf 1876195) (lf 3441009))) (node (node (node (lf 756688309946753158) (lf 15369207836) (lf 756688309946753158) (lf 756688309946753158)) (lf 58827831861259) (lf 12322785372643846045710) (lf 1666395641519816786)) (node (node (lf 10035244958226898321416) (lf 12483182650) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 16174686377) (lf 16443416787) (lf 3383707)) (node (lf 50029725442067) (lf 846779546229620890) (lf 68725718491165) (lf 3162439)) (node (lf 1843357) (lf 5973286983) (lf 860201) (lf 3449251))) (node (node (node (lf 11476787339) (lf 128653464518686) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 62128917192783) (lf 8658001977)) (node (node (lf 3422773267) (lf 1597554) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 1777753) (lf 3490077)) (node (lf 120407060603019) (lf 12685107373) (lf 139103053717661) (lf 3342675)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 129758144315562) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 85772107743256) (lf 1204363) (lf 1204363)) (lf 95668787273890) (lf 129207314768011) (lf 139104396091597)) (node (node (lf 43432789794827) (lf 15704809578) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417102) (lf 132506252353737) (lf 139104127525053)) (node (node (lf 1237015) (lf 128657893703776) (lf 1237015) (lf 1237015)) (lf 3422871575) (lf 12765570287955625001034) (lf 3457327)) (node (lf 14832345237) (lf 811075) (lf 15101305049) (lf 3359083))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 13758980237) (lf 132507057856721)) (node (node (lf 113811198697611) (lf 131953073193006) (lf 113811198697611) (lf 113811198697611)) (lf 11216124826914660876304) (lf 981901281160872082) (lf 3219847)) (node (node (lf 48929945346057) (lf 138554572243056) (lf 48929945346057) (lf 48929945346057)) (lf 1531963) (lf 53332555817045) (lf 3506491)) (node (lf 10671595665) (lf 1026937276964864194) (lf 7047241799) (lf 3539313))) (node (node (node (lf 1138699) (lf 138548935098396) (lf 1138699) (lf 1138699)) (lf 102816082665643) (lf 114912858300615) (lf 2007157)) (node (node (lf 10035389090457605750792) (lf 14630469699) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1466419) (lf 14832803989) (lf 3375377)) (node (lf 50029859659795) (lf 846779546229620890) (lf 139103322218715) (lf 3162443)) (node (lf 1843345) (lf 5436416009) (lf 131957033566376) (lf 3187075))) (node (node (node (lf 13624500363) (lf 11677319203) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 53331750395921) (lf 8657903673)) (node (node (lf 12013707411) (lf 123159127523406) (lf 12013707411) (lf 12013707411)) (lf 7852204085) (lf 6510288969) (lf 3473695)) (node (lf 102815008776331) (lf 139100906021045) (lf 9298167940976408625308) (lf 3490139)) (node (lf 1417385) (lf 58829174317131) (lf 62129722712141) (lf 85771570872336)))) (node (node (node (node (lf 1597587) (lf 95667712540696) (lf 1597587) (lf 1597587)) (lf 7046766631) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 43433863536647) (lf 1335410) (lf 43433863536647) (lf 43433863536647)) (lf 97318524510351) (lf 8855378520966094717072) (lf 139104060407996)) (node (node (lf 1677910023) (lf 15704342629) (lf 1677910023) (lf 1677910023)) (lf 170427658059798) (lf 12765570287405265141786) (lf 3162419)) (node (lf 52228882915351) (lf 1859779) (lf 1859683) (lf 3506539))) (node (node (node (lf 11208417415) (lf 95667980976156) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 15906480269) (lf 132506990739632)) (node (node (lf 113811198828687) (lf 13087752250) (lf 113811198828687) (lf 113811198828687)) (lf 97318524493969) (lf 7852433491) (lf 3293443)) (node (lf 10268893321) (lf 1414163272303001642) (lf 68725718605909) (lf 3350935)) (node (lf 1302681) (lf 12027628456416746422278) (lf 196819561496614) (lf 3473779))) (node (node (node (lf 2885804043) (lf 102265185058846) (lf 2885804043) (lf 2885804043)) (lf 129205167055019) (lf 114363102478534) (lf 68727329415221)) (node (node (lf 7674638247921714299016) (lf 1876035) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225475784723) (lf 1777863) (lf 3277079)) (node (lf 50031738707987) (lf 68723570860085) (lf 139103053766861) (lf 3440975)) (node (lf 352291) (lf 14564270279) (lf 59930565173291) (lf 3416479))) (node (node (node (lf 918828892453707914) (lf 1597475) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992683) (lf 101553901283135817486237712) (lf 1693423836420833336)) (node (node (lf 14161240211) (lf 131955220676686) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 15101272277) (lf 3195173)) (node (lf 120409073868939) (lf 16980091053) (lf 6376087631) (lf 3375457)) (node (lf 1876141) (lf 58829174300683) (lf 59930564993069) (lf 95667175669776)))) (node (node (node (node (lf 2617319431) (lf 113259898847256) (lf 2617319431) (lf 2617319431)) (lf 7046766601) (lf 5167996941) (lf 62129722695761)) (node (node (lf 87420906365063) (lf 11677491246) (lf 87420906365063) (lf 87420906365063)) (lf 792729753094504590) (lf 63228026200147) (lf 8658067569)) (node (node (lf 10268893331) (lf 933989) (lf 10268893331) (lf 10268893331)) (lf 3825541145) (lf 120410684874907) (lf 3424567)) (node (lf 1288081172555055118) (lf 1679555) (lf 827491) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 113260167282716) (lf 22541666230281) (lf 22541666230281)) (lf 58827831877675) (lf 44535523106831) (lf 64329148555347)) (node (node (lf 7600842271574514024582) (lf 12483076154) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030849681) (lf 6241820693) (lf 3449251)) (node (lf 17044376608779) (lf 103916399648939) (lf 53332555767837) (lf 3227973)) (node (lf 10537345169) (lf 13893165191) (lf 925801) (lf 3252619))) (node (node (node (lf 5033517067) (lf 119857371365406) (lf 5033517067) (lf 5033517067)) (lf 8633859947400709554314) (lf 113813011087502) (lf 138554908639412)) (node (node (lf 3422724115) (lf 15705071722) (lf 3422724115) (lf 3422724115)) (lf 92487031319405306755432466) (lf 14161600663) (lf 3522841)) (node (lf 120407194837147) (lf 68723570810909) (lf 123709890928797) (lf 3211601)) (node (lf 1400995) (lf 15638077641) (lf 1630361895557480490) (lf 3359103))) (node (node (node (lf 43431850270731) (lf 14630469667) (lf 43431850270731) (lf 43431850270731)) (lf 15906349229) (lf 123709085573321) (lf 68727329235005)) (node (node (lf 15944596496403) (lf 14630559834) (lf 15944596496403) (lf 15944596496403)) (lf 12416622741) (lf 14564270233) (lf 3162411)) (node (lf 51129237069845) (lf 12685090993) (lf 53332690051161) (lf 3514795)) (node (lf 3154452519) (lf 99740291233316286277107722) (lf 110016824868412175078228012) (lf 119856431841296))))) (node (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 3154436103) (lf 129207314800843) (lf 139104127639757)) (node (node (lf 43432789811215) (lf 1335397) (lf 43432789811215) (lf 43432789811215)) (lf 26941189316623) (lf 132505178595473) (lf 14020102025498287898684)) (node (node (lf 810733705035423890) (lf 138553095848026) (lf 810733705035423890) (lf 810733705035423890)) (lf 3825623079) (lf 51133398278219) (lf 3359023)) (node (lf 10478164998020038606860) (lf 581699) (lf 12987084341976450695248) (lf 3457383))) (node (node (node (lf 4764917767) (lf 128653061865496) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 14027432139) (lf 13577380161132188794928)) (node (node (lf 113811198713999) (lf 11677769774) (lf 113811198713999) (lf 113811198713999)) (lf 26941189365777) (lf 14698586323) (lf 3162371)) (node (node (lf 711652314142883974) (lf 15704408170) (lf 711652314142883974) (lf 711652314142883974)) (lf 12416622745) (lf 990912328639266970) (lf 3391803)) (node (lf 10671546511) (lf 1745101) (lf 1908965) (lf 3457393))) (node (node (node (lf 900812294115631238) (lf 128653330300956) (lf 900812294115631238) (lf 900812294115631238)) (lf 90067113590792198824411146) (lf 12322848423588720623630) (lf 1666395641519816754)) (node (node (lf 10035389073414974177288) (lf 138550948364346) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 132503030800529) (lf 14832836821) (lf 3326217)) (node (lf 32437539397643) (lf 103366643826858) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 1253521) (lf 7047028807) (lf 7584161865) (lf 3473785))) (node (node (node (lf 13624270987) (lf 131951999451166) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 53331750412305) (lf 7852597337)) (node (node (lf 5570256915) (lf 16912449603) (lf 5570256915) (lf 5570256915)) (lf 3825639475) (lf 6510288981) (lf 3359007)) (node (lf 120409073885339) (lf 12685107357) (lf 139103053652125) (lf 3359067)) (node (lf 1384611) (lf 8560262142083443769480) (lf 129207784521898) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 86871619387416) (lf 1335435) (lf 1335435)) (lf 92370185240710) (lf 8043708269824413548682) (lf 139104396091565)) (node (node (lf 43433863536651) (lf 16107044899) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899384334) (lf 123709085524113) (lf 139104597410012)) (node (node (lf 17044108140563) (lf 131956428636256) (lf 17044108140563) (lf 17044108140563)) (lf 170428060811302) (lf 12765570287955625000986) (lf 3506479)) (node (lf 121508719730837) (lf 1630403) (lf 15101305041) (lf 3391851))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 14832771277) (lf 132507057856689)) (node (node (lf 96217938911367) (lf 11677876270) (lf 96217938911367) (lf 96217938911367)) (lf 11879702701) (lf 1744981) (lf 3227907)) (node (node (lf 10330573028832560988180) (lf 16912449650) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 33539064487963) (lf 53332555817037) (lf 3522875)) (node (lf 1302685) (lf 1630279) (lf 7047241767) (lf 3359091))) (node (node (node (lf 1006739467) (lf 10603487262) (lf 1006739467) (lf 1006739467)) (lf 129204361732267) (lf 114912858300559) (lf 8389566579)) (node (node (lf 11879456911) (lf 14631329882) (lf 11879456911) (lf 11879456911)) (lf 3959857203) (lf 9003002018649834406036) (lf 3490065)) (node (lf 32437673615371) (lf 102816283967642) (lf 123709890977949) (lf 3244363)) (node (lf 1008893188419813520) (lf 7047159881) (lf 128108407095464) (lf 3219847))) (node (node (node (lf 15944059559947) (lf 11678277678) (lf 15944059559947) (lf 15944059559947)) (lf 7315267629) (lf 62128917192777) (lf 7047159865)) (node (node (lf 10403111059) (lf 13825253454) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 53332287234073) (lf 3490079)) (node (lf 120407194820747) (lf 139100906021037) (lf 6510338139) (lf 3539291)) (node (lf 1482921) (lf 58829040082955) (lf 62129722712109) (lf 86871082516496)))) (node (node (node (node (lf 873787397950750854) (lf 102264782405656) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825606697) (lf 5436448843) (lf 9298226494919463764140)) (node (node (lf 43433863667727) (lf 16912449571) (lf 43433863667727) (lf 43433863667727)) (lf 96218744414351) (lf 8855446076609906966672) (lf 1056863)) (node (node (lf 2080563219) (lf 15705350250) (lf 2080563219) (lf 2080563219)) (lf 1515577) (lf 121510733439179) (lf 3309875)) (node (lf 1288046537603203086) (lf 630857) (lf 7718396003) (lf 3539307))) (node (node (node (lf 13356032135) (lf 102265050841116) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 1695823) (lf 132506990543024)) (node (node (lf 6420178585566483398790) (lf 113262180548666) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849705) (lf 6241853525) (lf 3326211)) (node (lf 7969822186296669536392) (lf 1414163272303001626) (lf 68725718605901) (lf 3547567)) (node (lf 1302673) (lf 13893181639) (lf 196819561267238) (lf 3506547))) (node (node (node (lf 5033287691) (lf 10603749406) (lf 5033287691) (lf 5033287691)) (lf 129204361715851) (lf 936862535504150670) (lf 112434676543674628493180980)) (node (node (lf 1204243) (lf 1597541) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 14564253847) (lf 3375385)) (node (lf 85232590957988797898440714) (lf 33539064438813) (lf 121510733389981) (lf 3457359)) (node (lf 417827) (lf 15638012103) (lf 1630362445917470794) (lf 3441021))) (node (node (node (lf 1171471) (lf 1597603) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 123709085573325) (lf 1693423835615526968)) (node (node (lf 14161436819) (lf 13825359950) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 14564368537) (lf 3309861)) (node (lf 6862900449933387776138) (lf 16980091037) (lf 6376087583) (lf 3440993)) (node (lf 1876149) (lf 58829979607051) (lf 68727060930637) (lf 102264245534736)))) (node (node (node (node (lf 4764803079) (lf 119856968712216) (lf 4764803079) (lf 4764803079)) (lf 89464347826477860678582280) (lf 6241787981) (lf 62129722695729)) (node (node (lf 96216999387271) (lf 13087653934) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688270) (lf 63227623530515) (lf 8658067553)) (node (node (lf 10671562903) (lf 1876082) (lf 10671562903) (lf 10671562903)) (lf 466985) (lf 120960977617098) (lf 3473719)) (node (lf 1288081172555022350) (lf 1745091) (lf 860261) (lf 3342701))) (node (node (node (lf 9740205152083657170950) (lf 119857237147676) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 32438747488267) (lf 52232104534087) (lf 64329148555315)) (node (node (lf 1187857) (lf 15369453626) (lf 1187857) (lf 1187857)) (lf 16174686381) (lf 7852433429) (lf 3482023)) (node (lf 32437673631771) (lf 103916399648923) (lf 68725987057741) (lf 3260741)) (node (lf 1286297) (lf 927851487757353094) (lf 7584161865) (lf 3375481))) (node (node (node (lf 80396297311661228071944203) (lf 123155906297886) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 8633913990596238000266) (lf 1712209) (lf 134705476960436)) (node (node (lf 1812127763) (lf 16107044931) (lf 1812127763) (lf 1812127763)) (lf 102816485367955) (lf 1728663) (lf 3244315)) (node (lf 102814874558611) (lf 11658617006051033448476) (lf 139103322218701) (lf 3244369)) (node (lf 1466531) (lf 14027399305) (lf 130307900137643) (lf 3383707))) (node (node (node (lf 17043571204103) (lf 14631067738) (lf 17043571204103) (lf 17043571204103)) (lf 15906218125) (lf 132505178595529) (lf 68726792364093)) (node (node (lf 29139004497941) (lf 15369715802) (lf 29139004497941) (lf 29139004497941)) (lf 16443187381) (lf 1008925627771322520) (lf 3244331)) (node (lf 51131384569883) (lf 1548473) (lf 53332690051153) (lf 3539297)) (node (lf 3154452519) (lf 120410416455883) (lf 110016824881924623227781164) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c63ff82ab1149 0x24ce0e981d90b69 0x116249ac3db0759 0xa3249bc45d07a6) (w 0x1f7c3c04939810a 0x24f63ef86e69277 0x20a249fc7c50e15 0x2da4a0c90f09e2)) (q (w 0x11ec22c494380ca 0x251e3e287c2928b 0x25263e187c50f49 0xeb24a5c1531175) (w 0x1f7c38344fd89fa 0x1dda4a7c7bf129b 0x16244a8c7c30f8a 0x25562de867092a7))) (q (q (w 0x1a624abc93d0ee9 0x1efa4acc6c50fba 0x1f7c3ee495b8fbe 0x257e34c877512bb) (w 0x24ec3df49618b12 0x258e2de89550b66 0x1fba4b2c7df0e49 0x1bda4b3c86708e6)) (q (w 0xe640f287410ee6 0x25ae35f878692d3 0x25743df496d8b72 0x1c624b7c69912bb) (w 0x101c28f495b92b6 0x25ce12a834692e3 0x25d61c883950bc1 0x25de0178067002d)))) (q (q (q (w 0x1e8a4bcc4271269 0x1f763ee897b8fbe 0x11ee23d84810759 0xe24bec9510ce9) (w 0x1bc24bfc44f07be 0x1ef43cd49818d86 0x17f61cc85fd0e7a 0xa8a4c1c77d0d9d)) (q (w 0x814145498584aa 0x262611b834a930f 0x21224a6c94d0f45 0x1a624c5c9030a66) (w 0x1b0c3f447e78fce 0x1bb2378c6f10d32 0x116a4c6c70d0f52 0x95442a498f875e))) (q (q (w 0x11cc2c4499190a6 0x26560a9819c9327 0x265e2b7857310b9 0x265c47d857710bd) (w 0x2666120828c932f 0x173a38ac7cd0e29 0x11e41d6499b87ae 0x267e1e983bf133b)) (q (w 0x67a4d0c98d0339 0x9dc34849a38226 0x180431949a584ea 0x26a630085e0934f) (w 0x7e24d5c367118d 0xddc4d549ad864e 0x26be36287d09357 0x1d5a4d8c77d0ef5))))) (q (q (q (q (w 0x1df43ac47578f52 0x26ce35e871c8eb3 0x59400b49b58626 0x1f7c3b349b782c2) (w 0x1b0439649b98eea 0x26f63ea87269377 0x26ec3b649bf8dd2 0x233c43f80169377)) (q (w 0x226447480169383 0x220c46980169387 0x22d44398016938b 0x272623e83ac938f) (w 0x27224e5c4ab002d 0x1f8c34c49c98a96 0x157c2ad83ac8fc7 0x26b619489ac939b))) (q (q (w 0x273e2aa83ff0a49 0x23aa27bc4f709f9 0x23aa27ec8a3016a 0x1c324e8c9c10156) (w 0x2ac47649d38d7e 0x2d445249d5938a 0x272c29449d791da 0x2766270845c9397)) (q (w 0x5da4edc4770759 0x5a4eec011002a 0x277e1d688899112 0x27860b5816f002d) (w 0x278e1c883930a3d 0x2796485856f11fd 0x279e489856f120d 0xc4a4f4c7df0e31)))) (q (q (q (w 0x1c824f5c67512b6 0x27b637783130d82 0x27be2d485ab0d1d 0x1baa4f8c97b0dcd) (w 0x27b40cb49f39366 0x18a436187ac93eb 0x27e63d487e493ef 0xa3c386c6990e1a)) (q (w 0x27f6361871093f7 0x15541d649ff851e 0x280e3ea87d29403 0x161a377c6c10ddd) (w 0x26b23bdc6c10ef6 0xd941b489231132 0x281e15781f8940b 0xe62504c0b5053d))) (q (q (w 0x77c1a34a0b8e72 0x16ac3484a0d83ba 0x28344d68a0f8b52 0x248c44c81f8941b) (w 0xc9c1948a0d1133 0x79435c86f89423 0x1be620485248d73 0xd1a503c2b3140d)) (q (w 0x284e1b2838504e6 0x6a250ac3690691 0x2a44504a1782e2 0x5a44e04a198156) (w 0xa6a50dc17102da 0x5a400b4a1d84aa 0x9542f24a1f82da 0x288e05a81a89443)))))) (q (q (q (q (q (w 0x1c6a512c2bb0709 0xc5419b8a27937a 0x28ae20480169453 0x1d4a4bec97d0b15) (w 0x1da2516c7750fbe 0x1a6c4354a2f8faa 0x28ce4f981969463 0x273251ac3b708b5)) (q (w 0x120c24688cb11e2 0x28e63ab86ec946f 0x1c7251dc6a310bd 0x19c05b493f927e) (w 0x1d5251ec45b08aa 0x15e442947558f8a 0x102428f4a3f9142 0x290e2de85b69483))) (q (q (w 0x2916437889f002d 0x291e465887b002d 0x21a4524c59710c9 0x29362cb890c9497) (w 0x293e52585731222 0x20bc43585430b15 0xbdc0844a5190be 0x218c2b9890a94a7)) (q (w 0x220c2b9885094ab 0x2966129829e94af 0x296e147898d033d 0x173a4cfc99f0c71) (w 0x297631b863507ba 0x243a52fc6f1033d 0x18e2530c6a10d46 0x1262531c3db07c2)))) (q (q (q (w 0x116c22e83db084e 0x299e35f87a694cb 0x2104489853911f5 0x9d413e85e494d3) (w 0x16a4218861894d7 0xe8c1d3849894db 0x29c62de862294df 0x1efc539c7df0f19)) (q (w 0x29de4a4867694eb 0x17ac34b85bd0c46 0x7b40f9832a94f3 0xfa424d852894f7) (w 0x29fe24d84e294fb 0x3cc1714a81875e 0x1892541c3470696 0x16f41488a85929a))) (q (q (w 0x81404285eb0556 0x93452e88a5121e 0x1a5c541823704ee 0x1eca543c90b1106) (w 0x191c3948a898f8a 0x2a2e1ad82d9066e 0x210454388bb027e 0xca419389ad10be)) (q (w 0x242c44181b5037e 0xe0c488864f0b2e 0x9dc30b4a8786fe 0x18e431a829b0862) (w 0x7ec102890f114a 0x19cc18785bb0b7a 0x1b1435d87bf0e36 0x1a5c32387af0f62))))) (q (q (q (q (w 0x193c48685971216 0x59c0e74a8d9226 0x109c2094a8f932e 0x2a4e22d8a9188ba) (w 0xa842ba803711da 0x5c450f81a511f6 0x2a1c53d825d151e 0x243444188d3017e)) (q (w 0x138a543c0690706 0xd428e89eb09ca 0xef4150845d03f6 0x97447689c5014e) (w 0x29ec089857902e6 0x71c42f89971042 0x1a454387ff036e 0xb6445d8349068e))) (q (q (w 0xe0c1bf8a8d059a 0x193c44183170d2e 0x2292543c9131222 0x2a3e102890f0576) (w 0x1c6c339830f0b7a 0x1ec436286bb0f7e 0x1a5c3238a8d0f5e 0x244c327890d0b2e)) (q (w 0x2a5e4bd878c952b 0x17ac54cc635121d 0x29d43394a9b8bd2 0x1a5c2f585bd0bb2) (w 0x2a7e3ef87ae953b 0x1a04550c5e90c69 0x19d4339857d0b76 0x2a8e3e887bf0d2e)))) (q (q (q (w 0x18e431a84310c2d 0x116a552c1f10462 0x13f44758aa7877a 0x116a554c171143e) (w 0x5cc00b83bd0166 0x15c44cb885b10b2 0x233c5544aab8ae6 0x15c42b78aab02e2)) (q (w 0xef45484aa98502 0x286c27e88eb119e 0x2a5c2ec4a9182e2 0x219c2f585bd0c46) (w 0x2a44555c8651496 0x9741408aa908be 0x15c42b7869700d2 0x2a4611b81dd0ae6))) (q (q (w 0x1042554c6971555 0x148c2948aab8852 0xa0427e80b5155b 0x14a426d845c955f) (w 0x15cc2b8899710b6 0x2ace111820c9563 0x138a55ac3bd0071 0x138a55bc38f0726)) (q (w 0x14a41ff845309ee 0x29c255cc4ab023a 0x219c3d18abb8bd6 0xeb43d7847f0d8a) (w 0x117c24d84a70c8a 0xef4090845b09c6 0x13dc434864f0d2e 0x59c1a74abd90b2))))))) (q (q (q (q (q (q (w 0x8dc16682d910aa 0x1e343d785dd0c8e 0x13c433a87bf0d8a 0xfa41ff8abd101e) (w 0x216c34b83bd08ba 0x15cc434864f0ae2 0x2b0653987d0957f 0x219c2f586810bae)) (q (w 0xeb41db845b08fe 0x12ac291852b0aa6 0xfa420483ff002e 0x1a5c55f89b71562) (w 0x216c52b8a55132e 0x21a432788590ae2 0xd3c42a4abf8ae6 0x191c11b82cd05b2))) (q (q (w 0x1b143c687af0bba 0x203c27886750f7e 0xfa420480171572 0x21642b8885b0d2e) (w 0x219a561c57310d2 0x117c1d6847f1576 0x2aee42c8697085e 0x1e8c55d84db1479)) (q (w 0x1ebc04d80ad0d8a 0x12ac2538645002e 0x2b0c29485250936 0x21642b8885b136e) (w 0x2b162b988690c9e 0x1914563ca9f0f45 0x115424d84a71576 0x21a432785290a4a)))) (q (q (q (w 0x17a431b88669577 0xa3c2eb82a50556 0xeb2564c7070f1a 0x138c1f38acb894e) (w 0x19d433984e50b76 0x113c56486c50f7e 0x216434b83e907fe 0x1f5438d4ac980ee)) (q (w 0x191c1878acd8f62 0x59c42a8acf85b2 0x1fbc1028ac91576 0x284015802f10a6) (w 0x2afc56283bd0166 0x216c52b8a55132e 0x15cc434864f0ae2 0x8dc1668346957f))) (q (q (w 0x1a14148830f06a2 0x1aec3e887090e36 0x1a5c3d787b10d8a 0x131c217856c958b) (w 0x191424d84e30a3e 0xbc0bb8455158a 0x18c05b8007077a 0x2b461028077132e)) (q (w 0x2aee55d84db0a51 0x191c34289af0f5d 0x26be34b82d906b6 0x2cc0508ad110a5) (w 0x216452b8063002e 0x20bc4d7885502e6 0x2b464cb886b10d2 0x5c569c3bd08b9))))) (q (q (q (q (w 0x2aec0b98ad102ea 0x216452b8a55132e 0x193c41789af10aa 0x162a568c86b10d2) (w 0x13c44be4ad592a2 0x2af422d880f08be 0x15c442d8697077a 0x150c2b988690c9e)) (q (w 0x2aa455281f892fb 0xd2411b82fb06fa 0x4740788a7b069e 0x131c22d84e308be) (w 0x5cc25585230ada 0x29541ff897d002e 0x216c568840910b2 0x26bc42a8a570ae2))) (q (q (w 0x219455f882f0a86 0x292c434864f062e 0x265c543857310d6 0x17a4319886686fb) (w 0x19cc34085bb0b7a 0x1ebc36287bf0fa2 0x113407c82cd0c8e 0x15b4266837d09c2)) (q (w 0x5c25581730a46 0x295c52a869712fa 0x193c4d7885510b2 0x2b441ff840910d2) (w 0x21ac55f882f0a86 0x216c18b88651496 0x265c54385730ae2 0x1c0b98ac286fb)))) (q (q (q (w 0x2af61028ac89553 0x28401588530fde 0x2aa400b89770166 0x2b44204837d08a6) (w 0x20bc2a189af10aa 0x292c434864f157e 0x21ac432885b10b2 0xc5c4cb8a5514ae)) (q (w 0xdf654385730ae2 0x278c294815d0ad9 0xe441c9839d073e 0x2b0e2a189ae92ef) (w 0x79c0f581b50655 0x15bc4e88977002e 0x2c40558a870ae2 0x131c2714ac986fa))) (q (q (w 0xffc229856d15af 0x5ac25585290a46 0x9741a34ad98246 0x29ec1bf82cd15b7) (w 0x22e456281b50c8e 0x193c2cb8543135e 0x13f4482883f040a 0x15bc18b8ad91202)) (q (w 0x2ac03b8a870ae2 0xdf45648013016a 0x19da562c37d035e 0x1945554ac98f7e) (w 0x5c41a785290a46 0xb3416c849b116e 0x2aae46586470c8a 0x23d44d682bf1545)))))) (q (q (q (q (q (w 0x19cc27885bd103a 0x1ebc36287bf0cea 0x23dc32785971556 0x21ec47588f111e6) (w 0x15bc18b8697158a 0x2a8e1be8a870ae2 0x22dc0b8837f0691 0x1ebc32382cd05b2)) (q (w 0x13c433a87bf0d8a 0x193c2cb81b5103a 0x1a5c47588f311ee 0x2b162b8856f062e) (w 0x2b760928123002d 0x2b7e29481a90812 0xef42c5845f08b5 0x5bc41b80170a86))) (q (q (w 0x126c56f817102d6 0x165c323864505b2 0x18dc4924ae18d2e 0x162c2f4845f08e6) (w 0x211c40285430d02 0x18dc4954ae38d2e 0x162c2f485eb08be 0x2b8442585430d02)) (q (w 0x1ebc3e9877715c6 0x1f0c36286bb0d7a 0x1a5c33a87bf0f82 0x266e2d3899a95c3) (w 0x11cc4958aa50c72 0x185a571c45f08b6 0x18d423c8ae58b52 0xe8430b4ae78c72)))) (q (q (q (w 0x2b9c2d385cf14ba 0x29e44934ae7954a 0x20245718ae71256 0xc5c53d8ae10c9e) (w 0x2b140db8383035e 0xdf44bb8a871546 0x2a8e54384f114f3 0x2b860f381eb0655)) (q (w 0x2b8e17982fb0691 0x1a04574ca030f81 0x25042de85eb0ce6 0xe0c53c8ae70afa) (w 0x209c53d882b0c9e 0xc5c34b8ae11546 0x6d41be8a87158a 0x2a441a34a7986fa))) (q (q (w 0xe0c1bf8ae70692 0x191c16682d91172 0x19d43df86c50f5e 0x6d440f8a7b09e2) (w 0x240448285970c9e 0xc5c34b8ac514f2 0x29e61be8a870ade 0x7ec10282a11161)) (q (w 0x1efc36287810b6a 0x2b9c49685bd0cee 0x29ec416838309e2 0x23e418b8697036a) (w 0x24a449785970ae2 0x2a8e0d78ad89523 0x2b1605580b11386 0x29e44f388f91522))))) (q (q (q (q (w 0xdf61be8a870ae2 0x2ac0588aa3002d 0x6a426f8ade94f3 0x299428e84e2950f) (w 0x81415088a49523 0x24fc1874aa383f6 0xb34570c29115bf 0xa42573c349046e)) (q (w 0x9045704aeb927e 0x9d412e4ae185b2 0x2bbe1a4834f15db 0x2bc605580b1143e) (w 0xd241a7806515d9 0x23b42ba88fa95db 0x234c578817115e7 0x1a9a57ac88315da))) (q (q (w 0xc3798af78f9a 0x8ec1218af983ca 0x8d42dd867295f7 0x243c36282c50f7e) (w 0x2bec1488a9d0e0e 0xd1c1b181f90422 0xac0188a1304ba 0x265c0b989c50032)) (q (w 0x193c576806315ea 0x2b8416d82d11176 0x242c48989110b2e 0x1a5c46889091106) (w 0x75c140807706fa 0x194433a4af5859a 0xfbc1cc84e915fb 0xc08d82430bba)))) (q (q (q (w 0x1acc39c86ab0daa 0x1d1c3a486a90d5a 0xf1c01383b50e8a 0x16d42dc859f070e) (w 0x1e3c38e87850626 0x1b1435d86bd0f7e 0x1a5c38387090e16 0x46e2cb85730ae2)) (q (w 0x22dc42a80a50fed 0x286c04e87fc87df 0x28400b46ad82e2 0x216442d87ef02e6) (w 0x18c356899714ae 0x15c42b783ef069e 0x6457d46ad8ae6 0x6941408857016e))) (q (q (w 0xb340eb834f00c6 0x21cc53c46b3846e 0x22dc45c8855116a 0x1b562b985710ade) (w 0x235c4308af111dd 0xaa436a86b3110e 0xa3c11b86ad017e 0xb6c168811b0522)) (q (w 0x75c140807715c2 0x46e2b98571059a 0x23dc48288e514f1 0x46c356c89510d2) (w 0x2bd42b785710ae6 0x219457888c08237 0x15c42b982d911e6 0x243446e888d124e)))))))) (q (q (q (q (q (q (q (w 0x46e16682810236 0x2442359c4f10ce9 0x1c2c14782a5151a 0x46c187871d0d7a) (w 0x113c31c474980ee 0x1bcc32981e4951b 0x86425187610d52 0x16d41c585a3096a)) (q (w 0x2bc62cb864b0c8e 0x35c5788a791209 0x77c17a82e3002a 0x2c450d834f0696) (w 0x193c2cb8aaa95e3 0x2bc447c88f711d6 0x1e1c38d86bb0f62 0x8dc0ea871f0d7e))) (q (q (w 0x15c42b7828f04ca 0x1af438582910e92 0x1dc08d830f0e3a 0x23cc53c89009557) (w 0x15c42b788dd111a 0x90455586d495e3 0x1af4385829115e2 0x1dc08d830f0e3a)) (q (w 0x193c3234aab8e92 0x2aac4358a4b10d2 0x1aec3d887490ae6 0x46e08d830f0e36) (w 0x26bc5688aa90da9 0x193c00b882f0a86 0x21a405980ad157e 0x21ac432885910a6)))) (q (q (q (w 0x265c2b8857310b6 0xd223a4ca5714aa 0x1f44078868506a2 0x1c6427286c509c6) (w 0x114c089831313d6 0x148c29488210a56 0x234c34b81731572 0x15e447689110c9e)) (q (w 0x1f543d84aa98956 0x2aa456788ba9557 0x23b405980ad138a 0x217c48885790c9e) (w 0x293c3a48913114a 0x2aa608d899714aa 0x27140b584ab1559 0x15d405480af11f6))) (q (q (w 0x234c4eb88a5086e 0x5ac2558aae955b 0x13f445080af148e 0x256c1874aaf9432) (w 0x3e427882cd0cea 0x2ae4291818d102a 0x5ac09184ab15b2 0x21bc45880170c9e)) (q (w 0x2d405888af1152 0x13f450c8977155e 0x2aa4556856f0ae2 0x1efa08dc6970236) (w 0xb3433a8647153e 0x63440a80f909e2 0x12ac56c8ab90a46 0x165c327816b0246))))) (q (q (q (q (w 0x22a443788b1002e 0x2d405888ab115e 0x13f450c8977155e 0x1a5c556856f0ae2) (w 0x191c5668310831b 0x185c31b890e9553 0x8dc14a8275153a 0xb6445d8349069e)) (q (w 0x113c0898aa9059a 0x2ae4294882107fe 0x193c48688d314aa 0x271425589111226) (w 0x15e447680ad0166 0x293c3a488a510be 0x46c102818d132e 0x210454588ba953b))) (q (q (w 0x4e4545c9b702e6 0x2cc05689c5153a 0x24442bc864f11da 0x234c48988a510be) (w 0x265c52b8a4f0e92 0x46e08d8205031a 0x20820c6c2410521 0x2a760da87498642)) (q (w 0x2b3e3238acd0629 0xa4438786ef032d 0x5cc00b801915f6 0xb6416d83091176) (w 0x2424468888100ee 0x18c09c888311a6 0x2b4638482908613 0x45c08c86bb15f6)))) (q (q (q (w 0xc243238acf0f62 0x2424468888100ee 0x234c54589c48613 0xc22545c1391106) (w 0x2a2c05988a5040a 0x15e4476859700c6 0x2a6c1a886828613 0x16d415285bb070a)) (q (w 0x1f443848783051e 0x1ebc3d886c50d76 0x2bb445d4a8b8d2e 0x2a2c32382cd05b2) (w 0x220c03b88a5040a 0x2712545c90d0b2e 0x2ae454580b3015a 0x217c2bc88ed0612))) (q (q (w 0xc8441081b5132e 0x2444327831f0636 0x234c4858913121a 0x5a184c11b06fa) (w 0x295c42c880f1572 0x2a2e05a80ad14aa 0x2a6e42d88cb155d 0x2abe2a189af10a9)) (q (w 0x26dc00b882f02e6 0x265c52b88591516 0x2a6c05a80b3015a 0x15cc2b8856f0502) (w 0x203c0e380b6959f 0x20f2578c1a500c6 0x57405886d51586 0x16d236ac57102e2)))))) (q (q (q (q (q (w 0x8d436285bb0f02 0xe0434281f90fa2 0x1a5c1a8836506c6 0xb345098ada95eb) (w 0x1c2435d87b10c8e 0x2bd41c282a5051e 0x6fc0bb882f0a86 0x2954429880f040a)) (q (w 0x2401580310daa 0x1dc1be8af1000e 0x46c1908acf0ae6 0x217236ac0630612) (w 0x15cc2b786d5034a 0x2b6440f46d58612 0x2b660da81af103a 0x29e456dc1b51025))) (q (q (w 0x2072578c977148e 0x2bc40558af5836a 0x28aa56ccad913a2 0x216c4078abb1572) (w 0x265c52a8a5710b2 0x2bb45574a2b95b2 0x129c0df8a53105e 0xffc27b84e3026e)) (q (w 0x295442d880f1576 0x2b3c2b98571132e 0x2c457a4a538b2e 0xcc015802f14a6) (w 0x28ac00380090016 0x15c42b7837d0daa 0x46c19083090ae6 0x2b1447c411b8b2e)))) (q (q (q (w 0x46c4f3886b0dab 0x46e18485730ae2 0x219236ac6d513cd 0x2234479890114f2) (w 0x193c36a4a2b91ba 0x294e327886a8dab 0xfa42eb46d58daa 0x28ac36a811a94f3)) (q (w 0xc242b785710ae6 0x15cc2b8856f0d5a 0x1a9c001411b8612 0x26f43c143098d52) (w 0x28ae19083128d5b 0x2abe362878d0bb5 0x60c37980fd0611 0xaa4060807b03ca))) (q (q (w 0x3061458291054e 0x26d20c1c64f0c91 0x9cc12f49b58642 0x2b163ea87089577) (w 0xa8c4524acf8e4e 0x171401e821e95e3 0xa8c55d82a0807b 0x76c0ee82a2843f)) (q (w 0xe1210fc21f15ff 0xdf412f8abb04ea 0x34c15d8a649577 0x14742718abb053e) (w 0x5c1de845d08b6 0x68c0b7817102d6 0x25dc08d8aff150e 0x8360ed820c81a7))))) (q (q (q (q (w 0x21cc2cb864f1585 0x5c44688951066 0x12a532c9c3138a 0x2aee1068ab507be) (w 0xb141bdc37b0709 0x2aea561c1ed03de 0x116c5618125090e 0x5c40b58a65077a)) (q (w 0x34c4bb837d02de 0x2992069c11b035e 0x3c0ee81df069e 0x6a454381250246) (w 0x2a42580c9770236 0x4941de845d036e 0x5c40b580d314ca 0x46c0d78b0102de))) (q (q (w 0x23da069c1b512ee 0x244a532c9110ae2 0x148a548c8f90ae2 0xa8c4504b0182e2) (w 0x14a40fd820500da 0x48c26f8313148e 0x6a438c810d024a 0x22dc3df81710d8a)) (q (w 0xc8427889af0cea 0x20f440e85970a86 0x193c34b857111e6 0x2c1603685289607) (w 0x49409184df138a 0x22ec0b8834f0352 0xc8454a82cd05b2 0x6bc0da8b031042)))) (q (q (q (w 0x46c0698a651522 0x15bc2b888ea81a7 0xef450d4a9595e6 0xd4422f834908b6) (w 0x20fc2a186850b16 0xb3416c88b9035e 0x1ebc3e987770c8e 0x1f0c36286bb0d7a)) (q (w 0x13c433a87bf0f82 0x1a5c0da881f0642 0x165c2b789050c9e 0x2bce2b78901120a) (w 0x2c0e1ad81af1081 0x2c0c3428505066d 0x1b1435e87d10e52 0xb6432387af0f66))) (q (q (w 0xbd417145058d2e 0x6a41a5834f0246 0x29a42ee815b046e 0x141445d88830a06) (w 0x23ec48685970c9e 0x279c54a8af31222 0x2aa2281c11b01a6 0x24440d4810d153a)) (q (w 0x116c23c84129607 0x287c0b683bd08ba 0x1a042f5890f1606 0x1af43e887910a06) (w 0x191c3d787b30d8a 0x22ec44188d30d2e 0x24342cb864f0a0a 0x2a54579891111f6))))))) (q (q (q (q (q (q (w 0x140e08d80d313ce 0x287c0b683bd1525 0x117403689c49527 0xd3c27081250246) (w 0x140c1668a930352 0x165c32785051176 0x220c486891111f6 0x279c54a8af311a6)) (q (w 0x1772069c11b01a6 0x8dc34285039582 0x1a5c1a4834f06a2 0x17741a889888a0b) (w 0x1af43e887910d0a 0x191c3d787b30d8a 0x14ac1f48505059a 0x141634b85230a52))) (q (q (w 0x11fc2eb85eb121d 0xffc35e83ad0f22 0x117422d87b307d2 0x126c26d84a70c8a) (w 0x2626488864f11a6 0x139427b87490ce9 0x214452474991a6 0x43401a81970546)) (q (w 0x2140fd8af09527 0x44c190819713d6 0x138c27284f71042 0xef446986971526) (w 0xc4a4f5c57911da 0xa8c19088a5040a 0x43409080351042 0x1efc38e874909c6)))) (q (q (q (w 0x1b9c37586c50d7a 0x243c24387ff13d6 0x17742eb82370bd6 0x116c488864f0d2e) (w 0x23b41de845d07d2 0x2a3c55146e78af2 0xc8433983130b7a 0x138c08681211042)) (q (w 0x1aec3df871b0e92 0x1b9c3c6878f0d8a 0x27141de845d07fe 0x141409c817302ea) (w 0x2624488864f0d2e 0x138a373c57911da 0x59410f83bd006a 0x90442088a5136e))) (q (q (w 0x4e419b833b06b6 0x22ec16c890d11a6 0x289445249eb9222 0xd442f58241121e) (w 0xfa434286810bba 0x1a5c29185290a56 0x2a4e1ff845c951f 0x2a3c4f584d50e92)) (q (w 0x1efc3e887290f22 0x1ebc3d986c50d7a 0x1b9c45d82d90c8e 0x193c2bc88ed1312) (w 0x244c486891110be 0x265c08d837d0d2e 0x34c5278a5714aa 0x150c3bb858a86fb))))) (q (q (q (q (w 0x2afc3e1882f0d7a 0x13dc40783210cea 0x117422d83ff08be 0x265c34b84e509aa) (w 0x21642b8885b14aa 0x1b9e2b988690c9e 0x20bc1a885430d09 0x21542828167068e)) (q (w 0x15cc34b82cd05b2 0x81415188528eef 0xebc271498983f6 0x1e0c18a85b9021a) (w 0x1ec435d89890e36 0x21a432787770c8e 0xd6c42a47778ae6 0x5c342882f02e6))) (q (q (w 0xef4034852b136e 0xfa422e8ab10a3e 0x1f5c3bb82370bba 0x295c4cb86970f22) (w 0x193c42c857110b6 0x1dde373857310d2 0x25f43c1c321101d 0x117427183ff0242)) (q (w 0x5d400b882f077a 0x2154282817302ce 0x1af43d9864705b2 0x295c52a89970eee) (w 0x193c42c857110b6 0x1416373857310d2 0x11fc2eb85eb10cd 0xffc35e83ad0f22)))) (q (q (q (w 0x117422d87b307d2 0x126c26d84a70c8a 0x2164434864f0a0a 0x15cc42d886b10ca) (w 0x2954527837d0ae2 0x34e08d80d3132e 0x59c4db80b304b5 0x15f42928a510237)) (q (w 0x1f44340852b0afe 0x21ac32786970eea 0x178413b85e910d2 0x265c20385e700ca) (w 0x21642cc857110b6 0x34c52a8a570ae6 0x46e032811a86fb 0x1864282c47f0759))) (q (q (w 0x136c253843308aa 0x5a2bec5290a4a 0xcea373c02f01de 0x814148477785b2) (w 0x1c943bb899112fb 0x1dc1be86c50e0e 0x15f409c823710d2 0x16642f085e704ee)) (q (w 0x2164069840714ae 0x29542b9857110b6 0x1b0c397437d932e 0x1cbe3ed87770d87) (w 0x14ac0b9868110aa 0x136c1de851f002e 0x4e41be806908ba 0x17a413b82370afa)))))) (q (q (q (q (q (w 0x21a42f085e70c9e 0x21ac42c84070b32 0x265c52a8a5710b6 0x15cc2b880d30d2e) (w 0x27ae327868486fb 0x2a4441e854306b6 0x5ac0ae801715a6 0xdf42b8869712ee)) (q (w 0x5641ad883e94a3 0x193c2f489c10d06 0x166422e85e1077a 0x27944f38a95119e) (w 0x15bc069869714a2 0xd6c3424a5186fa 0x19d2547c6970a86 0x6ac272881f0642))) (q (q (w 0x270409283bd09c6 0x126c547883f02b2 0x279c54a864f0c92 0xb641be856f0d2e) (w 0x1c9436287d10f7e 0x2a8e39486bd0f66 0x20f4547c64f151d 0x2a8c203815d1522)) (q (w 0x15c4069806914a2 0x1b143e881dd06fa 0x2a1c41e4a518e4a 0x2a3c54388f89547) (w 0x15c44bb81af1546 0xc8440f4a8f86fa 0x4341888a8f023e 0xdf42b78a510352)))) (q (q (q (w 0x1b143e882d903ba 0x1c9c35d871b0e4a 0x1dc4be84fc94a3 0x2afe0578ad8951f) (w 0x14a420388a10642 0x34c36a86490936 0xdf42b985710ade 0x15bc55f88a08dab)) (q (w 0x272a55fc37d0ae2 0x1aca4e5c4070162 0x272c5488abf0c9e 0x77406986970daa) (w 0x1c9436287bf05b2 0x19439486bd0f66 0x1c245288a8f12ee 0x15c411b87270d76))) (q (q (w 0x228236ac37d0ade 0x5ac00b80af0162 0x25dc03281dd0daa 0x1aec3848a51151e) (w 0x15bc2b882370e4e 0x1c2411b897d06fa 0x294403b87270d76 0x1ace19086b28dab)) (q (w 0xd6c528c1af1079 0x34c03289cb1522 0xdf44bb81dd0ae2 0x137c5828016957f) (w 0x6a409281231583 0x7741be8977157e 0xd6c0d7883e957f 0xdf42b78abf13ce))))) (q (q (q (q (w 0x1b543bb83350272 0x2ea36ac23705b2 0x22dc12a8abf836e 0x3409181a91396) (w 0x1b542b880d3000e 0x2b661be897703ba 0x1efc578c6b315e9 0x81414887070d8a)) (q (w 0x2a44057864f1142 0x1dc03289cb002e 0x15c406986970352 0xdf44bb81dd046e) (w 0x4945604af395b2 0x25dc0ee8ad915e6 0x2c45694ac186fa 0x5ac45b8017080e))) (q (q (w 0x25dc560817100d2 0x1b541be857101a6 0x2b543594ac183ba 0x6d440f4ad589e2) (w 0x150c22f8ad515b3 0x2c41de883f08b6 0x193c34b8a1b02b6 0x4340d44ad58ade)) (q (w 0x1c64547831315e7 0x1acc3df86c50e0e 0x2b540da881f0642 0x193c12a88a3040a) (w 0x2b044f38a951172 0x15bc06986970daa 0x1b5611b837d0ae2 0x96c00b80b515a5)))) (q (q (q (w 0x15f40b8806902d6 0x166420385e104ee 0x34c4bb88f7123e 0x1b540ee837d0ae2) (w 0x1b562b786d5120a 0x225420385990bcd 0x16e2560c8f7123e 0x25dc5604ad5840a)) (q (w 0x15c42b780d3120a 0x1662560c6d506fa 0x2bc2581c1e10b4a 0x1a5c3e986bb0f82) (w 0x150c5284b058ae2 0x17a434b8b050d02 0x2a442b8864f0bc6 0x25dc58185e7080e))) (q (q (w 0x2b0406986d506fa 0xcdc4b287d092ef 0x2a462a1868094a3 0x6bc35d883f0fa6) (w 0x6d440f86b30f82 0x16642f1864f0bd2 0x27944f388cf10fe 0xdf436a8ac112ee)) (q (w 0xdf606986970ade 0x22ea36ac6bf0e3d 0xd441ad85e315ce 0x1a5c34086850bd2) (w 0x193c4698b0301a6 0xdf410289111226 0xb641a788ba92ef 0xc3c11b89e7859a))))))))) (q (q (q (q (q (q (q (q (w 0x1b1438387190522 0x29a442089770fa2 0x275c54e8205035e 0x10dc4cb81a900ee) (w 0x25de1be8911152a 0x2b744ea840b08b9 0x234c27081250246 0x179a560c4371106)) (q (w 0x1a12573c06900d6 0x29a4420835b14a2 0x22ec16c89c502b2 0x220c4698697143e) (w 0x294609c89971226 0x29a416c815b1175 0x138c24d85130c92 0x1d9c3d787c10e92))) (q (q (w 0x1f443e986c50d76 0x4e447d890b0d2e 0x2c0c5738a51077a 0x265c560897711a6) (w 0xdf448889130c9e 0x34c54a840107d2 0x2c162f485e28ecf 0x144a583c1af132d)) (q (w 0x1efc3b4874914fe 0x1c6438d86c50d76 0x1b22289c90b0d2e 0xa4402f87090faa) (w 0xb6c001807b00de 0x1aa43538513061e 0x84419081e50de6 0x2aec41087ff040a)))) (q (q (q (w 0x9540da81b7114a 0x9c41ae85e3046e 0x5ec34086850bd2 0x1d9c5838a691082) (w 0x117422d83e90802 0x242446888810d2e 0x64003813911f6 0x2c0c5738a51077a)) (q (w 0x265c560897711a6 0x2444489864f01a6 0x29440588a9506fa 0x193c560897715ce) (w 0x265c54a8b031222 0xdf448988d301a6 0x19cc2d7830e8a27 0x1ecc3238a9d0d2e))) (q (q (w 0x1aec35e87bf0e36 0x1c9439387290d8a 0x1d9e1be82d9066e 0x24424bbc5e90d05) (w 0x11723b3c37d0ece 0x193c4884a51880e 0x21041ad8767160f 0x244c0b8815d1176)) (q (w 0x1d9e09c851306fa 0x14ac45d872f0d01 0x136c4e2851f02e6 0x2c1c09c8697077a) (w 0x8dc57389111226 0x101c2f085e90bce 0x144c42f857911da 0x1d9c1be88d31606))))) (q (q (q (q (w 0x2b5c28f472f81a6 0x29b423f83ad094e 0x117422a86e70862 0x179c2f082770e5e) (w 0x2c0c4768ae7080e 0x34c3b3885f0af2 0xdf4485888311a6 0x9dc2be46e78a26)) (q (w 0x2c0c20385e70bc2 0x1cbe0d7856c8afb 0x14942f084a70866 0x15e442f8b030a52) (w 0x144c373857d11da 0xdf406988d31216 0xefc1d1872e8ecf 0x1f043a484e30066))) (q (q (w 0x145c34087d30d76 0x244c58386970a56 0x15e442f888315ba 0x242c373857d11da) (w 0x1d9c202837d11a6 0x2442397c51301a6 0x2b34324474993ce 0x22941028749061e)) (q (w 0x126c25589c5015e 0x17a42ef872f0a46 0x2a744888913160e 0x15f4476857910be) (w 0x234c48585130dce 0x1cbe3b3837d01a6 0x229448782950c69 0x19cc14885bb0b7a)))) (q (q (q (w 0x1b1435e87bf0e16 0x1dc34b87190e3a 0xe0454c49e7846e 0x1efc33985bb0b7a) (w 0x229414887070d8a 0xb6445d82550692 0x1a5c4f3830f059a 0x24444898b0700ee)) (q (w 0x23b42bc885f153a 0x242c28986e70afa 0x34c39785e3046e 0x29b61be88d31606) (w 0x18d431b83dd0925 0x11142d88646959b 0x1efc36287530f5e 0x243c23485bd0ce6))) (q (q (w 0x1ffc45d82d9159a 0x22940518255052a 0x1cbc2f18a6d040a 0x2a743b383e9080a) (w 0x244c58380770d2e 0x15e442f8b031222 0x144c373857d11da 0xdf406988d31216)) (q (w 0x19403385e68e5f 0x34c581872f14db 0x6a2397c37d11a6 0x15e44764ad789be) (w 0x234c069885f0afa 0x1b9c289837d1216 0x2c2e26f85289613 0x6a43b3840d15b9)))))) (q (q (q (q (q (w 0x144c373872f1612 0x34c1be88d31106 0x18ac4a6828e81a7 0x22841558473040a) (w 0x1a5c04e80af0ff6 0x2bd21bec0770ae2 0x1afc3bc858b09e2 0x11cc31185138f4e)) (q (w 0x14ac55f80a30ff6 0xdf452384ab0a46 0x17a430088f50b7a 0xdf62b886970bc6) (w 0x144e2b886970a25 0x18ae2c589510ced 0x6d440e84f10642 0x2b3447a85bd08e6))) (q (q (w 0x1a5c05182950ff6 0x148c2958abf0ae2 0x1b9e2b88a470956 0x1cbe23982ab0c51) (w 0x193435947678d2e 0x6d41c0881d0d22 0x1e9e2de86768ef3 0x2b34278832111ea)) (q (w 0x1efc0da8779103a 0x81414887070d8a 0x1b9c04e80af1142 0x1dc1be82370bbe) (w 0x15c443d8add0352 0xe4458180d30d2e 0xdf62038405081a 0xb3416c8a151175)))) (q (q (q (w 0x1de630085e28dcf 0xa444988237121e 0x1c7435e870b051e 0x34c4528205061e) (w 0x243c2348a70929b 0x29c634b85e90c02 0x1a4455fc3510669 0x279c12a864d1176)) (q (w 0x1c9c53885e3046e 0x1c6c36286bb0f46 0x2c0c069830f0e32 0x8d40fc49e78722) (w 0xf5c1ec837306fe 0x139432684e30d22 0x191a584c6770ce6 0xd442d886910c9a))) (q (q (w 0x1d4c3d78335088a 0x2c243df86c50e4a 0x2b3448784690b7a 0x95414a824f1176) (w 0x34c34b82370bbe 0x242c4418a6507d2 0x1dc4a689e703f6 0x23b43ff83911606)) (q (w 0x19dc09680cc8ea7 0x1c643e186cf0622 0x16f436286bd0d82 0x1e8c3d287ab08d2) (w 0x180453882a5121e 0x7ec3a985e30536 0x148c2a883ad13ce 0x253405789c50956))))) (q (q (q (q (w 0x1a5c0da88210dce 0x29942028b0301a6 0x6a403b88ed1216 0x10344418add153a) (w 0xdf43ff84070722 0x1b9c4a6437d836e 0x2d40528a9d0d83 0x244456081a900ee)) (q (w 0x2a541c88b0301a6 0x285445c46cf86fa 0x240a3a9c2cd05b2 0x16f415287ab8c72) (w 0x1c2c33b828f0b76 0x1c7436286bd0f7e 0x8143a9830f0e32 0xc8403b844f09fa))) (q (q (w 0x2b7440f81a909e2 0x15bc482887f036a 0x2a5421b840b0d9e 0xe44069869706fa) (w 0x15c42b9885a86fb 0x23b42bc885e8d9f 0x265c20387538d9e 0xc8427b882093cf)) (q (w 0x2bc019894d09c6 0x242c5818077013a 0x10141c8888315ba 0x1ac0b589c50a3a) (w 0xdf40b888bb05b2 0x1a3a560c91113ce 0x29c433a8b098c9a 0x34c34b87a30f7e)))) (q (q (q (w 0x7ec11b82a2961b 0x1c64392830f0676 0xe0401b82a0961f 0x29c4272869509c6) (w 0x2c3c36287a3161a 0x34c3ff894d161b 0x147456e81391606 0x271420388ed0a36)) (q (w 0x22ec16c806b02d6 0x2a74488837d02e2 0x279c1c888831582 0x22458688a49623) (w 0x2a740db8b110ffe 0x22ec4e282d91582 0x146c0b8816b11da 0x4e406984070a3a))) (q (q (w 0x1ac4418add1222 0x2b064f3839106fa 0x2c3634a84cb0ad1 0xe0c50385df060a) (w 0x281e15082a30702 0x1aec11b87270eed 0xc3c159871b053e 0x34c50381fb041e)) (q (w 0x244448588830272 0x1c0d28a950802 0x6bc0bd80eb01e6 0xdf41968ac100d6) (w 0xf40f240eb93ce 0x1a9c35486f3050a 0xf603d80810006 0xcdc1338353129a))))))) (q (q (q (q (q (q (w 0x1c6c35d87270676 0x3ac4528205061e 0x5ec41087ff01ae 0x6bc0da81b71082) (w 0x1ac09c83911606 0x234444089e706fa 0x1bec1968ac11212 0x5ee12a829e81d7)) (q (w 0x2aec559822f1569 0xef422d838502f6 0x8841158ab48d4f 0x281e2de8624929b) (w 0xaec2f1890f0bd2 0xa944a68abb04aa 0x1ac56e8b030d2e 0x220c50f83bd08b6))) (q (q (w 0x2a541c889e706fa 0xda43534ab39582 0x34c0da8ab30d4f 0x2b0454a806b15ba) (w 0x220c50f87a3034a 0x6dc1c889e706fa 0xb640754ab393ce 0x3ae4888ab31176)) (q (w 0xc3c559c2051149 0x2ad638c82d9161e 0x7ec10289851149 0x2c4e1b483469623) (w 0x2c343484b1581a6 0xb3458a85df0682 0x22ec0ad8b11061e 0x3ac3628719156a)))) (q (q (q (w 0x244409c80d3034a 0x2a5420089e706fa 0x3ae4f38a9d1582 0x2b0643d840710fd) (w 0x1934586c3510d25 0x1efc39386b3066e 0x1c6438d86c50d76 0x8ac0254b118d2e)) (q (w 0x8ae26a803907c6 0xa8c1c085df0d29 0x7ec10288a10542 0x6d440e8b11061e) (w 0x146c0b888b705b2 0x4e40698a9514ca 0xdf40d280eb0ae2 0x11cc3144b1593ce))) (q (q (w 0x1ff448185bd162f 0x1b143d181b70576 0x95445c82d9161e 0x228c15082a3054a) (w 0x15bc34b81fb040a 0x11cc53b86289633 0xa9415d89030b7a 0xc3a53bc56f0d2e)) (q (w 0xb643bb8a27944e 0x5ec14f88b9046e 0x1eaa53bc56f14ee 0x19dc22f84730b76) (w 0x14ac3ba87bf0b16 0xc3c38c8b110d8a 0x13c42b7869705b2 0x22e43538a1a8f57))))) (q (q (q (q (w 0x1ff440f81390f56 0x2aec22d46a78ade 0xf24a6c3bd129a 0xcec147865306ae) (w 0x1c9c38586b3066e 0x1aec35e86fb0f7e 0x1c6438d871d0d8a 0x22e406b82d9061e)) (q (w 0xa944a68a1b1382 0x13c453b88a30d4e 0x6dc41f881f0ffa 0x21f434b81af036a) (w 0x15bc58c88fd119a 0x1a3a01ec139034a 0xf448246a78c02 0x2b740698b15080e))) (q (q (w 0x3ac2b785711582 0x279c1be839100d6 0xdf61908ad8807b 0xdf4203832115e9) (w 0x3ac2b78571007a 0x1ddc40b403d93ce 0x272a075c13902e2 0x3ac37dca870156)) (q (w 0x188c3d186c50e4a 0x180441485bd08e6 0x179c2f082370bd2 0x206c40e87eb1606) (w 0x1a5c190882b1026 0xf40698a9d0ae2 0x2082075c1b5036e 0x214a43ec80f0ae6)))) (q (q (q (w 0xe1405982a5051a 0x1a3403b8065002e 0x14a42928ab10956 0x21643678a5701a6) (w 0xa2a367c2370ae6 0x1ddc4c882050556 0x1c1c39286cf0272 0x11cc31187a30d8a)) (q (w 0x17a430088670b7a 0x2c0c2f385e1046e 0x15cc43488590fde 0x1b3e01e80d30d2e) (w 0x95445289311271 0x1c1c39287771176 0x147a466c2370ffe 0x11541c284db0d1a))) (q (q (w 0x188c312845f054a 0x2aca47ec5e90d2e 0x1b9c45d831504aa 0x233409c8195027e) (w 0x23f43d186c50e32 0x23b4300890f0b7a 0x2c0c2bc85e70bc2 0x234c488885f1082)) (q (w 0x71c01e80d30d9e 0xc5c190887d037e 0xb6432540eb81d6 0x2a742b7837c8d9f) (w 0x1662075c0eb132e 0x12622ccc1e1072a 0x1b9e22e8459076e 0x1dc0d280b50d81)))))) (q (q (q (q (q (w 0x3ac48881b70dce 0x181c3008a95132e 0xf44f285990bc2 0x253c33b46c181a6) (w 0x207c37384f1151e 0x240c2de81b5036e 0x180430386c10ade 0x16642f385e1046e)) (q (w 0x265c4f28a95086e 0x3ac01e80d30d2e 0x2c0c0ee85e68d83 0x1bee29483930df6) (w 0x2336360803d034a 0x147c47ec5511401 0x15442aa89de9273 0xef428f816f02d6))) (q (q (w 0xe3c1e984db0df6 0x34c466845d08b2 0x14a237dc6c1007a 0x233626d83bb13c2) (w 0x16f423985130c45 0x1a5c47688f50ff6 0x29c44bd8ab48a27 0x144c2b887ff1176)) (q (w 0xf8c01c829301aa 0x96c00b84e307b6 0x5c40b581a300ea 0x3ac294813902de) (w 0x156429586fb14ca 0x233430086090bd2 0x15442f085a9075a 0x179c0ee80d30aaa)))) (q (q (q (w 0x253601e86c11606 0x232a4a7c51915ad 0x25324bdc8d30ae2 0x1bec4bd86c1129e) (w 0x1e8c53887fe929b 0x22ec55a86c5036e 0x299407580d30ae2 0x1bec4bd8b030bc2)) (q (w 0x253429281710272 0x188a4e5c6c1007a 0x1b1428987a30afe 0x16f416c8b0f036e) (w 0x272c47688f5116e 0x4e40b7817104b6 0x1824300894d0a4a 0x179c2f081dd0bd2))) (q (q (w 0x34c34b8a651606 0x25ec36080eb007a 0x7bc17145138df6 0x96c1f383490b9a) (w 0x274057802b092e 0x129c3468017075a 0x181c26d84d30956 0x1942d486090c02)) (q (w 0x1784294852503ba 0x144c58181a50bce 0xf406986fb12f6 0x2a1414644978d82) (w 0x144e34b88a51262 0x1a340e789ad0709 0x12ac294851f0236 0x144c0598295002e))))) (q (q (q (q (w 0x17a411b8a570d82 0x19403b87530c12 0x243c2de88d30bce 0x29542cc85e10c02) (w 0x46e24b80d3007a 0x144e0b984ab0a51 0x29c050825b002e 0x1b04469811b0aff)) (q (w 0x34c2f0860914ae 0x16642f380650ea6 0x46e01e849714aa 0x2a2a2bfc0650afd) (w 0x264405987770272 0x19dc278897d10a6 0x1af438387250f86 0x188c3d187a50d8a))) (q (q (w 0x16f42bf87ef08e6 0x15cc42c886910ce 0x3ac34b80770236 0x179c11b8a570d82) (w 0x178430086090bd2 0x34c01e8a550b32 0xeb2075c4970ea6 0x136c1db851f0aa2)) (q (w 0x1d4c075845d071e 0x29542cc85e10c0e 0x1b0401e80d3092e 0x27142b98858807b) (w 0x138a075ca57002e 0xeb41db845507b6 0x7cc32f89a48237 0x5cc2a8825f092f)))) (q (q (q (w 0x197a2bfc5290a3e 0x7cc4d286c18992 0x5cc077825f09c6 0x185434846fb8956) (w 0x138c07c8a63067a 0x1f0e1b480d28e4b 0x3b416f865f0e49 0xa543e1834901e2)) (q (w 0xeb424b825f04ba 0x114c37d85230aa2 0xf4069857f07fe 0x543a98a5714aa) (w 0xd2a076c9970956 0x5cc076857f8f86 0x148a076c99701d6 0xc42392c559136e))) (q (q (w 0x253619081131466 0x5427b811d09c5 0xb6409f894c935b 0x244442f88bb1082) (w 0x1d4c05381ce936f 0x34c4cb8a570e4a 0x27861028ae09397 0xc844f089cb10a5)) (q (w 0x15cc432886910aa 0x3b44d6887d136e 0x295401e83ff08a6 0x12ac39280770ea6) (w 0x265c52b80eb002a 0x155408d40ed81a6 0x14a428f80ef0aa2 0x3ac00a84ab01da)))))))) (q (q (q (q (w 0x1d4c52a899701a6 0x15442aa893481db 0x278208dc51f08aa 0x21a442a88530642) (w 0x26de4db857310ca 0x7cc17a825d0695 0x15644db8aef05c6 0x265c01e80d30a36)) (q (w 0xbe434949b794ae 0x9724e5c3471506 0x279e34a89cb04ee 0x26dc52b803d06d2) (w 0x46c1ff84f710fa 0x34c52a800b077a 0x3b400387530166 0x28064cb84d300ee))) (q (q (w 0x244445d82d91299 0xc8455e4a338ae6 0x28cc43287ef10a6 0xf452786930c9a) (w 0x4e4015802f0142 0x21f44db85231402 0xef408d83ff09ee 0x2cc0698a550016)) (q (w 0x1dc07680070ea6 0x5dc1bb899709a6 0x21f44db85231402 0x134c08d83ff09ee) (w 0x1dc52a899701a6 0x2cc1de800b000e 0x1ec208dc75301da 0x192c4be887d958a)))) (q (q (q (w 0x214c4dbc2d90482 0x2806432886910aa 0x244445d89b71149 0x293c5008573121a) (w 0x28062f48b08936f 0x125c12e4a338c8a 0x272c28c834a94e3 0x129c4db836914e2)) (q (w 0xbc08d84e30936 0x34c07683bd0166 0x295c52a8997007a 0xb8a076c0770ea6) (w 0x2bb41a5811b86da 0x14a424d89b714ef 0x18c03280ad00ce 0x34c03b80ed001a))) (q (w 0x1d4c52b8997007a 0x29c408d89ca81db 0x102428e851715de 0x136c25584a708ba) (w 0x1a3c23f8614936f 0x214a4e5c65f075a 0x541c8a50ae6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(30,15772418143),(96,1851467136531195992414517115913512991634583211018738081798),(105,16913268831),(117,8264852994036614611039),(118,123155906682975),(141,9334903784442957152402),(189,1058448728581857422),(193,1666400589322010674),(198,11142315338119445266446),(262,11678318759),(271,8633913992245169733770),(277,537319478142376648735169036423),(388,14351864145614343323654),(445,76169189653278357254930588),(446,119857438474297),(503,6862832853051513225232),(573,8412670175645416308881),(587,1139536064278798507),(635,1026940025743884441),(638,8043496567099238236206),(641,1715930288477519914),(642,72846193301957053192437954),(649,120410080764051),(702,76170997632377406952587418),(703,1008909132277956703),(716,1868003),(766,2515288693821595292415957181939756),(789,38689463587335212473385016),(851,1139544862318485724),(854,2941243),(857,1693423836420907033),(860,15089887040847405711394),(864,134705477001396),(865,3547451),(871,1666395090623021115),(874,3465527),(883,72543814250580058970390670),(887,3514655),(888,19261292638),(892,990912328437547147),(893,42041582015112072879900266035590357130),(902,20335034462),(906,3186995),(914,76472638710392165332394118),(919,111225898279992692725637137),(932,1008899785354903603),(937,123159128031327),(938,3432783),(939,3481935),(940,3514703),(947,111225344837134236367839249),(955,1414193508872699930),(956,1139543212648317098),(957,15827882929327721644112),(961,86871619608606),(979,1693423836219506744),(981,2821341023083427510306059356677851435107557393),(993,123157987418207),(1006,3137905),(1009,28186771550),(1011,28723642462),(1086,3039535),(1092,1031430977094762630),(1100,1135006073687965820),(1126,66196142013839665502896287),(1150,9335079443522806939842),(1176,8264925050529462878257),(1177,24025825315),(1178,8412692695292954902722),(1179,113813011112078),(1180,76472970792326687528386754),(1181,3383655),(1182,3383583),(1183,2548015),(1184,1080987066072694873),(1185,6420237140058287759494),(1186,932357836364718222),(1187,3449209),(1188,3088753),(1189,8264979067335235330075),(1190,225197025543790606),(1191,995415928333394062),(1192,3088737),(1193,13909421545661928243280),(1194,1693423836421038168),(1195,2892063),(1196,27717009502),(1197,3088695),(1198,3137913),(1199,23690477662),(1200,576514084926324816),(1201,4722888962555404550214),(1202,3383611),(1203,8855148803293056737310),(1204,2028448957264014187371642338213922),(1205,3481959),(1206,233652798144550),(1207,25301090398),(1208,1058466873409683663),(1209,1058449279075893423),(1210,15839617219),(1211,14020592919508079771708),(1212,8412692695292954894530),(1213,123159128334431),(1214,166029410254862),(1215,517521505822737438281596846215),(1216,3547423),(1217,3514641),(1218,1058448728514674830),(1219,166029477404714),(1220,765698807601356830),(1221,8855419025868775497821),(1222,2482463),(1223,114363101986887),(1224,8670739917045080899614),(1225,106390195001530327535124497),(1226,10551960998558575091726),(1227,123159933337695),(1228,11142315338119512449038),(1229,15637995688),(1230,72846193301957053192405186),(1231,596757225045761111140496441478),(1232,1364642366220353550),(1233,1288081172555046926),(1234,139104596893867),(1235,1139543212648366288),(1236,1139543212648317130),(1237,103914385932346),(1238,8412661165696778182803),(1239,309520072913306434920503533597),(1240,3514721),(1241,3449143),(1242,231449747988502),(1243,42041582015112073359677755283794575502),(1244,2892123),(1245,2842939),(1246,3416379),(1247,2580767),(1248,981864992377716826),(1249,1134987379708313724),(1250,1008886590141939808),(1251,837749804301860922),(1252,564568668145934013705353814210),(1253,344404639867800581144864074013834462265516),(1254,9335079445721964413122),(1255,1139531116141191322),(1256,65892323891216899329704014),(1257,3481903),(1258,67705712620638843091812430),(1259,8264857495984155508782),(1260,113813010702478),(1261,68917073707745066117300418),(1262,878304192523108507),(1263,64080595611984007657504902),(1264,4243233054552677015566),(1265,14765744323),(1266,125909115551839),(1267,626468390156264046883840999562),(1268,3383607),(1269,14020102025498757660732),(1270,157783676993558),(1271,16980418780),(1272,3023135),(1273,2547999),(1274,2066206490085485101070),(1275,15901669914419323863088),(1276,3465599),(1277,4722789847626051534862),(1278,3547439),(1279,1950085030084919310),(1280,139102985822317),(1281,3416445),(1282,851283146326614140),(1283,1657395039200706608),(1284,932341891634380959),(1285,14315123807345938333762),(1286,9334899280843732517017),(1287,16980418748),(1288,6936818046561479237756),(1289,102816686686381),(1290,139100771729562),(1291,986391133402873998),(1292,716150965162065966),(1293,842260551895662682),(1294,1058448728581857446),(1295,7158178962800737738886),(1296,1062978718233223343),(1297,932341340804694166),(1298,132503769120943),(1299,173176839880742),(1300,2213875028713502097430),(1301,170426852646934),(1302,2892111),(1303,3416411),(1304,138549069357086),(1305,111834973357709642949214290),(1306,114363102470286),(1307,9335137992517120303182),(1308,2744607),(1309,123155906568222),(1310,62871780463815627174445190),(1311,927837191353917486),(1312,990912328639307915),(1313,196820165247014),(1314,783706608773414958),(1315,927821796849270862),(1316,1053929181941620766),(1317,128653464461342),(1318,1053965465825337440),(1319,1053965468711018591),(1320,1058466322848465038),(1321,1134993975368638494),(1322,125909115060319),(1323,123156242350175),(1324,842269899086741643),(1325,28411527860064937010446350),(1326,1085497267870630056),(1327,576512431430483982),(1328,16107962497),(1329,132505715417264),(1330,123159127670879),(1331,3481969),(1332,9298167939323382202461),(1333,129206173802669),(1334,129207784038539),(1335,1080987070167130256),(1336,626468390451520031307223810186),(1337,3383659),(1338,3088747),(1339,5132029042185960474849879637770383),(1340,1630414672786972770),(1341,12416557208),(1342,120406858686539),(1343,118760544583763),(1344,118757322809415),(1345,1008901984646586414),(1347,66196326449734861892829326),(1348,3449203),(1350,8892375592454631850127),(1352,114852675792886373586575389),(1353,986402131606552718),(1354,123159933730911),(1355,3023211),(1356,8707908161061572706400),(1357,70729761150078405027676190),(1358,123155973406777),(1359,3383667),(1360,132506721845357),(1361,4442328072902321012045243900084252),(1362,76171219020309195453202601),(1363,114363101986951),(1364,4280162592937591848982),(1365,3416435),(1366,70730425304951790875959342),(1367,1860046026913169450),(1370,1015178537299303528322243690522),(1371,14497112214),(1372,564566854240583135817444253839),(1373,4239536166933935209913535662506119),(1375,1414234190802993194),(1377,9298244482926741102748),(1378,3399983),(1379,3039601),(1380,1855553422200864824),(1381,8412701701942118252738),(1382,72846488503903778604712080),(1383,2580783),(1384,1873523286328262670),(1385,113813010628743),(1386,196819158614063),(1389,10940047384),(1390,873787398823272586),(1391,166579770114086),(1393,102816753819802),(1394,1135037413930401964),(1395,129207784136843),(1396,3121529),(1397,1400645325454360590),(1398,70729060331475776149078159),(1400,113646627818476228039155790),(1401,87421510336535),(1402,113260368609304),(1403,3186947),(1404,2028404384168011861222355525255174),(1405,17780452848007417922643620327522975750),(1406,13872528067409711112248),(1407,11745386638),(1408,990912328639144095),(1409,1859778),(1410,129207784259693),(1411,123153691877472),(1413,120410080493719),(1414,139104597278781),(1416,6308455850890047079296001917534233),(1417,139100771729578),(1419,111225898279992692725645329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577915,get4 s2577915 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577915 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a16295864d0d25 0x1dd43df858b0d66 0x5cc2914a8b89e2 0xeb40758551151f) (w 0x116c1ff83b7077a 0x29544cb80d308b2 0x3aa558c0ed0ea6 0x13dc4d684e30242)) (q (w 0x29544cb83ff089a 0xef40754ab38ea6 0x265c294845d02e6 0x29c255ec0ed0ea6) (w 0x2b06291834b0aa2 0x2af4560851b13cd 0x1d4c07689b70f86 0xf44cb8a5514ae))) (q (q (w 0x102429449e781a6 0x34c4db89e702ea 0x295c52a8997007a 0x29024dbc0ed0ea6) (w 0x117426d83b711fa 0x23f24f3c0110812 0x117428f838f076e 0x24342b98864957b)) (q (w 0x2acc24081ce9583 0x15641d683b708b6 0xffc1c889e70aa2 0x34c52a80ed157a) (w 0x1e4a559c753132e 0x2b663958ad78f52 0x2b8612087770bba 0x2152577c9111176)))) (q (q (q (w 0x2bbc2b9886915c2 0xfa455985230272 0x29544cb80d3157a 0x2b040768a4f0ea6) (w 0x26de4db8a83007a 0x8340f681ef1395 0xffc28b83ad12fe 0x129c22e845b01d6)) (q (w 0xe4c26f84db0956 0x3b44f3803d136e 0x34c4cb8a550ea6 0x1a54181868e841b) (w 0x11fc4e5861512ff 0x9ec34749b7875a 0x7cc24b865f053e 0x145c4dbc45b136e))) (q (q (w 0xffc1c884db094e 0xeb41db89b69397 0x9dc13d829e936f 0x9d413c829e949f) (w 0x293e52786951507 0xd410f83410545 0x132427180ef01d6 0x279c01e86950d1e)) (q (w 0x34c52a875301da 0x2ace4cb8523041a 0xd434984c909c5 0x1bec12f80eb0682) (w 0x1854318829f0542 0x279c52b844d1566 0xffc4db89cb0a46 0x29543a98391132e))))) (q (q (q (q (w 0x3b41068a4f007a 0x88414f40eb81a6 0x87c12f820f0df7 0x3ac22d8ab1077a) (w 0xe444f38a57149e 0x1d4c076820d1396 0x34c01e899714aa 0x88401a820e81d7)) (q (w 0x197a110c29f0546 0xd2434889b785f2 0x125c30a825f0f86 0x25e423f84e30442) (w 0x146c1d683b708b6 0xffc4e580eb0aa2 0x279c52b803d0722 0x265c52a875301da))) (q (q (w 0x2af2075c20d01a6 0x3b4075845d09b6 0x34c4cb8a550ea6 0x5ac4448abc81d7) (w 0x6a426d838f02de 0x21fa076c3bd09c2 0x2a2a106c8830ade 0x16e41c087810fbe)) (q (w 0x228a3a9c6970f56 0x1d4c0fd8205043e 0x6d40db881f0ffa 0x22e409c80eb01a6) (w 0x241401e89010b2e 0xa8c45147818ade 0x1ff43a981fb040a 0x1a40da81b7103e)))) (q (q (q (w 0xdf445c85970f02 0x34c2b78901120a 0x287c09c83af007a 0x3ac27081a9041a) (w 0x1a41514753871e 0x1b543c34781843e 0x229236ac5b9061e 0x7ec10287ab8f02)) (q (w 0x2a7416c86d50f87 0x243448888bb0b2e 0x3b41068a1f0ea6 0x34c1de845908be) (w 0x6a41d7838f007a 0xeb2076c0eb09c2 0x220c4858753919a 0x23c43a947df871e))) (q (q (w 0x15543ef857110f6 0x3b454a851f0aa2 0x136c1c780eb01a6 0x1a3c181865e81db) (w 0xe9c3a9c42b0d2a 0x2a5420888f10a36 0x1f7e035803d01a6 0x104c1d384290ea5)) (q (w 0x1d4e01e80d313ca 0x9042dc86ad0eed 0x21bc4398597040a 0x5c446889515fe) (w 0x15c43ef83bd1436 0x4e41d7803d0ade 0x3b4035875302d6 0x3ac27081a9071e)))))) (q (q (q (q (q (w 0xdc57787aa90f7 0x243448889c50b2e 0x1d4c0b5887b02e2 0x4e407683e900d6) (w 0xf41c784e10352 0xdcc34940ed81d6 0x82c33a81f90c9a 0x1b143c08a4f0f7e)) (q (w 0x2bbc55a84e5114a 0x2b742cb8a9d09c6 0x243448888bb138a 0x3b401e86971106) (w 0x3ac0b581710272 0xcda270c0d313de 0x226c39587ab85b2 0x18c43c9829f0d7e))) (q (q (w 0x9f430a85d704be 0x1a4c34783510bd2 0x49427189790992 0x5c409c803d0012) (w 0xffc06989ef01d6 0x13842b887df08b6 0x1ac3a9851b0a3a 0x291243dc0ed07d2)) (q (w 0x5ac43d801715fe 0x21ee075806b0ea6 0x194c0708afb0181 0x1c6c33a8313061e) (w 0x84437087bf0e12 0x1fdc55d86c50d76 0x175c243878d0f1e 0xd442f4827d0c2a)))) (q (q (q (w 0x205c349868f0642 0x139427b89790992 0x5c56e801909c6 0x20dc43888bd1166) (w 0xa041028ae110e6 0x4e401e869710f6 0x3ac0ae816b02e2 0x116c1ff80d313de)) (q (w 0x147427085710fbe 0xfa403587530a36 0xa7c45540c181da 0xc3c12f8631040a) (w 0xc84588827d0c2a 0x132441386930d1e 0xb6427184f712f2 0x38644688c115ba))) (q (q (w 0x5c409c803d0182 0xffc06989ef01d6 0x13842b887df08b6 0x1ac3a9851b0a3a) (w 0x176a060c0ed07d2 0x165c060415d8482 0x5c409c803d01c2 0xffc06989ef01d6)) (q (w 0x13842b887df08b6 0x1ac3a9851b0a3a 0xce2060c0ed07d2 0x22bc12085db15b2) (w 0x185412f8631053e 0x1a3c1a885e904fa 0x138c4bc84c90d26 0x249c44a88c515ba))))) (q (q (q (q (w 0x3ac0b88139007a 0x116c1ff80d313de 0x147427085710fbe 0xfa403587530a36) (w 0x2802060c0c101da 0x162c35985d70a56 0x1aec3ba87bf0f1e 0xc4c38c871b0d8a)) (q (w 0x165c278820508be 0xdf440f88a308b6 0x1a5c54a8901120a 0x3b4075803d01a6) (w 0x7c57d40e18ade 0x16e417880fd043a 0x4c435986770bba 0x1efc3c78787025e))) (q (q (w 0x1b1435d86bf0dae 0xc4c38c871b0e3e 0x165c2788321040a 0x2324477881d1142) (w 0x2a8c53288f310f2 0x15c40708a870e4a 0xfa401e80d30d2e 0x88408f84df021a)) (q (w 0x494091801700da 0x7e07580c10352 0x1a4445d811b069d 0x175c2ee85e90482) (w 0x1c6c32686bb0f1e 0x22942cb83111552 0x24344888749153a 0x5c0368221003e)))) (q (q (q (w 0x4341f4803d01a6 0x3ac0d481250246 0x1f543c7401f8182 0x177408dc71b01c3) (w 0x21cc10282411456 0x204c1a78597148a 0x77c446889515fe 0x49400f800f03ba)) (q (w 0x6a40868123023e 0x3ac01e83e90182 0x30658581a8803f 0x8764e28571148d) (w 0x194c2e2823d03c9 0x1acc33b87770de6 0x1d143df87270d52 0x1c6c1da86c50d76))) (q (q (w 0x7ec18786d50e32 0xf041f183210072 0x139427b83ad103a 0x147c27184c70aaa) (w 0x232443c80190d2e 0x15c42cb88f111de 0x2bc2110c2d908ba 0xcdc1a886930c9a)) (q (w 0x1b1435e87bf0e52 0x253c32587af0f66 0x165c16c82210936 0x1a5c2b888f3116e) (w 0x4e4532803d01a6 0x5ac10e812502e2 0x2a5407580c102de 0x876076801f08ba))))))) (q (q (q (q (q (q (w 0xd442f4864d0d21 0x1ec419b85d70c8e 0x10fc35d87270f1e 0x1f0c18786d50e36) (w 0x23b445d859705b2 0x5c410e890d153a 0x2a5453280c10272 0xf4069801f08ba)) (q (w 0x25ea00fc0ed01d6 0x3b400f839108ba 0x30623f845a803f 0x1e42076c6310c29) (w 0x177410ec7b30f8a 0x1b0c19a42218c8a 0xf8e562878e85e3 0x1b142de87a30ecd))) (q (q (w 0x10fe155828d0e0e 0x138635e871d061d 0x138a354c3690695 0x114c47e88c314c6) (w 0x12ac29485230556 0x22e445b88bf07de 0x7c0c880d30afe 0xa940758123002a)) (q (w 0x22e21f7c5710ade 0x15bc1f7816b1436 0x1aa21f7c00701d6 0xa3c1f788bb143e) (w 0x7c03b80d3040a 0x3ac00a8013000e 0x22dc2b888ba87df 0x5c03180ab14ee)))) (q (q (q (w 0x7c075803d01a6 0x1b860b8834e8dab 0x3ac0ef820d10e6 0x27542b789d0841b) (w 0x1c1e54a84370162 0x1b542b880b1116d 0x7c07588b51176 0x5c453b46d5841a)) (q (w 0xf406987070daa 0x836106801f01d6 0x175a36ac205061d 0x230c1f486330bd2) (w 0x16f42558529089e 0x16d445c88b70b76 0x8142b785710b2e 0x7c2bf88bb118a))) (q (q (w 0x1e1438486bb0f1e 0x8341f7870b0d7a 0x15bc45d43ef8502 0x1c960b581691172) (w 0x3ac120820d07de 0x24923a4c2370502 0xa3c23982a50c72 0x1af43ba870b0b16)) (q (w 0xf8438c871d0d8a 0x13c416c84e3061e 0x114c29588fd0642 0x148c41388c1089e) (w 0x12ac55c857f0a52 0x2b7400b880502d6 0x23cc05580b1014a 0x15bc2b882051202))))) (q (q (q (q (w 0x23744468917124e 0x1a5c11b8749121a 0x1dc075803d01a6 0xc842704749803e) (w 0x81416c88270e16 0x245c4938ab912fa 0x10a4208801f00ee 0x3401e80150a46)) (q (w 0x24aa270c4ab0a52 0x17a44048633087e 0x1e3c2ee85db0b2e 0x1c2427f86bb07c2) (w 0x1d2403b897d036a 0x294069855107d2 0x104422984e3089e 0xf400a85230852))) (q (q (w 0x48c294801f001a 0x278221fc4ab01d6 0x10fc3a9c911153a 0x7c03b80eb09c2) (w 0xdf44f0443f8e92 0x3ac3a9856f120a 0x24021bec01f00ee 0x10fc1be890d0ade)) (q (w 0x15bc482437d807a 0x1aec39387771222 0x4e40b5897d0e12 0x7c03b80eb06fa) (w 0x15fc460437d8e92 0xdf4392803d07de 0x132c34a437d81d6 0x269413b849707df)))) (q (q (q (w 0xdf412e81f504ea 0xf4069800d0026 0x7cc171437d8502 0x98412e817115da) (w 0x23ca130c1dd00ca 0x23742b880170162 0xe4c294443f921a 0x5c0d284978722)) (q (w 0x1386075801f0e0e 0x2a74190857115e9 0x2c453289e10aff 0x83403b843f09c2) (w 0x3ac00f870704c2 0x2b7a21fc281007a 0xb642bf897d040a 0x1dc07580ab14ca))) (q (q (w 0xc8456d44e1803e 0x10fc446889513c2 0x1c1c130820d09c2 0xf4140874906fa) (w 0x83600f807701d6 0x1ce4130c7cd0ec1 0x11b41cc84a306fb 0x1ecc2c58afd0c96)) (q (w 0x1b1435e87750f7e 0x15bc34b878d0f22 0x11cc2de862a887f 0x226c16c843e89c3) (w 0xe042f4834b0bae 0x13844568a630c66 0x138c53883c107c2 0x154447e832109e2)))))) (q (q (q (q (q (w 0xfa422784530a56 0x2ae42948523102a 0x35c0b584ab0b2e 0x227445387f515ba) (w 0x22bc52288ab1152 0x2d4052886f113e 0x2a6c27e8a190162 0x834556856f0ae2)) (q (w 0x64401e80d30d2e 0x1d3200fc01f01d6 0xfe439c803d8f9a 0x193c47c40d38732) (w 0x8362a489c881d7 0x29121fcc4830b25 0x1a4a21fc0b1016a 0xa9431344e186d2))) (q (q (w 0x15fe34b87a689fb 0x1a1a2c5c1fb0625 0x1f143c2462b8bd6 0x1c1e03184588d77) (w 0x138a392c54b0759 0x131c1d64727806e 0x1d3605a84588e93 0x11523a9c54b0a3d)) (q (w 0x5ac0d44761876e 0x16d42ea86248ecf 0x8b42e745d58516 0xeb23c6c6330c6e) (w 0x18da3c7c4f509f2 0x1e3c27147a78906 0x164a3d8c5170f5f 0x10a43d847b38f1e)))) (q (q (q (w 0x1f0e268851e8f63 0x164a392c5490e49 0x28cc2eb47df89aa 0x1c2c3c385d490df) (w 0x1b1435e86bf0f46 0xc4c38c871d0e3e 0x81434b83210b7a 0x2b5c2ed45d58556)) (q (w 0x11f44ed46bd8fb2 0x1b1605a845c8d7f 0x1c4238cc48308a9 0x204c00b471193ee) (w 0x2bdc39c471d9036 0x2be239cc3990006 0x19823ecc2cf05ae 0x5a330c68b0606))) (q (q (w 0x12341d641e783ce 0x204e264868e8d17 0x1a4a439c40708a9 0x1a4c458487b8a9a) (w 0x14a4214852290ff 0x22263ea86e89107 0x233634c895d0ce9 0x257c2c2494f8c9e)) (q (w 0x257e51787e092bb 0x1ce24bcc6990a1a 0x10421f5c3eb07e6 0xfce291851f00d6) (w 0x25ee18889f3033d 0xd2230bc4330c2d 0xccc325499782e2 0x135c26743338bba))))) (q (q (q (q (w 0xb1431a44d789ba 0x27262f585d689bb 0x1da24e5c1530335 0x122434547699112) (w 0xfc40a085108d17 0x18cc13d86169113 0x1ea43b549d18c72 0xfc42ee850d0f26)) (q (w 0xbe418183468f27 0x255e4ab85888f53 0x19da4edc13f0335 0x254e2de84f112a6) (w 0x14424f0c2d112d1 0x1bec15149e58a62 0x1c1e03587068df7 0x27de28789b90b09))) (q (q (w 0x1db4322877d0f6d 0x1adc39a87508f6f 0x1782500c00307f6 0x11bc3114a198c0e) (w 0x27cc1884a1f8b7e 0x22b430088b09467 0x66a527c6a10d36 0x1194311495792ae)) (q (w 0x295e231858894ab 0x2572532c7e10d31 0xdc441a4a778a86 0x2a1e29885331162) (w 0x257243fc53110fe 0x14ac43f4a8b8a62 0x1f4c3ea87e090ff 0x1f8634087d38d32)))) (q (q (q (w 0x1a0a3a1c7430731 0x27e43c34a958fa2 0x22b42de85b30d32 0x27e605581a88f0f) (w 0xcec54dc6c30fd1 0x25243114aa38d32 0xda444d494992aa 0x1c8e39b8722955b)) (q (w 0x2ac634c83110fd2 0x2ace22c803308a9 0x2aca55ac35b066d 0x25bc4aa4ac18906) (w 0x10cc218859292df 0x1f763ee8698958b 0x195c3a087730f75 0x16f42d946578732))) (q (q (w 0x1cf639e83988f77 0x2b6619081cb1029 0x14423a9c4050ea5 0x1d041cc4adb82a6) (w 0x17f613785fc8e83 0x1db21bec37d0731 0x2a6c34c476d8efa 0x2b764b788ac9537)) (q (w 0x103a24cc0a50931 0x2b7e2f185e100da 0x1e1254dca9b066d 0x1a3c45847558eaa) (w 0x2b861a883848f0b 0x257e34c895f0a1d 0xd22576c54912e1 0x21c0ce4aef86ce)))))))) (q (q (q (q (q (q (q (w 0x2bd604387f495e3 0x196a57bc3951605 0x16ac32f465b8b56 0xb8e0ef82e28cbf) (w 0x96a256c3930959 0x77412f425b83ba 0x9760ee825c84bf 0x83a207c391081d)) (q (w 0xe3c1df420f83b6 0x19762d5865c877f 0x104a170c1df05c1 0x16a430a44138722) (w 0x10461c884108c2b 0x18622e6c5a70b99 0x16a430946198b52 0x173e2d385ce8c27))) (q (q (w 0x1b0221fc0ab087d 0x16ac4db46c18b56 0x19862658660936f 0x2552124c1d50491) (w 0xe241fe49558d42 0xfee1c483fa87fb 0xb72125c1d50495 0x16842ff42dd83ae)) (q (w 0x17ee2d085fa8bff 0x1292251c38b0945 0x75412344a58716 0xed61c383b4848f) (w 0x1aca4d1c5731345 0x16a407646b38d46 0x272e2bb89ca81db 0x264a4f2c56f13c9)))) (q (q (q (w 0x1a844b149938d4a 0x28165028a1092c7 0x28022bec4970af9 0x75457d4a018712) (w 0x8ae26c822a9423 0xfaa26cc4971571 0xe443d843eb8712 0x2a2e2b78a8a8f63)) (q (w 0x27da4abc57312ad 0xe3c4cf49f78ade 0x29c60ee8a70933f 0xa4a9c6a312a5) (w 0x1adc00146b58d6a 0x1aae35580028d6f 0xa357c6af0005 0x1b2402f40038d62))) (q (q (w 0x1ac637981e480bf 0x792364c6f503c9 0x1cec1cc41e58dee 0xe6639f83988de7) (w 0x1a6237ac7e90d31 0x1f5437146998fca 0x17e3ea805e8dc7 0x1b6a36cc7c50db1)) (q (w 0x1df437246db8efa 0x1b7639b86dc8dcb 0x1bf237bc7cd0e89 0x1f3c35546fd8f9a) (w 0x1b263e786c88d57 0x1aba379c7cf0de5 0x1ef439e46af8f7a 0x1c063d087008e6f))))) (q (q (q (q (w 0xe62001c7a10005 0x1dcc35a43998f42 0x1cee3b987408d6b 0x1c12363c7350d8d) (w 0x1cd439947058e6a 0x1ade39a86b68e67 0x5a0edc1db002d 0x78400b41eb83d6)) (q (w 0x7460e8801683c3 0x5a0eec1dd002d 0x7a400b41df83be 0x1cd6443801683d3) (w 0x5a39ec851002d 0x224400b473f912a 0x1d1641980168e83 0x5a3b9c88d002d))) (q (q (w 0x240fc40178fe6 0x3e00781f88013 0x7e2009c01303f1 0x89c4cd41f990ee) (w 0x1e8626289b68efb 0x782330c5ab0cc1 0x21d40e841e1872a 0x1cd646b873483a3)) (q (w 0x3b20fcc8d903f1 0x216439e40ed8862 0x1cfe472873e8e7b 0x1d123a0c8e10e81) (w 0x23743b947459076 0x5e3fc80168ee7 0x2a2a3dec3691419 0xebc22a47c58d3e)))) (q (q (q (w 0x7b42e786388f9b 0x1e343e7cae504f6 0x1f960a48ab48fab 0x1fa6007800903bd) (w 0x25a23f9c4330c6d 0x17144b448338792 0x1a412e48518b86 0xd24034817890ef)) (q (w 0xd2413a825c910f 0x3407a888d869e 0x22563ee86269123 0x1e3238bc6b50e2d) (w 0x67442948d98c1a 0x115403384129337 0x9ec5724a0d88b6 0x1a62545c6330c72))) (q (q (w 0x22ac45689c915ae 0x1a4c13e8614956b 0x124457a84469573 0x245224af588be) (w 0x1a5257dc00f0026 0xc5c5704aff86d2 0x22562f5889495c3 0x2c0e09c849b0a45)) (q (w 0x66a584c4270a3d 0xfaa585c7e70dde 0x143c28883eb8942 0x44c5854b0f8aea) (w 0x214c40a81411623 0x2c5641a81bb0396 0x15dc58cc1bb10a5 0x228c2ae8b151637)))))) (q (q (q (q (q (w 0x227c45483ad0a92 0x2c7e2f487e0963b 0x143432285d30d01 0x17a427e45d39406) (w 0x2c860cd885289fb 0x179c591c2770c31 0xc5c1c24b258bc2 0x2c560e28b14964f)) (q (w 0x1e72594c03103b5 0x9c4595c5fb0e76 0x255453a89c8965b 0x263a4aac64f0b2e) (w 0x2c4440a498f80ee 0x12540dc81c910a6 0x214a53acb1d0b26 0x1ebc08681a31616))) (q (q (w 0x148c09c8a75089a 0x22a41d684a70a3e 0x29d658e8593113e 0x14743838ab31489) (w 0x2c5453a88a28e0f 0x2bd451c8af094eb 0x2c6457ac4910fea 0x147c29183e90272)) (q (w 0xfe42c988a1094e 0x227c45483ad14ea 0x29d658a88a3163a 0x29d2588c64f15b9) (w 0x227c45483ad09ea 0x2c6658d88a294eb 0xe1258dc1bb147d 0x7cc17e83630596)))) (q (q (q (w 0x2be2083c10703de 0x175c03c82010bde 0x1c8c53981970626 0x1efc16d82d11302) (w 0x19343398aa90f96 0x165c00c8107099e 0x2b640bb81270b7a 0x214c3d7810d01de)) (q (w 0x227c0e581c50376 0x21b444e88a71152 0x113409c806b07d2 0x1fd41fc88ad0a3e) (w 0x25c44558593090a 0x41e58c85231636 0xbf64d681211489 0x2c642538107115d))) (q (q (w 0x22a41d68a7509ea 0x25a2083cb1d113e 0x18a23d7c5f90bee 0x5ac5224a75854a) (w 0x1f743114ad982de 0x2c662f586228fbb 0x147a55ccab90d1d 0x101c5924b1b87d2)) (q (w 0x2c961a0825a963b 0x1e16326864f0f09 0x197a597c3030d29 0x10cc3c64b318606) (w 0x1ede3db850c9667 0x2cc63478b310d29 0x17fa59ac4290bc1 0x2cde2ee85d704d6))))) (q (q (q (q (w 0x129257dc8a915f5 0x2a1c34a44a586fa 0xfc44bc4a878a56 0xfc42cb85d69673) (w 0x2cee2f486011156 0x14ac59ec3770d29 0x1d2a59fc533106a 0x159c1d64b418d6e)) (q (w 0x1ae43cf45658aca 0x2d0e367889a8acf 0x2bea409c4c71025 0x2cc2160c2c70582) (w 0xccc28a42c79026 0x18a410b86728667 0x17ac34048138b92 0x20d40df881495f7))) (q (q (w 0x16242998b4589e2 0x11943f389b10b0e 0x2b7e57b8ade968f 0x1a0434282710bf5) (w 0x6740108b0e8bf7 0x20d442981411616 0x119c3fa81bd0366 0x205443688a70b0e)) (q (w 0x1bbc27684e709e2 0x25743f389b10eda 0x14c459d88b0961f 0x14c459f88b09677) (w 0x2c3c53280e11676 0x2cc2587cb47115a 0xf4c3194b3b8746 0xf7431a4b3f87ae)))) (q (q (q (w 0xb2431c4b478c6e 0x2c3e58788ae9693 0x18cc31a82c10925 0x16ec59883a3074e) (w 0x1a3c32683030ce2 0x10ac20842c18d2a 0x1cdc3b885468607 0x191407484a28a8f)) (q (w 0x10142f047718c8e 0x70c3fa4b4b8c06 0x2d362a1883508ce 0x1124221805707f9) (w 0x2d343b885ad0b2e 0x1cdc505874f04c2 0x229c32786710b86 0x1f8c4a38a89113a))) (q (q (w 0x14ec29f87e70eb2 0xe22d6cb0f115e 0x49404e83bb0086 0x6740fd885315b2) (w 0x10e421d87f50b72 0x149409c858908ce 0xeb42cb85d707d2 0x183445583f3094e)) (q (w 0x227c16085e90c02 0x14ac2bd84371152 0x251c35d86f51302 0x26c453280e10fc6) (w 0x228c2d688b10fce 0x11942c44043961e 0x1f9c4d88043115a 0x150c5a24043915e))))))) (q (q (q (q (q (q (w 0x43408f8b20813b 0x18a421285fc8583 0x148a21cc5bd0c46 0x131413a840d164a) (w 0x2cc434a85e10bc6 0x10e445686010d4e 0x14ac44e88a70ba2 0x2ab22d6caf71162)) (q (w 0x8042ec81e5047a 0x1e1434985b50bd2 0x1dc432686530cce 0x229c39d8a0b04c2) (w 0x17f62cb886d113a 0x1e1621284190bad 0x1f8c54486bb0bf9 0x1e144558a6501c2))) (q (q (w 0x299c2d688ab0b2e 0x22c4532869901c2 0x2c3c451852b013a 0x10c2c084e709da) (w 0x2764ae8043915e 0x17ee39d879d0bf5 0x17442fd84610b0d 0x139c276889d114e)) (q (w 0x1dc22fec64f0c36 0x165c2f88aad86fa 0x26c434085fd1156 0x29943f38a891406) (w 0x229c457864f0fc6 0x10c27384ed113a 0x96a2fec09d161e 0x148c34a834104ea)))) (q (q (q (w 0x2cfc17e84e295b3 0x22a444f8ad911fa 0x129c28b8b3085fb 0x178c202840d05fa) (w 0xbf63008af70bc2 0x1ac41f685f50bad 0x17d402a82469643 0xfb422385d70bba)) (q (w 0x1d8c380839908c2 0x229c323877105b2 0x2c8450543ed913a 0xb6c02683088e03) (w 0x4740908ab1148a 0x2c86436889d021a 0xd3c2f485191661 0x1341fa8a710bae))) (q (q (w 0xb6c16c83091136 0x126c253864b059a 0x8043808b2109c6 0x16cc2da83af0766) (w 0xfb4333866b0ca6 0x2a2407087590b2e 0x1f8c53287e70d76 0x22a445782fd1156)) (q (w 0x1394436889d114e 0x13c440a84e709da 0x22c458788a3013a 0x193c57d409d8bfa) (w 0x17f63bd87e687db 0x27445684650086 0x2cc42628ad88087 0x27630086a70bc6))))) (q (q (q (q (w 0xd2c380c2f505c5 0x269a538c34f0ef7 0x29121edc3db07c2 0x1a1256cc121023a) (w 0x3dc448466b8cd6 0x178412886189123 0x9441a54afb8bce 0x44c52f4b0f86ca)) (q (w 0x20543fa80871643 0x6ec0e581cd10a6 0x2cc2021c043114a 0xd4443d4b258c1a) (w 0x180456f4b458c9a 0x2d3e51c8446969b 0xeb25a8c2a51541 0x2c8a2a9c5570aa6))) (q (q (w 0x155e2f085e70866 0x149424d83e910dd 0x180c2f0486f8a46 0x182c034825a9647) (w 0x24d2305c5e10bce 0x18ca49ac4c7085e 0x29ac34a4b538c06 0x101450c4a6b8c12)) (q (w 0xd2c07982e2880b 0x1bf41234a19868e 0x2a2432246fd8d62 0x16ec2db4b558fc6) (w 0x18241bc869496af 0xe8c1d3810686f3 0x2d6e34589a696b3 0xccc12284a10d6d)))) (q (q (q (w 0x14b454387431136 0x21b444e88a70a5e 0x2d762eb85e90bba 0x20d21f5c49d07d5) (w 0xde6295853306f2 0x2d4a5afc45f0c71 0x117c31b4b538d16 0x2d8e2f4869096c3)) (q (w 0x147a5b2c1130335 0xeb25b3c4330856 0x119458c4b69885e 0x2dae30786909633) (w 0x1f325b6c3650709 0x1740694b6f87d2 0x1dc21f899a81a7 0x266e13b825a887f))) (q (q (w 0x2dc6050809b1489 0xf6505803d07f5 0x2dce26584c512e1 0x14925bac139087d) (w 0xb4432345538aa6 0x181c59846558caa 0x19422c4b77875a 0x2c8e2008b2296f3)) (q (w 0x25c429284ab16e9 0x3d43834b75880e 0x101c4b885250e0f 0x25464a8858496f7) (w 0x2df63a3846b0de5 0x17bc31282650bb1 0x16d439d821303ca 0x11ac32886530cee)))))) (q (q (q (q (q (w 0x22b456e85bd08de 0x165c436889d114e 0x1aec4ac87bf0f46 0x2dfe53280e10fc6) (w 0xed25c0c6f30e8d 0x22925bec58716fa 0x71c3fa4b8392ba 0x25643ba858708e6)) (q (w 0x2e1645684f1102a 0x1a042fd84210b0d 0x227445387750fa2 0x11343c645fb8c36) (w 0x25642fd4b87876e 0x17ee45885d10c9e 0x2e1c271849b12f1 0x228c1f4840b15b2))) (q (q (w 0x17ec30082fd0bc2 0x205427384ed09ca 0x22bc5c18b8509e2 0x22844548599114a) (w 0xa45be42fd8086 0x22b43c385bd0b6a 0x165c021889d114e 0x1f8c35d89590eea)) (q (w 0x17ee4ae84e709da 0x25e62e282010b69 0x191c2f985f113c1 0x19ca4f0c64f0d02) (w 0x2df62da8ad9860e 0x17a42ec82371625 0x16ec2c3845f0c66 0xb3416c889b16fa)))) (q (q (q (w 0x3843df87750c8e 0x278445885fb14ca 0x13b427386bb12f2 0x1f443f18a8912ba) (w 0x2274436859712b2 0x3243fa49e1914e 0x115422e848700ee 0xfa420b841d04ca)) (q (w 0x17d401f85d70bb2 0x1d2c37986c90d8e 0xebc01483b50e8e 0x194c33385b30b6a) (w 0x13c42fd897913c2 0x3844ae84ed09ce 0x1f8c53286cd0d76 0xbf4455859712b2))) (q (q (w 0x2284436889d114e 0xfe45788a50086 0x1d22064c3af0b65 0x5cc21f42fd8852) (w 0x1db4288441d8272 0x102c22c45f58fce 0xee42fdcb71148a 0x12065b8848108b6)) (q (w 0xeb4363c4011289 0x22a444f848116e2 0x16d401483b48903 0x1d2621586328d9b) (w 0x14124a2c40108a9 0x11fc3b0450588f2 0x29161db8a0c93c3 0x2a2a3e7c42b0f9d))))) (q (q (q (q (w 0x1f3c3c647498e92 0x2df6166864a8f9f 0x299c2ec8a1f01a5 0x299434c8ab501c2) (w 0x10c44e88a70b2e 0x34e45588ad0bd6 0x2c7250fc3cb0b65 0x14940b38af70c16)) (q (w 0x14ec29580d3080e 0x228c2a188350a7e 0x229401f88b10a62 0x34e45780431142) (w 0x25c423c847f1595 0x14ac454889f16f6 0x229401f85311146 0xdf2305c0431142))) (q (q (w 0x193c33887710796 0x1dd43df8aab0b12 0x229c2cb895914ca 0x14c429f853b113a) (w 0x22ac45888a5007e 0x193c2768aac86fb 0xdf42cb8a651556 0x14fc29d889d114e)) (q (w 0x22c4452803f0a62 0x22bc069860b1156 0x197426740d39162 0x17ec5b88aa686fb) (w 0x268c0de88148bf7 0x6f603b80a510a6 0x2b7432684d5099d 0xedc1d684a9020a)))) (q (q (q (w 0x6f422c845b0802 0x14ac454889f0bf6 0x228401f8533106a 0x117c3f386ef0086) (w 0x1dd44c987f50b12 0x6f645288ad12b2 0x22aa267cb7f1149 0x1dd42c484cf037a)) (q (w 0x96a0dec8a512b2 0x2a1c2f085e30816 0x1ada1bcc60106f2 0x16cc3cf84a10052) (w 0x17fc19982450b6a 0x18cc135889b0b76 0x18342eb85dd150e 0x227422a8a0d07d2))) (q (q (w 0x228c297867910da 0xcce45585970c36 0x2dc26b815901f1 0x12a4082864d059a) (w 0x10fc322864b001a 0x142428380bf08b2 0x175c1d6847507d2 0x1bcc2f4860d0eba)) (q (w 0x16cc2dd83cb0c66 0xccc1d783b7077a 0x2aac35d858908be 0x1dd4377876d01c2) (w 0x25643f38a650fc6 0x186c1bc88ab0b2e 0x22a444f8af7037a 0x14b4297889d114e))))))))) (q (q (q (q (q (q (q (q (w 0x228c2998835115e 0xfc29580d3114a 0x10e2082c0431142 0x25643d1858109da) (w 0x174457b8379115a 0x14b433c889d114e 0x228401f88a51146 0x165c3c341598086)) (q (w 0xa42de85b4837b 0xf1450586f7076a 0x227445388ad037a 0x229401f852d0a5e) (w 0x1f8c35d85970086 0x67c03f8b5c837b 0x47c16088530a12 0x21fc5a1411f821a))) (q (q (w 0x47c271849b098a 0xeb427684f1102a 0x121c23c847f0fea 0x228c454889f0666) (w 0x47e455859709ca 0x199c3228507166d 0x16cc1e7873b0f3a 0x6f430d811f075e)) (q (w 0x1db40708aab0d76 0x1f9c53287e30dde 0x4140ac88ab0b2e 0x10c450889d114e) (w 0x14b429780d30cf2 0x229401f88a3115e 0x47e3df8670820b 0x214a0acc3a71649)))) (q (q (q (w 0x4e421f819d02d6 0x18cc45641bd80ee 0xebc2d985bb0c3a 0x175c22f845b0bd2) (w 0x38435d8589037a 0x29943f187750dde 0x22ac2cb89590fce 0x147c291897107d2)) (q (w 0x228401f852b114a 0xb0645781050086 0x1624437845f0e0d 0x29943ba80e11556) (w 0xcce455859712b2 0x96c22e89810839 0x162457384db0efe 0x29ac22f85250bce))) (q (q (w 0x14ac4528b7b080e 0x41402188a1007e 0xccc1608af701a6 0xfc29588a50582) (w 0x10c450810501a6 0x27c45ba42c1915e 0x12041e086e70b5a 0xd043498b73075a)) (q (w 0x2b9c07a860104b6 0x29ac29285e70bc2 0x227c4b88407080a 0x228433c852b1152) (w 0x2bdc06981050086 0xb0425b88a50b02 0x1b342d940d3807e 0x1bdc13087710cce))))) (q (q (q (q (w 0x227445384ed1416 0x38455586bb0f0a 0x22ac2cb8a650fc6 0x10c28088a501a6) (w 0xb0425b88af020a 0xe9c30a403f807e 0x273c383851e81a7 0x16f4314410587fe)) (q (w 0xb060e2803e84c3 0x1c01784ad09c5 0xde61db8333947a 0x2d6435f878d1621) (w 0x22a402188a1007e 0x193c58f84e5113e 0x228c29c803f09f2 0xf3e16088351162))) (q (q (w 0x280c2f083ed1155 0x228c29c88ad14ca 0x2bdc56288351162 0x164c160856b0852) (w 0x22a45ac86bf079e 0x10c450803f113e 0x15ac56283a10f1a 0x1afc1e785930582)) (q (w 0x228444f88a916b2 0xce2160c03f0086 0x1bc40de43cf9376 0x115422c84d10a42) (w 0x1afc3c7854b07fe 0x10c450803f16b2 0x6f6160889f1152 0x4340d38a5f10a5)))) (q (q (q (w 0x116c22a87b100ee 0x22845ac86bf076e 0x41c44f88a90086 0x6f42c9803f0a96) (w 0xfc5ac86bf0582 0x227c45480431142 0x6f627c8592834f 0x2dda0d3c1a7115d)) (q (w 0x102e27c82c1939a 0xe841ea83db1419 0xfc58a88a2883b 0x416082878e887f) (w 0x69c21f854d0b26 0x227c4548b590d7e 0xfe01f80431142 0x22c2021c6a31149))) (q (q (w 0x10fe01f81a78d36 0x22b2240c11312f5 0x133e01f84a98d42 0x227c1f088d90f1d) (w 0x18343c743e19152 0x22a444f83e10c66 0x22245a688aa87c3 0x50457886e9145e)) (q (w 0x157c42988350fea 0x6ec0e281cd0a56 0x228c44f83e10b26 0x10fc01f80431142) (w 0x1d643ca43e1899e 0x22ac5278ade89af 0x20d40a08af507e2 0x12240dd81c510a6)))))) (q (q (q (q (q (w 0x228c44f84cf07c2 0x10e01f80431142 0xc4a1f0c6c30671 0x1a8c01f44cf8e46) (w 0x227c0ac878e8a0f 0x1a84456843f1152 0x273428388a5007e 0x1a844568483083a)) (q (w 0x10c01f88a9113e 0x107621f8507114a 0x156c1db837908b5 0x7340dd8593139a) (w 0x227c21f88a9083a 0xde60218507114a 0x22941bc84830951 0x10e01f80430a0e))) (q (q (w 0x18041d684c107e5 0x22a444f82c70c1a 0x1a8445684f90a9a 0x141c452869b1162) (w 0x4121bcc043007e 0x22c4456854d0906 0x1a8c34d86a1114a 0xfc454889f06f2)) (q (w 0x15340d341058086 0xfc35188a50b26 0x2720d3c1050086 0x16641f9851f081a) (w 0x15343458489094e 0x1a8445288b1115a 0x227c0d386a30d36 0x276021803f1152)))) (q (q (q (w 0x22c4456854d07f1 0x1a8c34d86a1114a 0xfc0218105013a 0x10e13d8690807f) (w 0xd3a04ec1490a1d 0x13c43e2410584aa 0xde61ad8686834f 0x1eba20ec237053d)) (q (w 0xd3a21fc5c70b92 0x48c0d444a984b2 0x52c0a786b68a0f 0x15842ae83ac8a43) (w 0x5c4294455d8b26 0xd2c17a834e8ac3 0x16b62ad86948b33 0xa6a2e3c1670695))) (q (q (w 0xdc434a45c98576 0x27e04f82a08bf7 0xd2a305c2bd053d 0x2bdc2f346cd84aa) (w 0x1bec10782a28de7 0x1c1e17a86928def 0x1d7629280f50a3d 0x2d823b8c6030f1d)) (q (w 0x130429147878bd2 0x2d422d44c1898e 0x1e7e21384128f3b 0x103a3cec79d08ba) (w 0x1fd62f385e30856 0x20d613c827b0d29 0xd1a436c227041d 0x672437c34b01e6))))) (q (q (q (q (w 0x197a43fc1410aee 0x28422d489b898a 0x23f4291489f877a 0x229e35d85b49143) (w 0x188a454c2d90c8d 0xbe417148ab958e 0x177454b86289163 0x7b41588a5c92f7)) (q (w 0x1c46388828e9377 0x267622a89e11339 0x1d9a4e7c9c91225 0x3c40ef47678246) (w 0x14942618b6893e3 0x7b412f4a4f8a52 0x1a410f86f7041e 0x1e7c22d4a6b8dee))) (q (q (w 0x2a1e4a386728f3f 0xa8a556c25314e1 0x1b1255ac1dd03b6 0x83a362c38f0722) (w 0x289c19b4ac78446 0x2b2e2198618944f 0xa3a567cacf0669 0x266c2f04add840a)) (q (w 0xf8c2ed499b8bce 0xebc2dc45db851a 0x11641e98a4e95bf 0x101c2f343d388ba) (w 0x81c0ff8af8949f 0x1a44219856883ff 0x165c32242078d26 0xe1c5c083b495eb)))) (q (q (q (w 0x2c5655586489623 0xc3a58fc9fd0515 0x167457c4b2585b2 0xafc5b64b37871a) (w 0x2d6657486729687 0x192a5aec64f13d6 0x38455585dd14fa 0x2d8613e861894fb)) (q (w 0x24aa567cacf0521 0xee40604b6988e6 0x2a2c1eb845a8183 0xd5419a43b988fe) (w 0x1c457c447f859e 0x165c323406f80de 0x178c21585e680e3 0x22404b87ee96e3))) (q (q (w 0x216c04287fa96eb 0x28fc01f4b7796ea 0x2dfe04b8a5e96f7 0x22dc42d813f1079) (w 0x219c09f88489703 0x150c2c24b839186 0x2e1e30285e2970b 0x111a5c4c69d0c45)) (q (w 0x1a9452a4b8b88ca 0x178c5b0834a94ab 0xbc437a4b6196e2 0x91c35a870285e3) (w 0x2e3e15c8808971b 0x247c00780090e7d 0x17a42958afe9723 0xacc15780089727))))))) (q (q (q (q (q (q (w 0x240ee829a972b 0x240ed81f9001e 0x244e34b97801e 0x2e5a5ccc8bf001e) (w 0xc41074b9783f2 0x9345cdc29f0536 0xa6c0318b28973b 0x4c5cc4b29853e)) (q (w 0x2e7e4378b289733 0xd2a5cbc013172d 0x130c2564b9f973e 0x3c39e44c38a32) (w 0x218c00988630012 0x1f5c2de8a868a33 0x18e42188ae4950f 0x254433a4ba18c6a))) (q (q (w 0x2e8e07b852892a3 0xa6a5d2c2fb068d 0x28625d3c2290446 0x2d42084ba986de) (w 0x197a5d5c5291106 0x269413b83ef87de 0x26ee30789ba975b 0x93c5d7c6090bc5)) (q (w 0x934541834a9763 0x2e961798ba49507 0x23d21f7c3ef0cb9 0x213232ec46708e6) (w 0x27125d9c5310a66 0x2ed645d816d02d2 0x2ede0fa860514b9 0x207a5dcc4f11019)))) (q (q (q (w 0x1a2c31c4bbb89e2 0x2efe2398952977b 0x2f0645d8533106d 0x110a5e1c6010c69) (w 0x220c2084bc587e2 0x2bc0d44bc78a52 0x2eac3b34bc9824a 0x125c5e481dd0956)) (q (w 0x1d9e12a825302e2 0xd225d5c1710695 0x241a5e5cae305c6 0x2ece5d9883f0a86) (w 0x20225e6c0eb11ed 0x24125e7c80b0c9e 0xbfc1f74bd18c9e 0x10cc30a4bd38d22))) (q (q (w 0xd8c16f834497ab 0xa5415782b30026 0x2f5e12a87f4868b 0x15aa5ecc2550bcd) (w 0x29a22b5c3a10746 0x17ac4324a699766 0x1a445ea869297b7 0x2e825eec2ff17ab)) (q (w 0x27a5efc29b04aa 0x123c1d6409f8416 0xd4150448b8916 0x23f42b4448f805e) (w 0x132c2b2842f139a 0xbac20f88328acb 0x1a04311826d042e 0x20ce34e86250d06))))) (q (q (q (q (w 0x1cf25f0c3a70925 0x161a5f1c09b0142 0x19412f4be588ca 0x7b45d38be78542) (w 0xe125f4c2290446 0x2cbc3534beb86d2 0x159434a4b2f8c02 0x1d6422345658d22)) (q (w 0x2fb62ba83f10fce 0x164a5f7c06b02ed 0x18043484bf18d16 0x2fd607085d897e7) (w 0x14425fbc3f110b9 0x59c2914bf987e2 0x1a742f587dc97f7 0x2ff612085d88fbb))) (q (q (w 0x1a525ffc53110b9 0x101c22c4c018a56 0x1a6c35189129807 0x165c4b68698980b) (w 0x17d60a485f492db 0x301e0fa827d14b9 0x1252604c4f1101d 0xe1224ac3a3074e)) (q (w 0xa6a605c2af06ea 0x117c2c94c0d80ca 0x303660682a0981f 0x304616282bf0a31) (w 0x304e241849116ed 0x305611682270541 0xee260bc1231569 0x104c49b43b98742)))) (q (q (q (w 0x6ec4324c198742 0x29660548a589837 0x30760ed86c5148d 0x307e295852314d1) (w 0x1d2382c7050ea1 0x19341824c2180c2 0xcdc34280fb059a 0x1b8c4de8a03030a)) (q (w 0x22c35b40fb86b6 0x19641d643058e86 0x3b613d80ec9847 0x185a261c0f50985) (w 0xe4417e46178b52 0x2f8e0528be285fb 0x1fa256dc57715b5 0x1a6c4f547e98026))) (q (q (w 0x18ae34e862a93d7 0x22224ddc1f51375 0x15e457848898aea 0x26562bb899495e3) (w 0x2f9259bc1d9166d 0x278c1f94be58d4a 0x12961c584a4984b 0xf258cc6a51631)) (q (w 0x7545c6403d8712 0x2ede0f68bb6971b 0x253a4b7c6a112dd 0x15d43c9494f8d36) (w 0x204e35088128f27 0x2d323d7c5a10f5d 0x167c21f4b4d8736 0x7fe0e981fe887f)))))) (q (q (q (q (q (w 0x103a428c59f10a1 0x309e2f085e300da 0x2e2a3f4c1f90fd1 0x15c45f24b8b8ae2) (w 0xfb635083ec97cb 0x2ce2556c00d1559 0xe845a64b398aea 0x1e7605a879c969b)) (q (w 0x185221cc6a10871 0x1b2c04c4c2984ee 0xbfc1c240998d5e 0x30ae53d8b6c8d97) (w 0x30b6035851b0825 0x5da5ccc8bf1731 0x2bca617c005000e 0x165c2da4c3180ee))) (q (q (w 0x30d620383d29867 0x202a61bca7b0709 0x20f261cc8f908ce 0x97a61dc7ed08ce) (w 0x177c0368c3d84ee 0xa6c6068c3c987f 0x31061d08ae4987b 0x310e03b81fb0541)) (q (w 0x31162d385a90c69 0x2ca2620cc410b9d 0x7343f74c4780d2 0x11942348c4990be) (w 0x1784036825a9897 0x20c066425b8bc6 0x1ffc23488ec8107 0x178c5b88618819b)))) (q (q (q (w 0x31360098ab48c33 0xacc0fc8b95001e 0xfc42ee4c4f855e 0x314e1d183be98a3) (w 0x297262ac4d508a9 0x3bc0bc4a5d988a 0x6641f88b4e98af 0x1261f280488333)) (q (w 0x116a03ac43500e9 0x2e5a21ac2a10efa 0x17825a7c36506c6 0xd2262cc637089e) (w 0xc944b44c5b81de 0x31762a68afe864b 0x180457f4c5f8c02 0x183c1f78b6a98c3))) (q (q (w 0x247c327892296d7 0x270c3278b9098c7 0x318c004800f0026 0x3c00981e098cb) (w 0x2db2633c5a50012 0x193c4954c69855e 0x99c37e4c6b925a 0x31be1ff878e98db)) (q (w 0x5e2638c2b30709 0x31ce437834b00d6 0xd2263ac5bd0ce5 0x2e7a5d1c1731746) (w 0xe7457d4c7784aa 0x1ba57dc3950722 0x61c0c280fd01fe 0x4f409d86b681fb))))) (q (q (q (q (w 0x2f760f98bdc81ff 0x1a4a63cc3ef0d21 0x197a63dc7a10986 0x34e5ea8c7901a6) (w 0x178a63ec51b18e5 0x1fba63fc61904f6 0x31045d04c818556 0x320e1f485289883)) (q (w 0x1f4e34d87d313d5 0x2ca23d3c2c50f4d 0x1f4c4344c8582e6 0x21ac2a1801f06a2) (w 0x217c1b3882f06d2 0x322616c8310990f 0xd22645c0d10171 0x140c4f54c8d86da))) (q (q (w 0xd241a78351046e 0x27c432789af102e 0x1ec428d8409005e 0x14ac22a845b07d2) (w 0x1534416854f101a 0x21cc413882b0b2e 0x20942a483ad076e 0x140e00f854b1036)) (q (w 0x1ec640781bb003d 0x140e281881f0aee 0x140a4d7c1bb101d 0x1ec2281c01f0b1e) (w 0x140e281881d0af2 0x1c723d8c0b50869 0x24412800f0026 0x240ee4c8f904a)))) (q (q (q (w 0x12d45884c918026 0x20fa649c3c70836 0x6744ca8c95827e 0x2ff410e8646992f) (w 0xa2a10ec2d90b2e 0x23ea43ec64710fa 0x325264cc8ed07e2 0x46c1874c9582a6)) (q (w 0xb642cb820517fa 0x326e1b486908237 0xa6a64ecc45172d 0x17f264fc1fb046e) (w 0x13c44ae4ca18d46 0x7c488882b0d46 0x271429989c09947 0x244e24ca58e8a))) (q (q (w 0x2582653c00f0026 0x97c14f4ca98d46 0x20ba655c0050062 0x216a656c14902a6) (w 0x20da657c5750aee 0x32ac1074cb18282 0x32d600780169967 0x2c92653c90b194d)) (q (w 0x904102828b127e 0x24fe48888bb121a 0x1bd25c8c0131721 0x121c31c4b1f963e) (w 0x32e634e8698996f 0x2eba65dc13f16c9 0x1641244baf84a2 0x79265ec335066e)))))))) (q (q (q (q (q (q (q (w 0x32fe2d1821305da 0x269a660c09711d9 0x182a32dc65b0a0a 0xf3c2884cc38146) (w 0x331610582a0879f 0x2e7a39dc53b0e75 0x14ec3a14cc784fa 0x10342f3453b8a7e)) (q (w 0x295e2768a569993 0x1ae239dc53f0e75 0x17e4665c31f0636 0x333e56b85d8999b) (w 0x2aca668c4070eb9 0x1c8c1874cd3880e 0x26c204845899ab 0x33660a7830899af))) (q (q (w 0x1162560c4071581 0x333c65c4cdb8bbe 0x124431b4cb98bd6 0xf861f086f4999f) (w 0x1792550c5bb1541 0x1dc20e4cdd8802 0x337e0fd829a883b 0x68619c89bf0341)) (q (w 0x1ce2670c1190611 0x12fc06c80210792 0x161c3428423009e 0x6140ce819b0b0a) (w 0x1bbc4d887d1030e 0xcdc39689650dca 0x15cc1ad813f0a86 0xbcc512404f8d3e)))) (q (q (q (w 0x17a460040d985ea 0x25963b488888847 0x21b2600cb4711f9 0x1afc2c94ce38062) (w 0x339e299809c99cb 0x2fa2674c3570d61 0x31d2675c2311786 0x1bc45784ced8d42)) (q (w 0x33be29985fc8de3 0x18dc53184330759 0x33ce1648cb699e3 0x33d618f81fd061d) (w 0x33de14881930629 0x1ac466cc14b19b1 0x33dc1ac820303fa 0x27f4551833508fe))) (q (q (w 0x11fe37a86c30e46 0x1f62670c11719c1 0x8e411f820303fa 0xbc612082f099f3) (w 0x1ad267dc68d0709 0x18da67ec0910116 0x131c6784cff8c02 0x3406272859299e3)) (q (w 0xa32681c4830c71 0x1a41e94d05931a 0x110a536c5e714da 0x1d0c1fe83b108c6) (w 0xbec34847518ea2 0x33ae15b8cea9a0f 0x2d7a683c2ff1a0d 0x14ac3494d09854a))))) (q (q (q (q (w 0x159c2ff4d0b86a2 0x343604b89948acf 0x572687c5cb0759 0x2d14339415d87e2) (w 0x212c327884c968b 0x1c5e38b82dc9a23 0x55a689c24d1741 0xa420abc6af0dbe)) (q (w 0x35236fc19f131a 0x2cc150498d88be 0xa1c150803e9a2b 0xa1e152807703f6) (w 0x1c5e0eb80e50e2d 0x4da68bc5310d09 0x2cc1514d1989ca 0x347604287ec9a37))) (q (q (w 0x19743fd8465100d 0x347e0438a5e8cbb 0x1624298846711d5 0x25c0cf4d218b0a) (w 0x7e40078c909a47 0x33763038cdc9923 0x3496009800f02f1 0x349e1b7836d194d)) (q (w 0xc124fdc20513f5 0x128425884170122 0x2604287851110fe 0x1bd44ae8a2f0792) (w 0x5042998a650bfa 0x201c3008804860b 0x3412e886e9a53 0x2e4648f8b909a57)))) (q (q (q (w 0xc0a5afc5bb16bd 0x1ff2181c06d0bbe 0x21aa696c80b0a62 0x5044814bff97fe) (w 0x32441a74d2f9092 0x259443f4d318fd2 0x150429e874292cb 0x34ce0a98b0a8a7b)) (q (w 0x2cb269ac6ef10fd 0x2cb634086850842 0x17f451784170a21 0x5e269bc52f14ca) (w 0x32d20bcc005000e 0x212a65ac0090026 0xbe43f44d398a86 0x2bae57583149a77))) (q (q (w 0x143a69ec2d91535 0x23d21f5c51107d6 0x1d12287c8f30bd6 0x34fe00780090026) (w 0x3c00480130e81 0x246446f89689a83 0x9f45d04969911e 0x3d41a44d438c6a)) (q (w 0x117c03b845681eb 0xd1c16683149a8b 0x8b41398c909a8f 0x352e1028c329a93) (w 0x24926a6c37516d5 0x31d44614d4f98ea 0x7cc1b98bd49aa3 0x320664088669aa7)))))) (q (q (q (q (q (w 0x27f44c0828f033a 0x7bc0f982ca9aab 0x22dc04b88548597 0x2b3e1208ace9aaf) (w 0x1fb26acc13f15e1 0x2c4a6adc7f7027e 0x244e04d5d859a 0x35026afc013001e)) (q (w 0x13c440e4d419236 0x357e47f8d5e9ac3 0x358423384f10fd5 0x2c4a6b1c5850b0e) (w 0x200c65a4d659922 0x359e04287f6996b 0x205a6b4c4f11059 0x150c47c4d6b89e2))) (q (q (w 0x14c461c4d6d907a 0x21226b7c5890b0a 0x35a26b8c92d0a86 0x35be6b78d630a62) (w 0x161c6b084651281 0x1ff26b9c57b0b0a 0x23e26bac8eb0112 0x2e045854d778a1e)) (q (w 0x7cc6a64b7f96fe 0x35e6300825a9a9b 0x34826bdc46512c1 0x35bc69689071776) (w 0x11946b84d219ac6 0x23dc23388089afb 0x24b44a7892a9aff 0x2b264ac8ac89b03)))) (q (q (q (w 0x2b22021c04317a9 0x13146124d838b7a 0x1a4c34a865f0c22 0x2f065e088b88c23) (w 0x361641b81411171 0x281a397c5bd0e5d 0x202c40288070bd6 0x249463580709b0f)) (q (w 0x272c41f4d899256 0x7742f34d8b93b6 0x26864d0828c9b1b 0x30ea69fc8451a7d) (w 0x2ee261ccc390a86 0x30b261dcd690a86 0x8cc0244c2d8852 0x1d613f80748093))) (q (q (w 0x2f7213fc1d3197d 0x15d45e24bdd85f6 0x32fe2b78ce6978b 0x2d4a2b9c57313b5) (w 0x3c462d4b538752 0x295e2b88a5698b7 0x281a548c69f1521 0x1a843974a078d42)) (q (w 0x2dae0f98b6a8e5f 0x31b237ec1d50df9 0x16845954c6d83aa 0x339e0eb8cf89657) (w 0x154a2b3c5a10acd 0x31144cf4553892e 0x196e2d5865a933f 0xd2a3ecc1d70fb1))))) (q (q (q (q (w 0x15e43784c7d98fa 0xc162b783048de3 0x295a2b7c39d16a5 0x1a7c68b4a578d46) (w 0x2fe62ba8bf896a7 0x33c244ac69d1129 0x15d41f54cf1988a 0x15c62b8875087d7)) (q (w 0x2f822bac467088d 0x14cc3f647518746 0x9dc6484be18ffa 0x345e3f48d6499f3) (w 0x23f434981591845 0x9cc12e4c2383ee 0x1ff439789029acb 0x363e2f5890c8e5f))) (q (q (w 0x174e5178aab0ba5 0x31a6c8c5ef03c9 0x2bba062c0c51a12 0x14ac6074d0982ce) (w 0x31762f48c5c981f 0x24444898a690fa5 0x3656042887e9b27 0x21ac4058907109a)) (q (w 0x24146ca884a9b2f 0x171a6cac8691012 0x17ac50345c786ce 0x366e13e86189b33) (w 0x249c2f586bd0c55 0x2e7a35ec92f1256 0x297257dc25515f6 0x14e46884c419882)))) (q (q (q (w 0x1a0c5e886870d06 0x34466c18d8097a3 0x28945618c071881 0x24c44874c078576) (w 0x16d40148b109263 0x6660a081989b03 0x36766a08c6518e9 0x34b26cfc74b0769)) (q (w 0x2ee44204da188e6 0x369657888069b47 0x6ec0e688671706 0xd6c09f83369b4f) (w 0x26664fe89989b53 0x281a6d5c9cd0d29 0x2d8e152838116c6 0xed25f3cbe70535))) (q (q (w 0x26e45fc4b419682 0x26e60a4853317ca 0x21726d6c1fb043d 0x369a6d7ccad192a) (w 0x9346484da7838a 0x16f458b8d869b63 0x361e0ee8618962f 0x36ce44588db0f5d)) (q (w 0x36d620385570eb9 0x1d1255ac6c51569 0x266a6dbc16902b6 0x95c664499b880e) (w 0x36e62ac85229993 0xeb25bcc06d16f1 0x9d45b548d991b2 0x1e325b5cd790ef2))))))) (q (q (q (q (q (q (w 0x11541d083a90856 0x11e446c4dbb941a 0x9d46bc4479874e 0x1a346004dbd8ef2) (w 0xeac1d187ce9803 0x37062f48a5c9b7f 0x4da383c2f90e0d 0x36321eac3d507b2)) (q (w 0x113c20743d993c6 0x21945fc885a9b1b 0x37162cb8c509b87 0x7fa66bc48719ad) (w 0x15e447541ff85a6 0x21ea657ccaf10ba 0x15e44784dc78312 0x15e447a4dc990c6))) (q (q (w 0x8a46d84dcb90ce 0x2072114c2a10546 0x21aa6d8c80f0af2 0x23fa6e6c9070aee) (w 0x2ad26e7c8630aee 0x15e45234ab5816a 0x15e447c4dd18e7a 0x15dc4e04dd390d6)) (q (w 0x15dc4334dd58e7a 0x15dc4294dd79206 0x19c22d48539146 0x207c2bb880e9147) (w 0x21a44aa88669bb3 0x376c2bb89049bb7 0x21926edcdd712aa 0x1ff26eec9010aee)))) (q (q (q (w 0x9f43084ddf8aee 0x129c598861503e6 0x184600f854d07e6 0x1162e6804507cd) (w 0x165c6f0c57911ed 0x1e8c53989c91496 0x292e34b85eb0c46 0x378e432857911e5)) (q (w 0x2bd26f0cde110d1 0x147c54f8de58936 0x292c31183e90f46 0x17ac34b85bd0c9e) (w 0x3032525cde11bc6 0x15dc4344de783f6 0x2dbc4b14de9920a 0x318c2cb895512c7))) (q (q (w 0x11525b7c91f122e 0x25226f5c38f0722 0x245c4918c630bd6 0x37524a4c5bd0d2e) (w 0x188a6f6c011002a 0x2a5e34b85d7152e 0x1a5c2f588ab15e9 0xaac6ef8c809157)) (q (w 0x13e446c4ddf9bae 0x1f0c38c4def89ea 0x169c3a447c3803e 0x169c3ea47cf8f9e) (w 0x120c6f747d59516 0x1e3421987d49be3 0x18ca219cdbb076e 0x2a3a6f9c5a70b52))))) (q (q (q (q (w 0x546e84df58956 0x15e442a4df78022 0x15e43f74df9916e 0x103428f45798ff6) (w 0x10c4163440d984a 0x2c6fb4dfb8f1e 0x126c3e7851e9bef 0x19d43df8a9f15ea)) (q (w 0x1a5c0ac8dd30c9e 0x37dc3c784f909ca 0x13ec6d883211b92 0x37846f1801f0b26) (w 0x37f612a8b7a95eb 0x18421f9cb0907e5 0x184600f8b31158a 0x7c19081cb1b61))) (q (q (w 0x372c58d89549613 0x164c57a84e509a6 0x25566f18de1003e 0x292c253868b1b95) (w 0x7c4aa845f07e6 0x2d9a4aacdf71b92 0x7c3c782c709a6 0x129c3458610858f)) (q (w 0x374c163859307e6 0x37dc6e4801f12aa 0x1e3c2698752858f 0x374407784e287e7) (w 0x7146174611877e 0x11124aac01f065a 0xc3c42d871f0eae 0x8d40044445929a)))) (q (q (q (w 0xd1c1b1837f046b 0xdc0168445059a 0x36c45848dc9075e 0x2142222c01f0396) (w 0x215c417835d0a8a 0x1a0433982a703aa 0xa3c4be81970d06 0x274c3778a030f7e)) (q (w 0x1c7c390871b13d2 0x1114271810d0626 0x321451f8c13040a 0x18b431886050bbe) (w 0x2c2422f86970bd2 0x12442bc83e90272 0x37dc00f868b095e 0x1bc41744459b92))) (q (q (w 0x75c16880c510ae 0x16ec2e281130222 0xc3c6d8812d0b3e 0x72c33a86730626) (w 0x1c3c4a389b31306 0x304c102897d0e16 0x178c11b8255147e 0x25546fc8bfb088a)) (q (w 0x12442bc86110032 0x2c242c98697091a 0x103428f85230c9e 0x15e2062c01f0ea6) (w 0x95451f82ab039a 0x178c11b87771bf2 0x299c31186290bd2 0x19cc3e587c70d86)))))) (q (q (q (q (w 0x4e40628dcb0b7a 0x164c22f86970a46 0x316327801f1612 0xaac6fc8dfd0bc5) (w 0x188c31482d90bd2 0x1f1c54f8a670306 0x15e42de86730f7e 0x129c345848b1b96)) (q (w 0x1a5c32780c50936 0x164c22f8df71b92 0x30ba062c01f1612 0x184434a83410312) (w 0x7c24686010ef2 0x251c5a287aa8307 0x1a5c3d687a50d86 0x73424a41d7803e))) (q (q (w 0x75c31185e91662 0x7c2c9845f0d2e 0x19cc32684e083af 0x111634b87a5128e) (w 0x17a42f183410d29 0x75c6fc84450c46 0x4e40c18dcb0b7a 0x117c34b8523081a)) (q (w 0x374c2028b090b26 0x37246fb83f3018a 0xb1c57b8de1003e 0xe0411a8dd08307) (w 0x1a4c664837306fe 0x7ec102864d16f6 0x251c6fc8b250ce6 0x1eb43d284450e46)))) (q (q (q (w 0x17a430485bd0c46 0x2cc46e583dd07be 0x12ac253868b0582 0x2c240628dd30306) (w 0xb1c1f9859308be 0x37246f08df715ee 0x31ba062c01f0d2e 0x252448d41838722)) (q (w 0x1f0c6f9818283af 0x2dbc4914235803e 0x7c27281831236 0x147c2688454858f) (w 0x31411a82c707bf 0x27bc0c183de846b 0x8d6062801f046a 0x8d443984d112e1))) (q (w 0x8d600f8593018a 0x1e3c2d28b1d03ad 0x5da0ebc01f09ca 0xb1e077801f038a) (w 0xf7e102808513e9 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,1835103),(30,262473514573395310948597170186),(31,11677712430),(33,9335151511563211866289),(34,4868313157844931288909540452597894),(36,128103306305670),(39,2535548817783202240660741470543901),(47,126033247002113479417102347),(55,16616688715103144019930474951534026758),(56,1666395641519890482),(58,130302598029450),(65,82209907568657337390530567),(76,1582191371073917348503010435743750),(78,104575551798932480008347677),(79,792729753027223687),(96,1085481323139809415),(98,990912328370471007),(100,196825936887906),(102,8265069165717538734161),(105,9335133493863080427692),(108,132503299317935),(112,3416427),(117,1135020363647705166),(118,130307833077937),(122,950362888019001491),(125,69289822828910869462437631637948964890),(126,3166841946425577600608726120151796729356886022),(127,123615100178952994481725446),(130,1058448728716075162),(131,8301953677456122576942),(141,4243237584540784853039),(143,1855553423006302296),(171,1825580289944514897476308764278790),(172,139104395952333),(174,109411771653779054783848495),(188,981871590655615111),(189,1058448728581857422),(193,8412728727938801459403),(198,11142315338119445266446),(204,2170450587824128617940059114618894),(208,232750863449850680044907839502),(211,68725987041305),(222,123709823779017),(232,80273610948643),(235,5111761497535773372552882235891792),(237,873790146729820294),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(252,107214464712872),(255,19109680843794449563323722176403750922),(259,76473561110659443088392348),(262,68917073748282960456048834),(263,11275657350),(270,4280162598438572613679),(271,8633913992245169733770),(272,35063092001900240965287978),(276,68915671633582329186009230),(277,65590756609176836601135239),(282,990912328504688735),(291,10994520702001000833034),(292,10994736874783114616842),(293,10994736881380184383498),(301,8707921672960638042284),(302,1053937981860438154),(303,1053944578930204810),(304,1657395039200477232),(319,1819518574713471015),(323,51680335159311),(352,76473229087284363116740802),(355,6862900449383363461215),(357,1080963428250927248),(366,11289920815357093109778),(368,12483723443),(369,12081062034),(376,38689574254271261716135983),(382,1026942225639629000),(385,130305953980587),(386,21269980657280401574366061467044929565),(388,14351864145614343323654),(402,16617053857906804222971016431100248089),(409,36225844410562794734905367183320285327),(418,68915671597550781978534031),(444,114852675792881974466011165),(445,76169189653278357254930588),(446,76170444176008701803921556),(460,14794739153262386675778),(474,1468216364308684806),(476,9298244509316563935374),(479,113263121064070),(487,232760536037143348928926007322),(489,68916852324294334302339214),(490,7416487435122425118868),(492,581900130890490747562029564038),(493,1139543212648243401),(495,2066247022482131435537),(496,4722789854223926640666),(497,2973999),(501,57491443542417847953778846112267059206),(502,14020088509202183315548),(503,134706013634740),(505,8670996659068286476482),(508,1085491220020134095),(509,12175328513094859710474),(510,12175328519691929477130),(514,1139539913509396685),(517,76473229087284363452383426),(519,981897982156300426),(520,1053955576194228362),(521,1053962173263995018),(526,96768767647759),(529,139100838273117),(537,623994626214566608678711591119),(538,8597119600882410184846),(540,61147003104703472063191119724500549698),(543,309519165997612314212440637474),(546,111532741902845567738568760),(572,76473450448203351556948162),(573,8412670175645416308881),(575,174245343079428345645767579524690188976159),(576,3468240114926399725582),(583,96768768532615),(587,14698438810),(588,594278926414552331282430550159),(593,1522266157712302098),(594,34458075586179676921987090),(596,1058448728715903115),(598,119860996235410),(608,120411087610010),(609,14832787611),(615,238048025821206),(619,2974031),(620,68916852324267943271751823),(622,132506990739625),(624,139104597278907),(635,1026940025743884441),(638,13577871088677286715472),(641,121506236194840),(642,8892357580805304344770),(643,87421510377614),(647,8855491110951476633678),(649,120410080764051),(652,810742502202261534),(656,123615100291544634567647238),(669,123315045737123898500644930),(670,123314123386407213708361757),(675,2515266406971510306941989988876316),(681,8412701696994047139994),(683,9298240006267967611082),(686,68917073725758914401157277),(688,986403780672577695),(690,76473265980763713637466300),(691,307042983687456028022492430370),(693,1135028616763613340),(695,8892389116998885998797),(696,555396320233978627924627152200630601793546),(697,10551974491763392094230),(698,100948885029553636389298190),(702,9298217484421070184602),(703,1693415588674338872),(709,170435509944342),(716,102816485294234),(726,1139540463198052540),(739,120409073991837),(740,132502896591014),(742,16108036264),(743,15638003880),(745,69288605738238080202272175032671887442),(746,34156102435212852830846993),(749,32644945066119525420056590),(762,38689094629935189449990173),(765,1139540462862295197),(766,576514084926357584),(767,13429788193594314162220),(773,1085463728873414798),(777,1135039063399416012),(778,1080994218401956012),(779,1135037413930541228),(780,9298240006267967209642),(789,14020088508102268911676),(810,1666400589322141749),(811,2515308503280075497729613917339700),(813,74055598840513034964295874),(814,1080977169931051089),(815,16443408564),(816,16443482301),(821,114852675792873178171670585),(837,8892357587952331268290),(844,28455207006),(851,1139544862318485724),(852,139100771664026),(853,14499438098204019736582),(854,2941243),(855,14647012050793696149510),(856,14315123789751604543522),(857,206715971444761),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,3449191),(862,623994323982598223735732797482),(863,8412728724089973891266),(864,16443449524),(865,3547451),(866,113812541137055),(867,1058459725644046478),(868,14499591230488700059682),(869,134702792351920),(870,1058449279075868826),(871,1666395090623021115),(874,170428060811311),(876,3449113),(877,3514649),(878,3547417),(879,28411490944058791454490638),(880,986391134678106271),(881,3416349),(882,3514653),(883,72543814250580058970390670),(887,3514655),(888,576504185093308433),(889,15772237994),(890,28992077918),(891,96218677100678),(892,990912328437547147),(893,96218677321870),(894,247605539200129040543652315146),(896,12685041810),(898,2711851),(899,139102986346675),(902,20335034462),(904,316946806048744545341571121166),(906,3186995),(907,282270278373146871828672757766),(908,1085491219147604166),(910,684627416971264024),(913,3547447),(914,8412728729038447247554),(915,972892979441352839),(919,111230030823565154772009007),(921,3350845),(922,80273610948709),(923,14647165200672710262850),(924,2028448957264014187361744988487686),(925,122408351372412926619615298),(926,711649014735487006),(927,80273610948722),(928,1080944184179867760),(929,15052993570294320398402),(930,702641815480746012),(932,9298244509318241714379),(934,936862535503962271),(936,1008923428546789520),(938,2941263),(939,3481935),(940,3514703),(942,120960977551507),(944,114363102478537),(947,986391134476787871),(948,2842911),(950,3514715),(952,72846525446943617962418370),(953,1053922586415644778),(955,1414193508872699930),(956,1139543212648317098),(957,842271548018737298),(958,15637995687),(960,8633913992245169840270),(961,86871619608606),(962,1630361895557636173),(963,132502963200081),(966,1085497267870892232),(967,1026944424662892738),(969,32342381650910976496230442),(974,70730204160225930347012234),(975,70730204160228680669446282),(976,16443400371),(979,1085497267669557417),(980,134702725243050),(981,1414193508939948058),(983,2535581007851665260734022372622370),(984,8597119600882410184863),(985,8412728728487953268930),(987,287236849347507371761057022026),(989,196820165476422),(990,1139513522478481561),(994,68725987041368),(998,114363102478407),(999,9298244509316631060680),(1001,563013181648896060),(1002,9298244509316631068872),(1004,247607957310045204831870730246),(1006,4612194984016132948048),(1007,123709823779015),(1008,4722929496601989464156),(1009,28186771550),(1010,11585118278274758623261),(1011,28723642462),(1012,1026919683100868776),(1017,1085489020191482032),(1018,8670987648019868237962),(1033,13873608931871713525801),(1049,34714767393885933500583382057903757640672481845282),(1050,139102986313901),(1064,31737402160198258094604322),(1065,981880386882363438),(1078,15637733510),(1079,103366643761299),(1081,1058466322915647686),(1083,1053937981860438171),(1085,1139544861244612796),(1086,287236849347309189185243791398),(1087,1288079523287638030),(1089,120410617782426),(1091,539798683541831705747122258066),(1092,104576031414278396255133725),(1094,8633918497494601515146),(1096,1053958323832209555),(1098,4612194984015461744688),(1100,1135006073687965820),(1101,16443400372),(1103,114363102011527),(1104,76472970792326687394119834),(1105,936862535571259531),(1107,231454177771558),(1108,1666395641519816763),(1109,2535588437306359771240771248341072),(1112,16443138194),(1126,576524530286788664),(1132,76473450448206100537344194),(1150,9335079443522806939842),(1176,8855446057364291846193),(1177,24025825315),(1178,1026942225639678146),(1179,113813011112078),(1180,76472970792326687528386754),(1181,3383655),(1182,3383583),(1183,70730425426523139606970415),(1184,1080987066072694873),(1185,6420237140058287759494),(1186,1058460275534569670),(1187,3449209),(1189,8264979067335235330075),(1190,225197025543790606),(1191,563013181648863288),(1192,38689906309194081282752568),(1193,4169401061504629276697),(1195,38689205292379182997913622),(1196,27717009502),(1197,3088695),(1198,576514084926357592),(1199,4722789871818260496410),(1200,576514084926324816),(1201,62871780094486918598426699),(1202,32342160285471891861512206),(1203,8855148803293056737310),(1204,594245071879327059109264850984),(1205,3481959),(1206,4722884455656973713446),(1207,63779258482776),(1208,1058466873409683663),(1209,1058449279075893423),(1210,15839617219),(1211,14020592919508079771708),(1212,24025776169),(1213,2596428236058895349062786290679850),(1214,166029410254862),(1215,139104060407989),(1216,3547423),(1217,3514641),(1218,1058448728514674830),(1219,166029477404714),(1220,765698807601356830),(1221,8855419025868775497821),(1222,6493907013966452818001),(1223,114363101405199),(1224,8670739917045080899614),(1225,12987016787982040104977),(1226,1288079525166702606),(1227,986391685037965471),(1228,15975362285431414972430),(1229,71032730817082911062605962),(1230,72846193301955953345216706),(1231,8892375595203142484102),(1232,28411527860067136033734670),(1233,1288082821822488590),(1234,139104596893867),(1235,1139543212648366288),(1236,1139543212648317130),(1237,103914385932346),(1238,8412661165696778182803),(1239,123705258917912),(1240,3514721),(1241,3449143),(1242,231449747988502),(1243,16443408563),(1244,34156102444244244965580829),(1245,139104395583661),(1246,3416379),(1247,2580767),(1248,981864992377716826),(1249,1134987379708313724),(1250,1008886590141939808),(1251,837749804301860922),(1252,13356005721448725102666),(1253,1288079525166702614),(1254,9335079445721964413122),(1255,896344759033901351275193958474),(1256,76171219020335037466517712),(1257,3481903),(1258,67705712620638843091812430),(1259,8264857495984155508782),(1260,113813010702478),(1261,10551960980964509982742),(1262,878304192523108507),(1263,64080595611984007657504902),(1264,132505044336841),(1265,14765744323),(1266,12765709902292852490266),(1267,9335079442422489530507),(1269,1711436585595797564),(1270,157783676993558),(1271,16980418780),(1272,873796744135131270),(1273,2547999),(1275,38689205310399632647012378),(1276,932332544376094859),(1277,576512432571539470),(1278,3547439),(1279,1950085030084919310),(1280,262466865186225991416331452422),(1281,3416445),(1282,842274846687830140),(1283,202317723697200),(1284,932341891634380959),(1285,14315123807345938333762),(1286,8634058125577939419334),(1287,16980418748),(1288,2170465435547780508135207559380998),(1289,102816686686381),(1290,139100771729562),(1291,986391133402873998),(1292,103366643843242),(1293,842260551895662682),(1294,1058448728581857446),(1295,1612342548104814662),(1296,1062978718233223343),(1297,932341340804694166),(1298,132503769120943),(1299,2213875032012842385434),(1300,2213875028713502097430),(1301,170426852646934),(1302,2892111),(1303,3416411),(1304,138549069357086),(1305,157783677091862),(1306,114363102470286),(1307,9335137992517120303182),(1308,2744607),(1309,123155906568222),(1310,62871780463815627174445190),(1312,990912328639307915),(1313,196820165247014),(1314,8634058125577939419337),(1315,927821796849270862),(1316,1053929181941620766),(1318,1053965465825337440),(1319,1058470171944542378),(1320,1058466322848465038),(1321,1134993975368638494),(1322,13577312604388730871887),(1323,193520556695625),(1324,842269899086880907),(1325,28411527860064937010446350),(1326,132506990280872),(1327,576512431430483982),(1328,16107962497),(1329,132505715417264),(1330,27918336094),(1331,3481969),(1332,1135030266030686301),(1333,8633913992244431536262),(1334,581900735574761486513669161099),(1335,1080987070167130256),(1336,102815746965650),(1337,3383659),(1338,13577600845760602898512),(1339,4722929486155689426973),(1340,1630414672786972770),(1341,12416557208),(1342,1032508187134746197703323435050),(1343,118760544583763),(1344,118757322809415),(1345,842269349196808334),(1346,139100838338653),(1347,1715941834557890616),(1348,3449203),(1349,9298244509318241714380),(1350,8892375592454631850127),(1351,990912328639144083),(1352,14020088509751603503133),(1353,986402131606552718),(1354,15200693646216236204092),(1355,279807093823697197132455477322),(1356,8707908161061572706400),(1357,4722789854223926706202),(1358,123155973406777),(1359,3383667),(1360,132502963200105),(1361,4722789853673566847002),(1362,76171219020309195453202601),(1363,114363101986951),(1364,4280162592937591848982),(1365,3416435),(1366,102816082509963),(1367,1860046026913169450),(1368,576512433108434966),(1369,114363102478471),(1370,7637740263871517638790),(1371,14497112214),(1372,9335151511563212128460),(1373,4239536166933935209913535662506119),(1374,76472970792326687863947406),(1375,1414234190802993194),(1376,8892389113150192607367),(1377,9298244482926741102748),(1378,130307229155533),(1379,12416508038),(1380,576517933217022008),(1381,1135039063399309484),(1382,72846488503903778604712080),(1383,32340979549720044529565710),(1384,1873523286328262670),(1385,113813010628743),(1386,196819158614063),(1387,3481963),(1388,13872528067960540389415),(1389,12765561280205473407007),(1390,166029477404686),(1391,196825936838694),(1392,11811659833),(1393,102816753819802),(1394,1135037413930401964),(1395,129207784136843),(1396,3121529),(1397,1844886099645736075278),(1398,8670983144970466771151),(1399,102816283861146),(1400,1288072926217846801),(1401,87421510336535),(1403,227),(1404,2028404384168011861222355525255174),(1405,76171182131326297667141807),(1406,13872528067409711112248),(1407,139104060407995),(1408,990912328639144095),(1409,120960976576539),(1410,129207784259693),(1411,123153691877472),(1412,113260301639737),(1413,576512431430516758),(1414,139104597278781),(1415,129205167038618),(1416,30226244894692669781499910),(1417,139100771729578),(1418,1878064824006098994),(1419,7464550728467797449364106854015024),(1420,111225787599529900205940815),(1422,76171182131347190535807180),(1423,4722789847626051567654),(1424,576512431430508558),(1425,1085496717980852429),(1426,1396179110363332646),(1427,12617908281),(1428,7158129430352400441490),(1429,277331515939597768003812868140),(1430,4237315833064222388369022851401518292576829506),(1431,1139543212648267957),(1432,139104060408020),(1433,8892357585753039544520),(1434,1062978719844114637),(1435,29922832695026112912244742),(1436,4722848418613416312911),(1437,139104060408009),(1438,139104060407965),(1439,132506990485703),(1440,193140409413007300944476585990),(1441,132503702012077),(1443,132506990485680),(1444,132506722107537),(1445,1085496717980950733),(1446,9335137998014477091017),(1447,8412566580757278351528),(1448,132506721296433),(1449,14020088509750865256508),(1450,4722888963654916227154),(1451,196828218310694),(1452,1715941834557816888),(1453,626470506330048875623198916802),(1454,38690238431657698905260088),(1455,132502963167313),(1456,76171182131347188388020378),(1457,1657463767469269105),(1458,1288081172555055129),(1459,130306826453197),(1460,1080926589241925649),(1461,9335137998015013798062),(1462,102816686669997),(1464,129207784546474),(1465,1103511116020621519),(1466,711647911263723535),(1467,927828394320977935),(1468,114363102224523),(1469,113261375897646),(1470,1666430276136091730),(1471,4178636939805184104236678524428310),(1472,7600896314770914394139),(1473,8855274911783164182555),(1474,106390195055573523063570461),(1475,1085496717980573866),(1476,13577366650333306880080),(1477,12322934001327489499150),(1478,163425616307353245215308726278),(1479,97318524043280),(1480,98967590600818),(1481,139100771164253),(1482,1026919682966675591),(1483,8412526042313250930856),(1484,837768498281513018),(1485,96768768688296),(1486,842269899086995624),(1487,7158183480145401471146),(1488,9298244509318241452204),(1489,986399381686542483),(1490,102816753819818),(1491,101716571013289),(1492,1139513522142945450),(1493,986391685037899935),(1494,1139514071898759339),(1495,1139539913509134509),(1496,1139539913509036205),(1497,1135026963334570077),(1498,8264857502583775559738),(1499,132506923172013),(1500,702645111263797276),(1501,981868288160776281),(1502,72846340947976033335263408),(1503,4169401061503018410001),(1504,8265123232005697019962),(1505,1139543212648366256),(1506,12322906976431257542726),(1507,8634062630277010899082),(1508,96217939001479),(1509,846779546699251858),(1510,138552290484302),(1511,138548129734672),(1512,940910600227007778617708871740),(1513,139104060145849),(1514,9335151511563211866284),(1515,71032730812578761746538634),(1516,1058470170803527855),(1517,8633787863964255625246),(1518,1139542662825058485),(1519,623994626140594960057253593254),(1520,8043483056850581823504),(1521,932325396946477086),(1522,1585329197751697487),(1523,8633913992795529773222),(1524,1053944579802652841),(1525,139100771778736),(1526,4722848418062922276878),(1527,7490215850328657715346),(1528,72846193360509896266252482),(1529,1139544862318485692),(1530,1878060425422848042),(1531,8043492043707663343646),(1532,12765628834750780792858),(1533,990912328639144093),(1534,13355929156955920621615),(1535,9298140884736309698590),(1536,626470506071744914045481230512),(1537,1058466322915647630),(1538,16913268865),(1539,76171219020309745745911964),(1540,711652310518538270),(1541,139100570378413),(1542,96768768655499),(1543,123709554401361),(1544,1085466478122352670),(1545,8892344068353730928655),(1546,128104850071694),(1547,58639359327890676726710406),(1548,8634058125027780444298),(1549,128657960812574),(1550,52896666536813259746492494),(1551,9298167934925336166493),(1552,918845935957803149),(1553,76473450407667105881620661),(1554,8634067138824709456076),(1555,8707921672962785788108),(1556,1080994218401956011),(1557,102816149774488),(1558,128657693171867),(1559,837756402579759239),(1560,87421509361679),(1561,1612351895698735142),(1562,71032804604059206437519502),(1563,103365905588376),(1564,76169927396920719559073873),(1565,9297861658260877844569),(1566,8744810635517526139046),(1567,130305752514731),(1568,9298244509314483323048),(1569,96768767614991),(1570,16175112368),(1571,7158129430351393734795),(1572,86867861291024),(1573,711630868967972894),(1574,4624869764775942602002249773301894),(1575,1026919682966675598),(1576,13355924648408021327914),(1577,117111814414470),(1578,119310971953354),(1579,8043492070650799120522),(1580,72846488553454369823391887),(1581,103366643605651),(1582,1139534415481233517),(1583,9335137998014946959547),(1584,1139543212648267963),(1585,16913309813),(1586,1135006073687965813),(1587,124806650757288),(1588,102816686661805),(1589,138554572185712),(1590,247606446115881703097323814922),(1592,103366442475689),(1593,65893947393870761792094364),(1594,1693423836421038136),(1595,8670843516337842946223),(1596,139104060145844),(1597,1139526716819398811),(1598,66800641758581733673123996),(1599,9298240006267967250602),(1600,8855148803289835233310),(1601,120410617364555),(1602,66195846802871445708161179),(1603,1008910232930467870),(1604,1396179110363332630),(1605,7711666851204847190150),(1606,1139513522210095258),(1607,810742502202212376),(1608,1026919682631098536),(1609,2373311826293802140042169214885894),(1610,981870484633411611),(1611,86446239585475346231975950),(1612,8265123242997524987979),(1613,139104597409979),(1614,8892141388229699272872),(1615,96768767647783),(1616,53332622934096),(1617,123155503792220),(1618,67707889381477186628796509),(1619,1008905284121591904),(1620,53332622901328),(1621,70729023428980979902242951),(1622,711654509138894875),(1623,119860593147999),(1624,6862891406993494630427),(1625,70729023428980979902251175),(1626,810742502202146832),(1627,1085495067438088337),(1628,4612194984015730294826),(1629,10551960980964509982745),(1630,777516413555760094553181634604),(1631,12765583798204147130397),(1632,8265069139324829949967),(1633,1085463728873529489),(1634,792729753027199111),(1635,71636012991137276994363562),(1636,1058470171944280203),(1637,1842027227001487394),(1638,123617277250580948489543714),(1639,1085497267669303441),(1640,1058466873409659027),(1641,1058466322915647623),(1642,238048025919526),(1643,1085487920612253835),(1644,117570471193471488694116358),(1645,8744815151213861757070),(1646,1139539912234213546),(1647,96768768688167),(1648,14351864145615215845386),(1649,15637733519),(1650,68917073743777711762563266),(1651,30225580726323877744304167),(1652,960671695881713977011655163933),(1653,9335137971074227364009),(1654,206715971575864),(1655,4722803383716654219293),(1656,8892326058356624605360),(1657,132506722099345),(1658,170427658133545),(1659,767614100101202774585883484187),(1660,1067478468093370536),(1661,1139541012685193392),(1662,122406174417886809864421391),(1663,1139543212648169648),(1664,123709823778905),(1665,1085495068646301872),(1666,1292559484488859662),(1667,139104060121269),(1668,120409074057373),(1669,139104596238397),(1670,10551947481162623344671),(1671,72846377841457033391915177),(1672,9298239947435236065336),(1673,623994626214584604382704558251),(1674,932341891634348167),(1675,9335079424828491792552),(1676,6789090952341407989849),(1677,932341341542989959),(1678,5756032695184325312527),(1679,4722789864667407892497),(1680,7140032168159245733069956756283486),(1681,10551960991960700018710),(1682,564566551012904980684949651611),(1683,9335061411529963667552),(1684,9335119933581074186256),(1685,8633923006042031358099),(1686,9298140877039728304144),(1687,8855419025868774957083),(1688,8412557569709464420506),(1689,4722789871266356781078),(1690,1932094270001618958),(1691,4722803383716654194714),(1692,702630268997738589),(1693,1103507265045233832),(1694,4722884448507866341402),(1695,810742502202245148),(1696,1080962878159519856),(1697,9298244509318241558704),(1698,932356186828316687),(1699,11437828105245613670422),(1700,1049464069583937707),(1701,1612351895698735151),(1702,16980517037),(1703,113647882534843212341526584),(1704,113647882318670430227349560),(1705,1139544862251368629),(1706,8782877617357913236536398184661006),(1707,7600896314764337471503),(1708,10551893426970099425297),(1709,6862891436128740794384),(1710,139100771663923),(1711,981883686357368922),(1712,927825092632322126),(1713,871572052945076654060780372060),(1714,1053939631262097546),(1715,6862837345655286128655),(1716,1134990677303369817),(1717,837753100084912186),(1718,9298086840441269624910),(1719,7140032164530475989828513408204891),(1720,9298239962829606887517),(1721,871582330806827767166415913052),(1722,8043708236831480209423),(1723,9298240005716868702286),(1724,76473450479738993033724076),(1725,4722875442960160981071),(1726,76171181775491893016797263),(1727,927820695726727249),(1728,7261360159862230801419726171471943),(1729,576522881019347000),(1730,8043618171433854951451),(1731,5111761502371808633840335143911558),(1732,13651725653608265285682),(1733,86446239585475346231975958),(1734,8043721780623295242378),(1735,8634085101539662078048),(1736,1000289707918863523600560095266),(1737,76170591758937147002568764),(1738,86446239594516636052111407),(1739,708177872841365309530366246959),(1740,1657393389933256752),(1741,76171182140359338062487722),(1742,931007080724489586244934697016),(1743,1837511533753065478),(1744,76170370064718250629636177),(1745,1008892088639234076),(1746,86447051188181290870628378),(1747,10552618597779973734479),(1748,11585118260681968443421),(1749,76473265980772509730488508),(1750,8633913992243559088167),(1751,981871590654828571),(1753,4746393366420488496021469271588904),(1754,76171182131347190535807123),(1755,6899798441129537486876),(1756,1139531116342124698),(1757,8892384605701536342214),(1758,76473450479738993235148974),(1759,9298244509316966645963),(1760,132502963683437),(1761,856725236946700783730016108570),(1762,13355960682152842616874),(1763,9335151503315867771035),(1764,125907907100767),(1765,1080977170870698079),(1766,1135026963469008991),(1767,125908712407135),(1769,1135020366399242335),(1770,8043492065152099991647),(1771,1080983767940464735),(1772,981871590386688024),(1773,594277111143885665317488885834),(1774,1053962170176192607),(1775,72543592668941800184356911),(1776,113260301795423),(1777,1053955573106425951),(1778,1666447868389384299),(1779,96768768434215),(1780,119857371562079),(1781,13960339651),(1782,981891931754774623),(1783,76473450448213247966970050),(1784,76473450448213247966961858),(1785,16175112400),(1786,120960977428627),(1787,113262785183839),(1788,927843788423684154),(1789,76472970819353783857455298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577915 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26040018079032d 0x177425187970ec6 0x22b415182370442 0xc8455482db07be) (w 0x237c41488070b2e 0x8864928867111e 0x10362f58597152d 0x1f1c1508a6714e9)) (q (w 0xc841ef8673020e 0x10344328827100a 0x193c00f86970b7a 0x88425786be87bf) (w 0x117c32783df1236 0x11dc23e84850906 0xa944bd4221803e 0x41c15182a1046e))) (q (q (w 0x202c2cb85bd0baa 0x884494882d125a 0x1214241845f0d2e 0x88600f847708fa) (w 0xa8c3d18237155d 0x17542f581070c46 0x20ac2de8927125e 0xd4110892b1012)) (q (w 0x117c34b81270032 0x11dc23e84850906 0x277a083c10d003e 0x48409981eb06fa) (w 0x113427180ef020e 0x147c09c83e9089e 0x11f42808a410a46 0x278c22f847703ae)))) (q (q (q (w 0x31400f82350906 0x245c2de88aa81df 0x246c491891f18c6 0x3bc24d84a70d7e) (w 0x8d4241845f13c6 0x1afa077c0c5003e 0x25c458e84a70b4a 0x8d407784770906)) (q (w 0x3be00f80c513c6 0x2bfc0768c370c29 0x290416381cb06d2 0x138c23b848315da) (w 0x148c6fd851f089a 0x3bc4f786bf094e 0x278c062801f046a 0x167c1028c6c818b))) (q (q (w 0x16e434185d700ba 0x176416c82d10b66 0x1c41d785e912f2 0x280c6dd878d0b2e) (w 0x1f0449d8a73153e 0x376419086750f7e 0xfe427284fb09f2 0x373c657801f0d2e)) (q (w 0x3146ee8de90c9e 0x32bc4b18dda81df 0x37a42cb8dd70c9e 0x377400f80ef1a02) (w 0x2b6403840ef818a 0x24ec54f89470b6a 0x165c31187a30f4a 0x120c6eb85eb0b7a))))) (q (q (q (q (w 0x1a5c6ee80ef08be 0x37a43278caf003e 0x10043c740ef818a 0xe3c3b841078722) (w 0x13e408387190f1a 0x41c62a412187f2 0x4ce6578dcf003e 0x75e45c857710a9)) (q (w 0x3bc00f81330b25 0x3762099c0c51b9a 0x88600f83210396 0xa840fd8b2503ad) (w 0x178422785e304aa 0x17a41528ddf10a6 0x1c8c53386230c52 0x88433987cb0f8e))) (q (q (w 0x12142de8af70d2e 0x373432780ef08be 0x4cc2418dd71bd2 0x3be0628caf003e) (w 0x7c6f8838f1b75 0x4c17286c88267 0xed415782b30e8e 0xa6c15286290786)) (q (w 0x37542d085ef046e 0x100c05985d70bba 0x283422a845b07d2 0x81410483af10a6) (w 0x16d43dd897903f6 0x24ec5398a671266 0x15fc2de87bf0f8e 0x8842cb81331bae)))) (q (q (q (w 0x373c34b859309ca 0x3bc65784371bd2 0x4ce0628ddd003e 0x75a11ac00b1bd9) (w 0x188c16c85e915fe 0x1f1c54f8a6700e2 0x2ae432686730f7e 0x11dc110845f0d2e)) (q (w 0x16f46f48ddd01de 0x7c09984831bae 0x102a099c0c5195e 0xb1e00f859309ea) (w 0xb643268b0d0669 0x1b0c4a381d70ce6 0x188c3d687a5088a 0x17842f385e9046e))) (q (q (w 0x88422f8de90d2e 0x120c6eb85bd15ee 0x3bc11a8133058e 0x314657801f1b9e) (w 0x32240ca898886fb 0x1b0c0eb87ab164a 0x188c3d684450e46 0x1a4c2f485df06a2)) (q (w 0x113c6f486970d1e 0x375c11085bd06fa 0xb1c22f801f0906 0x3bc0998dcf046a) (w 0x214a1efc0c5195e 0x75c10282a502f6 0x299c64483130c52 0x1f2c3e3810d0e46)))))) (q (q (q (q (q (w 0x1934262867309c6 0xdf4227844d07be 0x37a434b82210b7a 0x120c6eb86bf08be) (w 0x3bc09982c71bf6 0x32bc00f8dcf046a 0x7345bb40c5818a 0x18da099c28f01df)) (q (w 0x8142f48b7b0576 0x24ec50185b50d02 0x16ec33987bf0f82 0x314295869713a2) (w 0xfb2163cdd31b92 0x165c1638dcb150e 0x374c29586970c9e 0x7c0628de30a9a))) (q (q (w 0x4ca163cb091bc2 0x17a434087db13fa 0x1a5c31c8633054a 0x4ce062852b003e) (w 0x138c3e5810d099d 0x4cc2dd83d70ce6 0x18e21bec697040a 0xd444b943df8576)) (q (w 0x322434282cd1bf2 0x4343918a030622 0x19cc27187cb0f82 0x2dec1ef85bb07ae) (w 0x314295869706fa 0xf7c5bd437d8c9e 0x19cc2d785bb0266 0x1f5c54f89470c8a)))) (q (q (q (w 0x17842f486810fa2 0x1a5c1be849b0a2e 0x1e3c2a483ad0a56 0x193c2a58df71b92) (w 0x31400f854d1ba6 0x81407782908267 0x65441740ef803e 0x37e4644877706b6)) (q (w 0x8dc0778b7b04aa 0x1a1434085e90bc6 0x27f439186c31406 0x16f433987cb0f82) (w 0x193c57b81331b96 0x37842a7852b0d2e 0x2c24163854d1ba6 0x7a077c01f018a))) (q (q (w 0x2d3c60341338b1a 0x73405b8a250576 0xc840e58502832b 0x72c41242c7803e) (w 0x312200c32106fb 0x172c0ca42c7858e 0x6562a7854d13a2 0x3102099c1330189)) (q (w 0x15340ca8a7b0706 0xeb46f980c5003e 0x3142a4854b1be6 0x172c0e58deb003e) (w 0xbc2a688730e92 0xedc28b84e308b6 0xeb44f084090266 0x3142a4854b1be6))))) (q (q (q (q (w 0x6560778deb003e 0x245c6ce8ae907d9 0x7d448d8923123e 0x1772201c1f703e2) (w 0x29cc4a38d4f0b2e 0x27ac32787d10fae 0xa6c1a882370d7a 0x1a5c1178225070a)) (q (w 0x2d7435e440b8566 0xe1414d8351046e 0xf9c2dd8231044e 0x102e15986970816) (w 0x1eec09e82091681 0x1c8c35d81970626 0x65e3cb87911302 0x8dc1a78ba706f5))) (q (q (w 0x21342cb81970bba 0x24a444b88e7125a 0xacc205892f10d6 0x2dc02281ef03da) (w 0x153c2a6852b039a 0x1dc1e0801f018a 0xeb421b812701ae 0x1a5c295854d0806)) (q (w 0xfa400f85490a96 0x27c408680c50a36 0x10246f5845b005e 0x17341f3412788aa) (w 0x138c4d6813503ce 0x116c271802f024e 0xedc22a85170812 0x2c742018549075a)))) (q (q (q (w 0x14ac2a682c715ee 0x3bc6f581950d2e 0x31400f854b0266 0x3be062801f0b1e) (w 0xfa41838adf08a9 0x29cc54f89c90c8e 0x1a5c34087d11276 0x3242093c5eb0b2e)) (q (w 0x120c2194133857e 0x373c65780c5003e 0x256c644413581de 0x36ec1db89cc832b) (w 0x31400f8483026a 0x3bc11a8dcf195e 0xfb40938b58826b 0x31429586970c9e))) (q (q (w 0x49e2de80ef195e 0x37344e6855f1489 0x32bc062801f024e 0x3bc6ee82351b9e) (w 0x7c09a8dd70b1e 0x49e0778de9018a 0xe040eb8c730bcd 0x8141458b25046e)) (q (w 0x18e41ef82a510a6 0x1c8c4a386730b76 0x1a043ed87d713fa 0x15746e685e90c9e) (w 0x14ac34b89cd0f1a 0x1e3c1108483018a 0x8d46e78af71646 0x4d6077801f195e))))))) (q (q (q (q (q (q (w 0x7c06281c50ad5 0x33c199419781de 0x65c67f8779052a 0x4d41d183b708b6) (w 0x7c2418b230f1e 0x37a411a8dcf195e 0x20fa067c0ef15ee 0xb6419d835b195a)) (q (w 0x25f44c78a42826b 0x75c12a8853040a 0x17a42f18237026a 0x24ec50189eb0d02) (w 0x1efc3e089fd0d86 0x157411086730f96 0x37342ab864f05fa 0x14ac00f8697139a))) (q (q (w 0x8d46e78caf018a 0x4d60778dd70b7a 0xc3c11b8d5d03ad 0x3bc102897d164a) (w 0x29fa11ac72313fa 0xb646448649021a 0x178c3468c72858f 0xb1c0eb82fd84aa)) (q (w 0x1c8c54f823510a6 0x1a5c33987cb0f7e 0x158c2de80ef1bd2 0x377a163c0c5003e) (w 0x1c7c4e9828f039a 0x7c1028b250667 0x2e9c67d437b81de 0x32b40c244038bc6)))) (q (q (q (w 0x44c095885d105e 0x1ca437289b31912 0x1a441a883350e5a 0x11420182370bbe) (w 0x14ac0e58b630a06 0xb1c32680c50ac6 0x2cc16c8455032e 0x1dc1bd8853014e)) (q (w 0x1eb465783b708b6 0x8846eb87cb0afe 0x49c067813509f2 0x3bc00f8de915ee) (w 0x8dc656833a8257 0x44c159840310ba 0x32240e58503008a 0x29c09587230d86))) (q (q (w 0xb641bd88530166 0x1dc27c822103ae 0x158c65783b708b6 0x49c0678135032e) (w 0x7c0778de915ee 0xccc1874045818a 0x8d43c585b50c7e 0x4ae077801f040a)) (q (w 0x11409582fd10a5 0x1dc0cb8563058e 0xedc22a845b0442 0x31400f813509f2) (w 0x16f457b8de9195e 0x3bc09380cf1bae 0x116062801f0b1e 0x112062c5eb1b65))))) (q (q (q (q (w 0x36ea00fc01f0376 0x7a46c3404589aa 0x3be4bc81e4819f 0xd24646836f1921) (w 0x269c5b587790b96 0x12ac5e34127874a 0x33e0f080ce8257 0x1d0209ac1fb1649)) (q (w 0x1bda0c2c16902da 0x2c40d4419784a6 0x31fc0bd41d7824a 0x16a42f0422184aa) (w 0x180461342358b4a 0xbf621885e0858f 0x24b2199c01f12b1 0x18da1bdc6a10d36))) (q (q (w 0x21c4054403987a 0x10363b48bf88817 0xa42219ca030cd5 0x111600f82050e1a) (w 0x2cca23bc42f0fe5 0x16f4499442f885e 0xc7c100831288fb 0x12565ed88668917)) (q (w 0x5a267cd8f121d 0x119448144d18112 0x2eec4ae450391d6 0x66a28bc01f11f6) (w 0x2d1a2a2c01f13da 0x1194433454b8c02 0x26fc19d455d90b6 0x15de35088f48ad7)))) (q (q (q (w 0x240a2bcc6a11249 0x1a8c476457f8d42 0x17563518ca68b9b 0x2432304c6a110cd) (w 0xfc12086118d46 0x1a8c47d463f803e 0x19ae4ff876e8c93 0x111234bc01f12b9)) (q (w 0x77459446bd812e 0x6720afc16302be 0x33120b1c01f081a 0x2c8440e440d856e) (w 0x1762364c01f10b6 0x143e47c88f30a1e 0x2f22267c4cf1225 0x94c0ee46e582b6))) (q (q (w 0x1af635e88668e1b 0x1d4e00f89ed1a45 0x1aa23b4c4e712d1 0x10c6154771846e) (w 0x2c4a3bbc36917aa 0x257a3d6c369110e 0x2fdc43247c1803e 0x4ce16281328f87)) (q (w 0x66a3e3c01f12a1 0x7c0cf419b803e 0x162600f8588833f 0x6722c2c01f0b09) (w 0x7c4c9419d803e 0x144600f85108f97 0x161a286c01f0a19 0x7c2c14587803e)))))) (q (q (q (q (q (w 0x145600f85148b07 0x1122223c01f088d 0x7c2214449803e 0x112e00f844a8887) (w 0x296a3ebc01f14bd 0x7c4a747db803e 0x20fe00f89da8fe7 0x2ac2429c01f12a5)) (q (w 0x7c4664857803e 0x1bd600f86f4910f 0x29923f1c01f0fc5 0x7c3f348ab803e) (w 0x1a6600f86988fcf 0x2a8a3dbc01f0f6d 0x7c58548cd803e 0xfe00f803e91d7))) (q (q (w 0x17d2491c01f12c1 0x7c04e45f5803e 0x1f7600f87dc813b 0x2d5249dc01f12d9) (w 0x7c5df4949803e 0x17f600f85fc929f 0x2d924a8c01f12dd 0x7c3f04953803e)) (q (w 0x255600f8c968fc3 0x2a6a3e9c01f0fa5 0x7c1e74959803e 0x256e00f8cba879f) (w 0x32824aec01f1951 0x7c65c495f803e 0xbc600f82f092c3 0x11fa44ac01f1129)))) (q (q (q (w 0x7c0d0447f803e 0x258e00f8cee8343 0x27ea4b6c01f163d 0x7c143496f803e) (w 0x25c600f8d36850f 0x347a1f0c01f07c1 0x7c6b14973803e 0x262600f8d6e92f7)) (q (w 0x35524c7c01f1ae5 0x7c2404993803e 0x26b600f8d3c8903 0x34424d0c01f1341) (w 0x7c6c149db803e 0x66600f819893bf 0x1b7a4f4c01f1b25 0x7c2ba46df803e))) (q (q (w 0x27d600f8d8a8aeb 0x34824fdc01f1709 0x7c56449ff803e 0x290600f8b7e947f) (w 0x174a525c01f14ed 0x7c6bd45d3803e 0x297e00f8d3294b7 0x1f9a00fc01f1a45)) (q (w 0x1db43f34a659a6a 0x29d60dd886894e7 0xf3a53bc20515d5 0x259441b4a7f8292) (w 0x259645c88b71182 0xa82543c9dd092d 0x18b46134a978172 0x338c14f44898912))))) (q (q (q (q (w 0x272c658462d8536 0x34946984a9b8336 0x2a8e043819e953f 0x1d0a554c085033d) (w 0x1292274c4e909de 0x109431344ef8962 0x11ac3ba87a30b0e 0x11842978586955f)) (q (w 0x28e651c84489563 0x67a564c13f0339 0x2ba60428adf9a0a 0x12f625e80db0e71) (w 0x66a516ca2d0b0d 0x36e087812f01b6 0x43e19483271721 0x1bd2575c2ab12dd))) (q (q (w 0x339c1894aed9302 0x12a60b684a895eb 0x311a584ca031155 0x95437d4b0b801a) (w 0x2c6e12088cc961b 0x363258fc0771469 0x13c42c24b21884e 0x2d0613686b89667)) (q (w 0x3a3cfc79f08b9 0x2d161298a830df6 0x138a5aac58f08b5 0x1d545e24b598986) (w 0x2d82234c4690f76 0x36aa302c5e30c0a 0x2d6a3aac6010a96 0x117c2214b5b9a1e)))) (q (q (q (w 0xbee17d869296bb 0x672207c429081d 0x31323adc75b1302 0x2a8a007c00f0012) (w 0x1d251cc0871472 0x18622c80d500c2 0x28325b1cba51431 0x1db45fc4b6587ae)) (q (w 0x81416c887c96df 0x2dee2af815890fb 0x2dfe30686011849 0x7fe072805b03fd) (w 0x2e162a68b4d1399 0x4e43adc75b088d 0x2efe28f88a107d2 0x5e0088015002d))) (q (q (w 0x1d5c2c9845f088d 0x6740b186ed0a56 0x2140ce416387e2 0x2fde0bc8bca97b7) (w 0x22e24dfc9bf0671 0x15924fac9f51536 0x309a54dc60112ea 0x161a603c5e1084e)) (q (w 0x299c34c4c2b8a56 0x313601880b8988f 0xfee1fd87050491 0x254a382cb151155) (w 0x121c31b4b158282 0x318e203852898ab 0xd2a636c5310b09 0xabc5cf4c6f86ce)))))))) (q (q (q (q (q (q (q (w 0x1a621b2c24d06ca 0xccc54a4c8d95ae 0x2f9254ac5eb0d3a 0x3dc1714c978a62) (w 0x32a623985869943 0x2d8a657c14111d5 0x14cc2884bad975a 0x32a45c986269963)) (q (w 0xca41c24b9388e6 0x2f5417c80d29973 0x1ea43484cbb849a 0x9543bc4ce386da) (w 0x18d46638ba099df 0x1e743be82a0998f 0x1d643f34cfb816a 0x67c08c80fe9a03))) (q (q (w 0x21dc1a34d05833a 0x335437a4d118692 0xc5c1b3838499ab 0x331e6898cc69a3f) (w 0x2c2c59481690171 0xc9c5124d13853e 0x2bdc0bc81269a43 0x49e59f81bb147a)) (q (w 0x2d92343cb090d0d 0x1e3c1fc4b658742 0x34c6576819c9a47 0x34ce34f85430bf9) (w 0x257a3cec3bd0f39 0x48c5114d358a66 0x32c60a48cb09a6f 0xf9a07ec52b01f9)))) (q (q (q (w 0xf9e2c789cd0b1a 0x1f8269ec46712b9 0x12343924d4f8c9e 0x28863008a209aab) (w 0x23841db89cd06f5 0x23d422d87df1236 0x219c0e68807010e 0x1f7e03b845f0376)) (q (w 0x159c34a827101f9 0x17742ec84170bd2 0x22b412a89250b2e 0x8dc09c8209040a) (w 0x2c4c1a483130916 0x1b8c07089b306d2 0xb6437486eb1186 0x12040cf82cd05a2))) (q (q (w 0x223c46f83210226 0x20a442488671232 0x201c1bd892b0d36 0x6ec0e281cb039a) (w 0x1e841a440fd8fbe 0x15341b484e10a46 0x147c5f785228917 0x3f607e890e8f43)) (q (w 0x17723efcbdd01a5 0x54c46148ad991a 0x9643bd4bef9206 0x1a3430b44a98952) (w 0x337c01f477b84fa 0x22b435d82410b6a 0x243c53085bd0fc6 0x2982646c59714ba))))) (q (q (q (q (w 0x286266fcc051a9a 0x193c4544d6383e6 0x22ac3488aab1226 0x22ec0f98cdf07de) (w 0x9e413d82731ac6 0x165c48842739222 0x2292139c90d04e6 0x1a4414d85e917fa)) (q (w 0x19343278913134a 0x165c55580e10c8e 0xc5c59282d903f6 0x22ac37a8723070a) (w 0xfbe486827319be 0x90417881ff0671 0x16d40fd829b114a 0x1a642de89bd12d6))) (q (q (w 0x32342cb890f1156 0x98c0f68cdf14ba 0x9cc486890911a2 0xfbc13a827d06a2) (w 0x16f413e8a9883ff 0x7cc6a58a190b76 0x337c452869912d6 0x243413981ff1176)) (q (w 0x7fe13981ed1736 0x29742cb84cf0bb1 0x9dc63c88ab01c2 0x337c0ff823704ea) (w 0x9cc48681ed03e6 0x183c52e41ff9222 0xb64466426383da 0xfbe19087ea84e7)))) (q (q (q (w 0xe241c685d711b5 0x22a60428aea914b 0x29b254ccaf716d5 0x7cc5d44a6d880e) (w 0x24440e5882a9753 0xafc1628b90991b 0x297e0898a5e99bf 0x358e67f822d134d)) (q (w 0x24da6b7c2a3007d 0x15643494d73880e 0x360e04289a09af7 0x361e1b8815b0695) (w 0x33fc54dc54b1535 0x36366718c789b17 0x2c826c7c36916c5 0x11944294b2180ce))) (q (q (w 0x364e62d81a890a7 0x33c23edc0850fb5 0x229c3f14935926a 0x33c615887e8914f) (w 0x216c4338b1910d5 0x12543124b1990ca 0x308224ac86710d6 0x2ffc42f442d885a)) (q (w 0x1974066890e97ff 0x308612a85e28cbb 0x2fd6455859717e9 0x26526cec9470fc5) (w 0x1a8c45d499595da 0x31f231fc63f1b57 0x2c4c35487070316 0x3b42b24db186d2)))))) (q (q (q (q (q (w 0x30a26d9c93708b2 0x36cc6168aff0856 0xa8462782f90692 0xda41b2825517aa) (w 0xe3c1c8845c9b93 0x1174213845a9b97 0x35063508d409b9b 0x24ba6e7c69b1131)) (q (w 0x1a8c3ff4dd18d36 0x360e09f8d829ba7 0x32126eac4831be5 0x1c1c1714dd78682) (w 0x343e6878bbc9bb3 0x2fc22aac55502b1 0x18526edc54d0f1e 0x2a4a614cc291752))) (q (q (w 0x2282549c0b3077a 0x33e26eec3a3094e 0xe9c2b74cf98b52 0x36de0b68db68adf) (w 0x27ea5c3c251170d 0x4458549fb8d3e 0x32a63528ca89617 0x2d92636c69f18d9)) (q (w 0x1a9455743dd87ba 0x24d66228934955f 0x27421d5c3ab1bb9 0x37cc3c649d19be6) (w 0x1596507856496cb 0x1f1a090c4830241 0xe8421747c78d46 0x2d6e0f88b5a885f)))) (q (q (q (w 0x184a007c1f9001d 0x1a7c52541f99852 0x292e0b68b448c27 0x2f42254c00d0951) (w 0xdbc5d64b458d36 0x2c5e3518b16975b 0x32ea4edc37b13b5 0x372c6d94bd184aa)) (q (w 0x2efe47e8bbe9853 0x29624280a508b1 0x10ba4efc6a113bd 0x1a6c6a7442f8752) (w 0x29b60088a6c9977 0x11e252dc6a514b5 0x120c2444479873a 0x2a60548a4a8913))) (q (q (w 0x2eb2302c2550c09 0x1a8c1824a4b83e6 0x2eb65078c28860b 0x30a619483270011) (w 0x284a6a7c0b31989 0x129c6ed4a1394f6 0x2d761f48b5c9b67 0x29726edc1491081)) (q (w 0x1a8407e4ddd84ee 0x6443508b8281fb 0x378635088069bbf 0x190e28a864318a1) (w 0x202a6f1c69b120d 0x21c28c4de98d36 0x1a6c4634ded996a 0xda45078d169bef))))) (q (q (q (q (w 0x37e635088489a2f 0x21aa6fdc6a11185 0x2934453440b8816 0x30e434b48a79222) (w 0x259442a4c399246 0x217c51d8b3292cb 0x1c1e38387e89667 0x18ca3f4cc7f053d)) (q (w 0x180c60386371a92 0x69c4354d4996e2 0x69e407885d10be 0x215a6fec113103d) (w 0x20846ffc3210226 0xc844434e0190be 0x32544df89549c07 0x93e1278b9a9c0b))) (q (q (w 0x25564aa8d850339 0x15126c2c1130dbd 0x3405c4e078226 0x119c2fe4e09800e) (w 0xc4c17387169c17 0x39c2774e0d862a 0x1a5427e838481cf 0x13f66ce8c7489df)) (q (w 0x253a6cecd49058d 0x81466a494f8642 0x7b45028c7099ab 0x31c64d887e6940b) (w 0x2e2c066498f931e 0x135c22340cd888e 0x44c3a944d78bae 0x3306660885e8ea7)))) (q (q (q (w 0x383e433809711e9 0x3e2429c32110a5 0xadc678411d823a 0x18942328d7699e3) (w 0x177c14e46258c52 0xf5c2e7878d045a 0x1dc222422d8efa 0x178467c85e6853b)) (q (w 0x13cc19183248f1b 0xebc2db432389d6 0x1dc3108457064b 0x117c2228987040a) (w 0x13ce2418b7889d7 0x3072708c1bd16c9 0x30764c28169006e 0x384e0fd82051add))) (q (q (w 0x338435a8093033d 0x230a09dc13d0276 0x118c29d4e1588ca 0x278270bc5850b12) (w 0x228e1db85051146 0x2d92315cb090c55 0x14ac2c78cbb0bd2 0x218c42c89cd10d6)) (q (w 0x13f44334b0990d2 0x28c440783211612 0x218c42c89cd14a6 0x1a42584c1cb10d2) (w 0x9ec0f98e198cbe 0x9e641a855b04f2 0x111a13dca7317f1 0x17ac5c4483587e2))))))) (q (q (q (q (q (q (w 0x19e033840e94e7 0x2e260a08cad106d 0x158c422883b1399 0x32545c488b89c37) (w 0x322457087aa9713 0x1bac4d986e9137a 0x38760438198992b 0x16ca2b7c56f0f1d)) (q (w 0xbfc17d4d819b02 0x387e190880c85f7 0x9541ca83910bcd 0x15341f985929c43) (w 0x1e3c26a89449c47 0x105c21085d6928b 0x86c10985b49c4b 0x86e5a58d488427))) (q (q (w 0x230234fc69f0fc1 0x9044c34d498b2e 0x38a61e684bc9c4f 0xb1a125c7030495) (w 0x1ce259ac601166a 0x127462880590766 0x112c71283c30942 0x20d459c859717f2)) (q (w 0x1a6456b875707e2 0x352a39cc7e70eda 0x119c4914e2b8b7a 0x3262dd80c888cf) (w 0x273a623cc470c51 0x273e487890d149a 0x249a716ca5318e9 0x219a717c92f1b32)))) (q (q (q (w 0x36ea718c807010a 0x2b40cb4e338a0a 0x1db42884197800a 0x38de670801e9c6b) (w 0x32ea71ccccb18e9 0xccc3ba85830c3a 0x189c1758b408b07 0x193c4a84b418d06)) (q (w 0x204c6668b409c77 0x38ec27685810a76 0xccc3d187bf0fa2 0x1a8441c88311086) (w 0xd646654b418c9e 0xd664188843106e 0x193c3508b4109f9 0x193c67644fd9082))) (q (q (w 0xd64196835e9683 0x1d0c3998b4105d6 0x1f4c65d85f90bee 0xccc3df88391086) (w 0x210435084e709da 0x160c08f435989fa 0x210427e83590666 0x47e0e5864f0d42)) (q (w 0x1efc08f8e1f18e9 0x47e32786a10666 0x1eb21accd9b0bc5 0x219a07ac36901ea) (w 0x272a1afc86b0fba 0xe045a744fd8226 0xaec57b87e88b07 0x20a399c25502f6))))) (q (q (q (q (w 0x3144445403b8076 0x2e72041c1d503b2 0x1fa65d087ad83da 0x31142c18d21172d) (w 0x1fa4126862c9073 0x1f4c42548438cf2 0xd446438aed10fe 0x8c460a8a2500ee)) (q (w 0x29a460288431072 0x14043f481b5037e 0x29ec62048398cf2 0x73c1b38a250462) (w 0x210e33c88390fd2 0x262633c8c711311 0x1f8c4a38b070ce5 0x296467d8989153a))) (q (q (w 0x1fa42dd8c051086 0x20e641c86790a02 0x3102421c1fb0a89 0x29ec33c87e90462) (w 0x1a1a4c4c839038e 0x301406886370bd2 0x28941a88583182a 0x20e40e18a691312)) (q (w 0x311428086790fd2 0x243413d88ec8d0f 0x1fa66ee862c84f7 0x67c0cd807f19b1) (w 0x7540ec85d89073 0x1d4e19087529313 0x38ba4e5c29b007d 0x31fc57d4a59854a)))) (q (q (q (w 0x2bdc57dc25506b2 0x101c2278dbe973b 0x31bc2b681b70176 0x1aa458085611106) (w 0x6d46514c718376 0x24bc48889050a62 0x340038c710d52 0x3c40d481690376)) (q (w 0x31c665082e302d2 0x6d448885331945 0x2eac42589050376 0x31c66388363035e) (w 0x2f2c078829d0351 0x24443518237115e 0x31c419e83430376 0x31d6102896c853b))) (q (q (w 0x1a8c14e8385054a 0x8dc19e81bb1222 0xe1214ec8af18e2 0xb8c17981b70596) (w 0x2022638c29d0e02 0x1dc35181b715d6 0x3c40dd81a91222 0xa744958c7102d2)) (q (w 0x44c57440f1915e 0x1aa44158237053b 0x1a74488892f0396 0xaac042896f0d4a) (w 0x20240798869115e 0xc8424046a581e2 0x73a575c1cb1056 0x31c609484811a3e)))))) (q (q (q (q (q (w 0x307c45584330c25 0xe145f58351125e 0x3dc16f8cdf062e 0x212c48886a301e6) (w 0x31c441581bf19aa 0x337c57589110d46 0xb7c16686a51256 0x3c44348809010a)) (q (w 0x1a8c6ff4433915e 0x71c41581cd1222 0x3c443482cd0866 0x244435188568867) (w 0x12040428809039a 0x22bc19086a58226 0x2bae0788869059a 0x1ac260fc6a30fad))) (q (q (w 0xa4414681fd054e 0x4f45388ce1046e 0x1bd44fe8981033a 0x24744718893183e) (w 0x2024042884b0d46 0x24440e381bf10d2 0x22bc575882b0396 0x10cc17182e501e2)) (q (w 0x2bae0e3882a8867 0x307e09c88eb0226 0x307c4048aed17b5 0x3c443488af0d46) (w 0x253260fc4330272 0x20ac0e68809010a 0x22bc60f89110396 0x4e40788869059a)))) (q (q (q (w 0xc8451940f18866 0x1bd2219c11312a6 0x261a4a6c9810d42 0x8dc519c385054a) (w 0x2c4c1b48d4d0f7a 0x1bb44e980f1115e 0x24bc34d86f4983f 0x26044a6892b183e)) (q (w 0x71c5ed8808929b 0x11124a6c8af129a 0x8dc40480850d36 0x24bc45781c7069e) (w 0x3c44a68139142a 0x307e0da8868929b 0x44c3eb494d929a 0x202263fc82b18e3))) (q (q (w 0x26c46548ccb836e 0x6ec4884ccd8fce 0x3366239895c99ab 0x244427881b71012) (w 0x20ac63f88690376 0x2ba263fc92b129a 0x1a8463f4cdf8556 0xda44cb4c7f9256)) (q (w 0x14cc2a18905125e 0x265c0d7884a932f 0x3c466a86a3199a 0x4e44754ccd9256) (w 0x18ae315892699ab 0x150c1a48c3506a2 0x239448f892f19aa 0x285267dc6a31256))))) (q (q (q (q (w 0x33563518cfb19aa 0x1a8c66a8caf1209 0x7340e189111096 0x44c04b880911ee) (w 0x1dc6668869010a 0x20ac07888af18fe 0x70c4254c7f929a 0x26044828b15195f)) (q (w 0x20ac0db88690dea 0x33560428c70999b 0x253466688091056 0x265c6514cfb915e) (w 0x33ec43481bb1222 0x265e42580f1129a 0x265c0d78cd510d1 0x253466688091056))) (q (q (w 0x13c44154997915e 0x318443b4ccd9222 0x24bc5898a151a9a 0x333434b852b0a86) (w 0x3c44a68c7f1222 0x70c42581cd10ef 0x21a40898972999b 0x20244a6882b0376)) (q (w 0x212a4b9c8f7199a 0x265c0788d0910ee 0x13cc2be888c90ef 0x28541a7887712e6) (w 0x265c63f80f1123e 0x21a408988ea89e7 0x13cc09c817110ef 0x13ce4a6882b132e)))) (q (q (q (w 0x273459f8a3d1709 0x7140bc82c90b1e 0x317c3aa8c610c02 0x28546a681bb1a22) (w 0x1a8c4888dd106d2 0x247c0788c7f09e6 0xfdc02f40f191ca 0xd443aa87d9124e)) (q (w 0x1bc70282a5054e 0x80c0fe8ce7051a 0xb5c167854513a6 0x21408986e90dda) (w 0x3654656884b0d4a 0x714190880910d2 0x72c41581cd0376 0x247c48e88e31126))) (q (q (w 0x374448288c511ca 0x3c445786a31222 0x13ce350892a80bf 0x297c434405f80be) (w 0x24140e581bb1056 0x1a96078805f118a 0x21a402f8a5f15d5 0x253648280f1118a)) (q (w 0x253440480851329 0x3c446288af10d2 0xf24a6c05f120a 0x1a5c25884a50002) (w 0x258c65f846d08e2 0x212c40485330bea 0x1db448e81af036e 0xb5c25240018fce))))))))) (q (q (q (q (q (q (q (q (w 0x11c458d86970962 0x14cc4b18cbf08da 0x6dc42588090292 0x1f9c3b6891d035e) (w 0x22bc4a689050002 0x244402f80f1118a 0x6dc6bf40018d4a 0x10dc0d7884b12c6)) (q (w 0x3c468688c485af 0x43f386ef120a 0x21a2238c05f115e 0x2444000847105ae) (w 0x6482805f0d4a 0x202441584f108cd 0x17e35181b7036a 0xb5e04b86a318e1))) (q (q (w 0x1bbc56481bf1095 0x25c16b882b0fce 0x2314351805f10d2 0x1d4a02fc8af01e2) (w 0x6ec43482d7840a 0x17c48881cb1056 0x9044be405f915e 0x266a233c085124e)) (q (w 0x129657b847194da 0x67c37689d308ce 0x22bc48f8113010a 0x17c47b80f1118a) (w 0x247c25244678002 0x402f88f701e2 0x23141208c74894b 0x17d649389110d46)))) (q (q (q (w 0x212c19d817f0669 0x20403d81af0fb2 0x17d415482a7088a 0x328c35188ab137a) (w 0x4a448e88e31222 0x6ec46289270482 0x22bc2338869094a 0x734488407b81e2)) (q (w 0x256c65740818d46 0x5fe03d8cca8253 0x5fc4348aed0251 0x231403d88090102) (w 0x206575807b81e2 0x9042228085183d 0x247c57b8471124e 0x23dc07888c5115e))) (q (q (w 0x1ec415800100be 0x2442000c0811012 0x20ac00086a30396 0x44c00f400180f6) (w 0xdbc3078694803f 0x14b4231874280bf 0x2ac427486971246 0x145203dc7e71362)) (q (w 0x1db40a688eb01c6 0x28b422340818fce 0x14a429183e90a56 0x1dd4615851e81e3) (w 0x6743ad893d07d2 0x2862094c0f10272 0x5fe12a8bd91b62 0x44c475832f0621))))) (q (q (q (q (w 0xa82154c6f50e46 0xaec343432f8576 0xd4017898486df 0x8dc6e883e0805f) (w 0xd6c09f8001053e 0x21a442588c5125e 0x256c2a18c8c806b 0x313c1c1838101f6)) (q (w 0x247c37a88ab1302 0x212c434813f0002 0x231401a892f1ba2 0x1dc5768ac8806b) (w 0x212c6e88869006a 0x34cc4884035918a 0x18ea07dc45f0906 0xa8461f803710da))) (q (q (w 0x2d422c845b053e 0x24ac07d82bb0002 0xd4497884b0002 0x24442a18ca881f7) (w 0xccc3ba8b8f0376 0x30d448244678002 0x239448f81390292 0x14403983fa894b)) (q (w 0x61c19c851104d2 0x14637189bd145e 0x24bc4258dd108cd 0xf84252862a80e7) (w 0x8dc0dd89110a86 0x2d407d8073053e 0x212c1ad8dd10002 0x1ce01a892f118a)))) (q (q (q (w 0xccc3ba84f113f5 0x3ee415884b1222 0x34ca0c3c4651a65 0x244407d81b31afe) (w 0x6ec01a40fb9096 0x24bc01a807301f6 0x300435340359ba2 0x8dc35083e080e7)) (q (w 0xd4409c8381053e 0x3ee4958001118a 0x9a60c483730069 0x3ec60a83811785) (w 0x2bdc5d882691722 0x3ee0c480350002 0x30bc67f8c591915 0x18043bc81a5052a))) (q (q (w 0x8b45aa426995ce 0x132c32d85690a0a 0x2fcc28d840f0852 0x247c13480fb0d2a) (w 0x18042f08ae711ca 0x1a5207dcaf70002 0x180407d81890316 0x6260e2803481f7)) (q (w 0x1dc05a819d10d1 0x21dc415422d8002 0xcb401a81bf035e 0x18da01ac6791ba2) (w 0x328a134cb470aca 0x1a4c434852b0376 0x2e4441582ff0552 0xc5c6758d4d021e)))))) (q (q (q (q (q (w 0x41f08351144a 0xaa601a892f065a 0x341c08988431879 0x6ec5c8882b10d2) (w 0x1d5418b8ceb021e 0xaec472891f144a 0x353435189110002 0x20ac4ad8a7487c3)) (q (w 0xce439681cb0dde 0x212c19683e106a2 0x24bc3518911038a 0x2f9a01ac2a9006a) (w 0x148a154c1ed044e 0x1cc26288fd01f6 0x152c1d68cff1536 0x2ea207dc8e5123e))) (q (q (w 0x7ec70643e1849a 0x1dc029807f0542 0x26cc00088e30fae 0xaec5b443fb8fc6) (w 0x1e7a233c001171e 0x38e2252c45d00da 0x17b434787430c9a 0x13b431185e90bde)) (q (w 0x247447188930b7a 0xccc3d187e3128e 0x248c2fe84b70a56 0x1f7228fc9270d46) (w 0x249c28f892f0b7a 0x7941aa88c48a3f 0x1a0c1a8826d18ee 0x247444982190c3e)))) (q (q (q (w 0x10fa136c00111ca 0x2e744628cbd059e 0x224c313867f0bf2 0x1e8c000828111c6) (w 0x186c45589bd0666 0x9b21aac92f0ba2 0xccc3e883550cce 0x1c0c28f8923096e)) (q (w 0x1a8c2fe88e30e76 0x32f2136c92f123a 0xa045ce88c5059e 0x22ac4de85d10002) (w 0xb3c40986b8859f 0x18a433f826f0cf6 0x14ec381826d0c46 0x247447188930e76))) (q (q (w 0xccc3d187e3128e 0x147c30d86a30bfa 0x1a8c49184ed125e 0x2474471843884db) (w 0x19e42e883330f46 0x12dc28f826d09da 0x9b635189230bfa 0x212c27881bf1055)) (q (w 0x15401a42cf9a66 0x4fc6828a0b19c2 0x212c29e8541107e 0x2fac43481bf118a) (w 0x24744718893036a 0x17f425b87e70dde 0x20ac276826d1256 0x43c351892309e2))))) (q (q (q (q (w 0x9b449580011376 0x1a8c49184f11056 0xd4167892e806b 0x24aa01ac6a31246) (w 0x1e8c00082bb04c2 0xd415286a30666 0x7ec1d78a42806b 0x20ac2788a3e821f)) (q (w 0xdcc1c28d21062e 0x1a8c000860f1722 0x119c31c85bb0c6e 0x328a136c03508be) (w 0x15ec0e381c31a72 0x24ac6bf826d125e 0x9b601a88f708ca 0x21a4167c9a31055))) (q (q (w 0x305403b80a3038e 0x1194495863904da 0x1bbc00088f71afe 0x119c22f86a30fce) (w 0x290c49540a3806a 0x7ec1d7877d0c72 0x405382a108b6 0x117c35187e30d76)) (q (w 0x9b6051803508ce 0x212c0a084d91209 0x8b409c891f037e 0x10d405980ad0e7e) (w 0x1dc16780010c72 0x18e43d88869086a 0x9b440484731256 0xd422f84670146)))) (q (q (q (w 0x1a8c00087e70dde 0xef4059845c806b 0x8dc37940a3880e 0x9b621a8638845b) (w 0x2f64018886d1519 0x1592167ca1d02f6 0x2e4444a892f06e6 0xaec15982af1256)) (q (w 0x447282a501da 0xfea1aac45f124e 0x2412233c8eb027e 0x120c61288f71c3a) (w 0xbfc32f8615098a 0x2bfc1f084e1158a 0x117c493800117d6 0x5da28fc0351222))) (q (q (w 0xfa43ae85251616 0x21c0cc8447120a 0x20fc37687570002 0x14ee4258869118a) (w 0x14ec47b848309e5 0x44c2338dd10a3e 0x212c434882b1012 0x72c0e6858f0b22)) (q (w 0xd448881c50376 0xd561aa845f124e 0x173c26484e10551 0x44c2338dd111b2) (w 0x212c434882b1012 0x7140dd81cb039a 0x2444472891f126a 0x415d8639006a))))))) (q (q (q (q (q (q (w 0x273430b44c986aa 0x18b413b84c90b26 0x247c15d86390c6e 0xd4488800111ca) (w 0x1e8c52c435586aa 0x24ac6e8833308ce 0x122c48244c986aa 0x4e409f8141118a)) (q (w 0x1a8401a891111d6 0x202442581130992 0x7340e288691056 0xd5449581bb0396) (w 0x31021aac0351222 0xaec5458d0f0fd2 0xe861d183a10d16 0x212c434811308cd))) (q (q (w 0x7340e281bb1012 0x38bc15280351222 0xe8449583330f46 0xd540e5882b0002) (w 0x247c47280351222 0x17a42c78b3a8743 0x123449585bd0c46 0xd5401a891108be)) (q (w 0x119e1d083330f46 0x212c4828b1514e9 0x72c41585630a9a 0x6f2245c0351222) (w 0xd4488835508ce 0x1bd44c083a10916 0x23dc1f487608743 0x1ba451788890a22)))) (q (q (q (w 0x6ec4348b150282 0x6f2233c0351222 0x212c49384670a56 0x24440e5882b038a) (w 0x15340de4467806a 0x24446e88467120a 0x123427941bd806a 0x24441d08355037a)) (q (w 0x2bec0c441bd806a 0x2bdc01a89110002 0x6ec1b4817e86ab 0x119e16681048743) (w 0xf5c5f8845b1709 0x1de44d383db052a 0x24421edc3a319fe 0x23120c4c0350312))) (q (q (w 0x21a4415884b12b6 0x6ec0e581c50742 0xd4488800106aa 0x260430d81bd15ee) (w 0x254a1aac6a10dea 0x2024196811307f6 0x7340c488691056 0xd448881bb0396)) (q (w 0x1bd44c080010576 0x2dec07d84888313 0x24446778cff1786 0x415d8af7006a) (w 0x46e881888003 0x60de83551256 0x192a01ac62f0c59 0xc2439b82d5093e))))) (q (q (q (q (w 0x17fc2b387990f36 0x9413782190c3e 0xa444b683c700ae 0x25ac37a89fd1866) (w 0x106c4558aab0d32 0x251207dc597115a 0x62640e88251036 0x1a644b587cd0f75)) (q (w 0x206c40e86bf0d42 0x21420dec4f5104a 0x1a0c2ec82eb04ce 0x1efc3e88ad70ce2) (w 0x252419986990966 0x193c34d87f31976 0x11e45b2882d0bd2 0x105441288191022))) (q (q (w 0xa0c4e542d58b2e 0x7ec1e18261054a 0x22b42da87bb046e 0xfa43d1896b1b02) (w 0x6f419986990ca2 0x20a435085bd12a2 0x208c000859705aa 0x1e3c20a84f909ca)) (q (w 0x209440d881d0d7e 0x1afc0c4882709ea 0x13d4412881b103a 0xb0471d882c8313) (w 0x139440d88250002 0x38420dec4f509f2 0x20a4345842f0c06 0x209440d878f037a)))) (q (q (q (w 0xd6c3e941bd89ea 0xa0e3278a9484c3 0x193c41689cd09c1 0x13e427289510c9a) (w 0x441488251036 0x17bc11e85d88583 0xec43a186b905ab 0x84c3288ad70f76)) (q (w 0x254434c86bb05da 0xb0440b87e3147e 0x1a842de80010b2e 0x208c40c88111052) (w 0x206c3c7841509ca 0x6240de8827104a 0x6f43458dee837b 0xb06412881b09ea))) (q (q (w 0xaec40a808912dd 0xd444bb4355854a 0x1fac1aa83850c76 0xc5c33881cd0b76) (w 0xccc44387bf0fa2 0x6f4345818909ca 0x1a6c412881b09ea 0x20c4c2c1105a)) (q (w 0x20b40c481bd8c9e 0x38dc35841898582 0x6ec1538243101e 0x2044044896f088a) (w 0x7343f588231032 0x278412e8c7c854f 0x2d941a883a31146 0x185c0e281bb0d0a)))))) (q (q (q (q (q (w 0x20741fc84830a56 0x206c4128815054e 0x1bd44c081bd0312 0x20b434d83330fa2) (w 0x2d0c18d831f104e 0x4ec0ce42a7862e 0x1e9c35881e50d92 0x17a42f9880f00ee)) (q (w 0x1a0c40681bb182a 0xd8c1b38b971a86 0xa9c51282bb06a2 0xc5c18f831b1686) (w 0x209441188191022 0x1f4437a8981037a 0x209c416869b0666 0x350c61b8ba08277))) (q (q (w 0x17a426e42a78576 0xd441b18683191e 0xc3c1668a131a22 0x16ec1538815040a) (w 0x1efc3e8813b0ce6 0x1a6c37a83330e46 0x2e7a09dc82d037a 0x14ac1a885930c62)) (q (w 0x17a43e887e10d06 0x4610864f0666 0x62440d825515ee 0x1bca160c82d0d36) (w 0x111c1aac23707d2 0x12443f58089088a 0x4842c9881d08be 0x1a643ab8189104a)))) (q (q (q (w 0x35542418c068763 0x8dc4c382a50c6e 0x14ac34085e90bc6 0xccc4fe87d10762) (w 0x206c4128af70dea 0xb0440a882d0d36 0x4ee09d882d037a 0x1a141ad81c51019)) (q (w 0x356440742c18a56 0x6ec40e880d0fd6 0xb041fc81c5039a 0x1bd419989810fa2) (w 0x205c416869b0312 0x4ee41681bd0276 0x203a160cd011789 0x1db41d8c1bb1112))) (q (q (w 0x2cfc2f485d70f2a 0x165c2b1880d0a56 0x2d3441383f10002 0x153440f881d139a) (w 0x206c412818917e2 0x382470943c38276 0x25ac2da81cd0376 0x2ce43b58663046e)) (q (w 0x12b428687b70f26 0xfc400085970936 0x1fac551880e87f7 0x1dbc4c081cd0376) (w 0xfec271810d0762 0x20745a688270786 0x153440f89cd0a56 0x6245f88563101a))))) (q (q (q (q (w 0xec609d881b104a 0x205440781411341 0x1dc0dd8237054a 0x18042f1854b07b6) (w 0xec41db8dbb08b6 0x15342b1881f101a 0x4ec3458bf1139a 0x2bdc0c4881b104a)) (q (w 0x20342fd88168763 0x135c0a081530bd2 0x209c2cb83f102c6 0x2bdc000881f058e) (w 0x203c043845f074e 0x20742c984910fd6 0x4ec1d8855b07f2 0x129c5df41638312))) (q (q (w 0x2094407808702c6 0x207422f83a31036 0x164c24887eb07f2 0x62409d83b10ab6) (w 0xb64000413b8376 0x29cc60783ec82c7 0x193456c86468763 0x30cc1d8882d0eee)) (q (w 0x1efc3e8896b1512 0xccc34c87e30f46 0x1a840c488270b2e 0x4ec41485bd0002) (w 0x207c22f8e228763 0xaac1028a650e22 0x71440a880d010a 0x206c412836902fe)))) (q (q (q (w 0x16f457b81910d42 0xf0e1d8813b1052 0xf0c57d88a91029 0x20a43508af70762) (w 0x7343f589af0276 0x1a741ad89588763 0xfc20e82728787 0x203c155813f1592)) (q (w 0x7340dd880d0fd6 0x260431482a5038a 0x419986f50f46 0xec440b845f0b7a) (w 0xf6e09d88290d42 0x20b45648b1f1399 0xb6437a83c31302 0x4fc2c986a1104a))) (q (q (w 0x71440681bb101e 0x6241ed83b1102e 0x409d88291036 0x624378881c8313) (w 0x20343f5880f027e 0x1a840e281cd0376 0x4ec41483b1102e 0xf0e2f4815c8313)) (q (w 0x1b0c5928c9f0669 0x1a421edc2d90e46 0x1dac1a88ad70786 0x9041f88bf9079e) (w 0x14b42978a0a8787 0xfee120847e879f 0xb641398b030e09 0x1e8c3ba8b92882b)))))))) (q (q (q (q (q (q (w 0x4e43b8828c8837 0x208220ecbdb010a 0x11e6351842f8312 0x122656b85970bb1) (w 0x209c2f4823717e9 0xe1463b8bd316c6 0xa94199841a8917 0x11e41d888211052)) (q (w 0x122c15d82b90fd6 0xda440d800108f2 0x29bc60e845a88f3 0x103c0d28207086e) (w 0xe845ec817f0a36 0xda4366818b15ce 0x257442f417f89c2 0x283c6e58dc88917))) (q (q (w 0x1a8c34b449f86d2 0x208226bc8d30993 0x337c3fe44f38d46 0x351a27ac85d1206) (w 0x1b7c37582371366 0x162227cc205033e 0x504219450d8d46 0x1f2c5f085848a3f)) (q (w 0x15a60ce8a3a8a77 0x359a2c4c0f31161 0x347447587d7027e 0x73440245ed8fae) (w 0x2bd421945f5810a 0x10ca2fcc13f0642 0x7140dd8865195a 0x67a2fdc6a3121a)))) (q (q (q (w 0x17d40898c8913e6 0x17ea2fac6a3121a 0x17d460d45fb85b2 0x17d619086a3121a) (w 0x44c37589b30bf1 0x6ec423886512b6 0x243446d8915038a 0x72c41345f98d46)) (q (w 0x1a8c48688c10bf2 0x209c21988648bf3 0xb3409c81cb0376 0x1a8c4868b130d52) (w 0x17fe34d89288bfb 0x17e611b85f90bfa 0x25922fec2810c7d 0x180e295854d0ac6))) (q (q (w 0x373a314c69b11d1 0x23e2315c1f703e2 0xb44508462f8d36 0xc440fe820305b6) (w 0x44c1d8463b8626 0x2c4c2c486a88c7f 0x29840e5837b0eee 0x17e41208dfb046e)) (q (w 0x18ee31d80008ca3 0xc840cf86eb1366 0x73440b87f7010a 0x22f445985fd0396) (w 0x17e232dc5f90482 0x67c37589b30c76 0x363231dc321010a 0x17a434d88e706d2))))) (q (q (q (q (w 0x1ba40708237114a 0x24846ae84808cc7 0x8dc31d869b0642 0x196c042819f0cc6) (w 0x198e34d882c8c77 0xec2333cc050396 0xda427c43b18396 0x196c042863b0cce)) (q (w 0xfbc0e58dd289f3 0xc4418b8beb0592 0x4e40cd86eb1366 0x18ee58986a9059a) (w 0x194432d84f9180a 0x7346f4467b846e 0x196c27c863b0cf6 0x11a27cc651046e))) (q (q (w 0x138c09b83d5005a 0x139426b84f6805b 0x62c30681cf005a 0x31ec67182f70a56) (w 0xb141648d170e0e 0x1aa45898b4317d6 0xda45b18369141e 0x4340c883b1180a)) (q (w 0x8dc32884f90226 0x17f40e58816808f 0x90427c8113008e 0x81433540478bf2) (w 0x278442e8b771b86 0x36c4584852b0a9a 0xa941628c110e0e 0x4e46c78b4317d6)))) (q (q (q (w 0x218c5188b130d52 0x19440e681bb10aa 0x11c11b85f90482 0xa3c5fc8d74826f) (w 0x1e2c3c489fd0eda 0x165c27183af0b72 0x2eb426385cd040a 0x30b40008c7b040e)) (q (w 0x345c38382f90a56 0x194415282c5057e 0x2c4c0db8d870bf2 0x4e41b48bab141e) (w 0x301435481a3034a 0x11c51d85fd046e 0x2d8c5f54047826e 0x8dc6028369008e))) (q (q (w 0x2023c1370bfa 0x1a442f485d90b2e 0xa94145870901c2 0x11c3088c05040a) (w 0xb1415f85d505f2 0x268431f8b88826f 0x7140e582a515be 0x2dda145c87b0376)) (q (w 0x261a1d8c07708b6 0xc8436a871f13a6 0x6ec0e582cd101e 0x1fb428f87fc87ab) (w 0xb2414580850fd6 0xa2e43d81c50396 0xb3414582a507a9 0xf562d58d3a8517)))))) (q (q (q (q (q (w 0xf5409b80470515 0x37a2145c2c5057e 0x6ec3338a31053a 0x11c16481370516) (w 0x44c0c44137854a 0x37e46c18de08517 0x37ec30481c5039a 0xa7609b82a5008e)) (q (w 0x73431f8ae91bc1 0xa7415286090396 0x29840dd8137008e 0x34ac1714137826e) (w 0xa0417982e11496 0x120214ec137070a 0x28c46f48667010a 0x3014263c1cd0376))) (q (q (w 0x4dc1668385062e 0x38146fd4137853a 0xda4170429d8c12 0x199a27cc2f509af) (w 0x28c2263c4c70642 0xb34263451f8376 0x17e62a68522898f 0x4dc17a84d7098d)) (q (w 0x301427c8136898f 0x33dc19d4137898e 0x131e4fe87230d86 0x361226bc69b1099) (w 0x37a45188205010a 0x11c27cc6670376 0x26fc56445fd980a 0x17f231dc085027e)))) (q (q (q (w 0x11622fecc05039a 0x1c64465463f8906 0x2912328c38f0722 0x17f42af89cd0a9a) (w 0x44c10286de8cb7 0x7340dd8b7710b6 0x196c333c1cb103a 0x17f451b8651008e)) (q (w 0x196e2fe8a371be6 0x37c2333c0470ccd 0x196c33383f913de 0x175232dc5fd0ca2) (w 0x17a46a684dd12fe 0x165c6a585d90b76 0x1c2c07086bb0002 0x11c10282910e12))) (q (q (w 0x28ec6e980850c22 0x1a4a333c65b0bfa 0xdcc164866b8d96 0x32540cd467b8bfa) (w 0x19ee33d86668cff 0x44c36f807700c1 0x8140e381c309e6 0x183c33d85d50466)) (q (w 0xb246798c55090e 0x17f40238a3b0cce 0xcd2333c65b0b9a 0x19ee16c8c330d5a) (w 0x2340c6a311a5 0x8146d583510cf6 0x16ec1188beb070a 0x46c0004687858a))))) (q (q (q (w 0x18441b4869b9b56 0x1a762f4865b0bfa 0xa0434e8d110d35 0x13cc19081ed026e) (w 0x1a1c31a85e9036a 0x11c2fe86110cce 0x3442333c2c50cb6 0x17c688468786d2)) (q (w 0x4326821c80bf 0xdcc4bf86930bd2 0x17f430881ff0baa 0x87635186670cb6) (w 0x173c1d183d71c65 0xdd41b985d48d37 0x17c10e8daa8d3b 0x4dc14086670d3a))) (q (q (w 0x2d4202fc5fd0cb6 0x242c49f811b0d36 0x1a0430886a30642 0xcb40da84f30b9a) (w 0x1dc568421d8cb6 0x165c616845b14fa 0xeb44f083b7040a 0x15442aa8a0f0a0a)) (w 0x1a043088047043a 0xb642e6869d00be 0x10ec5fd0cb6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(1,14794586003383372562438),(4,1026919682631073927),(7,8412526041763293757582),(9,1026919682631073939),(11,107212048482320),(15,1288072927291629593),(22,534853572365972554773314044048),(23,1058448728514551943),(26,1085497817961980074),(29,82209907568657337927475207),(30,262473514573395310948597170186),(31,1425454),(33,9335151511563211866289),(34,8892384605702140330191),(35,128651517878315),(36,128103306305670),(39,2535548817783202240660741470543901),(40,567608602161276519391595796364699631829009),(47,8892384606795745312815),(48,586846450401634976841080094856),(51,995415378242396303),(55,16616688715103144019930474951534026758),(56,1666395641519890482),(57,5132053817309495511269981197672624),(58,130302598029450),(61,1010197761372883686390122430489),(64,576510785048797203),(65,1630431714076123171),(76,1582191371073917348503010435743750),(78,12765561280206010277917),(79,792729753027223687),(81,1058466322848276615),(82,1013423729169129617),(84,8412557569709665673355),(96,1085481323139809415),(98,579393721486876025016562384936),(100,196828219367522),(102,827011653689239581708784320526),(103,76171182131329593450250374),(105,9335133493863080427692),(108,132503299317935),(109,86448526675474818955157523),(112,3416427),(115,34458075608697675058839579),(117,1135020363647705166),(118,130307833077937),(119,122114716100248164981112866),(120,542281211494700017224017109006),(122,76472601821403770323714204),(125,1427416491869816153540521680619884476620914722),(126,131950053163089),(127,123615100178952994481725446),(130,1058448728716075162),(131,8670996659068152176843),(135,196825937404017),(141,4243237584540784853039),(142,7748434236364347834515),(143,702630269064978460),(144,8892389114799862808783),(147,23112682201356930344008378435105006640469541879952),(148,542281210535329704456755601422),(149,8634062628074497925258),(153,1085492866602901675),(154,1396207701423775800),(155,128654873993263),(157,132506251886616),(171,1825580289944514897476308764278790),(172,139104395952333),(174,109411771653779054783848495),(175,58639802126322834567553158),(177,483379),(188,981871590655615111),(189,1058448728581857422),(191,626471413208894537028995506320),(193,8412728727938801459403),(194,8855279415932480438384),(195,563012082338488349),(196,15100739608),(198,11142315338119445266446),(202,1697920285397155862),(203,113812004266123),(204,264946674421302464850604245006),(205,157232243359766),(206,157232243359758),(207,157232243326990),(208,18136064199188363872485390),(211,9298167939323516878878),(222,1024117),(232,80273610948643),(235,113810125045895),(237,873790146729820294),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(252,1080994218401956027),(255,128657894252640),(259,76473561110659443088392348),(262,68917073748282960456048834),(263,11275657350),(265,196819158507561),(269,72846451628441024945823924),(270,4888640121199189199597384409505839),(271,8633913992245169733770),(272,76171182131347188388061326),(276,68915671633582329186009230),(277,65590756609176836601135239),(278,15772237867),(282,15772459210),(291,10994520702001000833034),(292,10994736874783114616842),(293,14905446625006609326090),(295,1058442681200779432),(301,8707921672960638042284),(302,1053937981860438154),(303,1053944578930204810),(304,563013181514407965),(305,139104395591853),(308,9335137998562622144688),(310,8892267506061763010702),(313,576523978181787674),(316,139103321858221),(317,579423645832091459789945266202),(319,1819518574713471015),(321,563013182924087356),(323,3288653839),(325,123705258926103),(334,4868318102954409813387209565618190),(339,9298244509318241443992),(340,8634125667475641458857),(352,4722848418062922276934),(355,76473450479738995181469900),(357,1080963428250927248),(359,72846451619423379055313071),(362,13355951674954057474093),(363,43433863667737),(366,11289920815357093109778),(368,12483723443),(369,12081062034),(376,4722848401019082522671),(381,139102986379445),(382,1058470171273437386),(385,130305953980587),(386,2332724721747607905148502559416349),(388,14351864145614343323654),(401,247614909260764848597254815769),(402,196825936887846),(407,132502896558222),(409,3383424),(418,68915671597550781978534031),(426,15771197483),(428,9298240006267967348906),(431,76171181784504590567866398),(434,106665178685613),(439,72846414716917036459466843),(444,114852675792881974466011165),(445,16913399937),(446,15369773080),(460,14794739153262386675778),(464,9335110971469380149423),(469,1139531116543754394),(472,7674737334260475486223),(474,1468216364308684806),(476,9298244509316563935374),(479,113263121064070),(481,5132053776805204168304699088691226),(487,117269494288334069109948482),(489,68916852324294334302339214),(490,134702188298408),(492,581900130890490747562029564038),(493,130872714015390714659561528),(494,1053970420540760265),(495,132506722107567),(496,139100771705005),(497,2973999),(499,626467785988668796628127727752),(501,57491443542417847953778846112267059206),(502,14020088509202183315548),(503,83572547854352),(505,8670996659068286476482),(508,1085491220020134095),(509,21270183498708504413061608527297265695),(510,12175328519691929477130),(512,15369773113),(513,72846414644858892733243558),(514,1139539913509396685),(517,9297870661063897899023),(518,1085463728806281351),(519,995415378242396298),(520,1053955576194228362),(521,1053962173263995018),(522,66499000329233421088284714),(525,1020139063828902778260771176465),(526,747802231259366832843847360529),(529,139100838273117),(534,111611974221965),(535,10201333784),(537,27489871282201),(538,8597119600882410184846),(540,61147003104703472063191119724500549698),(543,309519165997612314212440637474),(545,1504246261309063238),(546,70371898638350),(547,1504246261309063182),(548,1504246261309030414),(549,1504245711217672206),(563,1058448728514576435),(564,34156102448747844593041425),(568,71032804635591001771557038),(571,132505983885488),(572,1139513521807228952),(573,8412670175645416308881),(574,24025899043),(575,21270183481367067735304609252541480991),(576,252229069004021774),(580,1914093070799691818),(581,1008893183855820830),(583,96768768532615),(586,7464550728467797512414501032820766),(587,14698438810),(588,594278926414552331282430550159),(591,626470203065373612714256285838),(593,1522266157712302098),(594,8634058125027579355278),(596,1058448727440834699),(598,119860996235410),(606,16617236399593237087901235419493253126),(608,120411087610010),(609,14832787611),(611,130868396914290128599695391),(612,6510313560),(615,9298240005718076661856),(616,44131105699797614385815567),(619,138548935139356),(620,68916852324267943271751823),(622,132506990739625),(624,139104597278907),(628,123314123386405014953541657),(629,7261850416460390607644873627918378),(631,911200341589544677946864574544),(634,594277111143971224361338486806),(635,1026940025743884441),(636,9298172402239267004458),(638,1288079525166702617),(641,8855419053355559501905),(642,8892357580805304344770),(643,87421510377614),(646,193520556769360),(647,896344759624742151614636867626),(648,1558296054712582170),(649,120410080764051),(650,1558295504352788506),(651,8265123213312120291418),(652,810742502202261534),(655,138553565650974),(656,123615100291544634567647238),(669,871575679870109450539054669912),(670,123314123386407213708361757),(674,252222471934263318),(675,2515266406971510306941989988876316),(677,1139543212648112304),(681,8412701696994047139994),(682,139104395944141),(683,9298240006267967611082),(686,8855364983771751915550),(688,986403780672577695),(690,9335115465721481019580),(691,307042983687456028022492430370),(692,10552546503348470366222),(693,1292565532004139034),(695,72846451646456524242100418),(696,555396320233978627924627152200630601793546),(697,10551974491763392094230),(698,12322861933837510909966),(699,131955220815950),(700,131957099864170),(702,9298217484421070184602),(703,131956026122330),(705,1026924631440089256),(706,1585337444088905816),(707,1585337444088905808),(708,16443138203),(709,170435509944342),(716,102816485294234),(726,1139540463198052540),(739,120409073991837),(740,132502896591014),(742,123159127793742),(743,15638003880),(745,8458081755156015649691427482067026),(746,1008905284121591937),(749,32644945066119525420056590),(758,56220806644819972243841046),(762,70726920225399059008315417),(764,1139534415481421978),(765,70726920225399061155897369),(766,138554169630767),(767,138554169630826),(769,5132029053672489917274566487916558),(770,76170997623352613364146330),(772,131951999590430),(773,1085463728873414798),(776,128657893892202),(777,68725987016733),(778,1080994218401956012),(779,1135037413930541228),(780,9298240006267967209642),(786,61149599567608198992587028488545640496),(788,16913031297),(789,138553834438785),(790,128104917229738),(791,138552290582606),(797,18136064221712409658892305),(799,1085491219147604110),(801,60154584807748857885839356254906302490),(804,123159933100122),(808,132506252238926),(810,1666400589322141749),(811,2515308503280075497729613917339700),(813,8892384609544524382255),(814,1080987069696835665),(815,16443408564),(816,16443482301),(817,138548666703896),(821,1139531664621740208),(829,34760565385559713171980326),(831,6493771860340583383062),(832,15033983105),(835,9335106446426121814188),(837,8892357587952331268290),(843,70375254491224),(844,3473536),(846,1139533863711998081),(847,563013732344275036),(851,1139544862318485724),(852,139100771664026),(853,14499438098204019736582),(855,14647012050793696149510),(856,14315123789751604543522),(857,206715971444761),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,3449191),(862,72541378924527372957245482),(863,8412728724089973891266),(864,16443449524),(865,3547451),(866,113812541137055),(867,1058459725644046478),(869,134702792351920),(870,1058449279075868826),(871,1666395090623021115),(876,3449113),(877,3514649),(878,3547417),(880,986391134678106271),(882,842269348257308807),(883,72543814250580058970390670),(887,3514655),(888,576504185093308433),(889,15772237994),(890,3539072),(891,96218677100678),(892,990912328437547147),(893,96218677321870),(894,247605539200129040543652315146),(896,12685041810),(898,576524531696025650),(902,7158178969948368552070),(906,3186995),(907,282270278373146871828672757766),(910,684627416971264024),(913,3547447),(914,8412728729038447247554),(915,972892979441352839),(919,111230030823565154772009007),(921,1135036311264419982),(922,80273610948709),(923,14647165200672710262850),(924,21269980674612468855732192019950616590),(925,122408351372412926619615298),(926,711649014735487006),(928,1080944184179867760),(929,15052993570294320398402),(930,702641815480746012),(932,9298244509318241714379),(934,936862535503962271),(936,1008923428546789520),(938,626470506330030859573341421744),(939,3481935),(940,3514703),(942,120960977551507),(944,114363102478537),(947,986391134476787871),(948,4868055632764935815341953088061480),(950,3514715),(953,1053922586415644778),(955,9335151511563211858072),(956,1139543212648317098),(957,130307833176253),(958,15637995687),(960,8633913992245169840270),(961,86871619608606),(962,1630361895557636173),(963,132502963200081),(966,1058470170803470504),(967,1026944424662892738),(974,70730204160213284889378951),(975,8634058125027579117706),(976,66499000698567076326113426),(979,1085497267669557417),(980,134702725243050),(981,1414193508939948058),(982,102816149790893),(983,2535581007851665260734022372622370),(985,8412728728487953268930),(989,196820165476422),(990,1139513522478481561),(992,576511335945879578),(993,8634058098081557733406),(994,68725987041368),(995,522470889263661112),(997,1585329197751664657),(999,9298244509316631060680),(1001,68727195009084),(1002,9298244509316631068872),(1003,70370824732686),(1005,1771099121151404851217),(1007,9335133493863080468652),(1008,576529479565672540),(1009,3440768),(1010,11585118278274758623261),(1011,3506304),(1017,68727194976312),(1018,8670987648019868237962),(1049,34714767393885933500583382057903757640672481845282),(1050,12322906976431257542670),(1052,963203791195364248658964037649),(1055,1288061931101593622),(1064,31737402160198258094604322),(1065,62128917176345),(1067,70372502683670),(1078,15637733510),(1079,103366643761299),(1081,1058466322915647686),(1085,1139544861244612796),(1086,35063091961346401560289322),(1087,1288079523287638030),(1089,120410617782426),(1091,70376529526840),(1094,8633918497494601515146),(1096,1053958323832209555),(1098,563012083009585200),(1100,1135006073687965820),(1101,16443400372),(1103,114363102011527),(1104,76472970792326687394119834),(1106,199027308986435),(1107,8634085103188325433382),(1109,3408000),(1110,576519582752784426),(1112,16443138194),(1126,576493191252230170),(1141,70370824765462),(1150,9335079443522806939842),(1176,8855446057364291846193),(1177,24025825315),(1178,1085489020795371696),(1179,113813011112078),(1180,76472970792326687528386754),(1181,576523981403242534),(1182,3383583),(1184,1080987066072694873),(1185,6420237140058287759494),(1187,3449209),(1188,576524531696156754),(1189,8264979067335235330075),(1191,62128916733969),(1192,7785554008),(1193,157232243359769),(1194,10552519497145680912398),(1195,38689205292379182997913622),(1196,576493741612089370),(1197,1288061931101593625),(1198,6510280784),(1199,6510313552),(1200,563012083009732650),(1203,8855148803293056737310),(1204,594245071879327059109264850984),(1205,3481959),(1206,576487143736950822),(1207,70371965788174),(1208,576514084724908058),(1210,15839617219),(1212,24025776169),(1213,106393072869272052497653852),(1214,166029410254862),(1216,3547423),(1217,3514641),(1218,1058448728514674830),(1219,166029477404714),(1220,199018853261347),(1221,8855419025868775497821),(1222,6493907013966452818001),(1223,8855364980475297538140),(1224,8670739917045080899614),(1225,1072128615400135867292757213198),(1226,576510784042164238),(1228,15975362285431414972430),(1230,72846193301955953345216706),(1231,8892375595203142484102),(1233,1288082821822488590),(1234,139104596893867),(1235,1139543212648366288),(1236,1139543212648317130),(1237,103914385932346),(1238,576523978249035802),(1240,3514721),(1241,3449143),(1242,231449747988502),(1243,16443408563),(1244,34156102444244244965580829),(1246,3416379),(1247,1292566082363932698),(1248,981864992377716826),(1249,1134987379708313724),(1250,1008886590141939808),(1251,837749804301860922),(1252,13356005721448725102666),(1253,96768433111086),(1254,9335079445721964413122),(1255,896344759624742161511382515786),(1256,9298244509318241820880),(1257,3481903),(1258,67705712620638843091812430),(1259,8264857495984155508782),(1260,113813010702478),(1261,138554571948088),(1262,878304192523108507),(1263,7584022584),(1264,132505044336841),(1265,14765744323),(1266,12765709902292852490266),(1267,9335079442422489530507),(1268,9298167939323382202428),(1269,1711436585595797564),(1270,157783676993558),(1271,16980418780),(1272,873796744135131270),(1273,2547999),(1274,10552519497145680912406),(1275,38689205310399632647012378),(1276,932332544376094859),(1277,1585335794821431325),(1278,3547439),(1279,871585958027251676400141205601),(1280,262466865186225991416331452422),(1281,3416445),(1282,6936818041063719772284),(1283,202317723697200),(1284,932341891634380959),(1285,14315123807345938333762),(1286,8634058125577939419334),(1287,16980418748),(1288,2170465435547780508135207559380998),(1289,102816283992216),(1290,139100771729562),(1291,986391133402873998),(1292,103366643843242),(1293,842260551895662682),(1294,1058448728581857446),(1295,1612342548104814662),(1296,9335137998013403193519),(1297,932341340804694166),(1298,132503769120943),(1299,2213875032012842385434),(1300,2213875028713502097430),(1301,170426852646934),(1303,3416411),(1304,138549069357086),(1305,1360190453907316778),(1306,114363102470286),(1308,2951834874649078054929),(1309,123155906568222),(1310,62871780463815627174445190),(1311,70375724220472),(1312,510087517066062512721049673750),(1313,196820165247014),(1315,927821796849270862),(1316,1053929181941620766),(1318,1053965465825337440),(1319,1058470171944542378),(1320,1058466322848465038),(1321,1134993975368638494),(1322,13577312604388730871887),(1323,193520556695625),(1325,62128917250127),(1326,132506990280872),(1328,16107962497),(1329,132505715417264),(1330,576510782163099662),(1331,3481969),(1332,1135030266030686301),(1333,8633913992244431536262),(1334,8670996659618042208395),(1336,102815746965650),(1339,225205822710530062),(1340,1630414672786972770),(1341,12416557208),(1343,27808651491857247890653213),(1344,118757322809415),(1345,842269349196808334),(1346,139100838338653),(1347,986395533261389980),(1348,3449203),(1351,990912328639144083),(1352,14020088509751603503133),(1353,986402131606364295),(1354,563013732679901244),(1355,510084495378747827149696221318),(1356,1139543212647989422),(1358,123155973406777),(1359,564566551271195428713596698780),(1360,132502963200105),(1361,1288072926217814033),(1362,76171219020309195453202601),(1363,114363101986951),(1364,1288055334031769617),(1365,3416435),(1366,102816082509963),(1367,1855545175393804336),(1369,114363102478471),(1370,7637740263871517638790),(1371,14497112214),(1372,9335151511563212128460),(1373,4239536166933935209913535662506119),(1374,76472970792326687863947406),(1375,1414234190802993194),(1376,8892389113150192607367),(1377,9298244482926741102748),(1378,130307229155533),(1379,12416508038),(1380,1288061931101593614),(1381,1135039063399309484),(1382,72846488503903778604712080),(1383,32340979549720044529565710),(1385,113813010628743),(1386,196819158614063),(1387,3481963),(1389,12765561280205473407007),(1390,166029477404686),(1392,11811659833),(1393,102816753819802),(1394,1135037413930401964),(1395,129207784136843),(1399,102816283861146),(1400,1288072926217846801),(1401,87421510336535),(1403,227),(1404,2028404384168011861222355525255174),(1405,9298240006267967332527),(1406,13872528067409711112248),(1407,139104060407995),(1408,990912328639144095),(1410,129207784259693),(1411,123153691877472),(1412,1013431425616298014),(1413,96768768565387),(1414,1058448728514699406),(1415,129205167038618),(1416,30226244894692669781499910),(1417,139100771729578),(1418,1288079523287638041),(1419,911200040096166680829572685872),(1420,7464550728467797728603775821422622),(1421,4722848400468722704410),(1422,76171182131347190535807180),(1424,119860794843279),(1425,1085496717980852429),(1426,1396179110363332646),(1427,12617908281),(1428,7158129430352400441490),(1429,277331515939597768003812868140),(1430,4237315833064222388369022851401518292576829506),(1431,1139543212648267957),(1432,139104060408020),(1433,12987516721075648184345),(1434,76473450479738995382894798),(1435,29922832695026112912244742),(1436,4722848418613416312911),(1438,139104060407965),(1439,132506990485703),(1440,1693422187086487608),(1441,132503702012077),(1442,114857251004273410274328636),(1443,132506990485680),(1444,132506722107537),(1445,1085496717980950733),(1446,9335137998014477091017),(1447,8412566580757278351528),(1449,14020088509750865256508),(1451,196828218310694),(1452,995414278193504406),(1453,626470506330017341628304867497),(1454,1504317188130594886),(1455,132502963167313),(1456,76171182131347188388020378),(1457,103366643884202),(1458,132506990543048),(1459,130306826453197),(1461,9335137998015013798062),(1462,102816686669997),(1463,15827788350986566361114),(1464,129207784546474),(1465,1103511116020621519),(1466,711647911263723535),(1467,927828394320977935),(1468,114363102224523),(1469,139104395993293),(1470,1666430276136091730),(1471,76473450488742895968469198),(1472,7600896314770914394139),(1473,8855274911783164182555),(1475,1085496717980688557),(1476,8043618172539943247899),(1477,12322934001327489499150),(1478,163425616307353245215308726278),(1482,1026919682966675591),(1483,8412526042313250930856),(1484,837768498281513018),(1485,96768768688296),(1487,7158183480145401471146),(1488,9298244509318241452204),(1489,986399381686542483),(1490,102816753819818),(1491,101716571013289),(1492,139100771688618),(1495,1139539913509134509),(1496,1139539913509036205),(1497,1135026963334570077),(1498,8264857502583775559738),(1499,132506923172013),(1500,702645111263797276),(1501,981868288160776281),(1502,72846340947976033335263408),(1504,8265123232005697019962),(1505,1139543212648366256),(1507,8634062630277010899082),(1508,96217939001479),(1509,846779546699251858),(1510,138552290484302),(1511,138548129734672),(1512,76473413374560222181712043),(1514,9335151511563211866284),(1515,71032730812578761746538634),(1516,1058470170803527855),(1517,1288055334031802385),(1518,1139542662825058485),(1519,623994626140594960057253593254),(1520,8043483056850581823504),(1521,932325396946477086),(1522,1585329197751697487),(1523,8633913992795529773222),(1524,1053944579802652841),(1525,139100771778736),(1526,4722848418062922276878),(1527,8855419042361449373723),(1528,72846193360509896266252482),(1529,1139544862318485692),(1531,539798683541863223797553971335),(1532,12765628834750780792858),(1533,990912328639144093),(1534,13355929156955920621615),(1535,9298167939323516395550),(1536,626470506071744914045481230512),(1537,1058466322915647630),(1538,16913268865),(1540,711652310518538270),(1541,139100570378413),(1542,96768768655499),(1544,1085466478122352670),(1545,8892344068353730928655),(1546,128104850071694),(1547,58639359327890676726710406),(1548,8634058125027780444298),(1552,1062978719843836079),(1553,76473450407667105881620661),(1554,8634067138824709456076),(1555,8707921672962785788108),(1556,1026922431410020487),(1558,128657693171867),(1560,87421509361679),(1561,1612351895698735142),(1562,71032804604059206437519502),(1564,76169927396920721639481432),(1565,9297861658260877844569),(1566,8744810635517526139046),(1567,130305752514731),(1568,9298244509314483323048),(1569,96768767614991),(1570,16175112368),(1571,576522881690370096),(1572,86867861291024),(1573,711630868967972894),(1574,7600810746377189580938),(1575,1026919682966675598),(1576,13355924648408021327914),(1577,117111814414470),(1578,1085497266461343889),(1579,8043492070650799120522),(1580,72846488553454369823391887),(1581,103366643605651),(1582,1139534415481233517),(1585,1058466323049865370),(1586,1135006073687965813),(1587,124806650757288),(1588,102816686661805),(1589,138554572185712),(1590,1585335794821455960),(1591,102815746990234),(1593,65893947393870761792094364),(1596,139104060145844),(1600,8855148803289835233310),(1601,120410617364555),(1602,66195846802871445708161179),(1603,1008910232930467870),(1604,1396179110363332630),(1607,810742502202212376),(1608,1026919682631098536),(1609,2373311826293802140042169214885894),(1610,10589223795069578067990),(1611,12987070839973862924367),(1612,8265123242997524987979),(1613,139104597409979),(1614,8892141388229699272872),(1616,14161445043),(1618,67707889381477186628796509),(1619,1008905284121591904),(1620,1585329197751697425),(1621,70729023428980979902242951),(1622,711654509138894875),(1624,12765583798203610259485),(1625,70729023428980979902251175),(1626,810742502202146832),(1627,1085495067438088337),(1628,103365905555609),(1629,68727195140188),(1631,12765583798204147130397),(1632,8265069173412978876431),(1633,1085463728873529489),(1634,792729753027199111),(1635,623994626214584608231733461167),(1636,1058470171944280203),(1639,1085497267669303441),(1640,1058466873409659027),(1641,1058466322915647623),(1643,1085487920612253835),(1644,62128917250065),(1645,8744815151213861757070),(1646,1139539912234213546),(1648,14351864145615215845386),(1649,1139540460647653546),(1650,68917073743777711762563266),(1651,30225580726323877744304167),(1652,960671695881713977011655163933),(1653,9335137971074227364009),(1654,206715971575864),(1655,9335137998015013806255),(1656,8892357563211104788655),(1657,132506722099345),(1658,170427658133545),(1659,767614100101202774585883484187),(1660,130304208887976),(1662,122406174417886809864421391),(1663,1139543212648169648),(1665,1085495068646301872),(1666,123623216890462264161968142),(1667,139104060121269),(1668,120409074057373),(1669,139104596238397),(1671,596756016009261034817843495081),(1672,8633923006042299809964),(1673,4178656755611262944001057986052230),(1674,932341891634348167),(1675,1139513522142937256),(1676,6789090952341407989849),(1677,932341341542989959),(1680,1085470876437438617),(1681,72846193360509895662207170),(1682,564566551012904980684949651611),(1683,9335061411529963667552),(1684,9335119933581074186256),(1686,9298140877039728304144),(1687,8855419025868774957083),(1688,70370824765454),(1689,68725986951197),(1690,53332421509149),(1691,932341340804694163),(1694,53332220174353),(1695,810742502202245148),(1696,1080962878159519873),(1697,9298244509318241558704),(1698,932356186828316687),(1700,1053944575104409658),(1701,1612351895698735151),(1702,16980517037),(1703,932341891634372743),(1704,113647882318670430227349560),(1705,1139544862251368629),(1707,7600896314764337471503),(1709,6862891436128740794384),(1711,981883686357368922),(1712,927825092632322126),(1713,1139543212648169641),(1714,1053939631262097546),(1716,1134990677303369817),(1717,837753100084912186),(1718,9298086840441269624910),(1719,93469629595694),(1720,9298239962829606887517),(1721,1058466322848489614),(1723,9298240005716868702286),(1724,76473450479738993033724076),(1725,1139544860841705629),(1726,76171181775491893016797263),(1728,886396503889432470876431417416),(1731,1139513521471742109),(1732,13651725653608265285682),(1733,9335137998015148032176),(1736,1000289707918863523600560095266),(1737,6936818032266620067982),(1739,708177872841365309530366246959),(1740,1657393389933256752),(1742,626470506330030860124707995828),(1743,1837511533753065478),(1744,76170370064718250629636177),(1745,1008892088639234076),(1746,86447051188181290870628378),(1747,10552618597779973734479),(1748,11585118260681968443421),(1749,123157785616442),(1750,8633913992243559088167),(1751,981871590654828571),(1752,9334966834837874622622),(1753,626470506071762928445131686082),(1754,76171182131347190535807123),(1755,842260551895662620),(1756,1139531116342124698),(1757,8892384605701536342214),(1758,76473450479738993235148974),(1760,132502963683437),(1761,856725236946700783730016108570),(1762,13355960682152842616874),(1763,9335151503315867771035),(1764,42041703709566067864962077983834947726),(1765,13893132430),(1766,113813212414094),(1767,1135006073687965825),(1769,123154967044112),(1770,132506520920271),(1771,66195846811884692344004763),(1772,139102986330258),(1773,8264843959346414444571),(1775,8855274910681839951899),(1776,131951060066320),(1777,138553095888986),(1778,1666447868389384299),(1779,96768768434215),(1780,138548129832976),(1781,13960339651),(1782,54408008319311277428695055),(1785,16175112400),(1786,120960977428627),(1787,138550948405306),(1788,131951865372700),(1789,131953878638650),(1790,981868287690530839),(1792,8264852997334478094386),(1793,70376529526809),(1794,65892212823396703455666190),(1795,252222471934263321),(1796,927828394523099279),(1797,576514084792033297),(1799,8855364983772758269967),(1800,1085497267669663952),(1801,11409670183),(1802,8855274878243026100282),(1803,8276094666767776804783863443873858),(1804,1139540462325432500),(1805,1139534415615557660),(1808,129205704024239),(1810,1630361895557537869),(1811,1360145915297792047),(1812,136128400686889749762659555718424179056646),(1813,1612351896101412911),(1814,931007077698989339636171997214),(1816,8855148803294063091727),(1818,1932094823784333338)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577915 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36ac279ca131a21 0xa040da8001043a 0x17f432d869d026e 0x352c2dd8cf2843b) (w 0x131c042878b1ba6 0x154616c820514ee 0x191c325859f1925 0x352c2dc85d90bba)) (q (w 0x4643c587970f72 0x8142cb8551098e 0x3442263c5cd05b2 0x131c6d585519a9a) (w 0x184409b80470502 0x17f410e8a3b0d3a 0x36aa10ec0010cb6 0x2fac10283510cf6))) (q (q (w 0x2d1c2dd82310aca 0xb1434084dd0c6e 0xc5c08d8daa898f 0x17a43bd83851a22) (w 0xb140f68611098e 0x196c02f821d0002 0xa0402381370bfa 0xe1411884dc80bf)) (q (w 0x6dc6e9421d858a 0x131e04b80891476 0x410282d9159e 0x8741b48dab06a2) (w 0x8762fe805f0c22 0x165c14883e30bb1 0x426383e3840a 0x17c023821d0bd2)))) (q (q (q (w 0x11c1f1421d8c22 0x22b2c0010c22 0x21f46d545cd87c6 0x165c348864d1a22) (w 0xa9430881370502 0x17a415f8001008e 0x1a7402f84c70aca 0x175232dc5fd043a)) (q (w 0x1a746a686910d96 0x131c2b285e90cb6 0x87602f85fd043a 0xe14263c1cb0655) (w 0x17f232dc21d0acb 0x17ec41346678cd6 0x17c2fe8cad0786 0x207c190811a8787))) (q (q (w 0x46e2f483c31202 0x34444608d5707c5 0x158c34481cb0236 0xa04333852b0a9a) (w 0x17c21b8137008e 0x6ec2fe860f0bd2 0x46e000865b043a 0x21721e1c5f5104d)) (q (w 0xf0c0ae881f003e 0x1c3c07086ef0396 0x11c5bb828d0e12 0x410e805f086e) (w 0xb2415281bb0bd2 0x1eca0aec21d0236 0x176a1e1c54d13c6 0x22e43fb83f10112))))) (q (q (q (q (w 0x34441e1815d1182 0x46c15282c901da 0x16a42f4860f0c1a 0x17f409b80470502) (w 0x180a08dc21d00be 0x1a543fb80890376 0x4dc1408d4d1a22 0x17f410e805f086e)) (q (w 0x57610e81cd0236 0x255442e8cad1b85 0x1c243878a2f0dde 0x6ec1528b77051a) (w 0x153432f8d07070a 0x16b434881c50a56 0x17c21b80470d2a 0x17f42a8821d039a))) (q (q (w 0x46c0ae8281026e 0x44c0e48c8e8237 0x4fc31d81a1196a 0x6ec28c415d812e) (w 0xdcc69f8b9902ba 0xd441b4837706ea 0x17c2fe80470236 0x224624411b843a)) (q (w 0xf0e2bd809702bb 0x21541028163159d 0xf0c1b4835110ca 0x17c10e85fd0376) (w 0x1bbc00f813a87c7 0x8140e582910e1e 0x6ec1e183e3003f 0x4ee10e805f008e)))) (q (q (q (w 0x8721f1c54d13c5 0x11c02f8097003e 0x9a42f485cc803f 0x7c2fe886510b2) (w 0x46c162813b0376 0x17c1e18047043a 0x2b2200fc21d0376 0x37ec6ef82d90ad6)) (q (w 0x7346f0405f9bf2 0xcec39686ef17b6 0xb6453080471bbe 0x11e00f80011bf6) (w 0x298402381bb0c11 0xa0409b81ed0d0e 0x7c53081c5003e 0xdd41b98d408237))) (q (q (w 0x182427980468277 0x4ec0e581c50376 0x4dc1408a610236 0x7e00f837b003e) (w 0x11e1a982d3066d 0x37da08dc1130fb5 0x46c6f4413782c6 0x46e1bd82a50592)) (q (w 0xc5c09b83630709 0x1bac4d983150626 0x214089811b033e 0x7340dd8de91462) (w 0x54c2a2411b8cc6 0x2fcc43d857f0226 0x7c1c2831705fe 0x22d43aa413786e6)))))) (q (q (q (q (q (w 0x4e4703421d9bf6 0x8745f58ae3062e 0xdcc00f81f7026e 0x182442c8754826f) (w 0x1a84414421d8376 0x4dc40d875505a7 0xdcc0fb801f043a 0x1a2c0938b4c826f)) (q (w 0x15342b189cd07aa 0x2fcc16489750b5a 0x7cc1408601165e 0x4dc1b9801f03ee) (w 0x73416541278236 0x46c09b8281024e 0x49e1648cce8237 0xe1208dc2050235))) (q (q (w 0xcac09d8d4104f2 0x345c6bc41378236 0x87600f828118ce 0x7d415f83751b15) (w 0x46c00f8137043a 0x373c15f8bb6826f 0x7c08d813706f6 0x198c16b8a308237)) (q (w 0x28f44398178826f 0x16dc16683af069e 0x8145618237062a 0x16ec11881c509f2) (w 0x26cc35d84831a06 0x67c09b86eb0c5e 0xa045188113010a 0xb140e68de90cc6)))) (q (q (q (w 0x6ec00f837b0236 0x67c4da86ea826f 0x378430480850226 0x87610281cd0376) (w 0xb146c583691531 0x874169427983e2 0xa0408d813704f2 0x18aa08dc1cb003e)) (q (w 0x1444324413783ea 0x285451781390a36 0x261c1ea825b0e12 0x14ac15282bf058a) (w 0x283c34a8d8b17e6 0x1de411b86010502 0x301453089a907d2 0x36f210ec01f0236))) (q (q (w 0x7c140821d06d2 0x2bdc08d8c0514c2 0xaec3408268803f 0x46e00f803f14c2) (w 0x7c01f8cb31879 0x83c2478726843b 0x96e00f803f0576 0xcbc03b81a50ad1)) (q (w 0x17643cb898104b6 0x4e426189350b2e 0x87450a84e10002 0x36417f8b9b046e) (w 0x184451286810baa 0xfc15d8c451b16 0x46c30785e9003e 0x6940e7427994c2))))) (q (q (q (q (w 0x11443a841a58316 0x316c65084e3133e 0x6945e58a15000e 0x18e40688a25126a) (w 0x69600f803f0576 0x345450a815f039d 0x191c3a882cd016a 0x694349864d0cbe)) (q (w 0x165c2ec87911512 0x8dc114800101a2 0x8c45d382230c72 0x9e40f78ceb140a) (w 0x362c308811b0bd2 0x1a0415d8a25188a 0x19e400f803f14c2 0x2e47048bf68237))) (q (q (w 0x164c0fc8483184a 0x1b0450e889b074e 0x6ec1148c0d0cbe 0x283c57f81c5039a) (w 0x138417f85650446 0x7c01f83850236 0x1dc02f800082bf 0x2e9c30482a1046e)) (q (w 0x6ec2b28ceb0446 0x7c01f81c5070a 0x1a4a02fc15f0236 0x17e1c2805f05fe) (w 0x1a40bc83dd152d 0x2b8c5d285cf04b6 0x7c01f823101ea 0x8c45cb821d05e6)))) (q (q (q (w 0x31146c586390c6e 0x29ec0e281cd0376 0x163c2c683850396 0x17c2a6801f007e) (w 0x58c6fd40f58236 0x2c5437589b30622 0x37e402f854d0afe 0x44c1c28317038a)) (q (w 0x3d430481cb05a6 0x38620afc11b0376 0x2c4c12a8bdd0c2a 0x26cc18882cd02be) (w 0x15fc0898b150dd6 0x3d416986091bf2 0x17c2ad855f0a9a 0xc5c0e581c514f6))) (q (q (w 0x7c01f83850376 0x31742ec405f8236 0x1ba40cc80e10afe 0x15dc4a980fd010e) (w 0xa4c50a849f0272 0xf542cb8237052a 0xe8402185790f52 0x37842bd800115ee)) (q (w 0x44c0e28df90572 0x72c16981bb0c12 0x46c15782b31a82 0x7c01f805f0576) (w 0x18246ef84328087 0x71400082d90376 0x10c6fd81cb05a6 0x7c01f805f0576))))))) (q (q (q (q (q (q (w 0x11dc53040438236 0x2d451d405f8abe 0x36ac5308e05159a 0xddc1a8801f007e) (w 0x3d603b804306d2 0x6ec2ad8b5b0539 0xda41bb835101ea 0xdcc1ba8b9700ee)) (q (w 0x1a344ba805f046a 0x3d6021801f007e 0x3f6600854d14c1 0x1a344ba823501ea) (w 0x3f402140f58086 0x33fc05a829c81fb 0x7c01f8b2100ce 0x10c1b4837706a2))) (q (q (w 0x2b34530411b80ee 0x1a3408d854d080e 0x8dc02f80f50086 0x3f40f885d480bf) (w 0x10c1b983750a9a 0x298460a8bc281eb 0x10c1b983750baa 0x1ba207ec01f007e)) (q (w 0x52427e808700a2 0x37842bf82d30c12 0x33fc14e8df91bf6 0x3f40e581bb0b1e) (w 0xd4411b805f01ea 0x14ac2e8836906ee 0x7c021868d12ea 0x298422983e680a3)))) (q (q (q (w 0x89407a863500ce 0x178c2d28c67044e 0xdd414d829f0bca 0xfc346897506e6) (w 0x381202fc043003e 0x3f46d58a3b00ee 0xda41bb835101ea 0x73411b868d12ea)) (q (w 0x10c02f8051036e 0x2bdc62c849280a3 0x152c3008cff02b2 0x3f45308cff01a2) (w 0x38243d0405f80a2 0x305457b81bb058e 0x2f0c3d381271136 0xddc5bd86a70c02))) (q (q (w 0x1444f78b9706d2 0x17c021837306ea 0x2028c01f007e 0x44c4ad813f192a) (w 0xddc6fc81bb0c12 0x14416983691bf6 0x146021805f0396 0x17e15d82b30275)) (q (w 0x10c00f803f00a2 0x7c02f803e80a3 0x327409d405f8086 0xdcc1ba801f007e) (w 0x43427140678086 0x32ac6d78a29077e 0x163c61e8b7f03f6 0x18e431a848d0b22))))) (q (q (q (q (w 0x7c01f82a91a06 0xda41bb837506a2 0x17c03380510086 0x3d60dd800105b2) (w 0x1824145813f0cfd 0x6ec07a80fd9bf2 0x17c0e5804306ee 0xc8451340f58002)) (q (w 0x7ec0c484a71b5e 0xaa431a8bbd187a 0x3d41c981bb01fa 0x7c40e5800105b2) (w 0xd4400f803f00ce 0x144021836906ee 0xbb457c406780be 0x9c122823d01c6))) (q (q (w 0x229432586470b3e 0x30cc2dc85d91312 0x1ca44b58ad71512 0x1eac5138a290e56) (w 0x7ec2f4821106a2 0x30f4308859705b2 0xda453082a90c6a 0x7c01f805f00a2)) (q (w 0x38e03380430d3a 0x3d64b5866d1865 0x3d43da86650c8d 0x149c32440f58b2e) (w 0x192c1f4850b0936 0xf6c3cb87b90bae 0x165c071813901ea 0x17a4308835105b2)))) (q (q (q (w 0x18d461e81fb0ef6 0x1441b48a610552 0x1a7400f803f00be 0x17e00080670086) (w 0x7ec14589ed033d 0x22dc61e8855010e 0x340c31a81bb0642 0x72c15487f7102e)) (q (w 0xacc6fd8dab039a 0xda4028805f1732 0xfc021837506e6 0x32240004043803e) (w 0x714561831700a3 0x30140e5828b1bee 0x1bac4d9804306f6 0x17e0218c050a3e))) (q (q (w 0x19e02181bb1809 0xc468984670629 0x340c0bd825503f6 0x7b431482a717be) (w 0x28c414586eb1366 0xdec15d81cb00ce 0x17c0e6801f007e 0x2018c043180a)) (q (w 0x16ec37586bb1866 0xaec31682550bfe 0xc402f801f007e 0x1492071c04306f6) (w 0x31441f48de30e4a 0x4dc3148c050bba 0x185c29240f58086 0xfa41f886371bc6)))))) (q (q (q (q (q (w 0x16c451c844b08be 0x3840f680e301ea 0xa2c37687570dd2 0x37a40e580671462) (w 0x1dc2e58c05039a 0x28941a08237182a 0x18b412a85ff0462 0xfc018837b0576)) (q (w 0x19e021805f003e 0x1d74071c0451589 0x7743e787d50c2e 0x18bc6a784830f4e) (w 0x18b4606825500ce 0x17c01885cb044e 0xdec15d8629180a 0x7b400f803f0086))) (q (q (w 0x1dc145819e8063 0x340c0dd84351462 0xaec60281cb0906 0x7c01f804306f6) (w 0xa2c551405f8062 0x7340dd8de91462 0x18bc0188c050396 0x9b2018c04300be)) (q (w 0x1dc043862f0906 0x10c1bd82bb180a 0x159202fc01f007e 0xaec6028dcf04fa) (w 0x7c01f804306f6 0x4fc26b40678062 0x37a402f81c50342 0x10c602828b039a)))) (q (q (q (w 0x3d411b8b9a81eb 0xaec1a883631bee 0xc400f803f06f6 0x1446fb40f58086) (w 0x19c07a8a25062e 0x17c0cf86eb1366 0x301414581cd1bd2 0x7c01f804306f6)) (q (w 0x14412a8c4080a3 0xc5c18981fb0536 0x19c0f980f5144a 0x7c01f837b0576) (w 0x67c37589b30062 0xa2c0e68de900be 0xaec52e8043180a 0x7c01f804306f6))) (q (q (w 0x10c60281cb0062 0x7e0218c050a3e 0x37d2018c0770ded 0x287c16040438d1a) (w 0x2e3437f83b30e6e 0x1aec1f888ad048e 0x1b82028c01f0fc6 0x1eba02fcbc701ee)) (q (w 0x25c6984067863e 0x7c62340f5803e 0x14dc2fb87e081fb 0x1344523411b803e) (w 0x216404b88ca824f 0x380c5428696826f 0x202c09dc01f09e2 0xfbc3f584f10fe6))))) (q (q (q (q (w 0x56600080890ffe 0x4ec5e68d6d0f8d 0x57e6b0881d0642 0x6d40dd815911da) (w 0x5665bb8381035e 0x25c4338853101d 0x7340e38cc102be 0xb241c081b70386)) (q (w 0x7c2c2415982b2 0x66600f867482bf 0x19c20d0c01f0ced 0x7c33941a5803e) (w 0x87600f86268423 0x1a0a112c01f0c45 0x7c2c34229803e 0x91e00f8684846b))) (q (q (w 0x2bf212dc01f0fad 0x7c42b4279803e 0xa7600f895684fb 0xcca154c01f13ed) (w 0x7c44342bf803e 0xb2e00f86f4858f 0x22aa169c01f0fc5 0x7c3f342d7803e)) (q (w 0xcde00f86988667 0x23321bac01f1671 0x7c475437b803e 0xefe00f8bec8743) (w 0x25221e1c01f1275 0x7c4ac43d5803e 0xbc600f82f087bb 0x1bc21f3c01f08fd)))) (q (q (q (w 0x7c4b64435803e 0x119e00f896e88a3 0x25c223fc01f1659 0x7c4bd448d803e) (w 0x134600f8d50893f 0x27fa26bc01f1359 0x7c51f44f3803e 0xde600f837889f3)) (q (w 0x174a27ec01f1481 0x7c222451f803e 0x145e00f8516888b 0x1af2293c01f0f81) (w 0x7c1394537803e 0x156e00f8a6484e7 0x12522afc01f1159 0x7c4534495803e))) (q (q (w 0x159600f8c388ac7 0x263a2b4c01f0e09 0x7c275456b803e 0x15de00f8b1a89d7) (w 0x38022bcc01f1c05 0x7c4ca457b803e 0x161600f8e168aff 0x13ba2c3c01f0c49)) (q (w 0x7c13d44ef803e 0x163600f873884f7 0x1ea2c8c01f1c15 0x7c716407b803e) (w 0x3c600f80f08b5b 0x202094c01f0251 0x7c07d4081803e 0xb0600f82c081f7)))))))) (q (q (q (q (q (q (q (w 0x10521fdc01f07f5 0x7c20d4415803e 0x14ee00f853a8837 0x9ea00fc01f0bd9) (w 0x1e722dbc51712be 0xfc432145cd800a 0x130c49a84e28ba7 0x2e5c5f582ff09c2)) (q (w 0x2f2415d8c451882 0x49401b83650416 0x29a42db420b8016 0x4e41c287df0bab) (w 0x6d4594834102e2 0x2c00383650dca 0x17340db820b0cba 0xd960dd8bc902e2))) (q (q (w 0xd1c2c487770ba9 0x19741b283810526 0x17340db81390416 0x6ec0da8bc902e2) (w 0xe8c256420b8dca 0x1c01c84e30096 0xd9632e85d48097 0xe8e3ff8a4d08d1)) (q (w 0x23b2234c65d0b6d 0x23ec487890d0746 0x1e944a386b28747 0x17a41d1898b043a) (w 0x1934234852b0d2a 0xebc1b2877708f2 0x1974000822b0096 0xcbc1a082a50566)))) (q (q (q (w 0x173410582a30542 0x2f240b881390dca 0x4940db81b50376 0x16240bf404b815e) (w 0xaec1a38af70442 0x12c12a817b0702 0x12e5e480af036e 0x78415d8b1315f5)) (q (w 0x5a40b68b2903be 0x15b2057ce2104aa 0x2f5c31c8df50ea2 0x28240dd81db10da) (w 0xaec66185c90152 0x30845b88afb0b52 0x2bc354859915ee 0x12c12a8e21035e))) (q (q (w 0xe7c27f8ab68153 0x13cc15f8774815f 0x18b405a876713d2 0xd445a78d43182a) (w 0x6ec0d782bb188a 0x5ee05481b5036e 0x124a0bfc1ed1549 0x35a448941db816a)) (q (w 0x5fc571832a8417 0x2a40da817b144a 0x197c103417b8576 0x288c31c8751040f) (w 0x324409181bb0462 0x2b8c5e581b70ece 0x1aa41b48beb04c6 0xaec622817b035e))))) (q (q (q (q (w 0xda45e88a1482f7 0x273a110c17b0d52 0x2b5c2b5890d1932 0x65c60b422b866e) (w 0x12c36280b51446 0x29c4556805e84c7 0x8aa02fc0a90ece 0x2a4131805f14d2)) (q (w 0x6d40d7822102f6 0xcca02fc1bb0002 0x81a0bdc53916de 0x28640ee839f0376) (w 0x68c057420786d2 0x7ac1cd81bb036a 0x4e40bd89c3040e 0x5c40ad8a1b1b6e))) (q (q (w 0x2ad452380a90ee6 0x17c0b4804b02da 0x42cb855e8097 0x9cc000405f846e) (w 0x2be26b80008153 0x23cc0bdc489066d 0x81e1e188c08347 0x8864328a4917f9)) (q (w 0x30ca115c1cb0515 0x352c46042638b7a 0x22ec5e084c8865f 0xe8e30e8d8086cb) (w 0x230c45d8a5b116d 0x11e616c827c88d3 0x8a2244c2d90aed 0x157a249c3510bd2)))) (q (q (q (w 0x150c13044ad846e 0x13fe57b855684c3 0x115a2bbc53112bd 0x31543be8ae50856) (w 0x29c1508487196e 0x16de04484668b13 0x191a2e4c13909ad 0x2142334307860e)) (q (w 0x17566ed88fa8b9b 0x25e41e183b31421 0x17662cb820518a2 0x257c533852b09dd) (w 0xaec6c545db866e 0x179611b817a8bbb 0xb822f6cc15001d 0x14ac24f42f585ea))) (q (q (w 0x17ee54482d28beb 0xdf22fec54d13dd 0x17dc67689510646 0xc8e46a88850b36) (w 0x23c415d85b7007d 0x12446ea82a51006 0xc8c48d8b65188a 0x1f4c13882d3128e)) (q (w 0xe940008cbb18ca 0x7d40f888990b52 0x33b2138c52b03ee 0x319416989470802) (w 0xc8e0fa81f103ee 0x22fc1bec04b007d 0x111c20a89871bda 0x178c61383e9046e)))))) (q (q (q (q (q (w 0x16a41d485a50f1a 0x7c40fa800111e2 0x1d5c16589fd03ee 0xdf46f64401866e) (w 0x22fc47f88350bb2 0x3a416882d9184a 0x165c1ea86470936 0x3843ab8401122e)) (q (w 0xb5c19b86bb1512 0x23c40008c6505a6 0x12446ea845f054a 0xc8c48d8633188a) (w 0x7d40f881f704e2 0x16a42d3859b0752 0x345c45f427191aa 0x28bc5fc81490647))) (q (q (w 0x7d40f881f705ae 0x27bc29583a51c36 0x245c13885fd11fe 0xebc2c78a0c8803) (w 0x27bc1d485970f76 0x375448d82d30d76 0x17f448b840111e2 0x29fc19143a984e2)) (q (w 0x1e342f183e9046e 0x7c42d281f70752 0xd441d28e1b03ea 0x14ac2d485ab0d22) (w 0x9c42fe88ff13de 0x6dc65a42718002 0x218c6f9891b1952 0x257c3ba813f08be)))) (q (q (q (w 0x7c40fb82bf09ae 0xd44138890b03ea 0xddc42289ef0a56 0x42d485ab0d22) (w 0x7dc0f88d17117e 0x17ac0bd432383ea 0x1a7c1758066874b 0x16042738ced13d6)) (q (w 0xb5c4a889471406 0x23544428c6505a6 0x7d40f883231132 0x37cc48d846f03ee) (w 0x4138890b08be 0x13c40df882480cf 0x242c699895d108a 0x19c191889904e2))) (q (q (w 0x19e0fb81f103ea 0x119a0f8c757066d 0xaac2e641f5854a 0x9c627d828a83ef) (w 0xc8e4ee854f13c5 0xea64328aa91009 0x10063ff8d2d0469 0xe4c25386bf08b5)) (q (w 0xaac713449180ce 0x24343ff88bb121e 0x153e165895f13fa 0x1dcc2c7c2050785) (w 0x2c8c033821a8b37 0x169610284508437 0x27321d6c0670759 0x19c27b45a780ce))))) (q (q (q (q (w 0x15f6033857c89ef 0x2af22d4c06711f9 0x19c4f345ab80ce 0x136603384d88b6f) (w 0x1a2a2e6c0670f1d 0x19c00945d980ce 0x2603380088027 0x24e21e9c06707a5)) (q (w 0x19c45045f780ce 0x17fe0338b948bfb 0x832301c06717e1 0x19c282420d80ce) (w 0xd1603383448a0b 0x2d3a304c067189d 0x19c692460d80ce 0x18460338c908c1f))) (q (q (w 0x30022a9c0670aa5 0x19c1f9461d80ce 0x188e033899c87e7 0x4820c1c0670305) (w 0x19c083412180ce 0x18960338724820f 0x3a099c0670265 0x19c54f400f80ce)) (q (w 0x11ee033847a8c4f 0x343a314c06714d9 0x19c6e4462b80ce 0x18ce0338db28c5f) (w 0x15ba31dc0671851 0x19c678456f80ce 0x19260338c348c87 0x339232dc0671b39)))) (q (q (q (w 0x19c2c1465f80ce 0x11c603384708b07 0x362a039c06700e5 0x19c2ee466380ce) (w 0x19960338d228bbb 0x1692033c0670bd9 0xa9415d803f0482 0x33a22f6c8bb121a)) (q (w 0x50c178830906a6 0x80c24482d9028e 0x81401f414383fa 0x2c9457082f083fb) (w 0x24340fe800105b2 0x7f616989b3007e 0x30340328af30b15 0x2101c25f1616))) (q (q (w 0x80c14d81fb164a 0x7fe0ff82d31366 0x17b445d81fd062e 0xd441ed80008407) (w 0x80c1c282cb153a 0x7f645d85ed03fa 0x1e020ffc1ff1175 0xb4c57989b3026a)) (q (w 0x12c45d82d904fa 0x32a09ac0b50002 0x79403786b500fa 0x2c9408885ef042a) (w 0x401d8c89043a 0x260c4d987a305ca 0xb4c15f80fd194e 0xa9415982af0666))))))) (q (q (q (q (q (q (w 0x7f40ff890f0cba 0x4d4476804b1176 0x6dc42088210ffe 0x234444081af036a) (w 0xee54e890d1212 0x193c2b1830b0421 0x251c03b819f0002 0xb4c2dd8c150dde)) (q (w 0x244c6a18c410666 0x12e15d803b10be 0x22ec420813f015d 0x1f61a88beb06ee) (w 0x350c02582750c59 0xaec01d885f00fa 0x35ec47d404b944a 0x151409f81531082))) (q (q (w 0x20840898be703f6 0x2fa46538d2105fe 0xaec01d885f1176 0x3534025837f062e) (w 0x2e6c13b8c4080fb 0xaec5f4807d14ba 0x5fc620407d8096 0x32e2f485e4815f)) (q (w 0x2bc0008269173e 0x12c1bf807d0f5a 0x12e48688d30576 0xb4c4a381bd19d9) (w 0x12c48787df1226 0xe0c3d6837f062e 0x244c5838a9480fb 0x243c1c28beb06a2)))) (q (q (q (w 0x4d603e890d0096 0xafc3d184cf140d 0xc1c67641bd921e 0x43268a4d04c6) (w 0x1aec54481bd17aa 0xa941c082d3128e 0x243c03e8c69026a 0x33203ec90d0096)) (q (w 0x33647687ff010e 0xc64358859705a9 0x20e40008c89063a 0x6fc0e188210ffe) (w 0x2344440883f1082 0xccc37788bb1212 0xb5c07082d31366 0x3ba09ac90d121e))) (q (q (w 0x11c26b8a4d06ae 0x445d89091102 0x4fc56480790d6a 0x6fc0e388410ffe) (w 0x46408b81131042 0x1bbc35d86c3026a 0x220419982d30596 0x1f442f88bb11a2)) (q (w 0x4c201dc03b0096 0x12e20f812f1c52 0x294c16685fb0c8d 0x2bec00083470b2a) (w 0x21ac44a88651322 0x21541b188670502 0x1f415f841a80fb 0x219c4b385190fde))))) (q (q (q (q (w 0xaec15982b9055e 0x1f642f8855054a 0x17ec1c5838d0d9d 0xf7a09ac00101df) (w 0x22cc12a8c21006a 0x110a09acaf7026a 0x18c416788c903e2 0x2bdc1c483871842)) (q (w 0x3bc45941bd88be 0x3be0008135037a 0x16e409ac96b066d 0x3bc0dec89d040a) (w 0x18d2077c38d070e 0x175c2dd85e90576 0xcdc35d8ad70b66 0xe341c4838705a6))) (q (q (w 0xe1c0de80ef11b6 0x4d43dd40ef871a 0x3bc46f838d070e 0x6f62b68c2481df) (w 0x7c604681510339 0x208442f81130741 0x16cc540864a83ff 0x101c17e8cd28407)) (q (w 0x136c2d54215963a 0x5da10ec40708ba 0x83a0bbc5250eba 0x17da13ac985161a) (w 0x3a167c3ad094e 0x9545868a830b32 0xbc6243889e85ab 0x132217ecb33101d)))) (q (q (q (w 0x7b412742ff89e2 0xc1e4df819a849f 0x1f142648da11259 0xc6615f87750a1a) (w 0x3bc297852d0cad 0x3d402c8ce0863b 0x84c188437f81de 0x9ac5c686fd0232)) (q (w 0x1904285855f0bae 0x26cc16b80e10b2e 0x5340a882d30d76 0xf140d2438381de) (w 0x2cba0d2c5c30b66 0x9643bc4387966a 0xe2e1818b308713 0x118c0f88ce1079d))) (q (q (w 0xccc4ae84c90dde 0xf14160438d81de 0xf6e0778581079e 0x18e21c3c3870cb5) (w 0x165c25643df856e 0x66a256c00110de 0x141a2b1c31113e6 0x61603b8e0f030a)) (q (w 0x1ac4100831f1649 0x2b2408c80550612 0x26cc1ab83530742 0xb4c1ee82730dde) (w 0x223c06b82d90666 0x5ac43381391232 0x58442481731186 0x24b206bc00101de)))))) (q (q (q (q (q (w 0x197411a416b9b72 0xe146d382b9121e 0x35c47a85230a56 0xafc19987750dde) (w 0xe140ac81f486a7 0xb841798353007e 0x36220fac0f705ea 0x175c2f482f50d22)) (q (w 0x2b5c555852907d2 0xb3419b82d70b2e 0x7d463189250002 0x1f4a0fac0f701ae) (w 0xfa425642f586a2 0x24b417a8353924a 0x14ac44181f91936 0x318c0fa8529151e))) (q (q (w 0xbd600080f701ae 0xc0e35483031935 0xfc11b81850889 0x2c3c1818afb0c32) (w 0x2f1c294800715ee 0x35c07b800d05ea 0xfec0b5418583ea 0x246444788671706)) (q (w 0xc520b5c0ef1186 0x21240a1818d1862 0xb64244816b035e 0xcdc16989d31366) (w 0x448c888f007e 0x35c2558c63124a 0x34da0b5c0ef1186 0xb820c6c16b01ae)))) (q (q (q (w 0x20fac1f505f2 0x20a408988c308f2 0x12ac0fa80f90206 0xc840c6886701ae) (w 0x35c07c81031052 0x20a2170c1f50956 0x11e40df83038642 0x230c00082e1021a)) (q (w 0x8dc0188ac885c3 0xb64199837b0dde 0xb845c188491186 0x4003818d10ce) (w 0x19841a9403182d6 0x14a45478c6305ea 0x5ae01880d70956 0x2a3c1a8852b0fa5))) (q (q (w 0x285449680010956 0xc406b816b0692 0x37d426589b68063 0x35c1a4816b830a) (w 0xd3c11b8536830b 0x63601888f501ae 0x63c05d81b30215 0x3e450b8301099a)) (q (w 0x48c580800d000e 0x35c0188185031a 0x4145e340f98502 0xc400680f9007e) (w 0x3e60b584ab01ae 0x165c492410b83ea 0x44c190827c82d7 0x61616c88671052))))) (q (q (q (q (w 0x2e0c57881c7100d 0x1bbc0c2811d0206 0xc447a80d70666 0x219c00080f91186) (w 0x6d4081c4ab0216 0x12ac078410b8606 0x369c03b890f0cba 0x35c0858c8915e6)) (q (w 0x1bbc461803111ea 0x3e416989b30666 0x40a06bc1030002 0x57a06bc0d7036e) (w 0x250426440f19316 0x6bc0dd890f1316 0xe82081c1b501ae 0x40c43381c51a5e))) (q (q (w 0x40c433822b01ae 0xba41e5831c81af 0x6640d0815f18da 0x1bac49e89470eea) (w 0x42e0cd829d0ac6 0x1d7c0f8807908e9 0x14b41e7873719c2 0x3bc508411d81de)) (q (w 0x63607786ae830b 0x1ad2001c0ef0005 0x3bc35b418f81de 0x7d607784388333) (w 0xe62170c0ef0a8d 0x3bc50542f581de 0xc0e07787428603 0x1aaa184c0ef0611)))) (q (q (q (w 0x3bc3d7431d81de 0xe66077843e86a7 0x2e321fdc0ef0a41 0x3bc037443981de) (w 0x10fe077885080df 0x3fa23ac0ef1065 0x3bc59540ff81de 0x12b6077873a88f3)) (q (w 0x15c2027c0ef009d 0x3bc1f344cd81de 0x14860778cfc87cf 0x339a296c0ef19c1) (w 0x3bc29e453781de 0x55e07781568a7b 0xc1223fc0ef08fd 0x3bc38b430581de))) (q (q (w 0x13a607784e88a8f 0x341225ec0ef0979 0x3bc04c457181de 0x161607785848133) (w 0x1ea2c5c0ef0b19 0x3bc07d407b81de 0x146077805081f7 0x50a1e7c0ef079d)) (q (w 0x3bc025414381de 0x3be05687408097 0x18ca2c6c1911711 0x32ac5f343e387c6) (w 0x16ce33c8b448b57 0x15422e1cbb10c09 0xda45e8455186d2 0x17b630d8b168bcb))))))))) (q (q (q (q (q (q (q (q (w 0x225227ec19109f9 0x18a453545fb88be 0x140cb8af707a6 0x1605684090022) (w 0x2b6008840907a5 0x1be4312820d0ec1 0x153a302c4090022 0x188c22a845f14e2)) (q (w 0x129c032809b001a 0x14ac0088af70c52 0x2b430284090a4a 0x14a426d8005007e) (w 0x5fc561409b8812 0x1a420486f2815b 0x34cc43540698136 0x20120bfc85f105e))) (q (q (w 0x1bbc0bf8bdb0b1e 0x425385f70666 0x11641d7845f0a0a 0x335c22e863f126e) (w 0x59409c84090022 0x1a404d816f00c6 0x1fda204c005007e 0x1bbc5ed88050912)) (q (w 0xf0a2a7c03f0666 0x8140cc85bf1b3e 0x12244618871065e 0x36a42db89288b1f) (w 0x163c460884705b2 0x1aec0ce8021022e 0xb4c1d086ef0d86 0x10dc00083330596)))) (q (q (q (w 0x18c0b28139009a 0x1a42048005007e 0x2031c09b02ea 0x18c43288550912) (w 0x4e4002803f00d2 0x1604d816f02ea 0x7840028cd107b1 0xc02031c75d000a)) (q (w 0x9e416d80698612 0x9ac21c409b8622 0xfc462885d702cb 0x4d609a8c3282df) (w 0x12f20bac54d165d 0x14341e6801b0a5e 0x26c4098812f02be 0x158c02987210db6))) (q (q (w 0x9e608984810622 0x143400d81510095 0x4c40cd89a302be 0x44c36d86ef1362) (w 0x14bc32082a88037 0xc2417a82dd02a2 0x40436886d30e2a 0xf4400e80dd097e)) (q (w 0x3761748131025e 0x14bc1e5809b0a8d 0x57c28681510046 0x24f43bf819b1346) (w 0xba406e86d70dba 0x1c8435981a10626 0x44c13c801b0f92 0xc8440e401b89e2))))) (q (q (q (q (w 0x37618486b08137 0x406669840700c5 0x4a2154c65111c1 0x3ec0bd412988ca) (w 0x4dc0db812685bb 0xba601f8445007e 0x111417ac07708b9 0xfc1c7823705d2)) (q (w 0x125a174c1dd0722 0x1cf41e6c19d0272 0x1b141e8c3330dde 0xf660ee82e91196) (w 0x142c284864f0a3d 0x1dcc0ce85970abe 0x27042bf88b51c42 0xccc16b86ef07b2))) (q (q (w 0x1b1439e82371386 0xba40ee88cb0002 0xd242858b7c87b3 0x165c09c83710abe) (w 0x21fc3b9819d0e8a 0x22d43778a891c42 0x27042bf833305a6 0x4362873d046e)) (q (w 0xf640ee82e91196 0x77446586c507a2 0xe3c46582f505d2 0x9ca1b8c1dd0722) (w 0x9544e383d182a6 0xcdc56b8dc511ba 0xdc417481dd046e 0x2ada1ecc0011382)))) (q (q (q (w 0x1ec38e440989ca 0xc5410481ab0332 0x1d140d889c515e6 0x4e402981550292) (w 0x9544e3827305b2 0x2b5c4d98dc511ba 0x2164000833705a6 0x1cd40e8823707b2)) (q (w 0xba44e0807706e2 0x70c0de415583ba 0xa84107822317d6 0xe4c71082b9039a) (w 0x1fe403b839d073e 0x10dc0aa873d010e 0x6ae0ee82e906e2 0xe84264810d0811))) (q (q (w 0x125c4f181390a56 0x6c60ee81550e7a 0x234c0dec323092d 0x7740aa81ab0362) (w 0x125c09c80a88357 0x2a62b089c7046e 0x5541c883930356 0xe4c054415583ba)) (q (w 0x2a1a054c1dd0722 0x6720d5c9e30ab2 0x1bbc1e641b18272 0x2a439e81550666) (w 0xfc402f40a983ba 0x774710877306e2 0x17e05489c105d2 0x1d120aac3d10e79)))))) (q (q (q (q (q (w 0x5541398149035e 0x270402f89c70002 0x191a02fc2370152 0x13b403441558b5e) (w 0x8d420b8057093a 0x67456d8cbf02be 0x14cc377876d1362 0xc5c0fd830e80d3)) (q (w 0xd4411b83850536 0x1c8439687ab0676 0xfdc0cc41d185b2 0x144401084a10606) (w 0x156c1d08527091a 0x88e199876d0282 0x1184223841912bd 0xfaa191c3330eb2))) (q (q (w 0x112a19dc19d0126 0xcea1cfc0930766 0x4761d0819d023a 0x941e28309079d) (w 0x5342848443088e 0x119408e433b83e2 0x1db4377846108c6 0x193c2bc411d8666)) (q (w 0x12ac0b08c62879b 0xf46391831482c3 0x191c18485a30d61 0x75416c8239047e) (w 0xfae1e688c687b3 0x9f21eccb3707b1 0x14e408f43f787de 0x14840f244098fa6)))) (q (q (q (w 0x8141e882ca882f 0x106618e874687a3 0x47e426811f1091 0xc4a1aec35d0fa5) (w 0x26641654443821a 0x219a223c90d1176 0x36bc26b44bd8b5a 0xa6614c803e897f)) (q (w 0x9ca284c0a7007d 0x119c01f451f8272 0xaf401f452180ee 0x1ac28e8412857b) (w 0xdbe1b7803e8a4f 0x1ac43818cf50491 0x1541ab852d031e 0x45c13984d7008e))) (q (q (w 0x15cc564813f0232 0xc7c108404785b2 0x139c23f80c50732 0x34cc548854309da) (w 0x2454445864f0c26 0xd7415f87d10f7e 0x6fc42340c58a86 0xe12062c929018a)) (q (w 0x9dc3de80d30266 0xd5e1b48c791432 0x106c01f82bb1249 0x71c1528805083a) (w 0xda41ab8327070a 0x6fc42380471182 0x6d443289151116 0x1b0c391898113fa))))) (q (q (q (q (w 0x406282bf0596 0x1dc6d68314808f 0x316165825b0e46 0xd5e02384f1104d) (w 0xae44928cd91009 0x2d7c27c435d8576 0x277c492839992ba 0x11c413832106ba)) (q (w 0xb64085435786ae 0x44c00d827902a6 0x245444581af10ca 0x11c41384f10642) (w 0x19f4170401b908e 0x57c25d83cb083e 0x251c3ba86b30342 0x14dc375893d060e))) (q (q (w 0xa742b185450336 0x42e08984f10642 0x14340af801d0095 0x26cc3ba81310626) (w 0xc84375893d0db2 0x70c1d4401d89e2 0x222c085814f003a 0x211c1ab803f122a)) (q (w 0x209c43281130036 0x36c0ab401d808e 0x14c04886db0dde 0x10cc18884810e42) (w 0x744608d09059a 0xfc44588650226 0x209c278832106ae 0x6c4808847008e)))) (q (q (q (w 0xce200dc847035e 0x23041a88147047e 0x26f40cc84e10276 0x1934295853d1252) (w 0x132430982d70796 0x222c4ae857909f2 0xc841ab803f122a 0x44408a801b09e2)) (q (w 0x209a00ec047104e 0x1eaa025c04705fe 0x26f4097817d0302 0x3224390871b0db6) (w 0x23041b4813a81b7 0x12c2a1892901b6 0x13c400d801d0002 0x6e02388270642))) (q (q (w 0xf0a00ec14d0741 0x157a023c023004a 0xfa025c05900b6 0x2c3401f40db849a) (w 0x4be2ac88408217 0x93a098c2d5007d 0x2f6401f4147855e 0x5f64a588fa829b)) (q (w 0x179a0c0c2a50731 0x68600a839100be 0x2572126c2b10f59 0x74c148424f88de) (w 0xbb411441d383aa 0xa7614f803e84f3 0xabe4af843b0a21 0x3ba158c52d0d61))))))) (q (q (q (q (q (q (w 0x14fc11a40ef8166 0x13142fe42d588c2 0x198c2a583ad00e6 0x63c38140738aaa) (w 0x2dcc6e342498492 0x153432f852502ee 0xc1e0028407037a 0x22ec461846512bd)) (q (w 0x168452a4311916e 0x139c2c243398b3e 0xd5e16a8a570606 0x23ea1aec119033d) (w 0x21c2ba427b84f6 0xb3e4f082ce8753 0x1e8c27384ed03e9 0xafc1888a5b0797))) (q (q (w 0x230c45b8465117a 0x295c27381f48623 0xce42328a5b17ca 0x3bc56987408837) (w 0xc620380050062 0x1f1427384ed08fd 0xafc3e885310aee 0x58405189c6883b)) (q (w 0xf8c61240a3800a 0xfa0b0c5550a9a 0xcec5f243e38542 0x141422d443388ca) (w 0x17e46dc884088ff 0x4be2a6812e8903 0xccc3b68533055d 0x11ec51a83ac855f)))) (q (q (q (w 0x269c1eb8b6488f7 0x169c32f44bb8c02 0x138622f8100898b 0x120c1dc87cf0c7d) (w 0x296c1e5895e89e3 0x107c0fa43cb857e 0x246408e41f5872e 0x140c5f788f5111e)) (q (w 0xe5e70a88b6823b 0xc22049c09306b9 0xf6c1d9808103e2 0xb044af83f10dde) (w 0xe5c460833312ba 0x7c645e8871116e 0x1a3a160c5570a49 0x193424d8ab916ce))) (q (q (w 0x225a1aec6470c96 0x7540ec888b12c2 0x107e0e284fc83b3 0x204227cc03b007d) (w 0x203227ec831037e 0x20b44118811009e 0xc840ca86b2809f 0x37f440f89070c9e)) (q (w 0x140e0df858c832b 0x2432297c64d0ad1 0x156459e401b8036 0x12241028cf68a63) (w 0x6c29bc24105b2 0xb2c4fe82d31366 0x128a29fc03f0002 0x15163258647096a))))) (q (q (q (q (w 0xfec3b285638b2e 0xb4c54481190ae7 0x76416c814b02a6 0x17bc11e817a8aff) (w 0x63c2cb864704fe 0x96c64483150046 0x2a244d981d90afe 0xb640a5814f05a6)) (q (w 0xb4c54482d91b12 0x158a011c01b0002 0x75412280030ec6 0x140400082d904e6) (w 0x1ac213fc2d31512 0x14b42d182ef12f2 0x165c13382450c8e 0x1aec26b82d904e6))) (q (q (w 0x41d082d31512 0x4720ecc01b03b2 0xfa4000845f08b2 0x24b448189e50aee) (w 0x46403b827f03b2 0x8c1d0819d022e 0x1bbc29f803b0036 0xe8a011c3330eda)) (q (w 0x175c4af8be50842 0x148c1e083e90a56 0x168c25a85fd0a52 0x165c32586470936) (w 0x1aec15f877505b2 0xb5c07082d31512 0x4e40c881ab0002 0x302c0df832a823b)))) (q (q (q (w 0x10ac30a81f303da 0x2e0c2ac85310a4a 0x47609c8191023a 0x13bc326831719d9) (w 0x11cc654852b0d26 0x16341bb81c30ffa 0x1dd40a9811d17de 0x47615f87bf0f46)) (q (w 0x1d8c1b080690a89 0xc2d182ef0e62 0x75412286470a5a 0xb64139859704ce) (w 0xccc1698a8909ae 0x41d08119022e 0x6c0118679023a 0x14ba011c53f0076))) (q (q (w 0x82a034c6930936 0x14ac4ae84150cfa 0x6fc0e1856b0cba 0x1b0c16c8237066a) (w 0x186409f811f0596 0x4e41608407028e 0x65208ec02315ee 0x54c08e858d037e)) (q (w 0x7d44af411d8002 0x12e4180819588d6 0x16741858ced13be 0x1d941da85451486) (w 0x24cc29683fb0e96 0x54c08c85bd0836 0x1dd433c814b029e 0x1aec15f87bf0f46)))))) (q (q (q (q (q (w 0x6ae16c82d31512 0x182432e83730bb5 0x7ec32482a10572 0x322418a8077062e) (w 0x26cc2e881ab04b6 0xb6409c849705a6 0x34a41f483a88357 0x14c447a81c30a4a)) (q (w 0x6ac5c180310ab2 0x6441d583ad0782 0x125c19987590ba2 0x2bdc08e84050272) (w 0xca46fe40318046 0xc5c17d8c891abe 0x11cc65485db0a56 0x16341bb81c30ffa))) (q (q (w 0x54c0a3803117de 0xb4c4d982bf0eea 0xc60008023023a 0xfa420381c30199) (w 0x210448781390582 0xddc03440cd827e 0xb64066812f0902 0x4fc420813915ee)) (q (w 0x5f400083330eb2 0x922018c0230062 0x45c0ea805504ce 0x67401084d704e6) (w 0xccc1d080698dde 0xc401182810ba2 0x81418a40318002 0x85c18d8b36819b)))) (q (q (q (w 0x11142338b250472 0xfec3b28545040a 0x53c0a5819303a6 0x140416589fd1512) (w 0x26cc16c80cd0232 0x476018803f05a6 0xbac097ccf50d61 0x22c11c852d164a)) (q (w 0x9cc43c88ef040a 0x47407a819d09ae 0xfc0118471019a 0xb4c4d983330dde) (w 0x8e16c8af70062 0xc543fe81c71bf9 0x54c5f7820503ee 0xb6416989b3007e))) (q (q (w 0xbac67a83d8823b 0x22c11c8289164a 0x135c13981170232 0x8c08e83a1033a) (w 0xccc377803f05b2 0xc41698a891366 0x13b412740238002 0x44c27e85728063)) (q (w 0x54c09f82d90232 0x379c18a411d8296 0x26cc544811d018a 0x6c16c82bb05a6) (w 0x8dc1bd411d8046 0x1bbc0ce8077053e 0xaec16c811d03a2 0x37f208ec0010046))))) (q (q (q (q (w 0x2a840bd41ab8a06 0x121c053826c83b3 0xb4c4d9853683eb 0x4122c2cb13fa) (w 0x47600d811d007e 0x30fc31d85f50a49 0x7ec150829b0172 0xa6a124c317164a)) (q (w 0xcd411b829f189a 0x2b341248a2506a2 0x332424b80730afa 0x6ac16c82bb1696) (w 0x4740a380230322 0xafc3ba81530272 0xb2c36182d31366 0x310c18a414795ee))) (q (q (w 0x6ae16989b304b6 0xb640e181c7009d 0xe1c24b8072809f 0x44c0a381f5009e) (w 0x47457b82d90356 0x409c80230576 0x101c167857c809f 0x7420a3cb4b092e)) (q (w 0x4742e8867f00d2 0x1a601182bb0502 0x1322027c001009e 0x15a425184b10966) (w 0x8e410b81e505da 0x8142228467164a 0x63c3b285450b3a 0x4640c981d307f6)))) (q (q (q (w 0x52c0a7815305b2 0x27f41698a891366 0x33401f411d8596 0xfc16989b3023a) (w 0x200409740cd85b2 0xc5c17583850592 0x6742968289164a 0x8fc11c835117b6)) (q (w 0x135c37789b303aa 0xb6419982d304e6 0x13c0668023007e 0x402780cd0742) (w 0xec122803e809f 0x44c0d540cd8036 0x47615d81bf1042 0x178c35885e904f1))) (q (q (w 0xcc411c8b25042e 0x1f444d98467046e 0xb4c660852d07ce 0xf441028913057e) (w 0x47401f8b6b08e2 0x4fc0a7817d1082 0x2bdc44089090322 0x8c02780cd05b2)) (q (w 0x2102034c069023b 0xf740ff835b037e 0x4740348b6b1226 0x64457b82d9019a) (w 0x8e000804f0046 0x55c22483c50a79 0x7c41cb846917ca 0x1dd445d88bd116e)))))))) (q (q (q (q (q (q (w 0x230c1998759057e 0x45c08c81990326 0x21c44608d490096 0x30cc1e383b4809f) (w 0x157a034c8c1040e 0xe0c28581e30872 0xc34323864b0a8a 0x1d1c027843700d2)) (q (w 0x45c001831d0ec6 0x1aec43888bd0232 0x352402582d31512 0xb6c0b240039182) (w 0xfa4325855f0bae 0x14ac29185250936 0x22dc0f88be51172 0x2a2415f87751176))) (q (q (w 0x230c16b80e105a6 0x230412d80471a92 0xf1c29e404f8046 0x55c1038c331952) (w 0xb6c0fd80990332 0x140400280c5043e 0xafc3ba8871117a 0x12c14082d30d76)) (q (w 0x96c02380771a92 0xf3a034c4371182 0xc243e58ca909da 0x1a445c801d0132) (w 0x96c023804f086e 0x22f46a4804b0006 0x1dd446088bb10e2 0xa0401188c3057e)))) (q (q (q (w 0x2302001c0010272 0x63c6c8404f84c6 0x8dc02682e502f6 0xa84151821f0c12) (w 0x22f402781fb0402 0xb4c35d88c110e2 0xe8408b81191186 0x1bbc001819d00ee)) (q (w 0xe00080230666 0x46408b84190769 0xb6c1688184809b 0x26cc12d83150122) (w 0x1aec027406985a6 0xfc000820505a6 0xe01188c30006 0x33cc02681510a9d))) (q (q (w 0x20d2027c871086e 0x355c1c6858b0b02 0x22f40c8804f116e 0x1d6446088bb10e2) (w 0x16ec14080030666 0xcbc1028207078e 0x8c00082d30d76 0x134025854e809f)) (q (w 0x2304438843719e6 0xf1c2dd82811a92 0x1aec1978205040e 0x14f42c840cd85a6) (w 0x55c0cc8713055a 0x12c11d837f0432 0x355c07a844508ce 0xf1c02780cd116e))))) (q (q (q (q (w 0x644102832f040e 0x230445d8871117a 0xc30d82d30d76 0x45c08c80011a92) (w 0x34cc463404f8046 0x100c5f3845f1a9a 0x14f402e8198819b 0x17a44af817b0bae)) (q (w 0x16ec31c863508be 0x7ec1038c33078e 0xaec0df8837019a 0x45c40b804f007e) (w 0x21c445e81190226 0xb4c35d88c11176 0x352400182d701c2 0x1fda027c0230002))) (q (q (w 0x355c04285bb19e6 0x30ca066c191065e 0xa7c0fd823703b2 0x33401f82bb0542) (w 0x4027825b00ee 0x8c16986bb1182 0x63c12540038006 0x1114233805904ca)) (q (w 0x13e08b81190326 0x12bc24680310601 0x14b4238847b1172 0x1dc0458d570d8e) (w 0x7dc3fb804f033a 0x22f445a81910502 0xc2e888bb10e2 0xccc37788c315ee)))) (q (q (q (w 0x13452140598046 0x33616986bb0062 0x28e45c80a3106d 0x10dc0668151027a) (w 0x8c46188bb10e2 0x4760018059007e 0x12dc02d81990999 0x2f945c583230866)) (q (w 0x64c08e88b708d2 0x174445d8871117a 0xafc3ba88c30006 0x46419987590dde) (w 0x1fda08ec023022e 0x33403c812f838e 0x230c45d8871086e 0x4740ce8113102e))) (q (q (w 0x33601183330dde 0x52e0cc83570621 0x67406688b7011a 0x22ec43888bd023a) (w 0xafc3ba80030ba2 0x45c08c83330dde 0x1e8c0ca40cd8046 0x544051411d857e)) (q (w 0x1fda051c87101fe 0x1e407fc2a10572 0x14b4051819d00ee 0x193c08e83010606) (w 0x134401889df0972 0x174445d8871117a 0xafc3df88c30002 0xfc08c83330dde)))))) (w 0xc2c0fd800300b2 0x3cc023019a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,114),(1,128657894359071),(2,14698537099),(4,98967590600839),(7,810744151738220686),(9,98967590600851),(11,107212048482320),(13,15705309290),(14,50029859618835),(15,6862891436129814568982),(17,123157785042975),(22,534853572365972554773314044048),(23,1058448728514551943),(24,7584096329),(26,1085497817961980074),(29,128657894269024),(30,262473514573395310948597170186),(31,1425454),(33,9335119974817928274067),(34,8892384605702140330191),(35,63229099368455),(36,128103306305670),(37,58830448975883),(38,23576710133406150403743754),(39,32038674253788099702382615),(40,1193225997353045569094503711557484119368810506),(44,8855446063954851520535),(47,94018043199622),(48,586846450401634976841080094856),(49,8670960626971927199878),(51,1049437680969285774),(52,2332742053813228848118197135859734),(55,2028369718219765427300904573444102),(56,1666395641519890482),(57,76473450479735145279914138),(58,130302598029450),(60,8855446075509051744279),(61,15052993577442152669209),(62,8264938578373794807838),(64,50032745373715),(65,1630431714076123171),(73,157235464626183),(76,193132550029904561722414415878),(77,113259898847289),(78,12765561280206010277917),(79,792729753027223687),(82,1013423729169129617),(84,986382336437338246),(86,76171219020309745208991900),(87,9298244509315087335596),(96,1085481323139809415),(98,70729023424457031121362966),(100,196828219367522),(101,130303604449387),(102,8855446063954247540759),(103,76171182131329593450250374),(105,9335133493863080427692),(107,131956496031856),(108,132503299317935),(109,102815948431406),(110,247603725516224686323537100806),(112,3416427),(113,596758736424455115552935502029),(115,34458075608697675058839579),(117,1135020363647705166),(118,130307833077937),(119,8855369496720516964464),(120,106394327545113236149641304),(122,43433863667738),(124,1080984319642722416),(125,20605366681673886991663950783471468578),(126,62129386946608),(127,6862977016623738077200),(128,1058466873409667279),(129,131952066846832),(130,1058448728716075162),(131,1058469622054510795),(133,1058448728111824942),(135,196825937404017),(141,563013732679770189),(143,1135039057962623004),(144,1085496717913850063),(147,62265066808017147323080719),(148,66196436765371994835509262),(149,8634062628074497925258),(151,102264849514512),(152,1058448727105191982),(153,132503232192683),(154,63229100097574),(155,927848736225615887),(157,139100838174745),(161,284758551490926707518287921181),(163,8892389113699948421274),(165,263419596108848496886587680744452747519859306157654022),(166,1058470170803527726),(170,13651113095330808610855),(172,113261576314895),(174,5829603516290309537807),(175,193520556802136),(176,9335137997465191145678),(177,483379),(181,1080992561147805795),(183,60149737269758787654810196241998233606),(186,9335137998014946959541),(187,66499000662538279307149450),(188,981871590655615111),(189,63229167231018),(191,9298167906338033238046),(192,1085420842416275505),(193,1013430327245922507),(194,264949393471234821048244518918),(195,563012082338488349),(196,15100739608),(198,1787947744971800582),(199,1823976541990764550),(203,113812004266123),(204,1841990940500246534),(205,157232243359766),(206,157232243359758),(207,157232243326990),(208,1058470170333364358),(209,8634004031248475471914),(210,1693550280258109513),(211,9298167939323516878878),(213,792729745040334870),(216,157240564899854),(222,1013430325769355422),(233,166029410197518),(235,113810125045895),(237,554660311501097625746096128143),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(251,62125561339921),(252,1080994218401956027),(254,8892384608998594437216),(255,1008893188150919194),(257,916183835901705955752018722866),(259,8633913959253377761318),(261,1135030261601239129),(262,8302030249097497796802),(263,11275657350),(264,206715971502136),(265,196819158507561),(266,76171182131347190535807111),(269,1085496717980836020),(270,1139539913039536270),(271,8633913992245169733770),(272,896339316432751875460639875102),(273,156547669236556464984392350905939741892637),(274,1657386792527921232),(276,1711436585663037500),(277,15099748375),(278,15772237867),(282,193520556802128),(291,1711436585662906428),(294,132503701938349),(301,2080555022),(302,1053937981860438154),(303,1053944578930204810),(304,563013181849952285),(305,1612351896101412902),(308,9335137998562622144688),(310,8892267506061763010702),(312,123709621002263),(313,63225878364186),(314,1058448728514478214),(317,70730425570698803507068954),(318,3758506006),(321,563013182924087356),(323,3288653839),(325,123705258926103),(332,792727004046802990),(334,96768432914478),(339,9298244509318241443992),(340,123708145270862),(343,3579078221298399395855),(344,247603725516224686324409622538),(350,132503030603822),(351,413),(355,7785349176),(357,432),(361,420),(362,1585335794821357645),(363,416),(366,2515303549404298113320173177192482),(368,307039356319764441765379637276),(369,12081062034),(372,783720353205665926),(376,132505043869831),(378,113813011087375),(381,139102986379445),(382,12987516721079675224094),(383,6510313497),(385,1837523629186318408),(386,284756435760206032662715162653),(387,626468692572326018811812069534),(396,76171182054740908705538136),(401,53331616178190),(402,196825936887846),(409,428),(411,424),(412,1657386792058101839),(413,3724613747799689189566023328769629919654436891),(418,6899879516919020281999),(425,309519165997517732022256468002),(426,15771197483),(427,15054128499942016950351),(428,9298240006267967348906),(430,7505118023555179703296150748282930),(431,76171181784504590567866398),(434,8265123232005696979002),(439,72846414716917033103745070),(440,770195809891303502),(442,481935743771099215),(444,14020088505352482938909),(446,12550660142),(451,9335137998015014060238),(452,9335137998015013806219),(453,9335043409777113260203),(460,1085464273729814584),(463,1504245711217352711),(464,2080587798),(466,563013182924087338),(470,116561924391106),(472,7674737334260475486223),(474,1468216364308684806),(476,9298244509316563935374),(479,481935193277063182),(481,63229099819046),(485,37480869849650705367433295),(486,68727194976281),(489,8080606260471344087182),(490,63779392733266),(493,960673812940915499691307376719),(495,1085495067505189033),(496,139100771705005),(497,96768164479022),(501,9297996745908129579033),(502,14020088509202183315548),(503,83572547854352),(505,1058469622188810434),(507,684626311553138704),(508,1085491220020134095),(510,12175328519691929477130),(512,106394770294026689950908432),(513,72846414644858892733243558),(516,5755947164180304060476),(517,9297870661063897899023),(518,1085463728806281351),(519,995415378242396298),(520,1053955576194228362),(521,1053962173263995018),(523,2028369720335754596056372753874959),(525,111234162470882258912550991),(526,37783212012043701418991707),(527,8301962676950272303126),(529,139100838273117),(534,111611974221965),(535,10201333784),(537,3925385819705789055910756245440643864077787163),(538,43432789884945),(540,17531121683048928624328710),(543,3874194599632636837922),(545,170434436202534),(546,3154460686),(547,70730425426523139070091278),(549,1504245711217672206),(552,26391433527334),(563,3221610510),(564,8855446074959296397370),(568,8670987648569691291822),(570,4237642504136466491770432380115204790121078818),(571,132505983885488),(572,33853944816845430664527916),(574,24025899043),(575,8892285520461749043342),(580,517972784979501082),(581,1008893183855820830),(582,53332421484570),(583,96768768532615),(584,8302021237500062253198),(585,1711498163213279348),(586,911200040096166688525549699102),(588,594278926414552331282430550159),(591,12987435652987310841948),(594,8634058125027579355278),(596,1058448727440834699),(598,14942425704640249831496),(605,1139543212648169671),(606,113648325283739071741886494),(607,8043492070648114020411),(608,120411087610010),(609,14832787611),(610,76472860098352546236137666),(611,123707474739368),(612,6510313560),(615,9298240005718076661856),(620,8080606234080313499791),(622,132506990739625),(624,1058466873409658961),(628,15052993577442018426905),(629,886456349665575017098789642282),(632,9298244509317771944078),(633,106394770266998495654314081),(634,594277111143971224361338486806),(635,119310703411353),(636,128657893621806),(639,1135039063265091786),(642,1085484072456282306),(643,87421510377614),(644,113809185431598),(646,193520556769360),(647,896344759624742151614636867626),(648,1558296054712582170),(649,120410080764051),(650,1558295504352788506),(651,1008926173499719770),(652,810742502202261534),(655,85219869155370),(656,11678113840),(659,1053958324973297819),(662,1751918948825358346),(669,106393515609144219029741656),(670,15052993577442286829597),(675,34456525915544701768908806),(677,1139543212648112304),(680,9335137997462640672942),(681,986399382491603098),(682,139104395944141),(683,9298240006267967611082),(685,50029859676174),(686,8855364983771751915550),(687,58830449360938),(688,986403780672577695),(690,9298086840444423774296),(691,307042983687456028022492430370),(693,1080977170467922012),(695,8892389116998886039746),(696,15090724700481619468302),(698,12322861933837510909966),(699,68725987041360),(700,7785349145),(701,1008893188150919218),(702,1135036313412165786),(705,103916399616168),(707,7464550728467797728579036809797680),(708,623994626214472008344639209617),(709,284758551491075350497931313166),(710,981886983817388059),(716,102816485294234),(717,70727547518295753483665455),(722,3221610538),(723,1139534415615557826),(724,1139532216458084546),(725,8633913992795529773191),(726,113648324914420262663290910),(729,14020507366508322455612),(737,8670987630975357657242),(739,120409073991837),(740,85219869163579),(742,123709622419650),(743,15638003880),(745,7343088965789655503642497999257626),(746,8265123215508995792923),(748,1085491219483205826),(749,9334899279189632622672),(750,1139543212648005807),(754,9335133468023953154219),(758,111230473617480518912974896),(764,1139534415481421978),(765,941321049181347888),(767,98967926202503),(769,8892344074404938547394),(772,98967926202510),(773,1085463728873414798),(774,851283145722814632),(775,65893098771575330949005467),(776,98967590625448),(777,68725987016733),(779,1135037413930541228),(780,9298240006267967209642),(782,76473450416684750496833712),(786,1013431426891710658),(787,65893357062023359596052636),(789,72846082621489861283414185),(790,128104917229738),(791,5132043903511798943817614314750094),(797,101716369547399),(799,1085491219147604110),(801,1085466478256726191),(804,8670956116774357254286),(810,1666400589322141749),(814,1080987069696835665),(817,1139543212648005808),(818,8892344074404334502082),(835,9335106446426121814188),(847,563013732344275036),(851,1139544862318485724),(852,139100771664026),(857,206715971444761),(860,15089887040847405711394),(861,3449191),(865,3547451),(870,1058449279075868826),(883,72543814250580058970390670),(887,3514655),(889,15772237994),(891,96218677100678),(893,96218677321870),(896,12685041810),(902,7158178969948368552070),(913,3547447),(919,111230030823565154772009007),(921,1135036311264419982),(926,711649014735487006),(928,1080944184179867760),(932,9298244509318241714379),(934,936862535503962271),(940,3514703),(948,4868055632764935815341953088061480),(950,3514715),(953,1053922586415644778),(956,1139543212648317098),(961,86871619608606),(962,1630361895557636173),(963,132502963200081),(975,8634058125027579117706),(979,1085497267669557417),(989,196820165476422),(990,1139513522478481561),(993,8634058098081557733406),(994,68725987041368),(997,1585329197751664657),(999,9298244509316631060680),(1001,68727195009084),(1002,9298244509316631068872),(1007,9335133493863080468652),(1010,11585118278274758623261),(1018,8670987648019868237962),(1050,12322906976431257542670),(1078,15637733510),(1079,103366643761299),(1081,1058466322915647686),(1089,120410617782426),(1094,8633918497494601515146),(1096,1053958323832209555),(1100,1135006073687965820),(1101,16443400372),(1103,114363102011527),(1112,16443138194),(1176,8855446057364291846193),(1178,1085489020795371696),(1184,1080987066072694873),(1185,6420237140058287759494),(1191,62128916733969),(1192,7785554008),(1194,10552519497145680912398),(1198,6510280784),(1199,6510313552),(1204,594245071879327059109264850984),(1205,3481959),(1212,24025776169),(1214,166029410254862),(1216,3547423),(1217,3514641),(1219,166029477404714),(1220,199018853261347),(1222,6493907013966452818001),(1225,1072128615400135867292757213198),(1234,139104596893867),(1236,1139543212648317130),(1237,103914385932346),(1240,3514721),(1241,3449143),(1244,34156102444244244965580829),(1248,981864992377716826),(1249,1134987379708313724),(1250,1008886590141939808),(1252,13356005721448725102666),(1253,96768433111086),(1256,9298244509318241820880),(1257,3481903),(1258,67705712620638843091812430),(1259,8264857495984155508782),(1260,113813010702478),(1261,138554571948088),(1263,7584022584),(1265,14765744323),(1266,12765709902292852490266),(1268,9298167939323382202428),(1269,1711436585595797564),(1272,873796744135131270),(1274,10552519497145680912406),(1276,932332544376094859),(1277,1585335794821431325),(1278,3547439),(1280,262466865186225991416331452422),(1284,932341891634380959),(1286,8634058125577939419334),(1290,139100771729562),(1292,103366643843242),(1293,842260551895662682),(1296,9335137998013403193519),(1298,132503769120943),(1301,170426852646934),(1305,1360190453907316778),(1313,196820165247014),(1315,927821796849270862),(1316,1053929181941620766),(1318,1053965465825337440),(1319,1058470171944542378),(1320,1058466322848465038),(1321,1134993975368638494),(1322,13577312604388730871887),(1323,193520556695625),(1325,62128917250127),(1326,132506990280872),(1329,132505715417264),(1332,1135030266030686301),(1336,102815746965650),(1340,1630414672786972770),(1348,3449203),(1351,990912328639144083),(1352,14020088509751603503133),(1353,986402131606364295),(1358,123155973406777),(1360,132502963200105),(1361,1288072926217814033),(1363,114363101986951),(1366,102816082509963),(1367,1855545175393804336),(1369,114363102478471),(1371,14497112214),(1373,4239536166933935209913535662506119),(1375,1414234190802993194),(1376,8892389113150192607367),(1378,130307229155533),(1379,12416508038),(1381,1135039063399309484),(1385,113813010628743),(1386,196819158614063),(1387,3481963),(1390,166029477404686),(1393,102816753819802),(1394,1135037413930401964),(1395,129207784136843),(1399,102816283861146),(1400,1288072926217846801),(1401,87421510336535),(1403,227),(1405,9298240006267967332527),(1410,129207784259693),(1411,123153691877472),(1412,1013431425616298014),(1416,30226244894692669781499910),(1417,139100771729578),(1418,1288079523287638041),(1420,7464550728467797728603775821422622),(1422,76171182131347190535807180),(1424,119860794843279),(1426,1396179110363332646),(1427,12617908281),(1432,139104060408020),(1439,132506990485703),(1440,1693422187086487608),(1441,132503702012077),(1443,132506990485680),(1444,132506722107537),(1449,14020088509750865256508),(1451,196828218310694),(1452,995414278193504406),(1454,1504317188130594886),(1456,76171182131347188388020378),(1457,103366643884202),(1461,9335137998015013798062),(1462,102816686669997),(1464,129207784546474),(1466,711647911263723535),(1467,927828394320977935),(1468,114363102224523),(1469,139104395993293),(1472,7600896314770914394139),(1475,1085496717980688557),(1477,12322934001327489499150),(1485,96768768688296),(1487,7158183480145401471146),(1488,9298244509318241452204),(1489,986399381686542483),(1490,102816753819818),(1492,139100771688618),(1495,1139539913509134509),(1497,1135026963334570077),(1498,8264857502583775559738),(1500,702645111263797276),(1501,981868288160776281),(1504,8265123232005697019962),(1505,1139543212648366256),(1507,8634062630277010899082),(1511,138548129734672),(1514,9335151511563211866284),(1515,71032730812578761746538634),(1517,1288055334031802385),(1520,8043483056850581823504),(1521,932325396946477086),(1522,1585329197751697487),(1523,8633913992795529773222),(1525,139100771778736),(1533,990912328639144093),(1534,13355929156955920621615),(1535,9298167939323516395550),(1537,1058466322915647630),(1540,711652310518538270),(1544,1085466478122352670),(1545,8892344068353730928655),(1546,128104850071694),(1548,8634058125027780444298),(1552,1062978719843836079),(1553,76473450407667105881620661),(1558,128657693171867),(1561,1612351895698735142),(1565,9297861658260877844569),(1568,9298244509314483323048),(1572,86867861291024),(1573,711630868967972894),(1577,117111814414470),(1578,1085497266461343889),(1579,8043492070650799120522),(1581,103366643605651),(1586,1135006073687965813),(1587,124806650757288),(1589,138554572185712),(1591,102815746990234),(1593,65893947393870761792094364),(1596,139104060145844),(1600,8855148803289835233310),(1601,120410617364555),(1602,66195846802871445708161179),(1603,1008910232930467870),(1604,1396179110363332630),(1611,12987070839973862924367),(1616,14161445043),(1618,67707889381477186628796509),(1620,1585329197751697425),(1622,711654509138894875),(1624,12765583798203610259485),(1627,1085495067438088337),(1628,103365905555609),(1629,68727195140188),(1631,12765583798204147130397),(1632,8265069173412978876431),(1634,792729753027199111),(1635,623994626214584608231733461167),(1636,1058470171944280203),(1640,1058466873409659027),(1645,8744815151213861757070),(1646,1139539912234213546),(1649,1139540460647653546),(1653,9335137971074227364009),(1654,206715971575864),(1655,9335137998015013806255),(1657,132506722099345),(1660,130304208887976),(1663,1139543212648169648),(1665,1085495068646301872),(1668,120409074057373),(1669,139104596238397),(1676,6789090952341407989849),(1677,932341341542989959),(1683,9335061411529963667552),(1686,9298140877039728304144),(1689,68725986951197),(1690,53332421509149),(1694,53332220174353),(1698,932356186828316687),(1700,1053944575104409658),(1701,1612351895698735151),(1702,16980517037),(1703,932341891634372743),(1705,1139544862251368629),(1707,7600896314764337471503),(1709,6862891436128740794384),(1712,927825092632322126),(1713,1139543212648169641),(1714,1053939631262097546),(1716,1134990677303369817),(1717,837753100084912186),(1718,9298086840441269624910),(1719,93469629595694),(1720,9298239962829606887517),(1721,1058466322848489614),(1723,9298240005716868702286),(1726,76171181775491893016797263),(1728,886396503889432470876431417416),(1731,1139513521471742109),(1732,13651725653608265285682),(1737,6936818032266620067982),(1739,708177872841365309530366246959),(1740,1657393389933256752),(1744,76170370064718250629636177),(1745,1008892088639234076),(1746,86447051188181290870628378),(1752,9334966834837874622622),(1754,76171182131347190535807123),(1757,8892384605701536342214),(1760,132502963683437),(1761,856725236946700783730016108570),(1762,13355960682152842616874),(1765,13893132430),(1766,113813212414094),(1771,66195846811884692344004763),(1772,139102986330258),(1778,1666447868389384299),(1781,13960339651),(1786,120960977428627),(1790,981868287690530839),(1796,927828394523099279),(1800,1085497267669663952),(1801,11409670183),(1808,129205704024239),(1810,1630361895557537869),(1811,1360145915297792047),(1813,1612351896101412911),(1816,8855148803294063091727),(1818,1932094823784333338)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577915 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2340ce805b1715 0x2e2c19183fc80b7 0xafc3ba81930866 0xccc377875900b6) (w 0x10d403b80fe8147 0x6343a780a3033a 0x1e445b846900b6 0x16401f80cd03f6)) (q (w 0x21c445e8119022e 0x230c00185d11176 0x8c19987590dde 0x13a40df881680b3) (w 0x2640cc8aaf0f96 0x21c445e8209050e 0xa043ba80231176 0x1bbc0df89f480b7))) (q (q (w 0x4e445a86490666 0x96c1d0800300ee 0x205a03cc0590046 0xc4c03c80998642) (w 0x26cc15f88c300b6 0x27d421b805305a6 0x22e400e83330dde 0x4e445a80030c92)) (q (w 0x8c12d80770742 0x6fc04c401d80b2 0x7401f82050626 0xc45a864913ea) (w 0xb4c4d983330dde 0xe8412d80770272 0x52a00ec02300b2 0x1fdc15c81ab05b6)))) (q (q (q (w 0x355c5518093007e 0x96c029801d116e 0x22f40c880590742 0xc2e888bb10e2) (w 0x1bbc15f87750002 0x51a00ec0230666 0x14e0ce89550272 0x14ac5e0840702ed)) (q (w 0x9b412b845f12be 0x6fc0298077053e 0x2bdc45d81910576 0xccc3778003003a) (w 0x14e0118113102e 0x12344f2808b1401 0x13c45c88c7033a 0x14c01f847116d6))) (q (q (w 0x174445d8871086e 0x1bbc00e8af70006 0x45c08c83330eda 0xd5c46340538046) (w 0x25542b8813900e6 0x21c445e88b5033a 0x21c0974059906e 0x22ec15d81bf00b2)) (q (w 0xafc3ba801d0006 0x44c40b83330dde 0x1660118053116e 0x16401f804f01e9) (w 0x8c4388053116e 0x26aa029c0030ba2 0x22e44fa845f0aee 0x22ec45a864904da))))) (q (q (q (q (w 0xe8409c83330dde 0x7ec1898317144a 0x96c03b82bb0542 0x8c16989b30006) (w 0x262001c01d00a6 0x22dc55187f7038e 0xa840fd83130006 0xccc377801d0576)) (q (w 0x96c03b82d31366 0x116a001c02300a6 0x33cc24385bb064a 0x8146ab80850fee) (w 0x96c03b8003007e 0x64416986bb00a6 0x8ac001c01d0046 0x19240e289f4803b))) (q (q (w 0xe8412d813900ee 0x1bbc45a8003003a 0x7343fb40238666 0x22dc00e8aa300a7) (w 0xccc377802300b3 0x2b1458e40238006 0x16e20385e1060e 0xc0c881bd07e6)) (q (w 0x7142c6407395ee 0x1e600e83a10006 0x2a8c3f6407380e6 0x6ac15c81c5107a) (w 0x4fc19986ef05b2 0x107c01f80938742 0x7404cc0010006 0x340a011c02300e6)))) (q (q (q (w 0x7341eb80b70576 0x300c43981010c4a 0x1ce24180051582 0xa2c12d808700a5) (w 0x6f403981cb116e 0x14e01181910006 0x1cc029822b0131 0x6440018023037a)) (q (w 0x14e512803e8047 0x682011c02300f1 0x1ce1ca800b0022 0x29e204cc1c50005) (w 0xebc0f2845d0bde 0x151c6a482070426 0x7343fb807f031e 0x87c0fd831305ce))) (q (q (w 0x96c072813d00ee 0x1400e80c50742 0xb4c35d82cb0e46 0x22f400182d701c2) (w 0x16401188c110e2 0x1bbc4618099106e 0x31202cc0030666 0x14011801d02c6)) (q (w 0x24c000407f80b2 0x1fc02c8003003a 0x73400e801e80b3 0x7601f80030132) (w 0xa5c316401f80b2 0xaec2018d0304da 0x7400184830046 0x2a8c6ad401d803e)))))) (q (q (q (q (q (w 0x1bbc0c883a11702 0x740e6822b0666 0xc4a001c0990006 0xc03c401d87de) (w 0x4341388ab68007 0x8e295895e803f 0x21cc5f1845f19a2 0x165456a405994a2)) (q (w 0xb4c35d803f08e2 0x8b41394079875e 0x203a03fc40710aa 0x984359882f037e) (w 0x2b52049c86b14a6 0x8842cb820501f6 0xb5c07082d30d76 0x266120884f10c2))) (q (q (w 0x90471380c30889 0x2de327841c8147 0x24e15f87bf0125 0x11a2062c00310aa) (w 0x8dc28f40cd9ad6 0x15745ff895e81cb 0x194c2f786b881f7 0x191c25b8a550606)) (q (w 0x16f401889790f0a 0xb645248a5b17ca 0x213c42a885b10ce 0x1e8c19989b110c2) (w 0xb4c54486bb057e 0x1c207fc2d701c2 0xa942d2407181d6 0x1ffc044844681d7)))) (q (q (q (w 0xd9208ec03f1262 0x7f442f412f9ad6 0x12646e5413d8006 0x4fe1ce839b1bd6) (w 0xc292813900fd 0x29c03c407f880e 0x32a46b987ef00b2 0x26c403f852b0b52)) (q (w 0xc42f80030666 0x101c27f807e80b3 0x166001886700b2 0x11bc02e849d0079) (w 0x32c465f8273091a 0x21844178cad1a6a 0x1f2a01ec3330eda 0x6fc0e187ef1812))) (q (q (w 0x10dc19989b1007a 0x219c42f88550ba2 0xf602c800310ba 0x2bdc23880b50439) (w 0xfaa02ec03d00b3 0x1bca03cc8171ad6 0x1fe203857d01ca 0x178458e84310e99)) (q (w 0x29e57b840708e2 0x9ca02ec03d00ba 0x2eec0a48cb106aa 0x396199876d1772) (w 0x4ba078c53b01e1 0xccc4d880f101ca 0x3960d781b7036a 0x51e6b487e50a2d))))) (q (q (q (q (w 0x17601e805d01c9 0x384a02cc059014d 0x2a74592820513ae 0x8dc16587231176) (w 0x175421b88bb04e6 0x17445d81af00b2 0x4fc42c403d807a 0x360201ec003007a)) (q (w 0x12dc2a08a490b7a 0x1fbc4178ca90f96 0x218421b81c7037e 0xb4c35d83331362) (w 0x16600188670062 0x203c604832113bd 0x217c001886700b2 0xde202cc03d0006))) (q (q (w 0x35ac3e5405d8a86 0x97a053c8c30fee 0x182450440e5934a 0x187c713413f816a) (w 0x4fc01f8bfd1a96 0x191c3268d5301ca 0x1aec16589fd0b2e 0xb5c07082d31512)) (q (w 0x2c9209fc2d9000a 0xc8405880e51c26 0x40c41487410c9a 0x6c2cb813f0c8e) (w 0xb4c54482cb0e46 0x26c405382d9000a 0x6d40db803d0666 0x1d3401f40a780b2)))) (q (q (q (w 0x32c422f848907d2 0x2eec5dc8d350292 0x396199876d025e 0xccc4d880a701e2) (w 0x6dc0da803d0036 0x172053c059035e 0x253c40540f18bd6 0xb646c480f1105a)) (q (w 0xafc3e8811f00f2 0x6c05382d31512 0x6bc0db81b5007a 0x50c22840a780b2) (w 0xec01f89310482 0x242445d88811082 0x1640db81af014e 0xf2a01ec03d0036))) (q (q (w 0x157442d886710c2 0x31400186790ba2 0x16601e800310be 0xc01e80ff10bd) (w 0x250202cc0590036 0x19e42e88d610836 0xafc3d183331362 0x2b72053c65d12ba)) (q (w 0x21243f680890556 0x6d405340c5907a 0x29e01e8059036e 0x35c408f81871ad1) (w 0x15944af80f19ada 0x19740d781b5014e 0x29e01e8059036e 0x194c0378287018d))))))) (q (q (q (q (q (q (w 0x33b410080fd025a 0x44408a85bd13be 0x242454e827d164a 0x260c45d82d91102) (w 0x1efc16587230666 0x1ffc0da8821057e 0x243c0d78841036e 0x1640db865d014e)) (q (w 0x165c1ae406f807a 0x250416c89b91776 0x6d40668bb91ac2 0xb4c544801b035e) (w 0x1bc4af852b12ba 0xf402c81b70cba 0x6d44af895d01e2 0x1640db865d035e))) (q (q (w 0x47447640a7807a 0x6dc03780a70076 0xee000803d00b2 0xf64ae8d331ad1) (w 0x2dac11b8abf0bb9 0x180416c8af70bc6 0x215416586c30002 0x17202cc03b0006)) (q (w 0x70c417817f0f0e 0xafc3e8886b0592 0x203c60483cc80df 0x117c080885a814f) (w 0xbf42458d3d0a56 0xccc4d88c09034e 0x215402c806f0fde 0x261a063c0030076)))) (q (q (q (w 0xaec23c803f0472 0x91c31b84b9054a 0x117c1e4846d0bd2 0x1742a1835b0c26) (w 0x31c0df882f02fe 0x27f443585d10c36 0x1fbc15f87d10596 0xec42a805900de)) (q (w 0x86c0ed40598006 0x33fc2a58bc300ce 0x2dac2ee82bb06e6 0xec02ecd4d15ee) (w 0x51a033c059036e 0x35a45dc854300fe 0x1be16586c305b2 0x257429584e114d1))) (q (q (w 0x1fe19989b102be 0x30ec24f406f80de 0xccc4d8806f0aca 0x6dc0da800100f2) (w 0x1660338059035e 0x7ec61986691649 0xfc32382bb17ce 0x215404c8a4905b2)) (q (w 0x2a2435d82cb0e46 0xc6a6867905a6 0x16400d80678002 0x24c000406f8076) (w 0x1be001806f10aa 0xc841cc83810275 0x1e601d88171ad6 0x157a049c2bb1411))))) (q (q (q (q (w 0x2a24325849b1906 0x4e404cc59705a6 0x24c01f82410912 0xb646a6800504be) (w 0xaec05a826c8127 0x31c051803e818f 0x57c2868be108be 0x27f403c809301ca)) (q (w 0x6c19982cb1362 0x1bc0d781b7036a 0x60203cc0590076 0x904051898707de) (w 0x24e16589fd12ba 0x173a03cc0790001 0x2d415380ad0772 0xa9455040a38576))) (q (q (w 0x9047138d4b02f6 0x20dc6b58612816b 0x37041bc40c7918e 0x35a45dc80ad0a86) (w 0x27f47138093054a 0x31c15f87d10596 0xec00d80a3007e 0x1bc0d781b7036a)) (q (w 0x34f203cc05900f2 0x24e3fb88b71ad6 0x4d42a0831b087d 0xcd45dc84b7047a) (w 0x117c1a8898912ba 0x137431c8a250bd2 0x83c4368b2519d6 0xaec5f385ab03f6)))) (q (q (q (w 0x1c8c6a681af0036 0xb5c07082cb0d86 0xb6419989b1093e 0x6d40db803b0126) (w 0x28e03c805900de 0x6c05180b5007d 0xb4c35d82cb13fa 0x6d40db803b0126)) (q (w 0x16603c805900de 0x1fb46d18d3d1079 0x16602c80008127 0x24c6b48543093d) (w 0xccc4d880938aca 0x6d40db81af00b2 0x17202cc07900de 0x4f4001885f036e))) (q (q (w 0x2c940aa821080bb 0x1be00082d90c9e 0x244c001885f153a 0xafc3df82cb0e46) (w 0x17445d82d31512 0x27201dc03b00b2 0x20bc42e84bf1a16 0x5dc5ae885a80b3)) (q (w 0x153402d8cc90b26 0x16c431e803f00b2 0x2c94101864d040a 0x2a24272810d19da) (w 0x1d643b687230d76 0xb4c4ef827d0f7e 0xb6415f83330596 0x219c2de885515ee)))))) (q (q (q (q (q (w 0x71440780010642 0x80a02cc0030396 0x292416c8c89021a 0x2a2435d82cb0e46) (w 0x277c272800105a6 0x1640e5880f0642 0xc42a88670b7a 0x203a02cc03b0376)) (q (w 0x1efc25e83210396 0x6ec0008003057e 0xd7a02cc0590076 0x219442d85bd1896) (w 0xae401f405b90ce 0xa9415d852080bb 0x120c25d8cff08b6 0x42e485f880f3))) (q (q (w 0x1a9c34a889b06a2 0x276300854d02ea 0x1e404e8af7070d 0x1e60dd800310aa) (w 0x1e4001806710c9 0xec0dd803b00b2 0x203c190806e80b3 0x1c8c3df8a890396)) (q (w 0x21ac16582bf05a6 0x16401d800310aa 0xfa001c03b0376 0x2cc01f403b84aa) (w 0x19e14080ba80b3 0xfa037c2811285 0xaec01f4079856e 0x28e140825c813b)))) (q (q (q (w 0xfa056c253007d 0xa0405e40b38566 0x2ee14a803e816b 0xfa05ec2b5007d) (w 0xa0455d40c78526 0x39637d803e819b 0xfa078c2811121 0x2ab401f40ff8dee)) (q (w 0x4462ff803e8203 0xfa08acb9f007d 0xd1401f411d97ae 0x4be304803e825b) (w 0xfa09ac60b007d 0x305401f413d891e 0x50e306803e827f 0xfa0a3ccc5007d))) (q (q (w 0x36401f4149990a 0x52e68d803e81b3 0x22320a7ccc9007d 0x18b401f41518502) (w 0x3e007803e82a7 0xfa0aac6cd007d 0x170c01f4105820a 0x57e610803e82af)) (q (w 0xfa0b1ccef007d 0x331c01f41659736 0x5de510803e82eb 0x35920bec5e5007d) (w 0x103401f41818502 0x6366eb803e830f 0xfa0c8c62f007d 0x353c01f41939526))))) (q (q (q (q (w 0x686321803e832b 0xfa04fc09f007d 0x65c01f41a78b06 0x6ae57d803e832f) (w 0xfa0dec733007d 0xf8401f402f805e 0x766140855083a3 0xfa01ac035007d)) (q (w 0x9b401f41db9c42 0x7c6140868683c7 0xfa0fac70d007d 0x162401f41fd849a) (w 0x1f603e803e8407 0xfa103c275007d 0xa04498420987be 0x84e14082e88423))) (q (q (w 0x191a01fc0ef007d 0x18a077c5a30b3a 0x18e20382150aae 0x11641d78b570e91) (w 0x27a210ac50508fe 0x116210bca6912be 0x17cc4b442198e92 0x8861968002843f)) (q (w 0xc53881b10e79 0x6c4021886e8363 0x53c0af820700ee 0x10e001803b15ee) (w 0x29c428d8dd91625 0x179c0d58043000e 0x26040018af70076 0x146c6ec40438596)))) (q (q (q (w 0xc3548b1301e6 0x101c57b814c845b 0x369447a414d8006 0x64403e865d0bb6) (w 0x4e405d805d018e 0x5f43ef8a1517d6 0x8841b484f901b6 0x22c45ea407d8006)) (q (w 0x2ea4589886f0323 0x8e6001836900fa 0x11740fc851b1661 0x19641de80590326) (w 0x5cc5ea80d30152 0xc05680db0682 0x11042b8853c8327 0x260411c423d97ca))) (q (q (w 0x906021823f8596 0x59c68482cd0131 0x16405442458006 0xfa41d7845d0a26) (w 0x25ac2cb855f0f76 0xc0568237066e 0x17cc0d28768848f 0x27ec4bc82d10be2)) (q (w 0x5ac6c4817b18d6 0x91408f8247125a 0x1efc3ba801b09f2 0x2a2419b896b057e) (w 0x8f2123c23705a6 0x1eec2d0886b112e 0x5ec1d2850f0abe 0x260415f87750b2e)))))))) (q (q (q (q (q (q (q (w 0xcdc56b896b0596 0x10ec2b8423d8062 0x5ac1ab8d330abe 0x246447a8867125a) (w 0xafc3ba823d111e 0x47c11ec2cb1302 0x8dc00d84f9048a 0x133c0bd4245848e)) (q (w 0x142415285ec848f 0x98c0fd8d6f1396 0x3940d383468493 0x3e46c4803f059a) (w 0x25ac15f87a30492 0xc1698a89066e 0x3e62e38002807f 0x96c06f804b0871))) (q (q (w 0x99414c8077033a 0x161c0fd8029054a 0x16f413187bb1632 0x260415f87a30b2e) (w 0x88419b896b0596 0x139c10f4029847a 0x25e41688a910097 0x31ac16a8a5713f6)) (q (w 0x23d4496816b1b12 0xafc3e887750052 0xb4c544833712d6 0xfc07c811f0053) (w 0x904122801b09f2 0x32845e3403f8086 0xc2cc834f0202 0x37e1d2886a8087)))) (q (q (q (w 0xa07cc2471219 0xd8c00141a785be 0x9061b68002843f 0xa122c36b0005) (w 0x964001424b84a2 0xee01d8002849b 0xa0b9c1730005 0x5c4001416782ce)) (q (w 0x5b60b6800282e3 0xa127c3430005 0x56c0014251867e 0x5a60b4800282b7) (w 0xa129c3670005 0xd2c0014255868e 0x9661a6800284af 0xa12ec3490005))) (q (q (w 0x36c001425f869e 0x2b6056800281b7 0xa130c3690005 0xd040014265867a) (w 0x9b63de800284cf 0xa138ca1b0005 0x3c4001427395c6 0x9d65b6800281e3)) (q (w 0xa13cca8f0005 0x2d84001427d90de 0xa06538800284ff 0xa080c1010005) (w 0x2fac00142878d52 0xa4e1108bb48513 0xa08ac1150005 0x2fec001411d823a))))) (q (q (q (q (w 0xa5e5d28002852b 0xa096c12d0005 0x31cc001429998b6 0x50e0a180028537) (w 0xa14fcba30005 0x2c4c00142a1990e 0x5260a480028547 0xa153cd270005)) (q (w 0x54400142ad9686 0xace313800282a3 0xa15acb630005 0x55400142b79432) (w 0x416082800282ab 0xa0abc1570005 0x361c00142b999c6 0xb0663780028577))) (q (q (w 0xa167caef0005 0x58c001415f82be 0x5d60ba800282c7 0xa0bbc1770005) (w 0x5f4001410b8216 0xb56254800282fb 0xa0fcc1f90005 0x158400142d99bea)) (q (w 0xb9e5d7800285bf 0xa0c6c18d0005 0x2e1c00142e99b26 0xbb66d8800285d7) (w 0xa177cba90005 0xdbc0014301942a 0x65e0cb80028607 0xa0d5c1ab0005)))) (q (q (q (w 0xbc00141bd837a 0x7460e88002805f 0xa0ecc1d90005 0x88402843078b32) (w 0x76e0ed800280a3 0xa0f8c1f10005 0x7f400141f583ea 0xc261be800283fb)) (q (w 0xa185c5130005 0x4c40014207840e 0xe1c480028263 0x13a0b7c22102dd) (w 0x394007404f8442 0xfe01f800081cb 0x4fa04fc0bd013d 0x80c5d081cf09b2))) (q (q (w 0x27413082cf0286 0xfc0fa825d03fa 0x117c01141438076 0xef4253845b0a46) (w 0x65603c8194839f 0xf4c1ff81cf0759 0xfc0a180590182 0x1e430e85248287)) (q (w 0x9042aa86110822 0x1f3a0e7c0ad0076 0x172c2a983ad084e 0x914308807902ea) (w 0x2b401d8bc7094e 0x5d60fe825d039e 0x3462101c21f0011 0x1594049863b0056)))))) (q (q (q (q (q (w 0x27c0848147027a 0x5d410181ef00f2 0x12ac25380a9039e 0x50c5e382bf0eea) (w 0xfc0fe825d09f2 0x3102015c03b015a 0x246118109813a 0x7f402c81950182)) (q (w 0x2d6417d4009807e 0x274029813d14c6 0x5cc0548c230776 0x30601f8267015a) (w 0x1dc0ce817b10c9 0x184463c81870bd2 0x8dc01f81fd0182 0x5cc05482cb1302))) (q (q (w 0xec09c8267015a 0x294c6f288648183 0xcc272819d09c6 0x51c09e856500ee) (w 0xb2c4c08079013e 0x30408482d31512 0x2a4004803f03fa 0x99c0b380ad02e6)) (q (w 0xac27c803b0272 0x78a004c0010076 0x24d42718453089a 0xa7c13c8bc70342) (w 0x7d44f880f7034e 0x99412780ad007e 0xb8a015c03b0012 0xac003803381b2)))) (q (q (q (w 0x632004c009007e 0xae12a825f013a 0xa0470480d11691 0xb4049409f8262) (w 0x159415f84e50eea 0x23b457887fe805b 0xb2c016898110be 0xaf403c802f05ee)) (q (w 0x14740ef82e3056a 0x59c0b982510292 0xd4015809f0272 0x57c0b1814f0bce) (w 0x534004803f15ee 0x54c22782088057 0x68400980e50a52 0x10c183825f01ee))) (q (q (w 0x522016c1fd0502 0xfc016802f813a 0xa1a004c02b0012 0x69c069402b8076) (w 0xac11f402d84ca 0xde01b879e8057 0x248427684e70445 0x27ac2648897120e)) (q (w 0xa841298bb3023e 0xfe15f87d106a2 0x368204fc3a50415 0x27c4ae84c90386) (w 0x71c40540a9837e 0x13241f68ca9013e 0x1f443ba80a91766 0x8dc00d80f9057e))))) (q (q (q (q (w 0x2a2412e82cd1b12 0xfc57b81ab05a6 0x8dc07c80090036 0x202a01fcaf70356) (w 0xfa054cd2d07da 0xca4308403f8056 0x27c4a040c1864e 0x8dc18b89db0182)) (q (w 0x694236804a813f 0xf0c18c85770402 0x201c0b5892d02f6 0xebc2f6890318d6) (w 0x2ec308879f05ca 0xe14152805d0166 0x1efc3d1801b013e 0x36c19b896b057e))) (q (q (w 0x6ac11b80f9015a 0x3714170404b95ee 0x5ec27384250bd6 0x1c452d8be50062) (w 0xafc3ba8d8901de 0xb4c544833715ae 0x6fc0e184f2813f 0xb341a882588183)) (q (w 0x31ac6c4892d16a6 0x6c27c82491206 0x1f443d18af70356 0x2a2419b896b057e) (w 0xb0408f40d185a6 0x13e457b81ab0052 0x34457b81ab0036 0xae004802b007e)))) (q (q (q (w 0x201fc3bd0f3d 0xce4477402b8056 0x12c01d823e81a3 0x401582670012) (w 0x98417682b68097 0x36657b81ab0bce 0x1f1408c84b11621 0x694322830d0b72)) (q (w 0x5ac49683a1091a 0x219c4818c6b1b12 0x6c11c82491232 0xb2c4c084370272) (w 0x25ac15f87bf0f46 0x3641698a89066e 0x4004802b0096 0x174c13189028097))) (q (q (w 0x8f46bb809f061a 0x6c07d817b0742 0x2604015813900fa 0x25ac199876d0596) (w 0x12c004833715ae 0x47203ec03b046e 0x30408f409f95ce 0x8e415f87750052)) (q (w 0x1f416589810036 0xac0258af7013e 0x64412a40298012 0xa4000404b84fa) (w 0x2d646ec82548053 0x13dc00383bd054e 0xec66e82070216 0x4340ce807709f2))))))) (q (q (q (q (q (q (w 0xb2c0ff83a11302 0x6aa03ec85f0272 0xac03e84f915ee 0x2bdc04f407d8052) (w 0xac014807d09f2 0x40408e40298012 0x20c19d402b813e 0x26042328a5b17ca)) (q (w 0x1d6415f87750596 0x34419b8ad70666 0x68a03ec2bf0f46 0x2c846b140839aee) (w 0x5dc15c8c6701ca 0x27e01d87790c02 0x2740de8b210c71 0x2bdc2f185e7006a))) (q (q (w 0xa401d81fd013e 0x2bdc015409f8012 0x9a406581148057 0x27413080010036) (w 0x2132060c029013e 0x225c48389210446 0x13244f584ed09ce 0x14c1a882531766)) (q (w 0x1f4404e801b015e 0x2e82057c1fd057e 0x21aa065c1fd02a6 0xa4057885d0606) (w 0x4004809f0182 0x168c2d0869e8013 0x27c00484f88053 0x864064845a8013)))) (q (q (q (w 0xe7c0b7409f8b2e 0x22057c3f10b2e 0x96c43540098612 0x43414c83510fa6) (w 0xedc22d84e300ee 0x60c295820d0c4a 0x12ac18582d90bf2 0x96a060c1f50012)) (q (w 0x72c43580c98516 0x17e43e8852b13d6 0x1dc65082bf0a46 0xadc07f825f06a2) (w 0x30600480c1060e 0x116c248820d0a45 0x240608059077a 0xec09581f48183))) (q (q (w 0x2b2c05e862a81a3 0x4c05c85f90a92 0x57c0ab84ab05b2 0xa04183813116e2) (w 0x2408080d10086 0x1492009c0c115ee 0x51a021c54d0716 0xfda007c00f0222)) (q (w 0x97414582cd1546 0xccc377821f0396 0x34603b80c8817b 0x2f400780e58396) (w 0x20c004805b039a 0x129c02180db046e 0xa0401d8bc70012 0x4c00380c10202))))) (q (q (q (q (w 0x2ec063803881f7 0x185c4e88b4707ca 0x3ec2ec86030c4a 0x36c26f84d309b6) (w 0xec5e384a70086 0x4c00382810202 0x4e00080090182 0xe634681070b25)) (q (w 0x6ac0d081531a05 0x57c1838b210072 0x4c408281550bce 0xe657b803b0056) (w 0x120c02982310411 0xc040d3817d0c22 0x10e00480db04c2 0x199450683b70b4d))) (q (q (w 0x1292029c48316f6 0x7d4060c059077a 0x2400980390086 0xb601683008087) (w 0x6842718c530c55 0x69c07b89f10c22 0xb45bd85cd0602 0x36c004803903ea)) (q (w 0x1c040c8402d815a 0xcc18040c78602 0x10c0168007018e 0x36c00480130072) (w 0x129408783e2805b 0x156c6fe40338166 0x10e19986ef033e 0xca063c0df10c9)))) (q (q (q (w 0x47c0e5804300ee 0x36c10f82530c22 0x8dc063833712d6 0xf8a019c03904ba) (w 0x2402021c385158e 0x156a06fc907074a 0x2cc08f804300ee 0x9943088009038a)) (q (w 0x31c06f8033034e 0x36c11b81f501ae 0x4c0048039005a 0x2400980390182) (w 0x18dc0718ae48067 0xcc24184f10176 0x36c00480130072 0x2c5408f4033805a))) (q (q (w 0x10c0e582530312 0x37c06383330dde 0x8dc01681f501ae 0x10e00980090072) (w 0x176097805d0179 0x31c01980830086 0x8dc01681f501ae 0x10e00980090072)) (q (w 0x2ce03b822b033d 0x31c19986ef0086 0x8dc01681f501ae 0x10e00980090072) (w 0x7345d080b9027d 0xf8a05cc09d0212 0x2f65d08c41044e 0x2b406d80b90085)))))) (q (q (q (q (q (w 0x2401c8033005a 0x9cc1c240438026 0x240a007c00f043e 0xbcc1c240b981be) (w 0x3a060c70105c6 0x8dc041805d01b6 0x16c059803900b6 0x3e01c83330dde)) (q (w 0x219442d8dc510b9 0x72c06880bc80bb 0x10c007805d013a 0xb4019833715ae) (w 0x4c01c823701b6 0x98c432400f8012 0x79c0fd80d70192 0x25ac0b289cb0396))) (q (q (w 0x1dc0cb8009066e 0x36644e1402d81fe 0xa9409687730e82 0xafc3d180ff005a) (w 0x52a016c197050e 0x65c0168059006e 0xce07280fe805b 0x16c01980070501)) (q (w 0xe40078287005a 0x32a016c0130012 0xb41438033813a 0x4c0048039001e) (w 0xec0c9400f8002 0xef424884e28027 0xe84086828b09f6 0xde0638866805b)))) (q (q (q (w 0x7d402c8013005a 0x3c09c800902e6 0x1312009c03b046e 0xec3cf8c1909aa) (w 0x2ec1444039815a 0x1f7c06986590072 0x99c06d800917aa 0x4e009803b001e)) (q (w 0x2401cc22b0741 0x4c01b80438272 0x4e01d8237001e 0x1f52056c059154d) (w 0xedc1fc80bb08ee 0x14c6dd804509e2 0x120c05681f502e6 0x3c01d80090026))) (q (q (w 0x13ec2bc81888027 0x19340fc8ac509ca 0x1162a68bd50d2a 0x102c40383a51009) (w 0xe84578828b0392 0xdc19986ef033a 0x2f2022c0450106 0x1bbc0ce8077013a)) (q (w 0xfd406e40838666 0x25e42f980e905a2 0x5ec1ea86470abe 0x21ac529885b1492) (w 0x20c427886110ca 0x7d400c804502c2 0x8dc09c800902e6 0x25ac007826701b6))))) (q (q (q (q (w 0x4c1698a89066e 0xe402e40198076 0x4c19b8ad70032 0x4e400482370076) (w 0x8b42f34013801e 0x15bc2c9401995ee 0x640d580350c62 0x179c0af81490a36)) (q (w 0xa8a00ccaf70012 0x5cc004854d1bb2 0x3fa01cc00f0026 0x1bbc0ce8077005a) (w 0x16f424a402d8666 0xafc3d1802d10ce 0x240a482a5013a 0x3c00980190272))) (q (q (w 0x10c007402d8072 0xb401c803b80b6 0xbc00780130032 0x138a00cc013001e) (w 0x130c0c5845318ae 0x2b42b7812101fe 0x57c06c8483006a 0x65c57b80090bce)) (q (w 0x65c01f80fe805b 0x6c4130827c805f 0x65c017807700b2 0x360201ac3330dde) (w 0xfb408d81a50a6a 0x219c42e8a490b7a 0x2184432886b14a6 0x1bbc4b58035033a)))) (q (q (q (w 0xccc19b87bf0fa2 0xbc03b8437057e 0xcc0298008805f 0x3c09c802d005e) (w 0x12a016c0190026 0xac00981d104c2 0xac01d8019005a 0x5e2017c019005a)) (q (w 0x1e4145820f0382 0x67403b8d6f053a 0x1bbc09c80090742 0x117c1df40338666) (w 0x9ac02880551c22 0x109424e84a10bd2 0x292428a85d70a56 0x21743e1805d1b86))) (q (q (w 0xcc430886510b6 0xcdc3b68ad7005e 0x64016802b0666 0x3c09c80090026) (w 0xe82004c3090002 0xccc377819d0042 0x2ee42998bba801f 0x25f2009c95f12ba)) (q (w 0x117c22c801980ee 0x71c0e1857b0026 0x86004833713a6 0x24010806f0dcd) (w 0x16f41124021846e 0x734037845908be 0x1e8c003802101ae 0x24130829f057e))))))))) (q (q (q (q (q (q (q (q (w 0x4c117898c8043 0xb0c2bd80750512 0x25f2009c1c70386 0xae19b89d316ee) (w 0x2d401581cd0025 0x177c303829f0042 0x17a467c82770146 0x98411b800918f2)) (q (w 0xb34171800d000e 0xb0c06a40138602 0x2792010c0410142 0x846cb872f0282) (w 0x117c55983e9085a 0xa844f48a6912be 0x1db43778351023e 0x8615f87a30666))) (q (q (w 0x13d2016c485113d 0x27ac29c885d1bfa 0xb46cb802f8396 0xafc37787d10042) (w 0x184408f83510666 0x18c16780cf04ba 0x2457b824d0496 0x861718013046e)) (q (w 0x1422f8485042d 0xd44129815116f2 0xbc10b402d84ba 0x2de4002845f1b2e) (w 0xd441298151023e 0x1f4419986ef046e 0x38c2019c02d057e 0x81414880850152)))) (q (q (q (w 0x1f4401b80f90036 0xd619b89d3057e 0xb8c010803304b9 0x82a010c0130012) (w 0x1fc0e38a6913d6 0xd4415f87d113d2 0x2bdc6da81cd04a6 0x145c40883048067)) (q (w 0x47c53482ff05fa 0xccc4d8857b0386 0x97416680ef038e 0xcc0e682d31512) (w 0x27aa019caf71b6a 0x1bbc1298d9714d2 0xd4415f87d10666 0x94c08f8d97005e))) (q (q (w 0x1f4419986ef06a2 0xa94593402f857e 0x26cc1028451061e 0xe612e82cd05a6) (w 0xe201dc35308e9 0x2bdc6da8033005e 0x26400d402f846e 0xc141f688968067)) (q (w 0x6c01980b914d2 0x3bc15f87d101f2 0x47c1698a891b12 0xb416681c3039a) (w 0xb34019402d846e 0xce006803502a2 0xb401984c704e9 0xdc0c080a303da))))) (q (q (q (q (w 0x24010800d005e 0x35b2010c013046e 0xb62b5803d1afa 0x71c0168cc10889) (w 0xb600481cd023e 0xbe11b81c30055 0xbc11b802d0055 0x4e00480130042)) (q (w 0x4c1438af704fd 0xa0c20489008043 0xb671589288057 0xac3e9852b04f1) (w 0x3c41668d89005a 0xadc140825f06a2 0x25ac00982870582 0x841698a89066e))) (q (q (w 0x9dc06940138012 0x13c0ce402198f2 0x34051402b84b6 0x353409982e30cc6) (w 0x4c143830104c2 0x124030402d8012 0x315467982f10386 0x23e440581c7090e)) (q (w 0xacc1198060805f 0x70c65b848718aa 0x72c115801c8067 0xcc3fe841d0ffe) (w 0x26cc2e8861b0c92 0x44c189401d85a6 0x2ddc0e3881d0136 0x2f3c00e4035812e)))) (q (q (q (w 0xd432480331002 0x25c04282a5005e 0x274c222898700ee 0x81416989b3066e) (w 0x16cc017401d8012 0xacc1a8802f858a 0x21401a84070bd2 0xb0412b8077012e)) (q (w 0x8dc01585e70bc6 0x24102801d03aa 0xccc37782eb0ba2 0xb4c4d982bf0fa2) (w 0x178c2498256803b 0x7201cc2370067 0x76009802d15ee 0x217c3d385df0c7d))) (q (q (w 0x186c2be885d083a 0xf643588610ba2 0x2fc0e380a71891 0x111403b803d16ee) (w 0xafc3e88033046e 0x74529886b0a32 0x2bdc175802d0012 0x74c015401d8026)) (q (w 0xcdc4e983330dde 0xb4418d830e8057 0x8ec15880688067 0xf0c4bc82dd0486) (w 0x225c49089290b2e 0x814019833712d6 0x79201ec2d31366 0x352c0c789790b3e)))))) (q (q (q (q (q (w 0x464121823b0b2e 0x74c222802b022e 0xcdc4b589d304b6 0xb4c4d982050066) (w 0x1416681508083 0x121c2cb84010c8e 0xe9c3ea801b08be 0x26c410a83b909e2)) (q (w 0x2a2419b896b0666 0x105a021c00905a6 0x5ec228826f10f2 0x165c16d8979030a) (w 0x10c479807111de 0x1dc0488097010a 0xcc01e864f0082 0x2a244d9833712d6))) (q (q (w 0xf6004820505a6 0x11c2f9805701b9 0x106222817b0abe 0x19bc31c845f0915) (w 0x216c18982a51a06 0x941d9802708ce 0x16ec16d8041030a 0x25e456a86470066)) (q (w 0x21ac52482051a96 0x213c4308a5310ca 0x26cc19b896b007a 0x7400482d31512) (w 0xa82009c02d0026 0x7660883851a06 0x9619b89d31465 0xc1c1398237043e)))) (q (q (q (w 0x354a009c0090026 0xb60f981f105f2 0xa3201ec3c70099 0x336a020c33713a6) (w 0x3aa021cc55090e 0x117c22a4045846e 0x18c41de83b0808f 0x77c1c281590592)) (q (w 0x178c12a829704fa 0x2b9c2d28467046e 0x2410f8af70026 0x207402187ea8093) (w 0x1dc07a80850226 0x139460985928087 0x32ec163885f0a56 0x10c4358a53014e))) (q (q (w 0x17a41898237088a 0x297418b82b5064e 0x26cc02482a5070a 0x4e4004820505a6) (w 0x12610f81ef0026 0x4cc3088cb90085 0xbc3074043856e 0x94c2f18a4f0bd2)) (q (w 0xd4021835104ce 0x2bdc02482eb040a 0xb4c4d982bf0fa2 0x1dc5ed83a101ea) (w 0x2419986ef033a 0x217a017c0130272 0xca411880a71a06 0x120c5848592806b))))) (q (q (q (q (w 0x7415085cb0b9a 0x766088035070a 0xca422280a702b9 0xd615b8385046e) (w 0xd441338b050451 0x7442d8a53006a 0xbc28c8c1110d6 0x4c00482bf0fa2)) (q (w 0x2bdc024821b05d6 0x20a45a0882c803b 0x92017c317064e 0x87c0f98619046e) (w 0x1efc57b8113005e 0x4e400e83a1057e 0xea012c0090026 0x203c0e5885f09ce))) (q (q (w 0xc7c4a88321078a 0x294c2d685bd1486 0x21844358867040a 0x1f444b58025109e) (w 0xafc19b87a30f7e 0x961728009003a 0xc5c1948b411051 0xa941c28329105a)) (q (w 0x8dc12586110b4a 0xbe15f87bf056e 0x2bdc017826706b1 0x741d080250226) (w 0xbe00480130272 0x16b201ac359056d 0x169464081c70f06 0xafc3df8867046e)))) (q (q (q (w 0x74012802f006a 0x10200ecaf70012 0x141459f845b00ee 0x103c26582a5075a) (w 0x1a44331851b0852 0x26a411b82670d2a 0x243bc86010006 0xc43ff400395ee)) (q (w 0x1fac52181cb076a 0xcdc4b580091c62 0x179c0e1829a804b 0x208c182402f84c2) (w 0x70c217881f101a 0x1694152828904da 0x1d2c012802f046e 0x22c08b800f0332))) (q (q (w 0x67403b821d040a 0x1bbc5ed8af705ce 0xc1d081130666 0x74009813901ea) (w 0x11f4447400f8012 0xc19b896b001e 0x84a007c01d0026 0x5cc2038a4f15a6)) (q (w 0x71c40e402595ce 0x44c5ed800f0ff6 0x3d419983a10dde 0x3e00981390012) (w 0xa9411b80c10545 0x9f2017c28f0522 0x814222802f046e 0x108c288403184c2))))))) (q (q (q (q (q (q (w 0x217422f83e9044a 0xebc012845b08ba 0xc43385bd1486 0x984009813915ee) (w 0xafc3d183330eda 0xe004833712d6 0x4ec012c0bf1891 0xc5bb81c7101e)) (q (w 0xcdc4e9803100ee 0x984004800f040a 0x1fc401e4003803a 0x6c2438d4b0786) (w 0xee410284f10faa 0xcdc4b58215074e 0x132007c009040a 0x1fc46a583c30b7e))) (q (q (w 0x16d200ec205100a 0x223c0b58ad5007a 0xd6102833712d6 0x740e38263104d) (w 0xcdc4b5800f006a 0xe840898bdb01ea 0x1bbc0ce808b00ee 0xc10281390666)) (q (w 0xf0a007c0090026 0x23cc43c8d4b007a 0xcdc4b58205001e 0x67404583a101ea) (w 0x4e400183330dde 0x612007c0090026 0x193c4bc864705b6 0xb4c5448655088a)))) (q (q (q (w 0xab201dc33712d6 0x9c5d08313062e 0x26cc233803b054a 0x16ec10283c305a6) (w 0x9e19b896b1a96 0x149c209829502fd 0x117c241806b185a 0x1dc1d8845d1b9a)) (q (w 0x29244308cf3004e 0x25ac6a585bb10d6 0x21941e183af066e 0x12b411a403d840a) (w 0x119c4c98621004a 0x26c416580130272 0x8141e183c70666 0x218401b823b03ca))) (q (q (w 0x2a244358a490caa 0x219c2e0884f05a6 0xcdc4b588651a96 0x106004800f0006) (w 0x1dc14285fb08ad 0xdc4e483e90082 0x2b5c009803d10ce 0xebc4358a49066e)) (q (w 0x81400188650786 0x20ba01bc009001e 0x10f401281c31a66 0xecc430803b16ea) (w 0x216c00482050786 0x21944358a49006e 0x562007c00f0006 0xae461680ed08b2))))) (q (q (q (q (w 0x93c1718dd90182 0x9603b81d901e6 0x204401bc2dd0785 0x71c11b88271046) (w 0xd4016801d056e 0xcdc4b58261004a 0x81404581130cf2 0xe845ed80f5033a)) (q (w 0x2416589810272 0x984177804a803b 0xdc11b8031004a 0x213c4308865040a) (w 0x4c0078679003a 0xc00482cb13fa 0xb401082b68007 0x774140400f84c2))) (q (q (w 0xb8c0f980a28027 0x4a00ec1510502 0xb5400480670a0e 0x325c4e240218006) (w 0x27044e18a470e82 0xc16a8012806b 0x6a403b8444806f 0xa0411b8009024a)) (q (w 0x2762003c003000e 0x27c40a8403d80da 0x82020c009000a 0xc02010c003036e) (w 0xa016c02d05c6 0x24c07c4043836e 0x6d414081af046e 0xb419989b10006)))) (q (q (q (w 0xb601080430012 0x76414380450181 0x2a7422140438012 0x19404981a9040a) (w 0xc14081af0026 0xb2c39183331362 0xb402181b70012 0x8600181b50042)) (q (w 0x48c0d481b700cd 0xc0048021001a 0x2241484007800e 0x1e8c69a872e801b) (w 0x2240174021857e 0x8447687ff040a 0x56c1c3865d018a 0xb2c4fe8af702d2))) (q (q (w 0x6dc00381710012 0x81400640218006 0x6d424f88ed0ffe 0x8453487f5046e) (w 0x26c457b815b02da 0x2416589fd0666 0xc0db800702e2 0x94102802e801b)) (q (w 0x3e16589fd001e 0x29a413d81b5093d 0x26c40db800d001e 0x56c09c80090666) (w 0xc003817102d2 0xb2c4fe8030800f 0xc2a006c1a900ee 0x8dc222400f880e)))))) (q (q (q (q (q (w 0xa405b402184fe 0x145c2e8807f1ad2 0xe4222402594d2 0x1f440128913160e) (w 0x8430d8af7057e 0x1dc0068af7001e 0xdc0d781230352 0x1c0eb81b50012)) (q (w 0x2ac01e400d8006 0xa1c21b837113f2 0x3c00c82e8801f 0xc1308287046e) (w 0x2416589fd000e 0x114c26084e2801f 0xb6418588830ada 0x5440ef81a901e2))) (q (q (w 0x240028041035e 0x13ac403400583ae 0xa44228895f0186 0x1b411b8205048e) (w 0x6bc009828114d2 0xb4c35d82cb13fa 0xc0db80090036 0x340078005000e)) (q (w 0x4e001800703ae 0x27c1d780ab0b35 0x1aec4af845f1b76 0x2bcc515401985a6) (w 0x644ea82051042 0x10dc0d78a690026 0x1400d82cb0e46 0x6d40eb8009001e)))) (q (q (q (w 0x4e0018007001a 0x8444af86211a95 0x27f40818205051e 0x29a416986bb0596) (w 0x165c1d78ad48033 0x1aec4af845f1b76 0x9a010c01b05a6 0x844848913149a)) (q (w 0x29a40d480770032 0x6dc00981af0246 0x3400d800f000a 0x1c001800903ae) (w 0x22642f4869e800b 0x78415185e318ca 0x79c0f581e9194a 0x5b414981df03ba))) (q (q (w 0xc0b8816902b6 0xa8c2ef8c78801b 0x38d428b400f84c2 0xb8c0078a690666) (w 0x116c1f480cd03de 0xef40db81b515a6 0x2400680b1024a 0x5a40ad8139000e)) (q (w 0x36001800502e2 0x257c1d783e9008d 0xa4c652859b0a22 0x56c0b6813904e2) (w 0x5c4199876d02d2 0x3c058803e801f 0x140b68171001a 0x6ec00380030012))))) (q (q (q (q (w 0x2c001c0010006 0x1e1c98002800b 0xa004c38f0005 0x54001400b8022) (w 0x3e1c88002801b 0xa008c8750005 0x3402f401391ae 0x234a00ac00b000a)) (q (w 0x6600180070252 0x257c01a82bb1949 0x1d6441a802a8037 0x6446784650666) (w 0xc3a088cb11a6 0x8600680050016 0x7dc012c1cd002d 0x4dc01080050006))) (q (q (w 0x2c00188590e82 0x233a010c00d000a 0x234c2328019106a 0x8c4f140198006) (w 0xf6a011c00311a6 0x257c03e819b0a5a 0x23401188cf14b6 0xccc37787590032)) (q (w 0x1d0446588d308ca 0x840ed88dd10b2 0x2c00180130022 0x9200cc00d000a) (w 0xc2948139086a 0x8e0078007000a 0x7e001801f04b5 0x216404080af0001)))) (q (q (q (w 0xb5c07083330eb2 0xc0ed88dd07e2 0x8c467801f011a 0x8400c800310b2) (w 0x6a00cc0031196 0x26c4469846505be 0x232c3a080190666 0x34002800b002a)) (q (w 0x6e00780070006 0x6600d81bb0031 0x5a00dc0730005 0x6c00e401f826a) (w 0x2c46580f50272 0xc42c8003001a 0xccc37781b0803b 0x860058015001a))) (q (q (w 0x21c00f4023800a 0xc00c88cb00ee 0x740118015000a 0x132200ec00310b2) (w 0x162c1ba851101ce 0x118c3b681ad194a 0x15d400b883508c2 0x233c1f883330eb2)) (q (w 0x6c46e801d05be 0x4400988d31196 0xc00680050016 0x23a200fc00f000e) (w 0x662012cca50576 0x20ec03d82af028a 0x232c0d981ad1036 0x234c00e82df119e)))))))) (q (q (q (w 0x1c00180130022 0x49c0478095001e 0x1400588cb003e 0x159a00fc003001a) (w 0x171401d85d71c4a 0x186c61985970066 0xb4c35d82cb0e46 0xecc41a82d701c2)) (q (w 0xb7c46783f10896 0x81446583330eb2 0x237400e84450476 0x4c00880190036) (w 0x400780070006 0x40dc81268003 0x14005801d003e 0x600e8309001a))) (q (q (w 0xbd40114011886e 0x4e00780090002 0x233c2bb802512bd 0x2c00a88d305be) (w 0x1c001800d000a 0x117c6f54007801e 0x1e0018001000e 0xaac2338d4501f9)) (q (w 0xaa405285bd002e 0x240008013000e 0x440028003001e 0x117400040038612) (w 0x8403b800f0012 0x50006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h27 h31 h51 h55 h60 h61 h80 h95 h96 h107 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have good : Claims4 f s2577915 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3910,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u51 (R u27 Z926 27) 51),Z1881,Z2781⟩,⟨⟨Z306,Z3999,Z306,Z306⟩,Z1129,Z2044,(R Z3198 u61 61)⟩,⟨⟨(R Z484 u2 2),Z4128,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1331 82),Z2276,Z3522⟩,⟨Z690,(R u96 (R u80 Z1646 80) 96),Z2446,Z3784⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3931,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),(R u34 Z1917 34),Z2878⟩,⟨⟨Z333,Z4022,Z333,Z333⟩,(R (R Z1180 u95 95) u119 119),Z2083,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨(R u107 Z547 107),Z4151,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u60 (R u27 Z1404 27) 60),(R Z2324 u111 111),Z3578⟩,⟨(R Z750 u31 31),(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3823⟩⟩,⟨⟨⟨Z173,Z3952,Z173,Z173⟩,Z1038,Z1971,Z2922⟩,⟨⟨Z356,Z4060,Z356,Z356⟩,Z1224,(R u98 Z2145 98),Z3337⟩,⟨Z622,Z1481,Z2344,Z3639⟩,⟨(R u80 Z816 80),Z1799,(R u51 Z2654 51),Z3859⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3973,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1075,Z2013,(R Z3017 u124 124)⟩,⟨⟨(R u1 Z420 1),Z4096,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1283 u91 91) u121 121),(R u123 (R u107 Z2216 107) 123),Z3451⟩,⟨Z651,(R Z1526 u32 32),Z2370,Z3697⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),(R (R Z2747 u119 119) u125 125),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3915 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u51 (R u27 Z937 27) 51),Z1893,Z2788⟩,⟨⟨Z310,Z4004,Z310,Z310⟩,Z1141,Z2051,Z3220⟩,⟨⟨(R Z510 u66 66),Z4133,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u27 Z1344 27),Z2285,Z3538⟩,⟨(R u80 Z700 80),(R u34 (R u1 Z1666 1) 34),(R Z2460 u16 16),Z3791⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3936,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1007 82),(R u98 Z1936 98),(R Z2884 u55 55)⟩,⟨⟨Z340,Z4027,Z340,Z340⟩,Z1188,(R u107 Z2094 107),Z3318⟩,⟨⟨Z565,Z4161,Z565,Z565⟩,(R u96 Z1437 96),(R (R Z2328 u111 111) u125 125),Z3593⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98),Z3830⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3957,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1046,(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z376,Z4079,Z376,Z376⟩,(R u96 Z1228 96),(R u98 Z2157 98),Z3363⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),Z2356,Z3647⟩,⟨(R u80 Z821 80),(R u34 Z1810 34),(R u60 Z2665 60),Z3863⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3978 u121 121),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1082 18),Z2021,(R u60 Z3086 60)⟩,⟨⟨(R u1 Z426 1),Z4102,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),Z2236,Z3462⟩,⟨Z656,(R u96 Z1530 96),Z2377,Z3735⟩,⟨(R u82 Z902 82),Z1852,Z2753,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3920,(R u65 Z30 65),(R u65 Z30 65)⟩,Z970,Z1901,Z2799⟩,⟨⟨Z317,Z4010,Z317,Z317⟩,(R (R Z1155 u31 31) u55 55),Z2057,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u27 Z515 27),(R Z4138 u121 121),(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R (R u27 Z1364 27) u31 31) u59 59),(R Z2300 u61 61),Z3543⟩,⟨Z724,(R u98 (R u65 Z1692 65) 98),(R u80 Z2479 80),Z3805⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u98 Z1943 98),Z2901⟩,⟨⟨Z344,Z4033,Z344,Z344⟩,Z1212,(R u34 Z2119 34),Z3323⟩,⟨(R Z590 u16 16),Z1455,Z2332,Z3598⟩,⟨(R u80 Z807 80),(R u51 Z1752 51),(R u51 Z2610 51),Z3835⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3962,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1058,Z1991,(R u60 Z2968 60)⟩,⟨⟨(R u80 Z388 80),Z4085,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u27 Z1239 27),(R u107 Z2198 107),Z3412⟩,⟨Z633,Z1500,Z2361,Z3670⟩,⟨Z830,(R u34 Z1815 34),Z2700,Z3873⟩⟩,⟨⟨⟨Z261,Z3985,Z261,Z261⟩,(R u18 Z1094 18),Z2029,(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨(R u65 Z446 65),Z4107,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1308 18),(R u60 Z2242 60),Z3467⟩,⟨Z660,Z1536,(R u63 Z2390 63),Z3745⟩,⟨(R u82 Z909 82),Z1866,Z2761,Z3898⟩⟩⟩,⟨⟨⟨⟨Z88,Z3926,Z88,Z88⟩,(R u18 Z983 18),(R u34 Z1910 34),Z2805⟩,⟨⟨Z323,Z4016,Z323,Z323⟩,(R Z1176 u95 95),Z2063,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u27 Z529 27),Z4145,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u27 Z1397 27),Z2309,Z3572⟩,⟨(R Z746 u16 16),(R u34 (R Z1729 u2 2) 34),(R (R Z2538 u115 115) u121 121),Z3810⟩⟩,⟨⟨⟨Z139,Z3947,Z139,Z139⟩,Z1025,Z1959,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z348,Z4055,Z348,Z348⟩,(R u96 Z1216 96),(R u34 Z2131 34),Z3328⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),Z2339,Z3632⟩,⟨(R u80 Z812 80),Z1779,(R (R (R u51 Z2620 51) u55 55) u59 59),Z3841⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3968,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1069,(R (R Z2008 u111 111) u119 119),Z3010⟩,⟨⟨(R u1 Z408 1),Z4090,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u27 Z1248 27),(R u123 (R u107 Z2206 107) 123),Z3434⟩,⟨Z645,Z1509,Z2365,Z3686⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3877⟩⟩,⟨⟨⟨Z302,Z3993,Z302,Z302⟩,(R u82 Z1113 82),Z2040,Z3177⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,(R u82 Z1323 82),(R u107 Z2254 107),Z3496⟩,⟨Z666,Z1546,(R u63 Z2402 63),Z3761⟩,⟨(R u82 (R Z916 u66 66) 82),Z1874,Z2768,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3911,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u27 Z934 27),Z1882,Z2782⟩,⟨⟨Z307,Z4000,Z307,Z307⟩,Z1130,Z2045,(R Z3199 u61 61)⟩,⟨⟨Z486,Z4129,Z486,Z486⟩,(R u82 Z1332 82),Z2278,Z3524⟩,⟨(R Z692 u16 16),(R u96 (R u80 Z1649 80) 96),Z2456,Z3786⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3932,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z998 82),(R u34 Z1918 34),(R Z2880 u55 55)⟩,⟨⟨Z334,Z4024,Z334,Z334⟩,(R (R Z1181 u95 95) u119 119),(R Z2086 u43 43),(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨(R u107 Z551 107),Z4152,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u60 Z1410 60),(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨(R u80 Z751 80),(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3826⟩⟩,⟨⟨⟨Z174,Z3953,Z174,Z174⟩,Z1039,(R Z1979 u55 55),Z2932⟩,⟨⟨Z363,Z4061,Z363,Z363⟩,(R u96 Z1225 96),(R u98 Z2148 98),Z3339⟩,⟨Z624,Z1490,Z2345,Z3641⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1800 34),(R u60 (R u51 Z2655 51) 60),Z3860⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3974,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,Z2016,(R u60 Z3082 60)⟩,⟨⟨(R u1 Z421 1),(R Z4097 u121 121),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1285 u91 91) u121 121),(R (R u107 Z2218 107) u111 111),Z3452⟩,⟨Z652,(R u96 Z1527 96),Z2371,Z3703⟩,⟨(R u18 Z894 18),(R u98 Z1840 98),(R (R Z2748 u119 119) u125 125),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3917,(R u65 Z27 65),(R u65 Z27 65)⟩,Z949,Z1894,Z2789⟩,⟨⟨Z314,Z4007,Z314,Z314⟩,(R (R Z1151 u31 31) u55 55),Z2052,Z3222⟩,⟨⟨(R Z511 u66 66),Z4134,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u27 Z1349 27),Z2294,Z3539⟩,⟨(R u80 Z701 80),(R u34 (R u1 Z1668 1) 34),(R Z2461 u16 16),Z3792⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3937 u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1008 82),(R u98 Z1937 98),Z2885⟩,⟨⟨Z341,Z4029,Z341,Z341⟩,Z1192,(R u107 Z2103 107),Z3319⟩,⟨⟨Z569,(R Z4162 u121 121),Z569,Z569⟩,(R (R Z1444 u91 91) u124 124),Z2329,Z3594⟩,⟨(R u80 Z804 80),(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98),Z3831⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3958 u121 121),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1048,(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z377 u16 16),Z4080,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1231,(R u98 Z2160 98),Z3385⟩,⟨Z630,(R (R Z1497 u95 95) u125 125),Z2357,Z3651⟩,⟨(R u96 (R u80 Z822 80) 96),(R u34 Z1811 34),Z2692,Z3864⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3980,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),Z2025,(R u60 Z3087 60)⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1299 18),(R u60 Z2239 60),Z3463⟩,⟨Z657,Z1532,Z2380,Z3738⟩,⟨(R u82 Z903 82),Z1854,Z2755,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z972 18),Z1903,Z2800⟩,⟨⟨Z318,(R Z4011 u121 121),Z318,Z318⟩,Z1156,Z2059,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u27 Z518 27),Z4140,(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R (R u27 Z1366 27) u31 31) u59 59),(R Z2301 u61 61),Z3545⟩,⟨Z735,(R u98 (R u65 Z1694 65) 98),(R (R Z2482 u111 111) u128 128),Z3806⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3942,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z345,Z4051,Z345,Z345⟩,(R u96 Z1213 96),(R u34 Z2122 34),Z3324⟩,⟨(R u80 Z592 80),Z1464,Z2333,Z3604⟩,⟨(R u80 Z808 80),(R u51 Z1765 51),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3963,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1063,Z1997,(R u60 Z2969 60)⟩,⟨⟨(R u80 Z399 80),Z4086,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1242,(R u123 (R u107 Z2199 107) 123),Z3417⟩,⟨Z634,Z1506,Z2362,Z3680⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2706,Z3874⟩⟩,⟨⟨⟨Z262,Z3986,Z262,Z262⟩,(R u82 Z1103 82),Z2031,(R u60 (R Z3093 u59 59) 60)⟩,⟨⟨(R u65 Z449 65),Z4109,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),(R u60 Z2243 60),Z3488⟩,⟨Z663,(R u96 Z1539 96),(R u63 Z2392 63),Z3756⟩,⟨(R u82 Z910 82),Z1867,Z2762,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3927,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z985 18),(R u34 Z1911 34),Z2859⟩,⟨⟨Z330,Z4018,Z330,Z330⟩,(R (R Z1177 u95 95) u119 119),Z2064,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨(R Z534 u43 43),Z4146,(R Z534 u43 43),(R Z534 u43 43)⟩,(R u60 (R u27 Z1398 27) 60),Z2311,Z3574⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1730 98),Z2541,Z3813⟩⟩,⟨⟨⟨Z146,Z3948,Z146,Z146⟩,Z1027,Z1962,(R Z2911 u128 128)⟩,⟨⟨Z349,Z4056,Z349,Z349⟩,(R u96 Z1217 96),(R u34 Z2134 34),Z3331⟩,⟨Z619,(R (R Z1473 u31 31) u61 61),Z2341,Z3633⟩,⟨(R u96 (R u80 Z813 80) 96),(R u107 Z1781 107),Z2647,Z3848⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3969,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1070,(R (R Z2009 u111 111) u119 119),(R (R Z3012 u121 121) u124 124)⟩,⟨⟨(R u1 Z411 1),Z4093,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1251 27),(R u123 (R u107 Z2210 107) 123),Z3437⟩,⟨Z647,Z1510,Z2367,Z3688⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3879⟩⟩,⟨⟨⟨Z303,Z3994,Z303,Z303⟩,(R u82 Z1115 82),Z2041,Z3194⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,(R u82 Z1325 82),(R u107 Z2256 107),Z3508⟩,⟨Z669,Z1551,Z2435,Z3762⟩,⟨Z917,Z1875,Z2776,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3913,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u51 (R u27 Z935 27) 51),Z1886,Z2783⟩,⟨⟨Z308,Z4002,Z308,Z308⟩,Z1132,Z2046,(R Z3200 u61 61)⟩,⟨⟨Z492,(R Z4130 u121 121),Z492,Z492⟩,Z1337,Z2280,Z3525⟩,⟨(R Z694 u16 16),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2458 u16 16),Z3787⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3933,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z999 82),(R u34 Z1922 34),(R Z2881 u55 55)⟩,⟨⟨Z335,Z4025,Z335,Z335⟩,Z1182,(R Z2088 u43 43),(R u63 Z3272 63)⟩,⟨⟨(R u107 Z556 107),Z4158,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u60 Z1414 60),(R (R Z2326 u111 111) u125 125),Z3589⟩,⟨(R u80 Z752 80),(R u98 Z1737 98),(R u98 (R u82 Z2577 82) 98),Z3828⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3954,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1043,(R Z1981 u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z374 u16 16),(R Z4062 u121 121),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u96 Z1226 96),(R u98 Z2151 98),Z3341⟩,⟨Z625,(R Z1494 u95 95),Z2349,Z3642⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z1801 34),(R u60 (R u51 Z2656 51) 60),Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3976,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),Z2019,(R u60 Z3084 60)⟩,⟨⟨(R u1 Z423 1),(R Z4098 u121 121),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,Z2223,Z3456⟩,⟨Z653,(R u96 Z1528 96),Z2374,Z3706⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),(R (R Z2750 u119 119) u125 125),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3918,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z965 u91 91) u115 115),Z1898,Z2793⟩,⟨⟨Z315,Z4008,Z315,Z315⟩,(R (R Z1153 u31 31) u55 55),Z2054,Z3223⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,(R u27 Z1355 27),(R Z2297 u61 61),Z3540⟩,⟨(R u80 Z710 80),(R u34 (R u1 Z1669 1) 34),(R u80 Z2474 80),Z3801⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3939,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),(R u98 Z1938 98),Z2897⟩,⟨⟨Z342,Z4030,Z342,Z342⟩,(R Z1208 u32 32),(R Z2115 u121 121),Z3320⟩,⟨⟨Z574,Z4164,Z574,Z574⟩,Z1447,Z2330,Z3595⟩,⟨(R u80 Z805 80),(R u98 (R Z1745 u66 66) 98),(R u51 Z2597 51),Z3832⟩⟩,⟨⟨⟨Z194,Z3960,Z194,Z194⟩,Z1051,Z1985,Z2965⟩,⟨⟨(R Z378 u16 16),Z4083,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1235,(R u98 Z2161 98),Z3392⟩,⟨Z631,(R Z1498 u125 125),Z2358,Z3661⟩,⟨(R u96 (R u80 Z823 80) 96),(R u34 Z1812 34),(R (R Z2695 u115 115) u124 124),Z3866⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3981,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),Z2026,(R u60 Z3089 60)⟩,⟨⟨(R u65 Z440 65),Z4105,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1303 18),(R u60 Z2240 60),Z3464⟩,⟨Z658,Z1533,Z2381,Z3739⟩,⟨(R u82 Z906 82),Z1855,Z2756,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z974 18),Z1905,Z2802⟩,⟨⟨Z319,(R Z4012 u121 121),Z319,Z319⟩,Z1158,Z2060,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u27 Z520 27),Z4143,(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2302 u61 61),Z3553⟩,⟨Z737,(R u98 (R u65 Z1695 65) 98),Z2488,Z3808⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3943,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z346,Z4052,Z346,Z346⟩,Z1214,(R u34 Z2125 34),Z3325⟩,⟨(R u80 Z596 80),(R (R Z1469 u31 31) u61 61),Z2335,Z3613⟩,⟨(R u96 (R u80 Z809 80) 96),(R Z1768 u43 43),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3839⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3965,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1064,(R (R Z2005 u111 111) u119 119),Z2972⟩,⟨⟨Z402,Z4088,Z402,Z402⟩,Z1245,(R u123 (R u107 Z2204 107) 123),Z3427⟩,⟨Z637,Z1507,Z2363,Z3683⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2707,Z3875⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3990,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1107 82),Z2034,(R u60 (R Z3094 u59 59) 60)⟩,⟨⟨(R u65 Z450 65),Z4110,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),(R u107 Z2250 107),Z3489⟩,⟨Z664,(R u96 Z1541 96),(R u63 Z2396 63),Z3758⟩,⟨(R u82 Z912 82),Z1868,Z2763,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3928,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z986 18),(R u34 Z1912 34),Z2871⟩,⟨⟨Z331,Z4020,Z331,Z331⟩,(R Z1178 u119 119),Z2070,(R u63 Z3266 63)⟩,⟨⟨(R u107 Z542 107),(R Z4147 u121 121),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u27 Z1402 27),Z2320,Z3575⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1731 98),(R u34 (R u18 Z2551 18) 34),Z3816⟩⟩,⟨⟨⟨Z158,Z3949,Z158,Z158⟩,Z1032,Z1965,Z2920⟩,⟨⟨Z352,Z4057,Z352,Z352⟩,Z1218,(R u34 Z2135 34),Z3333⟩,⟨Z620,Z1478,Z2342,Z3635⟩,⟨(R u80 Z814 80),(R u107 Z1790 107),(R u60 (R u51 Z2652 51) 60),Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3971,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1072,(R (R Z2010 u111 111) u119 119),(R (R Z3013 u121 121) u124 124)⟩,⟨⟨(R u1 Z414 1),Z4094,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1260,(R u107 Z2211 107),Z3439⟩,⟨Z648,Z1519,Z2368,Z3690⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨Z304,Z3997,Z304,Z304⟩,(R u82 Z1120 82),Z2042,Z3196⟩,⟨⟨Z460,Z4125,Z460,Z460⟩,(R u82 Z1328 82),(R u107 Z2258 107),Z3517⟩,⟨Z678,(R u96 Z1643 96),Z2436,Z3763⟩,⟨(R u27 Z922 27),Z1877,Z2778,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u51 Z936 51),Z1892,Z2787⟩,⟨⟨Z309,Z4003,Z309,Z309⟩,Z1135,Z2047,(R Z3201 u61 61)⟩,⟨⟨(R Z506 u66 66),Z4132,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u27 Z1343 27),Z2281,Z3536⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1663 1) 34),(R Z2459 u16 16),Z3789⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3935,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),(R u98 Z1932 98),(R Z2883 u55 55)⟩,⟨⟨Z336,Z4026,Z336,Z336⟩,Z1185,(R u107 Z2091 107),Z3317⟩,⟨⟨(R Z559 u91 91),(R Z4159 u121 121),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u96 Z1432 96),(R Z2327 u125 125),Z3591⟩,⟨(R u80 Z755 80),(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z3829⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3956,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1044,(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z375 u16 16),Z4064,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1227,(R u98 Z2154 98),Z3359⟩,⟨Z626,(R (R Z1495 u95 95) u125 125),Z2354,Z3644⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z1802 34),(R u60 Z2664 60),Z3862⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3977,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),Z2020,(R u60 Z3085 60)⟩,⟨⟨(R u1 Z424 1),Z4101,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1290 18),(R u60 Z2235 60),Z3460⟩,⟨Z654,(R u96 Z1529 96),Z2375,Z3733⟩,⟨(R u82 Z901 82),Z1850,(R (R Z2752 u119 119) u125 125),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3919,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z967 u91 91) u115 115),Z1900,Z2794⟩,⟨⟨Z316,Z4009,Z316,Z316⟩,(R (R Z1154 u31 31) u55 55),Z2055,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z513,Z4137,Z513,Z513⟩,(R (R (R u27 Z1363 27) u31 31) u59 59),(R Z2299 u61 61),Z3542⟩,⟨Z716,(R u98 (R u65 Z1689 65) 98),(R u80 Z2476 80),Z3803⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),(R u98 Z1942 98),Z2898⟩,⟨⟨Z343,(R Z4031 u121 121),Z343,Z343⟩,(R u96 Z1210 96),Z2117,Z3321⟩,⟨⟨(R Z588 u16 16),(R Z4166 u121 121),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1453,Z2331,Z3596⟩,⟨(R u96 (R u80 Z806 80) 96),Z1746,(R u51 Z2598 51),Z3833⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3961,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1053,Z1988,(R u60 Z2966 60)⟩,⟨⟨(R u80 Z387 80),Z4084,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u27 Z1236 27),Z2166,Z3397⟩,⟨Z632,(R (R Z1499 u95 95) u125 125),Z2359,Z3665⟩,⟨(R u80 Z825 80),(R u34 Z1813 34),(R (R Z2697 u115 115) u124 124),Z3868⟩⟩,⟨⟨⟨Z249,Z3982,Z249,Z249⟩,(R u18 Z1089 18),Z2028,(R u60 Z3091 60)⟩,⟨⟨(R u65 Z443 65),Z4106,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),Z2241,Z3465⟩,⟨Z659,Z1535,(R u63 Z2385 63),Z3741⟩,⟨(R u82 Z907 82),Z1862,Z2757,Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3924,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z981 18),(R u34 Z1906 34),Z2804⟩,⟨⟨Z320,Z4015,Z320,Z320⟩,Z1167,Z2061,(R u63 Z3235 63)⟩,⟨⟨(R u27 Z524 27),Z4144,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1394,Z2307,Z3560⟩,⟨(R (R Z745 u16 16) u31 31),(R u34 Z1719 34),(R u51 Z2499 51),Z3809⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,Z1958,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z347,Z4053,Z347,Z347⟩,Z1215,(R u34 Z2128 34),Z3327⟩,⟨Z615,(R (R Z1470 u31 31) u61 61),Z2337,Z3620⟩,⟨(R u96 (R u80 Z811 80) 96),(R u107 Z1777 107),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3840⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3967,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1065,(R Z2006 u111 111),Z2990⟩,⟨⟨Z406,Z4089,Z406,Z406⟩,(R u27 Z1247 27),(R u107 Z2205 107),Z3432⟩,⟨Z643,Z1508,Z2364,Z3684⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3876⟩⟩,⟨⟨⟨Z300,Z3992,Z300,Z300⟩,(R u82 Z1109 82),Z2039,(R u60 (R Z3096 u59 59) 60)⟩,⟨⟨(R u65 Z452 65),(R Z4111 u121 121),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),(R u107 Z2253 107),Z3495⟩,⟨Z665,(R u96 Z1542 96),(R u63 Z2398 63),Z3760⟩,⟨(R u82 Z914 82),Z1872,Z2767,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3930,(R u1 Z92 1),(R u1 Z92 1)⟩,Z995,(R u34 Z1916 34),Z2872⟩,⟨⟨Z332,Z4021,Z332,Z332⟩,(R (R Z1179 u95 95) u119 119),Z2074,(R u63 Z3267 63)⟩,⟨⟨(R u107 Z545 107),(R Z4148 u121 121),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u60 (R u27 Z1403 27) 60),(R (R Z2323 u111 111) u125 125),Z3577⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1732 98),(R u34 (R u18 Z2557 18) 34),Z3817⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3951,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1037,Z1969,Z2921⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,(R u96 Z1223 96),(R u34 Z2137 34),Z3335⟩,⟨Z621,Z1479,Z2343,Z3637⟩,⟨(R u96 (R u80 Z815 80) 96),(R Z1795 u115 115),(R u51 Z2653 51),Z3858⟩⟩,⟨⟨⟨Z218,Z3972,Z218,Z218⟩,Z1074,Z2011,(R (R Z3015 u121 121) u124 124)⟩,⟨⟨(R u1 Z417 1),Z4095,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1267,(R u123 (R u107 Z2212 107) 123),Z3445⟩,⟨Z650,(R Z1521 u32 32),Z2369,Z3691⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),Z2736,Z3881⟩⟩,⟨⟨⟨Z305,Z3998,Z305,Z305⟩,(R u82 Z1121 82),Z2043,Z3197⟩,⟨⟨Z471,Z4126,Z471,Z471⟩,(R u82 Z1329 82),(R Z2275 u124 124),Z3521⟩,⟨Z681,(R u96 (R u80 Z1644 80) 96),Z2437,Z3764⟩,⟨(R u51 Z924 51),Z1880,Z2779,Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
