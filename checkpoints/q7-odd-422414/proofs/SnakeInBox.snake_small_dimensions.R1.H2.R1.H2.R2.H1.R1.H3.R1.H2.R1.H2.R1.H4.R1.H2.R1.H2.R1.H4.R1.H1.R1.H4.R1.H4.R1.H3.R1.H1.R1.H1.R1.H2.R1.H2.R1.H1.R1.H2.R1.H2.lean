import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s1640415 : Store4 := (node (node (node (node (node (lf 1138823) (lf 129207784521898) (lf 1138823) (lf 1138823)) (node (lf 2080587790) (lf 138548129792016) (lf 2080587790) (lf 2080587790)) (node (lf 66524279136281) (lf 786518) (lf 66524279136281) (lf 66524279136281)) (lf 1712209)) (node (node (lf 11476885643) (lf 132506722107568) (lf 11476885643) (lf 11476885643)) (node (lf 1515687) (lf 12885426206) (lf 1515687) (lf 1515687)) (node (lf 103916399648939) (lf 133057014022256) (lf 103916399648939) (lf 103916399648939)) (lf 48384350666774)) (node (node (lf 114909770817679) (lf 138554908754132) (lf 114909770817679) (lf 114909770817679)) (node (lf 26391433494542) (lf 13087719478) (lf 26391433494542) (lf 26391433494542)) (lf 106115489988768) (lf 16980353229)) (node (node (lf 83573018345606) (lf 1024113) (lf 83573018345606) (lf 83573018345606)) (node (lf 133603213631667) (lf 126456722931776) (lf 133603213631667) (lf 133603213631667)) (lf 14564270279) (lf 16175145191))) (node (node (node (lf 1597579) (lf 139104127639757) (lf 1597579) (lf 1597579)) (node (lf 106113677861009) (lf 13087473688) (lf 106113677861009) (lf 106113677861009)) (node (lf 12416639129) (lf 15435874400) (lf 12416639129) (lf 12416639129)) (lf 132505178579089)) (node (node (lf 112159850864778) (lf 134706483716275) (lf 112159850864778) (lf 112159850864778)) (node (lf 1908913) (lf 786462) (lf 1908913) (lf 1908913)) (node (lf 103366643826842) (lf 138554706460786) (lf 103366643826842) (lf 103366643826842)) (lf 66526426882073)) (node (node (lf 12013723795) (lf 136905641107641) (lf 12013723795) (lf 12013723795)) (node (lf 96768768655502) (lf 131953610063926) (lf 96768768655502) (lf 96768768655502)) (lf 1728707) (lf 63229100089443)) (node (node (lf 7969822190145161576584) (lf 991329) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 133053390676114) (lf 138551351017536) (lf 133053390676114) (lf 133053390676114)) (lf 1663051) (lf 16712081641))) (node (node (node (lf 10134610055) (lf 138554573168844) (lf 10134610055) (lf 10134610055)) (node (lf 56628540203047) (lf 131951596797976) (lf 56628540203047) (lf 56628540203047)) (node (lf 16711688377) (lf 16643981408) (lf 16711688377) (lf 16711688377)) (lf 16309199059)) (node (node (lf 43432789811215) (lf 134156727894194) (lf 43432789811215) (lf 43432789811215)) (node (lf 129205167055019) (lf 16912449566) (lf 129205167055019) (lf 129205167055019)) (lf 106115557187741) (lf 119311240331416)) (node (node (lf 116558702747794) (lf 136904768684216) (lf 116558702747794) (lf 116558702747794)) (node (lf 132504104607919) (lf 12483035194) (lf 132504104607919) (lf 132504104607919)) (lf 1745091) (lf 133056612294850)) (node (node (lf 10537361547) (lf 794689) (lf 10537361547) (lf 10537361547)) (node (lf 30239925518358) (lf 16644595832) (lf 30239925518358) (lf 30239925518358)) (lf 1053954476615417994) (lf 59380809351210))) (node (node (node (lf 13490069641) (lf 132507057660081) (lf 13490069641) (lf 13490069641)) (node (lf 12282290311) (lf 10469769244) (lf 12282290311) (lf 12282290311)) (node (lf 32989308665898) (lf 138553901154406) (lf 32989308665898) (lf 32989308665898)) (lf 14832836821)) (node (node (lf 79174434898054) (lf 136905641320661) (lf 79174434898054) (lf 79174434898054)) (node (lf 128655344099466) (lf 131953073193006) (lf 128655344099466) (lf 128655344099466)) (lf 138551150198940) (lf 1728715)) (node (node (lf 47832447000599) (lf 139104597409980) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607889) (lf 13087801408) (lf 132504104607889) (lf 132504104607889)) (lf 1630279) (lf 1044962122311188646)) (node (node (lf 8117288054694580748428) (lf 9664462864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 101167352135846) (lf 15704342606) (lf 101167352135846) (lf 101167352135846)) (lf 15906513101) (lf 129207851638955)))) (node (node (node (node (lf 1204359) (lf 1941613) (lf 1204359) (lf 1204359)) (node (lf 2080555022) (lf 10200793112) (lf 2080555022) (lf 2080555022)) (node (lf 12953526455) (lf 16107044950) (lf 12953526455) (lf 12953526455)) (lf 62128917192783)) (node (node (lf 13624500363) (lf 63779392733234) (lf 13624500363) (lf 13624500363)) (node (lf 1368201) (lf 1597470) (lf 1368201) (lf 1368201)) (node (lf 103916399648923) (lf 136355548954736) (lf 103916399648923) (lf 103916399648923)) (lf 1777753)) (node (node (lf 7674638247921714299016) (lf 138555110105300) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 25841342136334) (lf 12214452278) (lf 25841342136334) (lf 25841342136334)) (lf 106115221553312) (lf 16980353181)) (node (node (lf 119307280507029) (lf 1024097) (lf 119307280507029) (lf 119307280507029)) (node (lf 102266796662930) (lf 128655746220096) (lf 102266796662930) (lf 102266796662930)) (lf 14564335817) (lf 136904835915977))) (node (node (node (lf 1597587) (lf 139104396091597) (lf 1597587) (lf 1597587)) (node (lf 88521156264080) (lf 10201186328) (lf 88521156264080) (lf 88521156264080)) (node (lf 16711622839) (lf 15704342624) (lf 16711622839) (lf 16711622839)) (lf 132505178546321)) (node (node (lf 112160656171146) (lf 134706483585203) (lf 112160656171146) (lf 112160656171146)) (node (lf 1908921) (lf 15435874334) (lf 1908921) (lf 1908921)) (node (lf 103366643761306) (lf 138555109113976) (lf 103366643761306) (lf 103366643761306)) (lf 66526963769369)) (node (node (lf 12013756563) (lf 136905574121688) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (lf 1859779) (lf 133606435250403)) (node (node (lf 1269787) (lf 991297) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 1597526) (lf 1499191) (lf 1499191)) (lf 15772262603) (lf 16712016073))) (node (node (node (lf 11208351879) (lf 1974385) (lf 11208351879) (lf 11208351879)) (node (lf 12282355879) (lf 136349643374616) (lf 12282355879) (lf 12282355879)) (node (lf 136902151184537) (lf 16912449632) (lf 136902151184537) (lf 136902151184537)) (lf 1089987672217763986)) (node (node (lf 43433863553039) (lf 134156727763122) (lf 43433863553039) (lf 43433863553039)) (node (lf 129205167022219) (lf 100067235512366) (lf 129205167022219) (lf 129205167022219)) (lf 139101174472891) (lf 1810643)) (node (node (lf 1237015) (lf 139104664527037) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 131953878499386) (lf 12953460881) (lf 12953460881)) (lf 1679561) (lf 57181517660198)) (node (node (lf 12550643867) (lf 9663922192) (lf 12550643867) (lf 12550643867)) (node (lf 101717107957927) (lf 16913031292) (lf 101717107957927) (lf 101717107957927)) (lf 14027432139) (lf 130307900334283))) (node (node (node (lf 10403045515) (lf 132506990739664) (lf 10403045515) (lf 10403045515)) (node (lf 15503646887) (lf 131951865233436) (lf 15503646887) (lf 15503646887)) (node (lf 32989308665882) (lf 131957099724906) (lf 32989308665882) (lf 32989308665882)) (lf 16443449557)) (node (node (lf 95667176464522) (lf 139104664576213) (lf 95667176464522) (lf 95667176464522)) (node (lf 1433647) (lf 136351119769646) (lf 1433647) (lf 1433647)) (lf 106115557105825) (lf 1663131)) (node (node (lf 47832447049751) (lf 139104597278908) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 12885540928) (lf 1466419) (lf 1466419)) (lf 56630687948871) (lf 127558852591782)) (node (node (lf 8117414155484147122316) (lf 128652524994576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101167352135830) (lf 16107044942) (lf 101167352135830) (lf 101167352135830)) (lf 15906611405) (lf 129758144512202)))) (node (node (node (node (lf 1597575) (lf 139104396091627) (lf 1597575) (lf 1597575)) (node (lf 88521223381137) (lf 100065759117336) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115288719513) (lf 16643981398) (lf 106115288719513) (lf 106115288719513)) (lf 53331750412305)) (node (node (lf 7453250302387237781643) (lf 63228495937586) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1908903) (lf 639006) (lf 1908903) (lf 1908903)) (node (lf 102816351084699) (lf 138554572243056) (lf 102816351084699) (lf 102816351084699)) (lf 66526963769431)) (node (node (lf 12013707411) (lf 136905641238745) (lf 12013707411) (lf 12013707411)) (node (lf 96768768688294) (lf 12214517814) (lf 96768768688294) (lf 96768768688294)) (lf 1630403) (lf 139103053652125)) (node (node (lf 119307817394327) (lf 1024065) (lf 119307817394327) (lf 119307817394327)) (node (lf 133053390700723) (lf 131954281152576) (lf 133053390700723) (lf 133053390700723)) (lf 15638077641) (lf 16712016103))) (node (node (node (lf 106662426919046) (lf 131957302051020) (lf 106662426919046) (lf 106662426919046)) (node (lf 105563922071696) (lf 10201251864) (lf 105563922071696) (lf 105563922071696)) (node (lf 136901614297241) (lf 16107044960) (lf 136901614297241) (lf 136901614297241)) (lf 114912656949392)) (node (node (lf 1171471) (lf 133605898215603) (lf 1171471) (lf 1171471)) (node (lf 1400875) (lf 16107044894) (lf 1400875) (lf 1400875)) (lf 1548349) (lf 136903762026649)) (node (node (lf 14161436819) (lf 136905574121656) (lf 14161436819) (lf 14161436819)) (node (lf 12953460911) (lf 138550679928886) (lf 12953460911) (lf 12953460911)) (lf 1646787) (lf 128658297348290)) (node (node (lf 32437673631771) (lf 925793) (lf 32437673631771) (lf 32437673631771)) (node (lf 30790016974870) (lf 1597536) (lf 30790016974870) (lf 30790016974870)) (lf 13758980235) (lf 1925227))) (node (node (node (lf 11208417415) (lf 7584194609) (lf 11208417415) (lf 11208417415)) (node (lf 11745419399) (lf 138548666662936) (lf 11745419399) (lf 11745419399)) (node (lf 16711622809) (lf 131956831289446) (lf 16711622809) (lf 16711622809)) (lf 14564368595)) (node (node (lf 43433863667727) (lf 2007157) (lf 43433863667727) (lf 43433863667727)) (node (lf 102266259726474) (lf 105564793733166) (lf 102266259726474) (lf 102266259726474)) (lf 139100906021021) (lf 1810587)) (node (node (lf 30238650343447) (lf 139104127525053) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174817457) (lf 136351925076026) (lf 16174817457) (lf 16174817457)) (lf 1745101) (lf 127558852821190)) (node (node (lf 12550627467) (lf 105562780467216) (lf 12550627467) (lf 12550627467)) (node (lf 101717107957911) (lf 786510) (lf 101717107957911) (lf 101717107957911)) (lf 15906480331) (lf 130307900334251))) (node (node (node (lf 11476787339) (lf 132506990739632) (lf 11476787339) (lf 11476787339)) (node (lf 100617059360903) (lf 136349911810076) (lf 100617059360903) (lf 100617059360903)) (node (lf 32989308600346) (lf 136355146301546) (lf 32989308600346) (lf 32989308600346)) (lf 14564368533)) (node (node (lf 95667176464518) (lf 139104933028053) (lf 95667176464518) (lf 95667176464518)) (node (lf 26391433527334) (lf 138550143057966) (lf 26391433527334) (lf 26391433527334)) (lf 106115490054320) (lf 120960373571738)) (node (node (lf 100615582834835) (lf 139104060407996) (lf 100615582834835) (lf 100615582834835)) (node (lf 63225878470707) (lf 12885606464) (lf 63225878470707) (lf 63225878470707)) (lf 109964519030918) (lf 1908841)) (node (node (lf 17044175241230) (lf 131951059927056) (lf 17044175241230) (lf 17044175241230)) (node (lf 101167352037526) (lf 16643981390) (lf 101167352037526) (lf 101167352037526)) (lf 15906480269) (lf 129758144512170)))) (node (node (node (node (lf 1204363) (lf 132507057873101) (lf 1204363) (lf 1204363)) (node (lf 106113677893785) (lf 105563317338136) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184567) (lf 16912449622) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192721)) (node (node (lf 112710479093899) (lf 134706483716307) (lf 112710479093899) (lf 112710479093899)) (node (lf 1515697) (lf 704542) (lf 1515697) (lf 1515697)) (node (lf 103366643826858) (lf 136355683172466) (lf 103366643826858) (lf 103366643826858)) (lf 53332287348761)) (node (node (lf 10403111059) (lf 136905641238713) (lf 10403111059) (lf 10403111059)) (node (lf 96768768688270) (lf 12214599734) (lf 96768768688270) (lf 96768768688270)) (lf 1663171) (lf 1859683)) (node (node (lf 6789122479188201341064) (lf 991345) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 133053122240658) (lf 136352327729216) (lf 133053122240658) (lf 133053122240658)) (lf 15638143177) (lf 136905372803273))) (node (node (node (lf 11208302727) (lf 138554371817676) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 10201333784) (lf 1368103) (lf 1368103)) (node (lf 12953526425) (lf 16241279072) (lf 12953526425) (lf 12953526425)) (lf 1728595)) (node (node (lf 25840603766799) (lf 134156727894226) (lf 25840603766799) (lf 25840603766799)) (node (lf 58827831894059) (lf 16643981342) (lf 58827831894059) (lf 58827831894059)) (lf 35738222026781) (lf 136903761928345)) (node (node (lf 86321931657363) (lf 136905573990584) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686383) (lf 105565599039546) (lf 16174686383) (lf 16174686383)) (lf 1679555) (lf 133056343859394)) (node (node (lf 10537361555) (lf 925761) (lf 10537361555) (lf 10537361555)) (node (lf 30790016876566) (lf 16107724912) (lf 30790016876566) (lf 30790016876566)) (lf 15772246155) (lf 59380809351242))) (node (node (node (lf 13356032135) (lf 132507057856721) (lf 13356032135) (lf 13356032135)) (node (lf 15503581351) (lf 105563585773596) (lf 15503581351) (lf 15503581351)) (node (lf 1531963) (lf 136354877866086) (lf 1531963) (lf 1531963)) (lf 16443416787)) (node (node (lf 783705509597364358) (lf 139104933028083) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 128654538793098) (lf 11677728814) (lf 128654538793098) (lf 128654538793098)) (lf 139101174472861) (lf 14832787611)) (node (node (lf 47830836387863) (lf 139104597410012) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174686353) (lf 138550948364346) (lf 16174686353) (lf 16174686353)) (lf 116561924391106) (lf 127558852821158)) (node (node (lf 837755303000948874) (lf 9664315408) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 100617327796375) (lf 15435874382) (lf 100617327796375) (lf 100617327796375)) (lf 14832771277) (lf 130307900137643))) (node (node (node (lf 13624270987) (lf 132506990543024) (lf 13624270987) (lf 13624270987)) (node (lf 1450151) (lf 12214255646) (lf 1450151) (lf 1450151)) (node (lf 32438948806682) (lf 138554169589866) (lf 32438948806682) (lf 32438948806682)) (lf 16443482325)) (node (node (lf 95667109314694) (lf 136355885498580) (lf 95667109314694) (lf 95667109314694)) (node (lf 26391433527310) (lf 105565330604086) (lf 26391433527310) (lf 26391433527310)) (lf 106115490054304) (lf 16980353237)) (node (node (lf 100615582834823) (lf 1024121) (lf 100615582834823) (lf 100615582834823)) (node (lf 102816619585683) (lf 12885688384) (lf 102816619585683) (lf 102816619585683)) (lf 14027399367) (lf 136905372803303)) (node (node (lf 2080587798) (lf 136349106503696) (lf 2080587798) (lf 2080587798)) (node (lf 1515577) (lf 16912449614) (lf 1515577) (lf 1515577)) (lf 43985767284750) (lf 129758144315562)))))
set_option maxRecDepth 65536 in
private def p1640415 : Prog := (q (q (q (q (q (q (q (q (w 0xda196c16302ad 0x52c0fd432f803a 0x24405e4331828e 0xcd605780be8667) (w 0x8ca19bc0550105 0x3540a14339846e 0x1bc038800c8677 0xb3c13882d080df)) (q (w 0x996132831280e3 0x3219ec2d90019 0x7040ab433f85da 0xd0e11b824e8683) (w 0x4a21a2c0a504a1 0x8409343478266 0x34409e43498252 0xd3611b82308697))) (q (q (w 0x34615e80d10649 0x97e131825f0621 0xd3e1548269055d 0xd46133826d0621) (w 0xb9e16f826905cd 0xb9c138826b0621 0x25c0f081da85cf 0xb1c13482ca86a7)) (q (w 0xd5e04182ac86ab 0xd66041817f0549 0xc5a1adc1c90615 0x3221aec30904d2) (w 0x9a4191435f819a 0x3ea191c351061a 0x8821a8c05d01be 0x46a1b0c16302ce)))) (q (q (q (w 0x5e4107436381ba 0x4621b2c221043a 0x404077436781ba 0x40606d80ec81df) (w 0xda616a80af0575 0x7e00e801f0401 0x95a1b5c20503f9 0x6fc1a0436d840a)) (q (w 0xd0602a80ec837f 0x64a1b7c0dd01d9 0x40c09e4371832e 0x86610c820c86e7) (w 0x2f21bac13304b5 0x5840ab40bd815e 0x77404881d286ef 0x504053813e86f3))) (q (q (w 0xdf611b825686f7 0xba200cc01902ad 0x1fa174c26304e2 0x48c03b437f80d6) (w 0x15c03f40778096 0x8ae115823e8247 0x872107c17b041d 0x21c09f438181aa)) (q (w 0xe1601880808707 0x7ea1c3c06d00fd 0x16c03f43898412 0xe2e0f081d680ff) (w 0x3f21c6c15b0341 0xe3e02f80990212 0x20a1c8c1370705 0x85c1254393805a))))) (q (q (q (q (w 0xe5e0878142872b 0x7940eb80a104a1 0x75c00b815c8733 0x6fc1be401783aa) (w 0x90e121822e82bb 0xe6e07d801501f1 0x1420e7c14b039d 0x5240c94045808a)) (q (w 0x5c60a3817080a3 0x7320c9c14906e1 0x65c11541cd8296 0x5e60bc8218832f) (w 0x3210cc2ef0019 0x8405b422b85e2 0xbc602d80ec85df 0x20a1b8c13304b9))) (q (q (w 0xe7e018839d80b6 0x20a1d0c0130019 0x83412b43a380ae 0x8fc12b43a5847a) (w 0x87c0b2821c874f 0x5c60ba81708753 0x4aa0bac1f30379 0xbbc09441f38266)) (q (w 0xeae10881fa85df 0x50a1d6c0e101f1 0x41c09e43af81b2 0x7540b080168763) (w 0x6bc0d68156802f 0x6640bb832c835b 0xcb6089825082ef 0x39a0b5c16b0711)))) (q (q (q (w 0xe26093812b0096 0xdf21d9c10b04a1 0x6440df81570416 0xed610381568323) (w 0x55a1dbc23d02ad 0x4cc09343a5874a 0xeee0f083808773 0xe9a1dec1590341)) (q (w 0x8321d3c1550416 0x94c09e43bf82aa 0xf0606a8111049a 0x5de12b81770495) (w 0xe02125c11104a1 0xaf41e0c1e90782 0x98c15a82bb0572 0xadc138826904da))) (q (q (w 0xaee0cd8240856f 0x2b405f42bd849a 0xf0e039812a817f 0x6560cd8195045d) (w 0x49a1e2c0d3072d 0x7c2025c12b0096 0x23c06043c7815e 0x5ce0b9818c8793)) (q (w 0xc2a1e5c0490019 0x8021e6c2d1015e 0x91412b43cf816a 0xf4606d811884af) (w 0xed2077c05901dd 0x6cc12d43b586c2 0x38c0dc82010242 0x8dc118822f009a)))))) (q (q (q (q (q (w 0xcc01a82728373 0xa94017827684e7 0xd4041427384e6 0xab4036829a87a7) (w 0xd415043d585a6 0x6c1d043d785b6 0x4ac02580c7018a 0x9640cf823e8743)) (q (w 0x56c16e419f84ba 0x72c0eb42e185c2 0x29c05080c487b3 0x6140c382fa87b7) (w 0x61e102821c830b 0x9621eec0e70251 0x5ec10643df846e 0x7c60e381f082f7))) (q (q (w 0x83612c817b04b5 0xf2c00880150191 0x97200ac0fd01f2 0x2941264259837e) (w 0x9040cd83448797 0x7405c42418796 0x2841ed83458192 0x4d41e143db814e)) (q (w 0xf86099813c8787 0xf821f1c1c30115 0x3541f043e58222 0xfa613882a887cf) (w 0x55a1f5c1110499 0x99c156418b8316 0xc4c134832a84cf 0x99416f425f84be)))) (q (q (q (w 0x41c07c426585d2 0xcae083825085d3 0x6960d281a9051d 0x69414981a70621) (w 0xc040d5828c834b 0x33408181428353 0x6940d483048357 0x7600e80c4834b)) (q (w 0x3f407c804901d1 0x7600e80c88353 0xd94126819b0769 0x29406443b584a2) (w 0x7a41b243ed8152 0xfc604b81cc87df 0x74208dc06d0235 0x2241e241d18296))) (q (q (w 0x6460a4819087e7 0xee01d80010079 0x74a01ec3450189 0x4407e41d383ba) (w 0x7ec01180b483bb 0x5bc0ff41fb83fa 0xd1615e832a83fb 0x11c09443f583d2)) (q (w 0xdce06a8372808f 0x4441fbc0cd0279 0x51c0a783aa87f3 0x26c0e7414f8296) (w 0x67c1df823e8757 0x4c0ee423f841a 0x5940b182508027 0x77604d80fc82cb))))) (q (q (q (q (w 0xcac07e806500c1 0xec409f80a9013e 0x7e00f80388657 0xac2152c15b0549) (w 0xaa409982b184c6 0xab413682a88763 0x93415d8250877f 0x35404a80c48577)) (q (w 0x884105818c812b 0x24416143fb843a 0x7241e342f785ee 0xff611b824c878f) (w 0x15602d80550519 0x15414280570589 0xb2c048831680ab 0x5f60be8210851b))) (q (q (w 0xf4a125c1e50495 0x16c18042c580b6 0x54412143178552 0x5fa0a8c14b0292) (w 0x77c126417f82b6 0xc0413882dc8487 0x1006131830087ff 0x942201c031066d)) (q (w 0x45410581e9035a 0x46e097811a880b 0xf6a097c23704b5 0xc021edc0ab030e) (w 0xc02203c30504d2 0x7941fe440984da 0x102620483028817 0x100418384070782)))) (q (q (q (w 0x9b4181430787fe 0x101e01a80c28803 0x6bc0d6820902b9 0x72e0e581b8881b) (w 0x38a1f5c1e507d5 0x5ec097440f809a 0x81410f417b87be 0xa9e02a82a6843f)) (q (w 0x772208c12d06c5 0x9420eec08300a6 0x6240c5441383d2 0x5600e80148313) (w 0xff20c5c0cf07b5 0x5840ed43db8152 0x105604981a882c3 0xe721dac3b50439))) (q (q (w 0x27400a4417805e 0xd417e409d800a 0x106616582af073a 0xbe2028c0510379) (w 0xadc058827b0062 0x7a41da403184e6 0x9e41cf82f484f7 0x106e16382a905f3)) (q (w 0x4ee095813b018d 0x9ea090c1210189 0x105c140441d81aa 0x31c0a5801e882f) (w 0x7a405883b5012a 0x105c15b80d107de 0x98c13682cd064a 0x97c15881130112))))))) (q (q (q (q (q (q (w 0x9dc0c1827c803f 0x4ec15b4095830a 0xb4139803100d6 0xc92018c39d00fe) (w 0x384131826d07ea 0x29419640c7820a 0x31c07d80f900ca 0x97c132801f020a)) (q (w 0xfe40668120803f 0x34617c82c6818f 0x994044801f0835 0x98420e830c8243) (w 0x41412f831305da 0x99400f81210277 0x48609d841a803f 0xb1a09dc2610619))) (q (q (w 0x59c0d84183873a 0x59e127824d0332 0x61602a80590505 0x2dc03d82090051) (w 0x9740738007009e 0x4d40398129025e 0xa604683c30386 0x39c00380b70095)) (q (w 0x1ee17781268097 0x6660f480d70439 0xb1a104c39d057d 0xb1617a8277858a) (w 0xb940ccc4050331 0xbe6138826d05b2 0xb7c13781990619 0xa40ccc2f905da)))) (q (q (q (w 0x7dc05b4029803e 0x9740cb81bd0046 0x4d4039825b0252 0xb9a0cbc3c30386) (w 0x7dc0b840298052 0x9740c981bd0046 0x4d4039825b025e 0xeda011c3c30386)) (q (w 0x6b4128824f03d6 0x8c0cc808c826b 0xa40868351003e 0x51c0b7800c8053) (w 0xa601482e682df 0x4ae09580b3047d 0x10120b8c2290401 0xa41ff419385da))) (q (q (w 0x9cc13881828053 0x60e15b83e907fe 0xe1a0ccc06d0101 0xb1c1548299062e) (w 0x60c042807104e2 0x82415041838052 0x9d415b82db0066 0x1fa100c18307fe)) (q (w 0x21414b82a100da 0x60c15f82cf0402 0x6a203fc02907fe 0x4342094183814a) (w 0x8260cc82988403 0x7a40d4809f0439 0x9940e1819306fa 0x104a114c2e7021a))))) (q (q (q (q (w 0x97608680fb00ca 0x1c4114811b0531 0xc3412e80db0052 0x1fc173827104de) (w 0xd0a038c2710552 0x66414b411b881a 0x6a2042c0850453 0xdf40fd82758756)) (q (w 0x82c12b4297840a 0x8040d781ad07f6 0xa5c17183350196 0xb3c16c808d0386) (w 0x9b4172810d04ca 0xf5c03f82e705be 0x21401482b700e2 0xa416782b707ae))) (q (q (w 0xea40b9402980e2 0x1fe10281ff043e 0xa603880290541 0x942038c3c901f9) (w 0x5140ea408583be 0x674022408d8296 0x3f4007806900ce 0x4d2007c05f0736)) (q (w 0xd0c0c14045821a 0x2941fe406984a2 0x3ec07e80e9026b 0x34013807900c6) (w 0x7140868069071e 0x3f40518066804f 0x434013804f00ba 0x9e022838f00de)))) (q (q (q (w 0xada027c3690639 0x1761388301058a 0x7040b6815d00a1 0x11403a815302aa) (w 0xc340078193067e 0xd44132826f0046 0xbb4014805d021a 0x3202ec2710622)) (q (w 0x172031c3490736 0x1d4095405d84d6 0xb9c013820880cf 0x9dc01a82ed04ca) (w 0xc0402e82d105ea 0x17601482b704e2 0x104a00bc0170731 0x1e60d6806f822a))) (q (q (w 0x28e117840f0461 0x52c0048147079d 0x4560ef801681d3 0x3c202ec05d07d1) (w 0xe7416e412b8122 0xad41eb82a1057e 0x79400b414780ba 0x5760c781bc802f)) (q (w 0xb6408b80270451 0x5b403a8050804f 0x11419e81550382 0xb3c1a88023001e) (w 0xa415083d7004e 0x43413282b505b2 0x3e02e814705ce 0x8dc0d78191045d)))))) (q (q (q (q (q (w 0x434132800f0686 0x9b4172814705ce 0x3e0e6805d05be 0x46c0e7816b0089) (w 0x99416c800f021a 0x3e0a382e700ba 0xa8400781dd028d 0x42402e82b507ae)) (q (w 0x16c078400f828e 0x37418382ad0047 0x9b4164809105a6 0x2540bf8302804f) (w 0x4cc09f808904e6 0xbec1908315004e 0xaba013c26d0782 0xb5406e83070046))) (q (q (w 0x302014c26906aa 0x32c06c804584e6 0xc9c014805187c2 0x9a40138323051a) (w 0xf1a013c2b7001e 0xb1c04880bd042a 0x3c2014c3c1061a 0x224022405d862e)) (q (w 0x4cc1f0813f0196 0xb1c048802905a2 0x24406e805c8053 0x1441684045858e) (w 0x2440148323008a 0xc2c163830f0612 0x43c15b800f004e 0xaf41964027801e)))) (q (q (q (w 0x2440e481d30053 0xc64194831f008b 0x97c0898263059a 0xc3c022830880a3) (w 0x44c028830b058e 0xadc007802704be 0x4cc087813e804f 0xc6c1e0831c808b)) (q (w 0xf5408f4051863e 0xb4c05780dd0722 0x17608983c10592 0x256078808f0715) (w 0xc8c06e830700b6 0x1741a782cb05aa 0x9a41318051056e 0x3c0e8802704da))) (q (q (w 0x97c08a832480bb 0x2f6131826d05e6 0x17419083c1064d 0x3c1368269017a) (w 0x47a02ec02703a2 0xe4414c82a900da 0x3c606e80af0226 0x3c419183170129)) (q (w 0xc3204ac30f01ba 0xc4c12f8261022a 0xb1c168809501e3 0x3c02e82ed0616) (w 0x17601381d1056e 0xab4181805b06ad 0x25613983c10592 0xc12084c10f07c1))))) (q (q (q (q (w 0x11404480950832 0xadc1368269017a 0x3c0e8802700ba 0x5e1768016812b) (w 0xc8c05ec10f07cd 0xbb407881d1002e 0x744013805d012a 0x8dc0514017801e)) (q (w 0xda4203834e804f 0xd54048831d05fa 0x734013835d04d2 0xcea013c017056e) (w 0x44c205405d821e 0x3c604f81d6812b 0x43602e80950645 0xb5414e8199069d))) (q (q (w 0x22404a82b704e6 0x9c134810d010e 0xc8a013c017001e 0x9c09980bd02f6) (w 0x3a013c017001e 0x1b41c240958676 0x9b41318324817b 0xb4c057831a821b)) (q (w 0x3541f7825e822b 0x434013800f0237 0xcc19a4027804e 0x9cc0cc414784f2) (w 0x21c04482990552 0x5b61fe832282d7 0x5ac1cb810f0152 0x984189417385a2)))) (q (q (q (w 0x174186817302ff 0xadc00782d102d6 0x5fa00bc027002e 0x174186800f008a) (w 0x5e00b8027001e 0xaa416383170105 0x5c0448273004e 0xc0200bc2b7001e)) (q (w 0x41419d4027803e 0x27c0b681a8808b 0x4140a180450152 0xa7405e827e808b) (w 0x9a41a782d505fa 0x1141c880890782 0x17600b800f020a 0x9b41ea80810559))) (q (q (w 0x22402e816b84e6 0x5c0828391008a 0xeba022c2b7001e 0x2bc1e8405d8112) (w 0x97c02882d704ba 0x4f4096826904c6 0x84c02282b70286 0x3540078017020a)) (q (w 0x116022810d001e 0x5c08283e70235 0xcaa08dc045001e 0x4141a8813300be) (w 0x5b4070823e82db 0x414099835100c6 0x24136821880c7 0x4141a8805f00c6)))))))) (q (q (q (q (q (q (q (w 0x32c044827300e2 0xadc09983e1027e 0x1140078017020a 0x7c20040098236) (w 0x97a02fc1050286 0x2a404f83ad0052 0x46c004805f020a 0x260078017008a)) (q (w 0x21c14c80bd0551 0x50c06583348053 0x17413c80330052 0x9c0a14045820a) (w 0xf9c06a8105004f 0x41415b804505a2 0x9e2022c30b001e 0x50c04480298052))) (q (q (w 0x51a02ec2f5020a 0xb4402e80cb07e6 0x5c17a830b001e 0x9a02ec009056e) (w 0x482013c00f07c2 0x4141f9813f0266 0x27c07e405f801e 0x17c00f806300e3)) (q (w 0x11402e80270602 0x41400482ed05ea 0x3a004c00f002e 0xadc04a816b078a) (w 0xaa200bc00f0722 0xf1413c80330332 0x5c17a82d10532 0x5e00782b70722)))) (q (q (q (w 0x9e00b80950219 0x9c022c13b0625 0x6f200bc095002e 0xdb41d38021044e) (w 0x7e40df818d016a 0x3a403f821f0752 0x35410281fb0782 0x9e04381388043)) (q (w 0x9c09e80d5001d 0x2400b80890042 0xf541c24021801e 0x9b417d827d055a) (w 0x5c0448021010e 0xa41684021801e 0x5c044802105ea 0x5e007810f001e))) (q (q (w 0x7c12f82eb0839 0x43c08480218286 0x9e00b800f01aa 0xc02014c1330219) (w 0x9c1d8802901a2 0xa600783f3002e 0x96a02ec26d0559 0x49c0da81bb02e2)) (q (w 0x9cc05f81f30712 0x43409e80cb056e 0x9c08783f30052 0x9e0078009002e) (w 0xb1c15480310601 0xfcc014813f004e 0x7b40078017021e 0x43402240278012))))) (q (q (q (q (w 0x172018c0d50053 0x35401040458106 0x92010c133020a 0x1d405981fd02fa) (w 0x4cc010814f001a 0xe3c082835102de 0x861398044801b 0x86010826d0571)) (q (w 0x860108067067d 0xcb4010801f0811 0xeb407e805300ca 0x4f406a80a9013e) (w 0x5c1a8800d027e 0x4141c783f30076 0x260078009004e 0x26c0f283fd0351))) (q (q (w 0x3e10283ba801b 0xd1200bc2730105 0x40c04f80a9075a 0x8613482fc803f) (w 0xd0c0ca81eb0361 0x8140fd402587fa 0xb5c057831e804f 0x11608183f48077)) (q (w 0x17607c809f0279 0xd9202fc07107c1 0x612031c0d503c2 0x124023406581d6) (w 0x1161e08044808f 0x32033c10b00d1 0x41c1a2400d8216 0x1c61e0841c80d3)))) (q (q (q (w 0xaaa03ac23d0361 0xe8c147407f854a 0x52411740898602 0x26e0548068812b) (w 0xa9a054c0a70191 0xbdc07740b380ca 0x2f60f483b2816b 0xb9205fc2050751)) (q (w 0xbd2068c26d04e2 0x99c15740218042 0x13c134830a81d3 0x3ae08b82b7015e) (w 0xbfa082c3eb0399 0xf6a084c2f504c6 0xf04194410d814e 0x45e13682630642))) (q (q (w 0x252054c0a9056d 0x2cc14f40958296 0xbc4142405580aa 0x1c03040b38506) (w 0x45c19340018002 0x42c07d411784d2 0x4860f4821a8237 0x2412881650361)) (q (w 0x5dc06780a7047a 0xb9c053c1e9043a 0xb7c06882d904ca 0x4ee00481b0824f) (w 0xb7c06881270241 0x484173412785ce 0x49c138826f061a 0xc3417680a68243)))))) (q (q (q (q (q (w 0x49c090827104de 0x2a2053c26505ce 0xc22054c02d006a 0x4860ac815b03b6) (w 0x682054c0a90745 0x16405081a30242 0x85c126810b058e 0xe540d6828f0602)) (q (w 0xb7c137830d0416 0xb9c05382ed04ca 0x100c163412185ea 0x2f4037828f0552) (w 0x55c13c82f506c2 0x5e4090823d0312 0x81410582ed05ce 0x29c16f826f061a))) (q (q (w 0xbb403c406f84ca 0xcc1d18300817b 0x33c06b82b704f2 0x1bc15481e90442) (w 0xc3410580bd051e 0x99405382df04de 0xb82037c2f505ce 0x7440d0815903aa)) (q (w 0x29c13281e9040a 0xb6c0d382e701a2 0x9c416e82a100ae 0x284054405780de) (w 0xa8416d805707fa 0xb9c068826503d2 0xa1c037827105ba 0x9c410582d900f2)))) (q (q (q (w 0x994053806f01a2 0x77c046405785ce 0x814198825880df 0x23608183f680f3) (w 0x39a053c1350189 0x6dc11940a9809a 0xf0416640bd86ea 0x3340818014819f)) (q (w 0x95410740d18126 0x41c00f814281af 0x640b18042803f 0x20c1d8401982ae) (w 0xdc00d81f28087 0x6e1f280d3065e 0x6c04d80430279 0x4407a802d00a6))) (q (q (w 0x15c07b80c701c2 0x37c00480608023 0xde1af80568037 0x4600880f70036) (w 0x4400980f7006d 0x224154401181ea 0xadc00b83be8027 0x34c02b40178782)) (q (w 0xde1ad83088037 0xa41f080d3002d 0x3d40298057008a 0x4ea008c0e10022) (w 0x5541d2401782aa 0x10e122813b02ce 0x116008810b01f9 0x38402280f30481))))) (q (q (q (q (w 0x2260cb808a808b 0x4f402f80d30022 0x2340818009027e 0x11412f80118266) (w 0xe4c00c40118022 0x22c0a681530056 0x4c41d881b10002 0xecc126805d0472)) (q (w 0x7c052809f0576 0x24c00480fb00a6 0x7e083801105d2 0x11c10c826d067d) (w 0x7c09983c10692 0x4408380fb0736 0xcfc134822a803f 0x3ec00f8349008e))) (q (q (w 0x97a008c0110736 0x40c00f80110266 0x5419880b88023 0x24c081801d018a) (w 0x7e008801d819a 0x40c20a80950029 0x11612980cd0126 0x7e008801f011a)) (q (w 0x40c20a81510029 0x4400f80cd0126 0x2c0438060802b 0x11409c809d01fa) (w 0x334049801d01a2 0x6ac00a8107011a 0x4ec1d940158022 0x844052815302aa)))) (q (q (q (w 0x2c024807101f2 0x41c00a800900c2 0x54c1b08210803b 0x93403482390362) (w 0x7407e80a50766 0x7608380150012 0x3f405283810051 0x1c4014401f820e)) (q (w 0x7c030800b008b 0x41c00a8009003a 0x2c00280448017 0x6a2002c031020e) (w 0xdf2005c09f021a 0x10c03b822d02ea 0x940b3809503d6 0x6a411b83fd0002))) (q (q (w 0x5400482e901fa 0x2c09e813700ce 0x1408380110782 0xac01f8018803b) (w 0x4dc0a180010116 0x54c0a68107027a 0x2400880670362 0xdc1114001802a)) (q (w 0x45408c4019861e 0x36c00c826d05a6 0x5415b80010236 0x4f4096800d0782) (w 0x9d40fd8011020e 0x4d411a823d04a6 0x4f400e80990796 0x4400a80050016))))))) (q (q (q (q (q (q (w 0x161918001820e 0xbd401a80090025 0x5415b8001069e 0xa4c09183048017) (w 0x4dc14e806d0012 0xd3c12f800506e6 0x54005826905aa 0xb42000c0010022)) (q (w 0x1602780eb04d2 0x2e01083c10211 0x3615483c10561 0x4613c826904fd) (w 0x8ba009c11700ad 0x2c02b4015846e 0xd3411b81048017 0x7604880ee8033))) (q (q (w 0x7e09980bd0251 0x86164826d058d 0xe00180070071 0x632012c2b10551) (w 0x884105818902be 0xde2015c145043a 0x4341f24031838e 0x9f401782ac806f)) (q (w 0x9a413180508073 0x4c187403f80ae 0x10e05f80788027 0xa42022c0a50079) (w 0x9a413682930782 0x1fa023c263052a 0xac1a983590102 0x8ec05582210302)))) (q (q (q (w 0x41838055003e 0x494035802d027a 0x1f200fc1330742 0x402a806b005a) (w 0x7c09e811101d2 0xe8c059401f8266 0x4f407f830701b6 0xa7a015c0010266)) (q (w 0xd1c06d802b01da 0x4f407f802d003e 0x32400080550266 0x43c099813d0142) (w 0xa8a00fc133027a 0x284064802d00fa 0x4f4087828900b2 0x7c16083070266))) (q (q (w 0xa8a015c06b0002 0xac1a380db0682 0x4f407f810f0512 0x7c00082c10266) (w 0x1cc1ee401f819a 0x324020808b0006 0x8fc05580a10442 0xf941c4810f0162)) (q (w 0x4066813d0282 0xa3a001c01f0266 0x34c1f1401f808e 0xae099837b07ca) (w 0xdec09480730115 0xb61f280d30266 0x1c05b81f70379 0xb407380a9024a))))) (q (q (q (q (w 0xdc01583710712 0x1e00181330002 0xa7c157801d0555 0x2d4145401d8506) (w 0x1541e982c305fa 0x1c00182b7003a 0xb0a00ec001060e 0xf4c14f402b8002)) (q (w 0x4159802b00aa 0x40403d402b8006 0xef40ec402d81fe 0xf641c4819f03ea) (w 0x4f405080ab005a 0x154000813301a6 0x1c0018307034a 0x76015801d0002))) (q (q (w 0x1c00e80030111 0xc004813306f6 0x45413683cc8007 0x1615b80050782) (w 0x1e185826d007d 0x1416882630075 0x1c05780bb00ae 0x15c0018028800b)) (q (w 0xc62015c005003b 0x7ca016c30904c6 0x9e201bc05706fe 0x3541f7403b84c6) (w 0x1401b825f00ae 0xa02002c0ad0056 0x98c06740378076 0x15c00082c706aa)))) (q (q (q (w 0xfe02d83068077 0x16015803b000a 0x14015800d069e 0x7c02b400580ae) (w 0xb1c13182cc801b 0xd3a00fc0570002 0x15c000835500b6 0xee06a80568057)) (q (w 0x402540478052 0x5ec072817b00ae 0x2ec02b80010646 0xd3a01dc0470076) (w 0xf041aa830705e2 0x4f407f80db0002 0x52023c03b00ae 0x74071804d03e2))) (q (q (w 0x400383df0406 0x39200ec0570646 0x4023801d0006 0x7a00ec057000a) (w 0x44c00680250682 0x15c09e80ff04be 0x7600e803b01b6 0xee01280350211)) (q (w 0x11e168826905a9 0x7409680050231 0x4cc1e0804701b6 0x4aa024c01d00ae) (w 0x15c031802d007e 0x124012801f01b6 0x8dc0828014804b 0x4cc07180e5009a)))))) (q (q (q (q (q (w 0x15c00083230052 0x7600e8025002b 0xcca012c3670025 0x18c02b403f8196) (w 0x24401d80c28093 0x1400f8049005a 0x12600180568077 0x20a01ac035069d)) (q (w 0xd41a783070056 0x15c01d83c10016 0xd617783b88057 0xee169826d05a1) (w 0x12e14d826d0531 0xbc13c826d0071 0x9b418a402f877e 0x1b41df40398612))) (q (q (w 0xbc19b800c809b 0x91c00d8383077e 0x12c106802b00ae 0x7401a803b009a) (w 0x47c01580570176 0x374199803901e2 0x4c06580050076 0xd4015817b03a2)) (q (w 0x6e02b80bb003a 0xbe19c81b3025d 0x164017836f0025 0x34024803b060e) (w 0x6c09e80ff0226 0x84015801d00ae 0x3601580570002 0x15c01580010041)))) (q (q (q (w 0xec00c80248037 0x4b4015801d000a 0x6c02b800d0266 0xac014802b0646) (w 0x361c68108800b 0x1bc042837703b5 0x7c0478091005a 0x2a00dc0570782)) (q (w 0xbca00ec0c10066 0x15a012c2ed04c6 0x7a4128802b8222 0xdc00d801c805f) (w 0x9141da80cb01b2 0x9401782490336 0xe0200dc0570782 0x1400d820703d2))) (q (q (w 0xac126401b80ae 0x34016401d8036 0xf0400d802b0486 0x3618381a300ae) (w 0x740f380bb002d 0x6b40328306802f 0x9400f800d002e 0xac12780570782)) (q (w 0xc401c400d8036 0x140e581b907fa 0x15c01480010042 0xefa00bc00d0056) (w 0x4c06e83070046 0xa4001803b002e 0x15c000800d0042 0x8401c80910007))))) (q (q (q (q (w 0x5e02b8001001a 0x93200dc1e302c1 0x92c0f2801b00ea 0x5c0048003011e) (w 0x15c00680290056 0x3c02b40038176 0xc191800504be 0xd5401f80428013)) (q (w 0x241ae80570002 0x97c191836b015a 0x9a006c0050006 0x2ec02b800d0266) (w 0xc12f8323000a 0x8140e98380801b 0x244191800504be 0x4001835506ba))) (q (q (w 0x2400681c700ae 0xd2c024818a8007 0x15c00182b70646 0xc15b805707f2) (w 0xc8c1f68186800b 0xd3a004c003056e 0x41aa800b073e 0x104008832300ae)) (q (w 0x87c0c58143060e 0xadc09980090646 0x2602b80050006 0x47400980ad014d) (w 0xec025804d06c6 0x241e081110042 0x4cc09b812d0002 0xc15b8057000a)))) (q (q (q (w 0x15c00182b7019a 0xc06682b68013 0x1044002400b80ae 0x8940b4815c801b) (w 0x724006806b03de 0x35c101800701ba 0x87401e809706ba 0x15c0998323008a)) (q (w 0xc15b800b0012 0x28c0094007800a 0xf41f88253000e 0x2c1918045043a) (w 0x4cc0048003056e 0xe02b80050002 0x5400c84110025 0x2400280030782))) (q (q (w 0xf04025804d00ae 0x15c00281370006 0xd541e080208007 0x600180570002) (w 0x4cc00083c10075 0x40238057000a 0x602b80050266 0x4014400384be)) (w 0x94015827a800b 0x2c00280030002 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640415 : (runProg 5 (evenMask 217) (s1640415,get4 s1640415 0) p1640415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h64 h84 h86 h90 h95 h109 h111 h125 h128 h136
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u59 := (R u64 (R u63 Z3233 63) 64)
  have u55 := (R u64 (R u63 Z3234 63) 64)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u205 := (R u206 Z3881 206)
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s1640415 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2752 u119 119) u125 125),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),Z3917,(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1404,(R (R Z4115 u107 107) u112 112),Z1404,Z1404⟩,Z2011⟩,⟨⟨(R u65 Z237 65),(R (R Z2910 u119 119) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z3966 u79 79),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1478,Z4162,Z1478,Z1478⟩,(R (R (R Z2195 u47 47) u59 59) u171 171)⟩,⟨⟨Z388,(R (R Z3016 u90 90) u114 114),Z388,Z388⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z4037,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,(R (R Z1656 u95 95) u128 128),(R u109 Z2363 109)⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R u64 (R u63 Z3266 63) 64),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨Z1274,Z4073,Z1274,Z1274⟩,(R u98 Z1827 98),(R u84 Z2680 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z820,Z3927,Z820,Z820⟩,⟨(R u84 Z1428 84),(R Z4135 u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2053⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2947,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z3972 u79 79) u112 112),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4166,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2233⟩,⟨⟨(R u65 Z446 65),Z3113,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1180 u95 95) u119 119),Z4046,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R u98 (R u65 Z1694 65) 98),Z2499⟩,⟨⟨Z616,(R u64 (R u63 Z3270 63) 64),Z616,Z616⟩,⟨(R (R Z1286 u81 81) u90 90),Z4078,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z1852,(R u84 Z2691 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2805 u86 86) u114 114),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z935,Z3936,Z935,Z935⟩,⟨(R u84 Z1438 84),(R Z4139 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u109 Z2096 109)⟩,⟨⟨Z309,(R (R Z2960 u123 123) u125 125),Z309,Z309⟩,⟨Z1064,(R Z3980 u79 79),Z1064,Z1064⟩,Z1529,(R (R Z2271 u107 107) u112 112)⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z3122 u123 123) u128 128),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨Z1217,(R Z4056 u112 112),Z1217,Z1217⟩,(R u98 Z1732 98),(R (R Z2539 u81 81) u114 114)⟩,⟨⟨(R u109 Z653 109),(R u64 (R u63 Z3274 63) 64),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z4100,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩,(R Z1901 u103 103),(R (R (R Z2722 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z2901,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z951 84),(R Z3952 u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),Z4157,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩,(R u98 Z2154 98)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z2994,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4030,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R (R Z1551 u86 86) u90 90),(R u111 (R u109 Z2313 109) 111)⟩,⟨⟨Z522,(R (R Z3225 u125 125) u128 128),Z522,Z522⟩,⟨Z1228,Z4066,Z1228,Z1228⟩,Z1746,(R Z2643 u119 119)⟩,⟨⟨Z719,(R Z3909 u112 112),Z719,Z719⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z4109 u103 103),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u98 Z1943 98),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2753,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R Z3919 u79 79),(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u84 Z1425 84),(R Z4120 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2019⟩,⟨⟨(R u65 Z239 65),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z3968 u79 79),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1479,Z4163,Z1479,Z1479⟩,Z2223⟩,⟨⟨Z402,(R (R Z3017 u90 90) u114 114),Z402,Z402⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z4038 u103 103),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,(R (R Z1657 u95 95) u128 128),(R u109 Z2365 109)⟩,⟨⟨Z595,(R u64 (R u63 Z3267 63) 64),Z595,Z595⟩,⟨(R (R Z1282 u81 81) u90 90),Z4074,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u98 Z1836 98),Z2681⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2793,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z3928 u103 103),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R u84 Z1429 84),(R Z4136 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2056⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z2948,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z3975 u79 79),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1497 u95 95) u125 125),Z4167,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2242⟩,⟨⟨(R u65 Z449 65),(R (R Z3118 u123 123) u128 128),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1182,Z4048,Z1182,Z1182⟩,(R u98 (R u65 Z1695 65) 98),Z2525⟩,⟨⟨Z618,(R u64 (R u63 Z3271 63) 64),Z618,Z618⟩,⟨Z1341,(R Z4082 u107 107),Z1341,Z1341⟩,(R u109 Z1886 109),(R u84 Z2693 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z948 84),Z3938,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1439,(R Z4140 u112 112),Z1439,Z1439⟩,(R Z2114 u107 107)⟩,⟨⟨Z310,(R (R Z2961 u123 123) u125 125),Z310,Z310⟩,⟨Z1069,Z4017,Z1069,Z1069⟩,Z1530,(R u111 (R u109 Z2303 109) 111)⟩,⟨⟨Z512,Z3221,Z512,Z512⟩,⟨(R u84 Z1225 84),Z4061,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u98 Z1735 98),(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨(R u109 Z654 109),(R Z3897 u79 79),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1369,Z4102,Z1369,Z1369⟩,(R u98 Z1932 98),Z2732⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2906 u119 119) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z952 84),Z3957,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),Z4158,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩,(R u98 Z2157 98)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z2997,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1129,Z4032,Z1129,Z1129⟩,Z1646,(R u111 (R u109 Z2317 109) 111)⟩,⟨⟨Z531,(R (R Z3226 u125 125) u128 128),Z531,Z531⟩,⟨Z1235,(R Z4067 u103 103),Z1235,Z1235⟩,Z1763,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z722,Z3913,Z722,Z722⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z4110 u103 103),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u98 Z1948 98),(R (R Z2747 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2781,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z814,Z3923,Z814,Z814⟩,⟨Z1426,(R Z4122 u107 107),Z1426,Z1426⟩,Z2020⟩,⟨⟨Z244,(R (R (R Z2938 u59 59) u61 61) u185 185),Z244,Z244⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z3969 u79 79) u103 103),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1490,Z4164,Z1490,Z1490⟩,Z2229⟩,⟨⟨(R u65 Z440 65),Z3111,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z4039 u107 107),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R u98 (R u65 Z1689 65) 98),Z2375⟩,⟨⟨Z598,(R u64 (R u63 Z3268 63) 64),Z598,Z598⟩,⟨(R (R Z1283 u81 81) u90 90),Z4075,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u98 Z1837 98),(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z2802 u86 86) u114 114),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z827 u79 79) u112 112),(R Z3929 u107 107),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨Z1430,(R Z4137 u112 112),Z1430,Z1430⟩,(R (R Z2059 u103 103) u112 112)⟩,⟨⟨Z300,Z2958,Z300,Z300⟩,⟨Z1023,(R Z3977 u79 79),Z1023,Z1023⟩,Z1500,Z2265⟩,⟨⟨(R u65 Z452 65),(R (R Z3119 u123 123) u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1213 84),Z4049,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u98 Z1730 98),(R (R Z2537 u81 81) u114 114)⟩,⟨⟨Z621,(R u64 (R u63 Z3272 63) 64),Z621,Z621⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z4086 u112 112),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩,(R u109 Z1887 109),Z2700⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z2874 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z949 84),Z3939,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u84 Z1440 84),Z4154,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u98 Z2145 98)⟩,⟨⟨Z320,Z2965,Z320,Z320⟩,⟨(R (R Z1070 u81 81) u86 86),Z4019,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z1536,(R u111 (R u109 Z2306 109) 111)⟩,⟨⟨Z518,Z3223,Z518,Z518⟩,⟨(R u84 Z1226 84),Z4063,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u109 Z664 109),Z3903,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1370,(R (R Z4105 u103 103) u112 112),Z1370,Z1370⟩,(R u98 Z1937 98),Z2733⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z2907 u119 119) u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z960,Z3959,Z960,Z960⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),Z4160,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩,(R u98 Z2158 98)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3003,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z4033,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,(R (R Z1654 u95 95) u128 128),(R (R u109 Z2327 109) u125 125)⟩,⟨⟨Z541,(R (R Z3227 u125 125) u128 128),Z541,Z541⟩,⟨Z1248,(R Z4068 u107 107),Z1248,Z1248⟩,(R (R Z1794 u103 103) u107 107),Z2647⟩,⟨⟨(R (R (R Z746 u16 16) u47 47) u143 143),Z3914,(R (R (R Z746 u16 16) u47 47) u143 143),(R (R (R Z746 u16 16) u47 47) u143 143)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z4112 u103 103),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u98 Z1950 98),(R (R Z2748 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2782,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z815,Z3925,Z815,Z815⟩,⟨Z1427,(R Z4123 u107 107),Z1427,Z1427⟩,Z2031⟩,⟨⟨Z282,Z2946,Z282,Z282⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z3970 u79 79) u107 107),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4165,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2230⟩,⟨⟨(R u65 Z443 65),Z3112,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z4041 u112 112),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R u98 (R u65 Z1692 65) 98),Z2488⟩,⟨⟨Z612,(R u64 (R u63 Z3269 63) 64),Z612,Z612⟩,⟨(R (R Z1285 u81 81) u90 90),Z4077,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u98 Z1839 98),Z2690⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2804 u86 86) u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z917,(R Z3931 u112 112),Z917,Z917⟩,⟨(R u84 Z1437 84),(R Z4138 u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2064⟩,⟨⟨Z308,(R (R Z2959 u123 123) u125 125),Z308,Z308⟩,⟨Z1038,(R Z3979 u79 79),Z1038,Z1038⟩,Z1503,Z2269⟩,⟨⟨Z486,(R (R Z3120 u123 123) u128 128),Z486,Z486⟩,⟨(R u84 Z1215 84),Z4050,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u98 Z1731 98),(R (R Z2538 u81 81) u114 114)⟩,⟨⟨(R u109 Z651 109),(R u64 (R u63 Z3273 63) 64),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z4096,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩,(R u109 Z1898 109),(R (R (R Z2721 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2897,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z950 84),Z3946,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1447,Z4156,Z1447,Z1447⟩,(R u98 Z2151 98)⟩,⟨⟨(R Z347 u79 79),Z2992,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4025 u112 112),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z1542,(R u109 Z2309 109)⟩,⟨⟨Z519,(R (R Z3224 u125 125) u128 128),Z519,Z519⟩,⟨(R u84 Z1227 84),Z4064,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R Z665 u79 79),(R Z3906 u103 103),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨Z1381,(R Z4108 u103 103),Z1381,Z1381⟩,(R u98 Z1942 98),Z2736⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z2909 u119 119) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z3964 u79 79),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z4161,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩,(R u98 Z2160 98)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z3015 u90 90) u114 114),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z4035,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,(R (R Z1655 u95 95) u128 128),(R u109 Z2361 109)⟩,⟨⟨Z546,(R u64 (R u63 Z3265 63) 64),Z546,Z546⟩,⟨Z1273,(R Z4070 u112 112),Z1273,Z1273⟩,(R u98 Z1826 98),Z2678⟩,⟨⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),Z3916,(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1394,(R Z4113 u103 103),Z1394,Z1394⟩,(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R Z2750 u119 119) u125 125)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640415 ok1640415)
