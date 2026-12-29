import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2076497 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133056611369066) (lf 90119) (lf 90119)) (lf 3154468903) (lf 53332287348821) (lf 3178821)) (node (lf 5435957261) (lf 66524279136281) (lf 827491) (lf 3506553)) (node (lf 48929945346069) (lf 106115490054304) (lf 15839396016) (lf 286750)) (node (lf 53328528777241) (lf 14832738507) (lf 3350935) (lf 126456320278586))) (node (node (lf 319495) (lf 12953460911) (lf 136903761928345) (lf 3342675)) (node (lf 3422740499) (lf 1531963) (lf 127558852821158) (lf 102264245534736)) (node (lf 17044376608779) (lf 1679555) (lf 66528306159701) (lf 11677319203)) (node (lf 417827) (lf 1513254010118275088) (lf 3244315) (lf 704579))) (node (node (lf 110511187370119) (lf 16308920467) (lf 68725987057755) (lf 3408225)) (node (lf 15944596496403) (lf 35738222026797) (lf 7315742763) (lf 95667712540696)) (node (lf 102264984453258) (lf 5973286983) (lf 2039929) (lf 105564793733166)) (node (lf 3288670247) (lf 102158438020455122562727954) (lf 3162407) (lf 16912449603))) (node (node (lf 13624369291) (lf 11437233557518980268054) (lf 138553297895628) (lf 3211631)) (node (lf 47830433718279) (lf 16980123837) (lf 13429720636300764741676) (lf 10469269532)) (node (lf 8117414155484147122316) (lf 1663051) (lf 1711436585663037500) (lf 12214517814)) (node (lf 128654538793098) (lf 14564368595) (lf 3277113) (lf 16912449626)))) (node (node (node (node (lf 1138823) (lf 138554706460786) (lf 1138823) (lf 1138823)) (lf 96768768688294) (lf 66526963769431) (lf 3293509)) (node (lf 114910844690577) (lf 66524279021593) (lf 1892455) (lf 3375485)) (node (lf 101715631349911) (lf 581699) (lf 1666395641519816786) (lf 12885426206)) (node (lf 53328528744465) (lf 15906513101) (lf 3383707) (lf 138550948364346))) (node (node (lf 4765048839) (lf 1466419) (lf 136354006106264) (lf 3490135)) (node (lf 5570453523) (lf 1414163272303001626) (lf 1908841) (lf 9664380944)) (node (lf 50031738724379) (lf 1745101) (lf 13724936101522781798484) (lf 548899)) (node (lf 30239724216359) (lf 14027399313) (lf 3522845) (lf 786499))) (node (node (lf 1138699) (lf 133603213598867) (lf 68725718605853) (lf 3539297)) (node (lf 86321931657363) (lf 68723570860061) (lf 7181262891) (lf 10201096216)) (node (lf 85837127663781805736280076) (lf 7047159881) (lf 1693419988130136120) (lf 11677679662)) (node (lf 3288670217) (lf 133055068520594) (lf 3309867) (lf 827478))) (node (node (lf 9887797121270329483274) (lf 1396146124410372118) (lf 53332555800609) (lf 3359091)) (node (lf 47832446984211) (lf 1581121) (lf 16980484301) (lf 105563585773596)) (node (lf 1318945) (lf 15772246155) (lf 139104597410012) (lf 126456051843126)) (node (lf 4094009387) (lf 14832836821) (lf 3473723) (lf 16241279072)))) (node (node (node (lf 1597579) (lf 11745444006) (lf 66526426882073) (lf 3293511)) (node (lf 936845490254913672) (lf 16711622839) (lf 6913024071) (lf 3539325)) (node (lf 119309428072601) (lf 1630403) (lf 134706483716307) (lf 737310)) (node (lf 106113677893785) (lf 15906480269) (lf 3244303) (lf 12885639232))) (node (node (lf 13355901063) (lf 11289668611578869858322) (lf 1558296054712647754) (lf 3391835)) (node (lf 10403111059) (lf 103916399648923) (lf 16712016103) (lf 126453501706256)) (node (lf 50029859659787) (lf 56630687883271) (lf 139104664576213) (lf 786467)) (node (lf 100617059360903) (lf 1728595) (lf 3490079) (lf 15435874371))) (node (node (lf 352267) (lf 2007219) (lf 53332555702301) (lf 3342691)) (node (lf 117108525703317) (lf 11658900734477227884572) (lf 130307900137643) (lf 10201333784)) (node (lf 121506840682651) (lf 15638012103) (lf 136904835801273) (lf 128654538260526)) (node (lf 89464347826477860678582280) (lf 7852433491) (lf 3309875) (lf 16643981398))) (node (node (lf 112160656171146) (lf 101167352135830) (lf 1585320401054597152) (lf 3539315)) (node (lf 47832446984199) (lf 1441187618913452064) (lf 843823) (lf 10469720092)) (node (lf 53328528793629) (lf 6241755211) (lf 1139544861982818492) (lf 138550679928886)) (node (lf 7315267629) (lf 16443416725) (lf 3350935) (lf 15704342629)))) (node (node (node (lf 73735) (lf 35737416622097) (lf 53332287234073) (lf 3211601)) (node (lf 1812111379) (lf 12953526425) (lf 128108608643239) (lf 9663922192)) (node (lf 7969822186296669536392) (lf 598083) (lf 134156727763122) (lf 15704342558)) (node (lf 105563922071696) (lf 13960298694) (lf 3375385) (lf 128655746220096))) (node (node (lf 22541666230281) (lf 12282388627) (lf 1558295504352788506) (lf 3244381)) (node (lf 14161240211) (lf 103366643826842) (lf 136355080093896) (lf 138548129792016)) (node (lf 85232590957988797898440714) (lf 15503777927) (lf 16980582645) (lf 16643981347)) (node (lf 100067236438150) (lf 50033618214931) (lf 3227941) (lf 16241279043))) (node (node (lf 10403029131) (lf 2007229) (lf 105181121517887267174711324) (lf 3457387)) (node (lf 47830433718291) (lf 12685107357) (lf 129758144315562) (lf 133051108442136)) (node (lf 121508719763613) (lf 15638143177) (lf 136904768684216) (lf 102266795671606)) (node (lf 129205167055019) (lf 5973385237) (lf 3424567) (lf 15435874394))) (node (node (lf 3154370571) (lf 35737953558569) (lf 133606435250403) (lf 3375481)) (node (lf 100065759912082) (lf 106115557171361) (lf 15906513073) (lf 128653330300956)) (node (lf 35736342749201) (lf 7315529805) (lf 3227907) (lf 12482953274)) (node (lf 3288719403) (lf 1540279456911474710) (lf 3473729) (lf 128658296356966))))) (node (node (node (node (node (lf 548871) (lf 136355146301546) (lf 548871) (lf 548871)) (lf 385067) (lf 66526426882133) (lf 3195205)) (node (lf 5436219409) (lf 35737953443865) (lf 860261) (lf 3539321)) (node (lf 84628054252200188107210772) (lf 106115489988768) (lf 15570960560) (lf 11677319198)) (node (lf 35736342732817) (lf 15906480331) (lf 3449251) (lf 128655343566906))) (node (node (lf 581639) (lf 11879702673) (lf 136354006204616) (lf 3359063)) (node (lf 5570224147) (lf 33539064487963) (lf 1044962122311188646) (lf 105562780467216)) (node (lf 32437673631771) (lf 1745091) (lf 68727329415253) (lf 12214255651)) (node (lf 811043) (lf 1712333) (lf 3326235) (lf 1597526))) (node (node (lf 110511187435657) (lf 102816619585683) (lf 53332555816989) (lf 3440993)) (node (lf 46731190542357) (lf 35738222026781) (lf 59930565173323) (lf 100065759117336)) (node (lf 1286173) (lf 5973352521) (lf 66528305946681) (lf 11677491246)) (node (lf 3825541159) (lf 133604958691475) (lf 3309863) (lf 16913031292))) (node (node (lf 13624500363) (lf 1396146674501828646) (lf 121510263619740) (lf 3285391)) (node (lf 47832447000599) (lf 139101174472861) (lf 16980484331) (lf 95667980976156)) (node (lf 8117414157133615890572) (lf 58829979607051) (lf 1711436585662906428) (lf 12214550582)) (node (lf 128655344099466) (lf 14832804051) (lf 3359035) (lf 827488)))) (node (node (node (node (lf 1204359) (lf 138555109113976) (lf 1204359) (lf 1204359)) (lf 96768768688294) (lf 53332287348761) (lf 3342661)) (node (lf 936836693155217544) (lf 11511308769138242289688) (lf 7047274595) (lf 3391869)) (node (lf 119307817394327) (lf 614467) (lf 1666395641519816754) (lf 548894)) (node (lf 53330676293657) (lf 14027432077) (lf 3260681) (lf 12885450816))) (node (node (lf 10134560903) (lf 32439284424723) (lf 51133398278219) (lf 3539287)) (node (lf 10134659219) (lf 1414163272302936090) (lf 66527500755017) (lf 9664413712)) (node (lf 32437673615379) (lf 116561924391106) (lf 139104933028083) (lf 1597475)) (node (lf 56628540153895) (lf 1712273) (lf 3359007) (lf 1597536))) (node (node (lf 106507) (lf 1515699) (lf 68725987057749) (lf 3162467)) (node (lf 10268876947) (lf 68723839311917) (lf 13355929156955920744490) (lf 13087473688)) (node (lf 85837127663781805736230924) (lf 7047028745) (lf 1693419987324829752) (lf 11677728814)) (node (lf 7046832169) (lf 1744981) (lf 3326251) (lf 15435874390))) (node (node (lf 86321394720907) (lf 101717107957911) (lf 1585320401323098192) (lf 3391859)) (node (lf 30238650327047) (lf 35738221944865) (lf 138554371817676) (lf 10469531676)) (node (lf 18144022470681) (lf 1053954476615417994) (lf 139104597409980) (lf 128655075131446)) (node (lf 7315234859) (lf 16443449557) (lf 3506491) (lf 16643981408)))) (node (node (node (lf 1597587) (lf 1450033) (lf 66526963769429) (lf 3342663)) (node (lf 7674638256168252833928) (lf 106115288719513) (lf 6913024039) (lf 3383707)) (node (lf 6789122479188201341064) (lf 1663171) (lf 133605898215603) (lf 786462)) (node (lf 106113677893777) (lf 1712331) (lf 3178773) (lf 12885688384))) (node (node (lf 13356032135) (lf 11289920813158002606098) (lf 12765561280206010400794) (lf 3440987)) (node (lf 12013723795) (lf 103916399583387) (lf 15638257865) (lf 128652524994576)) (node (lf 50031738740763) (lf 12027736542807803314182) (lf 16980549875) (lf 15435874339)) (node (lf 127005875364007) (lf 50033618231379) (lf 3522847) (lf 15436636262))) (node (node (lf 614411) (lf 1548473) (lf 68725987057693) (lf 3211625)) (node (lf 14295441557) (lf 12953559227) (lf 129207851638955) (lf 10201374744)) (node (lf 121506572230805) (lf 14564335817) (lf 136905574121688) (lf 133052584837166)) (node (lf 1400875) (lf 5704933397) (lf 3326259) (lf 16912449622))) (node (node (lf 2080514059) (lf 101167352037526) (lf 12986944727638820388896) (lf 3309941)) (node (lf 100615582834835) (lf 1441187618913386528) (lf 201217742258222) (lf 10469769244)) (node (lf 18144022437905) (lf 7315497035) (lf 3162371) (lf 105565599039546)) (node (lf 7315365933) (lf 9003002018649834406036) (lf 3375425) (lf 16241279077)))) (node (node (node (lf 2617319431) (lf 35737416605713) (lf 66526963769369) (lf 3244369)) (node (lf 3422724115) (lf 16711688377) (lf 128108608413863) (lf 9663963152)) (node (lf 7969822190145161560200) (lf 630851) (lf 133605831098546) (lf 16241279006)) (node (lf 105563922038928) (lf 1712209) (lf 3424537) (lf 133053792796736))) (node (node (lf 40134926016521) (lf 16308953267) (lf 1810525) (lf 3342685)) (node (lf 14161436819) (lf 103366643761306) (lf 1925227) (lf 85772107743256)) (node (lf 102814874558611) (lf 1035937878814244998) (lf 16712114389) (lf 16912449571)) (node (lf 126456052433063) (lf 63227757748243) (lf 3260709) (lf 16241942642))) (node (node (lf 11476770955) (lf 2007189) (lf 105181121531399715324264476) (lf 3244397)) (node (lf 17044108140551) (lf 16980091067) (lf 129207784521898) (lf 136349643374616)) (node (lf 6936696433977169445004) (lf 14564270217) (lf 2072701) (lf 105565330604086)) (node (lf 129204361715851) (lf 7852499029) (lf 3506487) (lf 15704342618))) (node (node (lf 3154370567) (lf 35737953558553) (lf 128658297348290) (lf 3408249)) (node (lf 100065759912070) (lf 106115557105825) (lf 15638077617) (lf 133051376877596)) (node (lf 53328528793617) (lf 5436448781) (lf 3260675) (lf 12482986042)) (node (lf 3288719399) (lf 1540279456911376406) (lf 3506497) (lf 133056342933606))))) (node (node (node (node (node (lf 548875) (lf 138554169589866) (lf 548875) (lf 548875)) (lf 385063) (lf 48934106603545) (lf 3227973)) (node (lf 97317584773257) (lf 66524816023593) (lf 893029) (lf 3187075)) (node (lf 84628054252200188107210760) (lf 106115221553312) (lf 1990771) (lf 12214255646)) (node (lf 53328528777233) (lf 13758980237) (lf 3514795) (lf 133053390143546))) (node (node (lf 2617434119) (lf 12953460881) (lf 119311240331416) (lf 3408215)) (node (lf 3422773267) (lf 11584825526706189451290) (lf 127558852591782) (lf 9664225296)) (node (lf 50029859676187) (lf 1679561) (lf 68727597867093) (lf 12482723875)) (node (lf 1315106069726691362) (lf 14027432081) (lf 3391773) (lf 737347))) (node (node (lf 109960827576454) (lf 133603213631667) (lf 68725718605909) (lf 3490145)) (node (lf 1243039678253408274) (lf 68723839311931) (lf 7181459531) (lf 102264782405656)) (node (lf 51131384569883) (lf 7047094345) (lf 1693419988130267224) (lf 13087653934)) (node (lf 7046766631) (lf 133055135768770) (lf 3457321) (lf 737366))) (node (node (lf 909820593553113227) (lf 1396146674501828630) (lf 138553297895580) (lf 3309935)) (node (lf 30238650327059) (lf 16980091037) (lf 15906726093) (lf 100066027552796)) (node (lf 2080595991) (lf 12175328511995280900106) (lf 1711436585126035516) (lf 12214599734)) (node (lf 1053944579064422538) (lf 16443416787) (lf 3391803) (lf 15435874400)))) (node (node (node (lf 1597575) (lf 11812593834) (lf 66526426882121) (lf 3162439)) (node (lf 936845489248239752) (lf 12953526455) (lf 7047274567) (lf 3416479)) (node (lf 119307280507017) (lf 680003) (lf 1666395641519685682) (lf 1597470)) (node (lf 53330676293649) (lf 15906611405) (lf 3244301) (lf 13087801408))) (node (node (lf 11208302727) (lf 63225878470707) (lf 51133398278171) (lf 3293529)) (node (lf 10403094675) (lf 1414162721943142426) (lf 66527500754985) (lf 9664462864)) (node (lf 50029859659795) (lf 1630279) (lf 136905641320661) (lf 704547)) (node (lf 56628540203047) (lf 14027432081) (lf 3408159) (lf 827459))) (node (node (lf 2885787659) (lf 1548467) (lf 53332555767837) (lf 3195235)) (node (lf 117108257235091) (lf 68723839311901) (lf 130307900334283) (lf 10201251864)) (node (lf 88521223397525) (lf 14027399367) (lf 136905641238745) (lf 11677769774)) (node (lf 7046897705) (lf 5973385299) (lf 3162419) (lf 15704342614))) (node (node (lf 112710479126669) (lf 100617327796375) (lf 1585320401323098144) (lf 3424627)) (node (lf 47830836371463) (lf 35737953509409) (lf 876647) (lf 13087506460)) (node (lf 18144022470673) (lf 1679437) (lf 139104597278908) (lf 133053121708086)) (node (lf 4094042157) (lf 14564368533) (lf 3522875) (lf 16912449632)))) (node (node (node (lf 106662426919046) (lf 35737416622125) (lf 53332287332377) (lf 3162443)) (node (lf 1204243) (lf 136902151184567) (lf 6912794663) (lf 83572547584016)) (node (lf 7969714099905612644488) (lf 1728707) (lf 134156727894226) (lf 827422)) (node (lf 106113677861009) (lf 1712327) (lf 3277077) (lf 12885729344))) (node (node (lf 891803995751907463) (lf 11289920815357025861650) (lf 1558296054712647706) (lf 3490139)) (node (lf 14161207443) (lf 102816351084699) (lf 136904835915977) (lf 133050571571216)) (node (lf 50031738707979) (lf 15503794375) (lf 16443662549) (lf 15704342563)) (node (lf 127005338427527) (lf 63228026200147) (lf 3178789) (lf 15704342595))) (node (node (lf 5033385995) (lf 1515669) (lf 68725718556701) (lf 3309929)) (node (lf 1237015) (lf 106115557187741) (lf 129758144512202) (lf 126454038577176)) (node (lf 121506572230797) (lf 15638077641) (lf 136905574121656) (lf 136351119769646)) (node (lf 90068884478223274941366282) (lf 6241853525) (lf 3359031) (lf 786522))) (node (node (lf 2080514055) (lf 100617260679318) (lf 1859683) (lf 3342709)) (node (lf 100615582834823) (lf 1441187618644951072) (lf 15906709713) (lf 10469810204)) (node (lf 35736342749209) (lf 5167996941) (lf 3187075) (lf 12482797626)) (node (lf 7315234829) (lf 48934106587159) (lf 3408193) (lf 16643981413)))) (node (node (node (lf 4764803079) (lf 35737416572945) (lf 103972048106303450790821912) (lf 3293521)) (node (lf 5570207763) (lf 16711622809) (lf 127008828350631) (lf 95667175669776)) (node (lf 1269787) (lf 630857) (lf 2007157) (lf 16643981342)) (node (lf 319523) (lf 53331750395921) (lf 3490073) (lf 136352327729216))) (node (node (lf 9740205152083120300038) (lf 12550824083) (lf 53332555817045) (lf 3318163)) (node (lf 7748434236364146507923) (lf 102816283967642) (lf 7315742819) (lf 10200793112)) (node (lf 102814874558603) (lf 1646665) (lf 16980549845) (lf 100067235512366)) (node (lf 126455515504774) (lf 102157552558725185994768402) (lf 3309861) (lf 16643981379))) (node (node (lf 13624254603) (lf 1098981675520901268) (lf 139103053717661) (lf 3309933)) (node (lf 30238650343447) (lf 139100906021021) (lf 1941613) (lf 138548666662936)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 68727329235005) (lf 12214362166)) (node (lf 129205167022219) (lf 6241820693) (lf 3522871) (lf 16241279066))) (node (node (lf 1215997189231296518) (lf 66524816023607) (lf 133056343859394) (lf 3424633)) (node (lf 100065692762246) (lf 869298094524989600) (lf 15839592656) (lf 136349911810076)) (node (lf 53330676293663) (lf 7315628109) (lf 3293443) (lf 12483035194)) (node (lf 3288719399) (lf 1540278906820018198) (lf 3522881) (lf 136354877866086))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136355683172466) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510375) (lf 53332287348809) (lf 3260741)) (node (lf 114910844559497) (lf 66524816023577) (lf 958565) (lf 3219847)) (node (lf 84628054252200188107194376) (lf 1597507) (lf 64329148424243) (lf 12482723870)) (node (lf 53330676293661) (lf 14832771277) (lf 3547567) (lf 136351925076026))) (node (node (lf 4764917767) (lf 105564995960976) (lf 136354006204568) (lf 3424599)) (node (lf 5570256915) (lf 1414163272303001642) (lf 127008761233574) (lf 13087408144)) (node (lf 50029725442067) (lf 1745097) (lf 13724918087124272316500) (lf 12885426211)) (node (lf 1368103) (lf 1712329) (lf 3490077) (lf 1597530))) (node (node (lf 109961364447366) (lf 133602945163411) (lf 68725718605901) (lf 3514795)) (node (lf 1243039678521843730) (lf 68723570860077) (lf 7181459499) (lf 105563317338136)) (node (lf 85837127663781805736280084) (lf 5436416009) (lf 1693419988130267192) (lf 11677646894)) (node (lf 3825606697) (lf 116562394103954) (lf 3244331) (lf 786518))) (node (node (lf 42333143965709) (lf 1396146674501730326) (lf 138553297830044) (lf 3482023)) (node (lf 47830836371475) (lf 1135012671898730652) (lf 139104127639757) (lf 102265050841116)) (node (lf 1288047087694594070) (lf 15772262603) (lf 139104127525053) (lf 12214640694)) (node (lf 3288703019) (lf 14295916693) (lf 3440955) (lf 15704342624)))) (node (node (node (lf 1204363) (lf 11812593830) (lf 48934106505241) (lf 3211591)) (node (lf 936845490254913676) (lf 12416639129) (lf 7047274535) (lf 3506557)) (node (lf 119307817394313) (lf 811075) (lf 1666395090623021106) (lf 704542)) (node (lf 88521223381137) (lf 14832738445) (lf 3211535) (lf 12885606464))) (node (node (lf 11208417415) (lf 63225610002451) (lf 51133398212635) (lf 3359067)) (node (lf 14161191059) (lf 103916399648939) (lf 13282128667113555558440) (lf 9664503824)) (node (lf 32437673615371) (lf 56630687899719) (lf 16712114419) (lf 737315)) (node (lf 88859811084653856798556166) (lf 14027399313) (lf 3440927) (lf 1597541))) (node (node (lf 221195) (lf 1466517) (lf 68725987057741) (lf 3309923)) (node (lf 10537345173) (lf 68723570745373) (lf 130307900334251) (lf 10201284632)) (node (lf 103914654638235) (lf 14564270279) (lf 136905641107641) (lf 126455514972206)) (node (lf 7046766601) (lf 6241820755) (lf 3277107) (lf 16241279062))) (node (node (lf 112159850864778) (lf 101167352135846) (lf 1585320401323032608) (lf 3506547)) (node (lf 47832447049751) (lf 1441187618913452080) (lf 876591) (lf 10469687324)) (node (lf 35736342749213) (lf 5436448843) (lf 139104060407996) (lf 136351656640566)) (node (lf 3288702989) (lf 16443482325) (lf 3277117) (lf 15435874405)))) (node (node (node (lf 1105927) (lf 35737416622121) (lf 66526963769417) (lf 3342667)) (node (lf 1543675923) (lf 136901614297241) (lf 128108608643271) (lf 85771570872336)) (node (lf 7969822190145161576596) (lf 1859779) (lf 134156727894194) (lf 15435874334)) (node (lf 88521156264080) (lf 1663175) (lf 3326229) (lf 126456722931776))) (node (node (lf 1122313) (lf 12550856883) (lf 1558296054712582170) (lf 3539291)) (node (lf 12013756563) (lf 103366643826858) (lf 16712016073) (lf 136349106503696)) (node (lf 85231410240267290920763402) (lf 13490512007) (lf 139104933028053) (lf 16241279011)) (node (lf 127005875298439) (lf 63228026216531) (lf 3195173) (lf 15705071722))) (node (node (lf 5033517067) (lf 2007225) (lf 68725718491165) (lf 3342697)) (node (lf 17044108140563) (lf 139101174472891) (lf 129758144512170) (lf 128653061865496)) (node (lf 103914654638221) (lf 14027399305) (lf 136905573990584) (lf 138550143057966)) (node (lf 102816082649227) (lf 7852466261) (lf 3408183) (lf 827482))) (node (node (lf 3154370577) (lf 1515577) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 83573018345606) (lf 106115557171377) (lf 15906709681) (lf 126454307012636)) (node (lf 53328528793625) (lf 6241787981) (lf 3195139) (lf 13087752250)) (node (lf 1433647) (lf 1540279456911474758) (lf 3440961) (lf 16912449637)))) (node (node (node (lf 188423) (lf 106114751783057) (lf 136903762026649) (lf 3162451)) (node (lf 1812127763) (lf 136902151184537) (lf 127558852821190) (lf 100065222246416)) (node (lf 17044376608787) (lf 11953940565911115726914) (lf 68727597867123) (lf 16912449566)) (node (lf 352291) (lf 53331750363153) (lf 3522841) (lf 138551351017536))) (node (node (lf 84122371432583) (lf 16308986035) (lf 53332555817037) (lf 3375457)) (node (lf 1220629) (lf 1548349) (lf 7315742795) (lf 10200834072)) (node (lf 85772310036618) (lf 5436416071) (lf 1135043461982863572) (lf 102266258800686)) (node (lf 126456052375686) (lf 102158438002440724053245970) (lf 3326245) (lf 16644595832))) (node (node (lf 11476885643) (lf 1499191) (lf 139103053652125) (lf 3162479)) (node (lf 47830836387863) (lf 12953559197) (lf 68726792233005) (lf 10469228572)) (node (lf 8117414157133615939732) (lf 8560262142083443769480) (lf 1711436585663037532) (lf 13087719478)) (node (lf 102266259726474) (lf 7852433429) (lf 3211577) (lf 16643981402))) (node (node (lf 1187857) (lf 66524279136297) (lf 133056612294850) (lf 3449251)) (node (lf 1253401) (lf 106115490054320) (lf 15839592624) (lf 138548935098396)) (node (lf 35736342732825) (lf 7315496973) (lf 3326211) (lf 12483076154)) (node (lf 401455) (lf 1777753) (lf 3547567) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac2406c3530655 0x1a4c2d5480f80ee 0x59c409c5f31023 0x205e34985f2902b) (w 0x5f440cc13302cd 0x206e3ef871d0f0e 0xbd42fec5870bf9 0x207e08e82b8903b)) (q (w 0x17dc410c67f0cf9 0xbd4412c5471047 0x20a6099877c904f 0x190a415c479093d) (w 0x19f633e882d8cfe 0x11c2417c54908e2 0x204431f483182fa 0x20d634986789067))) (q (q (w 0x178a41bc6930c7d 0x20e631f85e38d26 0x18f42de483b8556 0x20f618f81a50c12) (w 0x175241fc80f0e2d 0xc5c26a4835906a 0x9c2421c3131083 0xea4195484584ee)) (q (w 0x161434043a9874a 0x16ce2c385b2908f 0x9c2424c1d90421 0x6c4139484b848a) (w 0x144426a484d81ea 0x21460778818909f 0xb0c378485382fa 0x764383485585e2)))) (q (q (q (w 0x3cc13848578e06 0x216e06a827090b3 0x21760be81790d59 0x173242fc2490029) (w 0x8cc2da85cd8d0a 0x9f41314861834a 0xd4424d84b890c7 0x219e16282ee90cb)) (q (w 0x207a434c3a30655 0x178c2f9481f857e 0x13f2436c2a710d7 0x6cc250486f89c6) (w 0x1d6c3cb84b110e3 0x138c26a48738e82 0x1a2c346864090eb 0x21e616e82b890ef))) (q (q (w 0x1a2243dc7a30029 0x191c322487d8b12 0x11bc440c5fb10ff 0x160e2c185d89107) (w 0x17d22ecc83308dd 0x52442c68b0d1a 0x18ba443c13b027a 0x222631f862f8d26)) (q (w 0x1792445c5850bd5 0x223e2d6888d8d1a 0x52445c88b0c69 0x4ec09e88918f4e) (w 0x18bc34448938ef6 0x225e44182f2912b 0x5244cc7c30029 0x1eac00a489b8f1a))))) (q (q (q (q (w 0x227e3bb8014913b 0x1752450c88105e5 0x211c2a448a38d26 0x22964118548908f) (w 0x99c453c8a30be5 0x22ae11482a89153 0x99c456c5850bb5 0x19fc31348af8b62)) (q (w 0xfec459c5af1163 0x22de3498622916b 0x160c2d748b98cf2 0x16c445682689177) (w 0x22fe05880fc917b 0x18a2460c75f0029 0x9f43e84847908e 0x9d2461c78f0ec2))) (q (q (w 0x10243b748c58366 0x18fa463c7650ec2 0x1a3434548c9916e 0x16162c285b09197) (w 0x16c617988170c45 0x1d943c9827d0fd5 0x177c34385b6902f 0xb4c3bc45df834a)) (q (w 0x233e300831e919b 0x16fa468c4f1095d 0x8422c0c1a50b02 0x188c1fd45bf83ae) (w 0x2356295855691a7 0x235e15c805f056d 0x23663a581d71139 0xbfa46dc1d909b1)))) (q (q (q (w 0x22342eb48dd8442 0x2386295851691bf 0x83a471c47909ad 0x1a3431848e58366) (w 0x10d4474c62511cf 0x23b623c851a91d7 0x10d2477c4b10ffd 0x8843ab48f1876e)) (q (w 0x23d625887ca91e7 0x129247bc3110675 0x6cc10848f98366 0x23f61db87d891f7) (w 0xb0c37f48ff8ff6 0xb0c37b4901858a 0xb0c3c249038f02 0x16fc00a49058df6))) (q (q (w 0x129a483c70d0e0e 0x52484c311062e 0x4943ea490b8e8a 0x75c106490d8de6) (w 0x13fc1aa84b8921f 0x8dc15b49118a02 0x3cc12182709227 0xd4c1ac8502922b)) (q (w 0x1d1c2048754922f 0x1d2c27787e69233 0x1fb422487d49237 0x12cc1af491d8de6) (w 0xae43be435f874e 0x248610c82f4923f 0x1d2a491c213041d 0x19fc336492580ee)))))) (q (q (q (q (q (w 0x19a2493c5e70cdb 0x221417849298d26 0x175a496c5631257 0x24c6335892f8d1a) (w 0x19a2499c229056d 0x19f4239487d90fa 0x92c12982b888e7 0x24de465867a926b)) (q (w 0xaa249cc5f305e1 0x1a142b9493b90d6 0x69400385b5127b 0x25062548546927f) (w 0x1522290c5210a91 0x147c38e49438836 0x251e15f82b8928b 0x1402335c68d0cd5))) (q (q (w 0x19a428549498426 0x16262f982290b12 0x1a334c9450e3d 0x9a22bac5750ae6) (w 0x152a4a2c2a711be 0x2536133894b906a 0x1b6a4a7c1e30421 0xaaa4a8c27b04fa)) (q (w 0x9f43a0486b90d6 0x23743a549538e7a 0x255e1d3832a92ab 0x17b24acc22d0559) (w 0x147c2b145878b0e 0x250e14089428bdb 0x1a22239c41b08e6 0x114c2af495b8bc6)))) (q (q (q (w 0x257e13e82f492bb 0x8424b0c4e309ad 0x764106496383a6 0x147415f856c92cb) (w 0x25a6271856892cf 0x1efa4b5c27d0e11 0x9924b6c78d04fa 0x1dc356496f914e)) (q (w 0x15b24b9c71312e3 0xa9a4bac43b0a3a 0x199c32c48df91be 0x15bc12c85688cb3) (w 0x25e611682a892ef 0x13f24bdc4b309f9 0x1a1430f497d89ba 0xc7c1de861f8c02))) (q (q (w 0x260628e854892ff 0x152a30ac6850c29 0xb5c2b649838952 0x261e0d38266930b) (w 0x127a4c4c2810f39 0xb24374498b866a 0x263e1f4832a931b 0x18c24c8c4b909f9)) (q (w 0x13744a4492f925e 0x26561f1832a9327 0x265e2a982570ab1 0x17962f2868d0c49) (w 0x8424ccc4110a91 0x1b2c00a499b83b6 0xc141298302933b 0x1c49e8600933f))))) (q (q (q (q (w 0x91413a493d863e 0x268e12282bc9343 0x1bba4d2c3eb0ad1 0x11b24d3c7c50252) (w 0xca423348a19142 0x94c138446588ca 0x1452233c2450572 0x229c17a49a987de)) (q (w 0x26b603b869e9357 0x15b43ab49af8e7a 0x26ce419846c9363 0x37c0b349b582ce) (w 0x26e616482aa936f 0x11f24ddc2450a35 0x8e413849bd893a 0x270634685ac937f))) (q (q (w 0x270e01c82890209 0xaaa4e2c4790a29 0xb3417849c7911e 0x229645282f09393) (w 0x140a4e5c38d09d5 0x232423849cd8962 0xc024e8c3fb139f 0x270431849d38322)) (q (w 0x4cc21b88190c63 0x1c03a83a09383 0x1a1434385730c32 0x14c18f86010c06) (w 0xecc49e457386de 0x12a428149d58772 0xbd42a5821313af 0x13f24edc28713b3)))) (q (q (q (w 0x96415b49cb9396 0x20cc23849dd84a2 0x2786091816693bf 0x26dc06f840b1169) (w 0x2796220843693c7 0x10d44f3c88908d9 0x1424323866e93d3 0x17c430b49eb8c6a)) (q (w 0x27b600383650afe 0x145a4f7c2450e7d 0x14d428a49f1848a 0xc124fac47913e7) (w 0x22b431449f7844a 0x27e615c873e915b 0x9924fdc22904c9 0x27fe0b389fd9176))) (q (q (w 0x155a500c4e30ead 0x20b42364a038496 0x125413446278c4e 0x3bc32286470bb6) (w 0x11b42208a00905b 0x277e4ef81669403 0x3bc45ac8b502cd 0x1a4c31f8a00940b)) (q (w 0x27da2d5c8190b56 0x1b0434e87410532 0x5a40bb817b02fa 0x3bc48c85ab1403) (w 0x1d1c3a487030e96 0x1c0c2d5873e940f 0x282616e86e28b57 0x282e22084430eae))))))) (q (q (q (q (q (q (w 0x18fc416869311a5 0x110450589b0905b 0x1cf4416846d11a7 0x37c0bb85ab048a) (w 0x1d3c11487490e06 0x107c1f4874b0d82 0x14643a38a0307fe 0x35408b49b18a5a)) (q (w 0x5a40bb83fb0d82 0x15242368277091a 0x19ec32086250a8a 0x11042af868b0d1a) (w 0xfac29883f10eae 0x8ec28c43f18a3a 0x1d3c26e83f10d17 0x234a505c7030e92))) (q (q (w 0x20b423648d38876 0xb544e9482d81de 0x1d043718a0d8532 0x5dc0be81710d82) (w 0x146411488d3105a 0x1cf4503873f07e2 0x1c0c3a589191416 0x1d3c26e87470e92)) (q (w 0x182c18f43f18eaa 0x234e17189d28c17 0xfc64fa89b107e1 0x16ae38181770b55) (w 0x99423688370ba9 0x20de06e81770bab 0x17524d8c8850ac9 0x1cf43a0895302fa)))) (q (q (q (w 0x27d61cd846e92a7 0x157a503c4f50aa5 0x5ec4164a0b90ee 0x18a63238628941f) (w 0xc12508c1dd10bd 0x17f44e44a138532 0x17fc2ee4a158c92 0x285e14b85568bbb)) (q (w 0x159250cc2c90551 0x286e32286470d1e 0x9ca50ec5dd04d1 0xe6250fc0330062) (w 0xbc0de433b8676 0xcaa510c26f04e2 0x1d141f88a2389ca 0x2896444846e87e3))) (q (q (w 0x1802513c0ef02cd 0x180618f864b0d0a 0x19ca514c4670e79 0xc7c29486090c7a) (w 0x28b645883f89457 0xadc2d54a2f8c86 0x1b04267840b01be 0x280c129829d0a2e)) (q (w 0x1d241f283e10aae 0x1d14272832b0e8e 0x16ae3a5870307e2 0xfe406a80ef1451) (w 0x18fc39f86930c46 0x27a4236811d0266 0x280422085ab1232 0x1d241d887030e96))))) (q (q (q (q (w 0xfc43a384e30eae 0x16ae05a827087e3 0x188e297823b0a2d 0x129a302c605063d) (w 0x96415c46938672 0x28c625885529453 0x1362519c52b0ad1 0xab251ac1d306c2)) (q (w 0x158a51bc73f0266 0x14bc3454a398a3a 0x28ee09984368d17 0x146a304c609063d) (w 0x15aa51ec51504a2 0x15aa51fc519055e 0x29062958519049a 0x8a441683ff1405))) (q (q (w 0x14bc34585190e7a 0x1d3c3a387031402 0xfc452087570882 0x290e14b884a9483) (w 0x1cfa520ca410e95 0x282609981251412 0xfc452083a31321 0xc7a522c7450656)) (q (w 0x29143a4461f8c3e 0x18d63238634948b 0x992523c8190e7d 0x29043a44a4981de) (w 0x20e641c82a89483 0x28da50aca1508d9 0x1104507873d048a 0xa9439f4a0f8452)))) (q (q (q (w 0x15ac51f82bf1412 0x191c2f58a0f0eae 0x74c0bd84710c8a 0xe4c1d584d90d3a) (w 0x1d2c48c89910736 0x146411487490e06 0x1d1c1f88a410e9e 0xbfa152ca450a6a)) (q (w 0xb5415c4645857e 0x28de25484fe941f 0x151251fc3670655 0x11e451e4a418952) (w 0x13f2152c2a5148b 0xbc1374a4b8962 0xa542ab4a4d84e2 0x11f618b847c949f))) (q (q (w 0xf1a4dec3111379 0xc541e243c7862a 0xf2618a83c8878b 0x7521b5c31306d5) (w 0x120c257419f833e 0x12be243852883ab 0x149a1b2c30b06c9 0x68411a4527890e)) (q (w 0x8ce0d08232846b 0x1382118c1a10461 0xc341e044e1890a 0xef618683bc8783) (w 0x6ba1dfc30d077d 0xc2419941af833a 0x11de0d184768667 0xd7a294c48311a1)))))) (q (q (q (q (q (w 0x684430435f866a 0x234618589ec90c3 0x20624eac30d13a9 0x15f400349ed82e6) (w 0x15fe2bf80068afb 0x1a2bbc577000d 0x15ec00345798af2 0x15ee2da81a4800f)) (q (w 0x6922dac5b70349 0x16ec0d245b78b72 0x6962de81a48b73 0xc7a0e8c5c503a1) (w 0x181c18f45bb8c06 0x16f633084f2863f 0x13ca2e2c66509e5 0x1a342d244f38cbe))) (q (q (w 0x166e33f859a8b4b 0x16720e8c66703a1 0x191c2d3459d8c8e 0x167e2ff859e8b4f) (w 0x192a2d4c5ff0b51 0x1a1430645ff8d0a 0x170634285c08c07 0x1932279c68509e5)) (q (w 0x1a1c2bb46078d0e 0x16d634385b48aef 0x15e22ddc6870b75 0x19dc2db45798cee) (w 0x181633b86048b6f 0x1a2c5c6630b15 0x198c2dc40078cc6 0xc7e331831e8b73)))) (q (q (q (w 0x1872306c63d0c21 0x18f431646118c7a 0x15f631e857c8c3b 0x165a304c63d0c11) (w 0x17c42d145978be2 0x172e2f885ca8b47 0x15fa2e9c5f10ba5 0xc3c23b457f8be2)) (q (w 0xc5c23d44778902 0x18b618b80148be3 0x5231ec72b0029 0x1ebc00a4647860e) (w 0x193638680148c97 0x5232fc7b30029 0x1bb400a46618f76 0x19963df80148cc7))) (q (q (w 0x52333c7b70029 0x5dc4f146778d4e 0x103420186088cff 0x1a1e44682a88d0b) (w 0x1d3a346c1291431 0x4cc4db46a789da 0x1cae16182f08ddb 0x12ae25584ad1079)) (q (w 0x1742256c05f03c1 0x22e41fc45d18afa 0x1a140d247af8a92 0x1a1e34385ac8d0b) (w 0x289a4f1c8210a95 0x1b8c3818a19824a 0x26a61f189a894a3 0x294e28b83e50a35))))) (q (q (q (q (w 0x160252ac4eb09f9 0x225421b4a578596 0x11240948a598aca 0x26c41794a5b8592) (w 0x297e05a83c694bb 0x9ca530c0bb078d 0x15fc3284a63836e 0x299e15f856494cb)) (q (w 0x152a534c21305e5 0x84c25482f51046 0x1462411c50109fa 0xa1449f4a6b8762) (w 0x29be109808e94db 0x21124e5c4b11395 0x84c52e4a718452 0x12c427e850309ba))) (q (q (w 0x16bc2088a2c94bb 0x29ce16b856e945b 0xbc2322c2770c89 0x225421a4a758bfa) (w 0xfe253cc55f14ef 0x104406f843511d2 0x38c3d74a7b876e 0x29f631884348f5f)) (q (w 0x29fe2b284dd0a01 0x157a53bca770ac5 0x232c21885090986 0x1a3428384348987) (w 0x204c1784a818ac6 0x2a1628385629507 0x28b2543c2dd0ad9 0x38c1fc4a2d81be)))) (q (q (q (w 0x216e114885a9513 0x14223d7c2810f5d 0x182432a4a8b8a3a 0x2a3e06f83f8951b) (w 0x19e417889670a91 0x2a4631588b70bfa 0x2a4e27086090cb9 0x194c0ea4a9583e6)) (q (w 0x124428445b58b6a 0x152254cc3f7152f 0x26da54dc2650a0e 0x17cc4ed4a9d82e6) (w 0x2a7e2d788111042 0x59a550c2bf0ac5 0x4745134aa3823a 0x2a9e28e8556954b))) (q (q (w 0x2a0622481291501 0x2aa609284490869 0x10c2555c2590add 0x12a427e4aad93d6) (w 0x2ac61c084d4955f 0x1d04559c1871141 0x1404371821305c2 0x15ac1c3845f057e)) (q (w 0xefa55ac4e90ad2 0xe1c4b4461f8c3e 0x2ade23c85111322 0x2ae622e845f0655) (w 0x28243718abb8ade 0x10c255ec745024a 0x11e41d884d506c2 0xfa44d24abf854a)))))))) (q (q (q (q (q (q (q (w 0xa1c0c582f0934b 0x158c0f984e09583 0x196c2704ac38abe 0x157c254897c8cb7) (w 0x94415c4ac58a8a 0x2b263008476958f 0x474565c3b10869 0x2b3e1128302959b)) (q (w 0xb8c3a04ad185c6 0xd441a684fc95a7 0x14041aa84fe869b 0x2b5617a874086a3) (w 0x135256bc21305e9 0x12bc2a24ad988f2 0x2b76299851695b7 0xc0a56fc2850349))) (q (q (w 0x18e422c4ae18326 0x7c41794ae38c0a 0x11b2572c2cb0ac2 0x2b9e2b1887790ee) (w 0xbc4574c88108d9 0x182432e8ac295d7 0x15f42e181ae9587 0x28be517846c95db)) (q (w 0x25a2559c2c31565 0x260a427c4e3109e 0x93415d4aef84ee 0x17640b34af1857a) (w 0xd4c1ac886e8bb3 0x1cf4140826495e7 0xaea57ac229048a 0x2be60ee8af7827a)))) (q (q (q (w 0x295257dc32d093d 0x2b1257ec3250966 0x1422562c8cb1042 0x9141374aff88ee) (w 0x212e13b884a9603 0x9dc581c51d0aa9 0x17f446582f10ac6 0xe6c23786490c82)) (q (w 0x171c0cf4a5d94ba 0x29762588a5c8b8f 0x114c1648a1b08dd 0x2c1601981b89437) (w 0x127a583c4e90ad1 0x9ca582c4a1160a 0x155a584c2750496 0x139426a4b0b87fe))) (q (q (w 0x2c3e25b832a961b 0xcaa588c4b5093d 0x2032589c421083e 0x265a406c3e9070e) (w 0xa7c2ac4b15896e 0x2c6616282f0962f 0x155258dc2c505e5 0x15b258ec5390522)) (q (w 0x2c8629c8b1f85b6 0x2c8e0bb80df13a1 0x2321aac355132d 0x90c13a4b25808e) (w 0x2ca61488556964f 0x8dc15c4b2b8a76 0x2a2a597c2d9165b 0x12a44374a8b88ee))))) (q (q (q (q (w 0x2cce16288a09663 0x2cd61b0862f0861 0x2972594c52f1651 0xd4c57e4b37858a) (w 0x15b417286e29673 0x11c259dc43b0886 0x3740b34b3d9102 0x298e07a8a62967f)) (q (w 0x14625a0c2450571 0x25f25a1c52f047e 0x1a24235855f0736 0x14024bec4410c7e) (w 0x298428b4b45870e 0x9145104a618a2a 0x2a061648a80968f 0x1d4427684b10e9d))) (q (q (w 0x2d2e2748b129693 0x2344309831d0665 0x9c02a809f0afe 0xfe41fb8431086a) (w 0x7060e0883c863b 0xd925a6c53b0aad 0x135230ac8cf0c2a 0x12c40de4b4f88fa)) (q (w 0x2d4629b832a837b 0x2b5613b829f15a9 0x16f451886071515 0x8742c04a8b8912) (w 0x1d0417882f50596 0x155c1d08277053e 0x182c2dd851d0c32 0x1c843a1874d1586)))) (q (q (q (w 0x2d4e14e85569587 0xde45aac55f0a3a 0x2b0e25d846f1586 0x2c12544c40b1511) (w 0x18525abc559052e 0x9445144b5980aa 0x29464e98a5096b7 0xfe41fb80270665)) (q (w 0xc761db831c96bb 0x190a4beca4112f9 0x11b4520c641158a 0x2bcc4d28422958b) (w 0x19e44be4b5f89c6 0x22dc4948a9892fb 0x2a661db851f12fa 0x16f4494860715fd))) (q (q (w 0xedc28f8a9912fa 0xd842448b4e8b7b 0x2a661b38b0c8c0f 0x2bfe0f7804b127d) (w 0x183a33ec67d08d9 0xc9c2314b0d8b76 0x2d8e283826496c3 0x10c25a7c361169d)) (q (w 0x12ec1db831d0c0e 0x1b8a303c62f116e 0xfc455f4ad395a6 0x18243398526957f) (w 0x20644f7851896cb 0x2da625484a496cf 0x2d925b5c5b31031 0x12925b6c55f07ae)))))) (q (q (q (q (q (w 0x15541968277130e 0x1094071852d07f6 0x2a825b7c7470d82 0xe8c4ab4aa18a3a) (w 0xe9c25b8a5492af 0x14bc2a94b718656 0x2dd62978a3096e7 0x138c57989a50655)) (q (w 0x2de640e864896ef 0x2dee4b483e30549 0x28cc5bd847b1351 0x1d141d18a070656) (w 0x14ac2a984b71462 0xc94194842296f7 0x173c11982ac96fb 0x1cc21b80070992))) (q (q (w 0xc025bfc13301da 0x28c4f44b8184b2 0x2144099881916fe 0x27be4f7873c8147) (w 0x11e44c5c4b31315 0x2e0e19683fa96ff 0x18fc45b862f0639 0x173c118431d88da)) (q (w 0x124407780070a1e 0x24a41fb83f9004e 0x4c4099863f116e 0x27a4236831d025a) (w 0x265a5c2c4bb076e 0x13745aa4b878962 0x232c218836109aa 0x2d5631f86410c5e)))) (q (q (q (w 0x2b0a5c4c36f11a1 0x15ca561c5f30d12 0x18bc2188435025a 0x2d542378ac30ae7) (w 0x1b043a68b8708fa 0xffc20384010816 0xedc3a18721170a 0x1d243ab87530e8e)) (q (w 0xfda561c74b0e06 0x2d2445b874f15f6 0xedc236863f09da 0x12c45ab4afb8ea2) (w 0x102c36086a716af 0x11fc57d83ff1717 0x1d2c3a28ac30ea2 0x2b0e3a387490ea6))) (q (q (w 0x24a421884c50a11 0x147c4be85bd0c5e 0x1d2c56187551232 0x1d243a983b70eae) (w 0x1c0c3a58a010e8e 0x25f65bf8abe8b7b 0x206428c823f0e7d 0x1b042af80df0a3a)) (q (w 0x2dcc27e842109ba 0x16cc15283a7096e 0x2afe32088cb0c92 0x1cfc39e8a430d81) (w 0x4cc06a80ef01be 0x2afc1d889e907f2 0x1d5c236863f116e 0x2b0e23c8b569487))))) (q (q (q (q (w 0x1cfc15c837314cd 0x4c409985130c2a 0x10c421a8b55023a 0x2afc31788cb0762) (w 0x1d0c3a6863f0c82 0x2a6419545138976 0x155c296851114cf 0x84c2b985f315aa)) (q (w 0xa941f883b10a02 0x11bc1cd8b73096e 0x100420586c10a26 0x1d1452183ff080e) (w 0x1d5c39087430e9a 0x14b45b3873c87e3 0x1b042128b6f01be 0x2c0c2af45118e8e))) (q (q (w 0x13f410984dd15aa 0x107c5b883a3139a 0x1442289c7570e8a 0x2ce4289842507c2) (w 0x19242ee85b30bfa 0x1904465863f116e 0x13b43a78b4908da 0x1d242de83f10ea2)) (q (w 0x2dd43a587470e06 0xfc43a884ed0e9e 0x1d1c38187490b7a 0x2dd43a745118e96) (w 0x14441ff875109da 0x1d24381874707e2 0x171a1f8c74b0b7a 0x3b402981e90af2)))) (q (q (q (w 0x206421b82ad0552 0x1cf4122873f0266 0x147428c8229105a 0xee415283a71482) (w 0x16cc39087430762 0x1d3c25d86490b0e 0x11b431f862f12fa 0x1cf4425854a8a23)) (q (w 0x354077848d0e7e 0x27a41fc83f70266 0x22dc4be874f0a22 0x190c410863f0c5e) (w 0xb54528451188da 0x3bc132895304ee 0x1cfc37182450e7a 0x144e1148133024a))) (q (q (w 0x15ce15c8aa10a31 0x144c36080df15e9 0x474099873f0ae6 0x914051873e8ae7) (w 0x14742c8851900fa 0x1cf4076855f0af2 0x289c0b38363097e 0xec41dc8573086e)) (q (w 0x16cc28287210e86 0x18bc32485870bba 0x11b432088cb0c7e 0x159412289468147) (w 0x3bc25f873f0e7a 0xfe4218811d0266 0x14443a880a313d2 0x190445b862f1196))))))) (q (q (q (q (q (q (w 0x1d5448c846d0c7e 0x1c0c3a3874b07e2 0x28e2de87490eae 0x5a41b1c2990601) (w 0x1d040bb86c107e3 0x2804051451182fa 0x18fa051c7030e96 0x2d3a2b9c46d0c0e)) (q (w 0x18bc49484311516 0x155a2dec4bb0ea6 0x11f456a8a9916a2 0x140425884b70426) (w 0x18fc237839b10de 0x138c3a285bd0be6 0xffc20586c11232 0x1c843a184e30ae6))) (q (q (w 0x15ce3a38753076e 0xae426282290a1d 0x18bc494873f0862 0x18fc08e8a090266) (w 0x19ca2dec46d13d2 0x2e2c48c45c78c12 0x1d4423f85bd07fe 0x1d143a983b70ae6)) (q (w 0x15ce3a487030e8e 0x269412383c70549 0xa5c2ab827115e6 0x59c39e86c101aa) (w 0x15ac5048a27136e 0x138c3a487470a56 0x15ac1728462848f 0x12a42a2851d12d2)))) (q (q (q (w 0xc9419383a710de 0x2adc4ca45bd89c6 0x10cc1b084d5109e 0x16f41528abd0762) (w 0x18bc41082470eaa 0x192431f86430b66 0x1d24381874508da 0x28c3a5857309c6)) (q (w 0x84c2f98ad4854b 0x1b0428085571022 0x102c5bd852b048e 0x138c15283ff1232) (w 0x28c2b987030e8e 0x20644f742478e96 0xa9611480df106e 0x37c1528a6b07f1))) (q (q (w 0x2ad413b8b130d82 0x16cc45b85530aaa 0x11b4324863f1692 0x154a152c52b0e8a) (w 0x14ac15283ff1692 0x37c57a8a46854b 0x914156873e8867 0x289c21b873d0992)) (q (w 0x8a421986c10a26 0x282409989f88867 0x9dc4c04513823a 0x3541d882710a32) (w 0x289c0b384350e7a 0x18bc41084330a26 0x190c2d985dd0b0e 0x246423686490c7e))))) (q (q (q (q (w 0x91c3a882a50eaa 0x1c0c3a3874b0ae6 0x1442123c0a30e92 0x91c0be817115a6) (w 0x28e3a587030146 0x1a4a123c1df09b5 0xce425242a5836e 0x1d22288c1b70867)) (q (w 0x28c3a587570882 0x135c1b481de8a27 0x18a4337457389aa 0x181e28e850c8b7b) (w 0x10ec27182e50add 0x1d2c05184430dc6 0x25da360c5130e92 0x14f4195472189d2))) (q (q (w 0x12cc3a6cb3b0e7f 0xcd43a6474f8e8a 0x10ec390874f093e 0x1d243a580a30a26) (w 0x1a9c3a286c108fe 0x2c42353c6c10ea2 0x1cc2ba46c1866a 0x13a451989908e8b)) (q (w 0x14cc59d474d8656 0x1d2c05185130d4e 0x12f42b040a38e92 0x1a9e1db83f88a27) (w 0x22923a4c3b707ed 0x217c15c474f8a3e 0x10c447483fc8ea3 0xbcc4c985648eab)))) (q (q (q (w 0x20de44582aa905b 0x15b2427c5390aad 0x20342a949538a72 0x14cc2b6497d8ad2) (w 0x264e299856a9303 0x2656195838d09f9 0x13a42b4854d09f9 0x27e653e8a2693df)) (q (w 0x6145734a01876e 0x11e428b4a0988a6 0xe161c2806e9467 0x52520c1290869) (w 0x11ea521c02f016a 0x11ee0ec820f036a 0x110c3b882dd0dc9 0x11045994a478882))) (q (q (w 0x2a2e0ed84d894a3 0x7bc1bd83d91079 0x2a860a48147038e 0x1db250ac4531429) (w 0x114c4504ab58a32 0xa1c3b74ab7859a 0x2afe0ec82bc957b 0x2c6a569c05f0029)) (q (w 0x136a441c4411106 0x74c1064ad588f2 0x164c0624af38556 0x26c458d4af58aea) (w 0x147428f8ab49363 0x106c1438aea956b 0x4ac097857e95f7 0x85410b857a9607)))))) (q (q (q (q (q (w 0xb144358b1a9623 0x4b4098857c90d7 0x2cee2218ab29667 0x2d2610a82170349) (w 0x14625a7c4410ec5 0x15b4007824d078e 0x11fc1cc853306d6 0x1da4437875f093e)) (q (w 0xc94437876b09da 0xd4c1a78359064e 0x10ec5a7877116a3 0xe6426684fc969f) (w 0xd6424f835316ab 0x1d625abc769069e 0x18fc15d862f1476 0xd841b5846d00c2))) (q (q (w 0x159c3ad839902fa 0x1d8c5a88221040e 0x295428184fd0e0a 0xd3c1ac832507fe) (w 0x13bc39e8b4f06a6 0xd642528b570ed6 0xe622b3c769069e 0x4744f28b5186c2)) (q (w 0x1d6431781d90576 0x11b415f82c50c7e 0x8843ad817d1142 0x140c38287630426) (w 0x1dac39e886f0ee2 0x2d3c2b384ed09e2 0xd4c1a7835907fe 0xe0c1cc45678eca)))) (q (q (q (w 0x2df425884fd169f 0x2d5e3b584ed0ed2 0x1264126856d14a9 0xe641b580630422) (w 0x13bc39e85190a2a 0x2d9e3b584ed0ed2 0x2b1628f84411589 0x1dc25b7c44313d1)) (q (w 0x1d6c4bb885d158a 0x834110822309ee 0x1dbc1cc836b00c6 0x1db423f849f0962) (w 0xfa41f583e116ce 0x1d943b18b570656 0x13b439e87690e0a 0xffc3af876b09de))) (q (q (w 0xb7c1814b578ace 0x1d6c3728b67844a 0x5ec0be81710d3e 0x2b143828b7182d2) (w 0x1d845b88b8496e7 0x1d743b284410e0a 0x1db45ab83ff0e46 0x2ac44b44b7b8ec6)) (q (w 0x2d7c258854d08fa 0x1dc443784e316ee 0x2ac65ab875f16f6 0x2dee1f583e10a29) (w 0x28ec5bfc23f0eb1 0x1104236863f0c5e 0xfac1f087710a32 0xd841b3832b16ee))))) (q (q (q (q (w 0x2dc42b383ff0ebe 0x2d5c1cc87050eca 0x299a558cab10ec6 0xe625abc47916f6) (w 0x12641074b8b86ce 0x1960ed8064971b 0xaea5c7c2230419 0x13e41064b9183b2)) (q (w 0xab25c9c1d911b6 0x14641638229033e 0xdcc3b685c90aca 0x39c46883b70afa) (w 0x28ec21a807300ea 0x2e4c3ac81331032 0x16cc2c3862f1196 0x11c4324863f0c82))) (q (q (w 0x1a7c3b8817b0882 0x13c439e83ab12d2 0x12ec1cd87230eba 0x2e5623c8b7a8b93) (w 0x2e5e23588890869 0x11045cccb770ee1 0xca41cd8133172e 0x1da45ca876d076e)) (q (w 0xfac1f083930b92 0x1d7c40687050eca 0x17263b083ff1562 0xe4c2e48b930eb1) (w 0xeac4d745c99562 0x17263828ab10b92 0x2ac42b3875f10d1 0x14622e4c7630b92)))) (q (q (q (w 0x127c23f8869849a 0x26942b684f50ebe 0xfac2768769101a 0x159c1d1832b07c2) (w 0x17243b58ab10ebe 0x1dbc28f8544972f 0x11fc24f84a90962 0x13b43b4875f0eda)) (q (w 0x13241564b9b8ed6 0x83a5cec1331476 0x2dfa5cfc49909f6 0x2e6c28c8229173a) (w 0xe8c19583e107d6 0x11042c3875f0ace 0x190c4108b970ee2 0x11c4324863f0c5e))) (q (q (w 0xeac34f817b0736 0x17243b58ab10eca 0x12922e4c70507fe 0x17243b14ab1973e) (w 0x2dfe1f083c68b93 0x16c25cbc1bf0421 0x1db42b68749057e 0xfa41f58b7b14aa)) (q (w 0x172419683ff0652 0x277459b87588b63 0xa743b885550882 0xcac211842509d2) (w 0x1d6c26d84fd0b62 0x84c110849d0936 0x159c3af820d0422 0x16c63b287610b92))))))))) (q (q (q (q (q (q (q (q (w 0x13a43ad886b0ee1 0x273427e82130442 0x1d7c19584230962 0x2dec3b64b9b8ace) (w 0x29545b98497173b 0xca42e483ff0ee2 0x2dec23a84ca96e7 0x1d24236876d0856)) (q (w 0x1964314887f07ee 0xafc15585e90bd6 0x2dcc4d2856d09ba 0xfa41f5841f0ede) (w 0x4cc33f86c31736 0x76c0eb876b0eb2 0xffc5b885b103a6 0xe5419d8763065a))) (q (q (w 0x1d843af80090ace 0x10ae3b287050b92 0x10aa265c24d0ad9 0x2dda215c5c9072e) (w 0x10ec22087710e42 0x1d743af876d063a 0x2d5c3b583ff0e46 0x1d8c382876516e2)) (q (w 0x13bc3b585670ebe 0x1cf427887690ec2 0x1104235442b8856 0x1dc422f874c88d7) (w 0x4cc59d886b0dca 0x1d6c3b2885d0ec6 0x74c10982210446 0x136428087050eb2)))) (q (q (q (w 0xe8c272847d11b6 0x1da4278873d1532 0x16c61b383290ebe 0xe8c272849709f9) (w 0xedc47545e99532 0x17a42d846598e92 0x16c62e483ff0ace 0x1d945b884411709)) (q (w 0x1d8c1ff87230eba 0x16c45cc87610eda 0x11b22f4c7050ebe 0x21823a6c44116e2) (w 0xbc40e381f10152 0x2c6c15489e90aca 0x23ae2208133058a 0x9dc2a8854b0edd))) (q (q (w 0x13742b282bf05fe 0x88428185010952 0xcc108455187fe 0xafc0ec82b710be) (w 0x1d6c475882d0eb2 0x1d9c3af8b710aa2 0x17f422085050b92 0x190446586490b0e)) (q (w 0xffc3a686431042 0x1dc421585c9072a 0x1da4278873d16ee 0xcac3b185e9172a) (w 0x1c142d8875f0ace 0x292c21145518eca 0xfa4406832b071a 0x13b43b485670ebe))))) (q (q (q (q (w 0x15b22d8c5510ed6 0x1dc437285e985ca 0x2e723a6c4410886 0x11b431f88b70e92) (w 0x84c28184970e9a 0x1d8419683ff05e6 0x15443b584ed0ed2 0xfac2d887630b92)) (q (w 0x92415487588e9b 0x1db421685190452 0x21fc3a483f708da 0x17cc2fd85e3116e) (w 0xcb41ff87650e9a 0x1da419c88c10ec2 0x17242a8876b09da 0xf841f587630856))) (q (q (w 0x1d363af85670656 0x884281849b041d 0x16c42b684ea905b 0x1d7c2b3832b07d6) (w 0x9043b6485f8aa2 0x9dc3b8825d158a 0xafc42f88230ae2 0x23041ff874d0eca)) (q (w 0xfb42d887630672 0x1d7c2b3832b07d6 0x13b43b4882d0eb6 0x15443b584ef0e7a) (w 0x1d923a6c5c90856 0x20b43ad874d02fa 0x1cf42e48b7d0e0a 0x1dac276876909de)))) (q (q (q (w 0x17223a6c76f0aa2 0x94c42f482d872a 0x292c27485390aaa 0x1d3427687690962) (w 0x217e2a8876b105a 0x1d64372813b02c1 0x2cdc15f82cd0196 0x159c2208a5d084a)) (q (w 0x16c43b1842b1182 0xca43b885c90672 0x295438281790722 0x88c34f8a4b10be) (w 0x12c428182210eb6 0x20b43a684ed0ed2 0x15443b584ef0e7a 0x88c10740cb8eca))) (q (q (w 0x1546220855e8857 0x10c22b3c43b08d9 0xfda2d8c46d1112 0x10a22e4c43911d2) (w 0x2b6a213c427064e 0xb7c1b144298b8e 0x1cf612482b88b8f 0x145a3a6c2df0601)) (q (w 0xada416c23f0a5e 0x57242fc2bb016e 0x61436f488980de 0x69c109820a830b) (w 0x23ae116850a8417 0x9dc284893104cd 0x26962a985590a3a 0x129c25481a71299)))))) (q (q (q (q (q (w 0x22a417a4a55893e 0x2b6e0598014958b 0x2bc25abc8210a8d 0x6c44a74b7183ae) (w 0x2df60d9827296e7 0x2b125c2c2210419 0x6e42534ac584f6 0x8641d586ac9733)) (q (w 0x2e761ac84a49737 0x15ac5cfc38d08c5 0x2e8628b82b10ada 0x13625d1c22d0a19) (w 0x8b41314ba589ba 0xc3c240893e974f 0x17cc45182628903 0x15e42c680689753))) (q (q (w 0x208428f854680d3 0x2eae10c8b1a8b1b 0x1fa249bc9370ac1 0x12c42504bad8a32) (w 0x2e7619a8b9c975f 0x51a511c9171445 0x13f2060c1270182 0x14ac5304127896e)) (q (w 0x14ac28b8a0316f6 0x2ece5bd8a609763 0x1a8a5dac0ef07f1 0x2ede3c9870902f6) (w 0x145a5dcc45308d9 0x2ece5d98a039406 0x1e6a5ddc1870dbd 0x27a25dec6b5043e)))) (q (q (q (w 0x24dc2a34bbf876e 0x2f0607a8274926f 0x95c28b4bc38362 0x140c1c484ea978b) (w 0x19f42a44bc789fe 0x2f2e19c80349793 0xada5e6c479094d 0xcb42534bcf84a6)) (q (w 0x2f4e1f183c697a3 0x1bfa5e7c24b179d 0x1b9a5eac4410886 0x1b925ebc77d0886) (w 0x138c27f4bd98886 0x2f76220877097b7 0x2f5437884530fc1 0x2f7e295856a97ab))) (q (q (w 0xc02313c6270d4d 0x6d41084be185a6 0x57c1c7806e97c7 0x76426d438f82b6) (w 0x2f9e017884897cb 0x1e6a535c51d14d5 0x2f5448e4be98a32 0x1cf405c8518923b)) (q (w 0x2fb60da820e97d7 0x83a5d4cba905dd 0x9bc56d8bef805e 0xe1c2314bf184e6) (w 0x1c0a5f9c3ef1572 0x6dc0d8871709e2 0x28c0d9871697eb 0xae25fbc4ef09da))))) (q (q (q (q (w 0x94412c89dd00be 0x2fee16b82fe97f3 0x2aae2718aab12d1 0x2fce2b58bf30add) (w 0x15aa5fec4b109fd 0x300629c8bff85b6 0x300e51884ed0e2d 0x301638c846307d2)) (q (w 0x3012603c4ad1269 0x1c3428184b71572 0x138c590838d0a72 0x20346014c059802) (w 0x2de42364c038e1a 0xa6c35e87090316 0x15541ff8b1304ee 0x10ec29c870d0aa6))) (q (q (w 0x84c27b871316f3 0x138c38c8c03180a 0x14e45908c01071a 0x301627687189807) (w 0x154a604c53712ad 0x25a46024c0b8a72 0xd0c205861e981b 0x11b4116837b0186)) (q (w 0x3040a4814708de 0x169443f82a91482 0x17d42fd85e30c5e 0xb0c09482f10be6) (w 0x10ec55c87110dbe 0x1c14389818b181a 0xa7414887090d7a 0x1c2c38682770536)))) (q (q (q (w 0x14e451887170e2a 0x138c2b540c1896e 0x302c06085568187 0x30660187070a72) (w 0x12c438b854d1819 0x1c244a48b3a981b 0xcac274856b05c2 0x20341f487110dbe)) (q (w 0x15343898c0d1572 0x300c383870d096e 0x2de22a6c0c107fe 0x13a438985030426) (w 0x203427e870d101a 0x3062a680c10e1a 0x15525bcc4ef0e31 0x30429c856d04a6))) (q (q (w 0x84c40e40c18a9a 0x300e25887168a9b 0x299a606c4410e21 0xcd423c870d172a) (w 0x10345ac4c0f96ea 0xfdc21884350806 0x157c34488b70c5e 0x1c440b086df0892)) (q (w 0x1c3c38a870b0172 0x298428e82590762 0x1c7c51e83c7015e 0x13741c6839109ce) (w 0xca41b6836715b2 0x2be38e84790976 0x11b436f816902b9 0x22dc2c3863f0d1a))))))) (q (q (q (q (q (q (w 0x110420483f70c56 0x1c1c271871f0e26 0x136c508805f00b6 0x1c44326836915b2) (w 0x1c341d883e70786 0x294c11489a90e1e 0x2bc19589f308f2 0xce419a8c0f0e3a)) (q (w 0x2be19684790e1a 0xcaa3d7c4110f5d 0x284627289f38966 0x2b645cc823b14a6) (w 0x1c34004806303b6 0x2d66057882b08f2 0x77c05d81b50c99 0x14bc41685150a2e))) (q (q (w 0x19340da81de981f 0x145428b80bb047e 0x304429a8a109823 0x20ac23c84a70e1a) (w 0x1c4a609cb59015e 0x1c4a60ac4310882 0x18cc41085450812 0xec4388870f182a)) (q (w 0x14742998a3d0e3e 0x129c6078c110e3a 0x2bc41584a908f2 0x304c56c836116b2) (w 0x303e21d856e96b3 0x304623c8b5912c1 0x102414080e314a9 0xb408c87130d7a)))) (q (q (q (w 0x1c142538b99005e 0x1840b04c138e1e 0x304c0da864d00ba 0x1c1c3888a5b0dbe) (w 0x8fc126824b049e 0x26a45ca8a530476 0x1c7c2588a110e3a 0x20ac253870d1822)) (q (w 0x137426d8361015e 0x296e23c8b5909ae 0x1c34508824114a5 0x2d6426b80af1056) (w 0x6fa057ca5b08f2 0x284600580b504e2 0x1c7252dc0610281 0x2d661ff84090ab2))) (q (q (w 0x1d2a608c3b70ea9 0xa542ac49199232 0x102420886d09827 0x1b6c20587ea982b) (w 0x106c3664c17982a 0x305c3e88c198f8e 0x3076128826e9837 0x307e3f3840b0dad)) (q (w 0x308636c840b0fd1 0x1ba611c1db0419 0x58c2b780590722 0x2bc38d4c2582be) (w 0x288a614c717184f 0x15645e3855507d6 0x1a9c2de850e9447 0x5ac59f45bd876e))))) (q (q (q (q (w 0xaec0eb8ada967f 0x172c30b4c2b8572 0x1a640c687128b97 0x9fc2a5418d90ba) (w 0x185e29d832a84ff 0x46a42ec9af0e09 0x147412e4c2d819e 0xaa42b180bf0452)) (q (w 0x169444688cb028e 0x61c44b40bf8592 0xa7461648978586 0xd7408d4c2f9626) (w 0x1092618c4b906b2 0x11fa619c3250652 0xc54521447f862e 0xe1602e83849487))) (q (q (w 0x171a5dbc18d176d 0x305460c45c78322 0x49e1d38126982b 0x187a0d1c1a30901) (w 0x121c5b24481861a 0x2c8e2058b228c3f 0x2ada30ac30b0c29 0x120c2554ab7830e)) (q (w 0x3e400580fa8957 0x3ee1248bea81f3 0x11ea124c18b15f5 0x164403e447b801a) (w 0x6c458445918af2 0x2d96166892c95f7 0x211e3a4851f108d 0x126e019849b037d)))) (q (q (q (w 0xbfa5f5c87f08d9 0x78a60cc28d05c2 0xbfa61ac4d100c6 0xc942754c37851a) (w 0x30ee0f1820c9873 0x244261ec1a7041d 0x30e425c4c3f8366 0x26a64d48a609873)) (q (w 0x238c56c806303bd 0x310612c855491c7 0x1f1a621c23b04dd 0x1fa4622c7d50d4e) (w 0x312628f87d2988f 0x2aac3cf4c4b8f9e 0x313e1108964989b 0x4fa33ec67d0a95))) (q (q (w 0x22542b14c518162 0xd7402348959552 0x31561d5819698a7 0x2f262bc39100e1) (w 0x2c415c4c598762 0x317625682b898b7 0x2d5a62fc4e314e5 0x21f42864b578a3a)) (q (w 0x17be2dc85ee90fb 0x1db4630c51f0edd 0xaec030813e98c7 0x37c3534c6590be) (w 0xbee17d820c98cf 0x486090811f0afd 0x31a648a884d0c99 0x31ae4658a390aad)))))) (q (q (q (q (q (w 0xada636c2370579 0xbc1384c6f848a 0x9c2638c2451602 0x31d60178c73846e) (w 0x83a63bcbef0c99 0x10443534c798362 0x31f60eb88fa98f7 0x2f1a19bc3370731)) (q (w 0x6cc1374c399872 0x320645b86a698ff 0x158a641c4530e25 0x1c62535c43514d6) (w 0x2532642c71b015e 0x2536140841101c6 0x1552643c22d04c9 0xb6c15c4c898536))) (q (q (w 0x323651489f09917 0x17b2647c4b11609 0x1552648c2f3110a 0x32562b58c9389ee) (w 0x1fe264bc23904dd 0x28c3fcc4f109de 0x326e09186f09933 0xb8429c8c9505fd)) (q (w 0x32762958554992b 0x1e0264dc1331935 0xa6c64a4c9f89da 0x328e278865e9943) (w 0x1b32652c2d70ad5 0x1f2a653c0ef01ba 0x13c436a4ca989e2 0x32b627887d89957)))) (q (q (q (w 0x1ff2657c4f10ff5 0x110c4484cb189e2 0x1ba659c663113a 0x32d60b1815f00b2) (w 0x1b7a61dc0091875 0x1b9a65bc1290266 0x30ec0df4cb9824a 0x37c3bc41bb8376)) (q (w 0x1d8265dc6c50e0e 0x329e65386c301be 0x32f60b981770d59 0x32fe35080770e0d) (w 0x13bc35980770e31 0x330e03b871c9983 0x502662c3ab0a05 0xbca663c0110026))) (q (q (w 0x1e4c3568bb70432 0x332e07782669993 0x2122666c123167d 0x5d41784ccf8362) (w 0x31d41394cd184f6 0xcac55c872098eb 0x23e411347218f56 0xd3411683af0eca)) (q (w 0x142c259835112f6 0x11f41c084631572 0x258455584d908ea 0x1df43f487ab09c6) (w 0x964128851d056e 0x13521a6c5330a7a 0x77c27e83690932 0x14f41a684e312ae))))) (q (q (q (q (w 0x944510826f0f56 0xd3648d866f04ae 0xeac26b849909f9 0x158466481d309ba) (w 0xd343f682c50556 0x246c38987d50266 0x2884137874b0a3a 0x17ac2fd825704a2)) (q (w 0xd363be87930d1e 0x9645fc8c5b0029 0x95c1378271005e 0x1eac1a6838184a2) (w 0x33261128970869b 0x9641a682ff0e26 0xe621a6c2570e96 0x146c230849d074a))) (q (q (w 0xf1c1db87e90a66 0x10ec1f78061086a 0x2274035816302b6 0x5bc36886f301e6) (w 0xc04356879302ea 0x4cc40c816900ee 0x96438987c70faa 0x9c401780d504b6)) (q (w 0x18d4128825704de 0xe043be834d0b0a 0x95c12887ab1442 0x11d44f5434d8e96) (w 0xcac4868a99086a 0x2aac4bd843b0e42 0x13c43f2895709c6 0x1c4c3a587ab1236)))) (q (q (q (w 0x1f543e387e9076e 0x1c8628e85330a7a 0x59c4f5c6311551 0x274c0b486f3121a) (w 0x2252669c7d50602 0x1f54379891d059a 0x8bc5324cd58fda 0x13bc03d807908ee)) (q (w 0x19b4284850d09e2 0xfac29f4a658c66 0x1b40158c2f0236 0x2edc0af8163117e) (w 0x95c12d825902d2 0xd04300402b81f2 0x311c1fe84770683 0x13bc33588b10a12))) (q (q (w 0x59c2d685af09e2 0x10ec22284470056 0x1f8c3d48a65086a 0x3543b287ab0e62) (w 0xedc3c98cd50fda 0x1c4c3ea87c70fd2 0x4cc48f402b8a3a 0x18063ea8713023a)) (q (w 0x160c155820104cd 0x247e2d685af111a 0x57c0ad806d08c1 0x335c0b786f299af) (w 0x247c5138169176e 0x1c4c15c877d058a 0x1f9266cc7930fda 0x33765228cdb89e2)))))))) (q (q (q (q (q (q (q (w 0x240a089dd03c2 0x336405888bf078e 0xac2978535102e 0xd343b2874b04b6) (w 0x180439087c701aa 0x246a015c25104b2 0xec41db87e919ba 0x1c843f6802b19a6)) (q (w 0x1c4c3e380f90faa 0x1d2c12b825901aa 0x2a644f9402b869a 0x13c43f28479160a) (w 0x1c863a587ab1236 0x1c824f9c0ef0f8d 0x33661a687218a6a 0xff423b83d50681))) (q (q (w 0x22c41b88509188e 0x299421a84390cd6 0x289c1db85ad0b5e 0x13bc3e387d501de) (w 0x33643f4860109e2 0x147439887e30f52 0xd343b2874b04a2 0x96412b830102d2)) (q (w 0x18a462343418e26 0x156428483ff0cde 0xedc64784b108ea 0x33663ea87c70fd2) (w 0x45c66ec18f12e1 0x14fc3d783eb0da2 0x2aac66a8cd90fd6 0xedc53284350876)))) (q (q (q (w 0x147439887a90fd2 0xd343b2825704b6 0x246c1a087930056 0x96430084f10fca) (w 0x1f543e3871304a2 0x27cc1a687210e96 0xae389834d0eca 0x25521a0c3b71745)) (q (w 0x237448d434d89e2 0x14fc4ab886e8c03 0x149c2e986748e43 0x147458545278466) (w 0x25562b1846d0ceb 0x27ce18b83151479 0x225616684491129 0x10da51ec2450a31))) (q (q (w 0x7449f4837906e 0x4141fd854b0396 0x167c45b882105ea 0x192431f86430bfa) (w 0x2996124846d0582 0x40c238859b0c85 0x164c22c80c706ee 0x4cc58185750c76)) (q (w 0x8c091812f0256 0x2a441fc83fb079e 0x37c532843b0fc2 0x4cc3eb87a50e5e) (w 0x11660ba812b025e 0x8c1e08b030c41 0x17cc45b83f907f6 0x112c162874f05e2))))) (q (q (q (q (w 0x4ac0ba8a6508b2 0x1cbc3d287d7025e 0x1f143ea80df0266 0x116607f8c150266) (w 0x164c1a380c7020d 0x1442bf85750c16 0x166c43f82ab08e2 0x110c21f843d0bc6)) (q (w 0x9242f985f70bf6 0x36c06b817505e2 0x299612b856c8c77 0x21fc2368ba38876) (w 0x87403e4cd58bf6 0x15dc2bd8b110b1e 0x35c06d80530aea 0x16cc31781671476))) (q (q (w 0x5d423686490c7e 0x1f4c66a82f51746 0x9dc15f82c50582 0x1cb43e487a102ea) (w 0xbc431d88149623 0x1cb43e387c51622 0x30540ba87a10f92 0x18ee13b845901fe)) (q (w 0xf4398839d13bd 0x16542c585b9063e 0xc3416182c1018e 0xf7c1a5801d013a) (w 0xbc417a84830396 0x41408183f907f6 0x22c42f9854b0a92 0x16bc40888210b36)))) (q (q (q (w 0x116431d80df136e 0x5d407f8277182a 0x2762778746807b 0x116635480770e1d) (w 0x162e227844b0c15 0x1a4a31dc0f504e5 0x8f415c4693836a 0x2e8e0d388489623)) (q (w 0xae266ac13b10f5 0x6cc4244cd98276 0x1f3c62588ea99bf 0x338611b826e91d7) (w 0x45a442c88505dd 0x17040d74ce381ea 0x3396012857b0b83 0xbae17582ed126d))) (q (q (w 0xbb62858927054d 0x2a4a493c21d0741 0xf341b7834303e2 0x10d4237846d0aca) (w 0x178c31a887f0d12 0x21ac15588370bd6 0x5f416284410266 0x1e84673c7c5126f)) (q (w 0x33a63c781d30f92 0x1f1a675c12f0ae9 0x1f12674c70f19d2 0x178c1558ced8266) (w 0x33c6258855499df 0x5f44618cef1271 0x8413349398f1e 0x178c1558b0301d6)))))) (q (q (q (q (q (w 0x105c2f9858b1146 0x230c45282f1125a 0x1cb43e487a10fa2 0x1e3c0be82c50ec2) (w 0x196e2db865a99e7 0x1e3c0e982c51271 0x122447a8bc69273 0xf8414e842499eb)) (q (w 0x24e46788a311672 0x1c3c3e384bb0ab6 0x145c28c84bb0be2 0x1f2a49cc77919d2) (w 0x14bc6794b3989da 0x24e43e3851d03a6 0x144a49cc7790e1e 0x156c3e888eb1896))) (q (q (w 0x144e3b0878f058a 0x33d4679c2070941 0x156c27687cb11ea 0x19b434485130976) (w 0x8b415385e70bc6 0x12ec49c87cf08fe 0xb143b081d319d2 0x2792289c7790f1e)) (q (w 0x24e61b087c50266 0x1594674c4410f89 0x24e426c84dd19eb 0x17cc2fa862f1196) (w 0x1f1c162817d05e2 0x1e3c461870f19ef 0x13941b384d899f3 0x15642968b0e99f7)))) (q (q (q (w 0x1b3467d8b130aae 0x1e8c67b827704f6 0x1d8467c87cd0e1e 0x832587c7cd0f1e) (w 0x24e43e34cf78426 0x4cc15485eb0c6a 0xb1423e84db0f8a 0x194267cc7cf045a)) (q (w 0x23ac01284771606 0x24a44318c870552 0x1cb43d088a30bc6 0x1f3c11682c50ab6) (w 0xd241be8a92804b 0x17b42b081f107aa 0x1a2443385490a8e 0x312c01285f30cf2))) (q (q (w 0x1f243d087d11186 0x1f3c3c782c50ab6 0x33a452e40258ec2 0x1f1c162817d07ab) (w 0x1e3c67c8489004a 0x2c3c38787610f9a 0xb142608cee90cf 0x17d446582c519ea)) (q (w 0x1e3c162817d05e2 0x5f43e344c18f8e 0x33be16283d4961f 0xb1417884c10be5) (w 0x33c2260c78f161e 0x9dc4618cf58a5e 0x1c3c27687cb0982 0x148c1de44c190ce))))) (q (q (q (q (w 0x2c0c285850f0c42 0x39407584c70266 0x24a464382a70552 0xbc42f988a30bc6) (w 0x1f1a1dec22d058a 0x2c3c1de88c307aa 0x1e3c162872d0f42 0x130459c87610f9e)) (q (w 0x1c3c3bc851310ce 0x188422283be877b 0x13242bf84370872 0xaac07280eb00a2) (w 0x20442f1862f1032 0x110452e43bf8266 0x294c1e343d582fa 0x69c13444c18a36))) (q (q (w 0x148e59c87cc8a27 0x39407580531711 0x161443f881908de 0x74c15588370bd6) (w 0x1f1c1108441041a 0x4cc39687cb09da 0xec428e8a7690cf 0x140a53bc51b0a2e)) (q (w 0x11bc107839b0932 0x1f341df863f0442 0x1e842208a7708f2 0x1f1c09985050e5a) (w 0xefe38787c510ce 0x1de2433c1db09b5 0xefe1de8761077e 0x29de22089b313d9)))) (q (q (q (w 0xe744658a9316d9 0x16b460a8419082a 0x329c4f68a770bb2 0x64c0c886a90d9a) (w 0x1f1c11084410606 0x1f243d087cb09da 0x2f144e944198266 0x18dc2d98819194e)) (q (w 0x4cc28d83b1086a 0x2ce624c8bc693db 0x27b423c8221041e 0x10642ad87c70882) (w 0x1bbc38785050f8a 0xefc15f82c9058e 0x329a1dfc3bd0ef2 0x239c53549ed8b8e))) (q (q (w 0x27b440c4a6b9196 0x33e62c38af293db 0x14c1b784bf11a1 0x11bc2b280e501d6) (w 0x21fc344881913ca 0x17ac2f185850c6a 0x33f622081330552 0xdbc1da83430c29)) (q (w 0x11b423780570992 0x18fc15689e5086a 0x16b4408888d11ce 0x33f416486ef13da) (w 0x8b439687c90882 0x1de43e381330ec2 0x306c140882e99ff 0x1f3c67f87c49a03))))))) (q (q (q (q (q (q (w 0x69c4a24cff8e1e 0x2516106820f03a6 0xefe1de83bf19fd 0x5dc37785c70d99) (w 0x1c3c3e38d0382e2 0x155a1dec3bd077e 0x23d21dfc52f0536 0x9ec1324d0589da)) (q (w 0x1cb467e87c49a0f 0xb141de82290ec2 0x33f63e387790f1e 0x329c13d896f19a1) (w 0x1e3a4b7c7610d9a 0x33f63878cfd161e 0x24f2684c0eb0ae9 0xf7c04b801f0686))) (q (q (w 0x11bc2b1837b0096 0x5240a3816708da 0x169c2c2887f0d12 0x114c15485eb0bc6) (w 0x251200fc2c90246 0x171c65387610442 0x1cb4681801f0dde 0x17124a2c7a10f92)) (q (w 0x232c5b68609097e 0xd0c20a8c150912 0x10642d685d906de 0x27b422089c114ee) (w 0x1f243d087c50266 0x329c3668d0303ee 0x2b8220cc70f0b8e 0x106435489ed843e)))) (q (q (q (w 0x1bbc4a282bf058e 0x1f243968d03003e 0x1066282870f0f42 0x251609984410bb1) (w 0x1de41de82290831 0x33f46818cff19fa 0x23721dec7c70e1e 0x2bca20cc24d0496)) (q (w 0xd7c0dd4a778bc6 0xef43e984e3041e 0x18bc56585188377 0x1f1417a81330be6) (w 0x15b412e843b04ee 0xb941098533019e 0xd741ab85029597 0x15ac55c89170376))) (q (q (w 0x2b2c17285330ada 0xef43e987790f46 0x6620ddc70f0f1e 0x1fc03e43578446) (w 0x20444b407d83ee 0xbcc2fa85a50292 0x110c3e240818586 0x1aa43e38081112f)) (q (w 0x1442bb858f00fa 0x278415580e501d6 0xbcc2f988110bc6 0x48c161872d0f42) (w 0x1bbc3c787610426 0x1f63bc870f0376 0x17ca040ccf90c91 0x2d144b4457794ee))))) (q (q (q (q (w 0x155c2f88b1309c6 0x327429588e10962 0x163e3d182771186 0x1f4c2c7857705e1) (w 0x1bbc09182c3077a 0x6ec03e878f0ef2 0x20643e2407d8e1e 0xbd42f988110377)) (q (w 0x26022bbc21304f6 0x15dc3b0458f85ca 0xb943e945778e1e 0x105424048e1877a) (w 0x10d4132846d0456 0xdbc47385830c7e 0x17642d685af1022 0xcf409988191382))) (q (q (w 0x15b421d8ab90f8a 0x1de43d187c90a66 0x1f4c3e388e10a0a 0x1b3413d8ca7077a) (w 0x1f438787610f1e 0x20442f98cd08457 0x1bbc1618123167e 0x1de403e86cd0456)) (q (w 0x1f6387878f0ec2 0x2902115c0430121 0x131c28544158886 0x15b4555851d0f9a) (w 0x178c49482a705ca 0x8b43c782f30be6 0x120610987610f9e 0x131e15f856d0fa5)))) (q (q (q (w 0x321c24781c519c9 0x1f44461854710c6 0x1f3c116872d0f92 0x7163c782c10ec2) (w 0x124c3e588f50941 0xab2470c475034e 0x3ac0d1812f00a2 0x2e9c134827901ca)) (q (w 0x147428581c511c2 0x178c4948821098e 0x8b42f985f71146 0x1e3c16087610f9e) (w 0xbd44a988c28347 0x84c3e981f70346 0x1204387878f057e 0x33b453b41a38fa6))) (q (q (w 0x120629c85e8838b 0x7142f982f11186 0x1e3c1de87d30ef2 0x131e067825c838b) (w 0x1f2c25983a70a05 0x1f3429e84ed0656 0x1f4c3d184e909c6 0x17a62b6856f077a)) (q (w 0x71415f83bd0fa6 0x245e589855891c3 0xef43bc81a311c1 0x155a470c07d0e1e) (w 0x29de3d185691696 0x1f4c29c83bd0fa6 0xbc413b88c3077a 0x8b415485e30be6)))))) (q (q (q (q (w 0xb0c09187610f9e 0x2b2e3bc878f0dde 0x238603e870f11c2 0x48c377858f0345) (w 0xbcc2f985e30552 0x1c3c3c787d30426 0x230c2958a768347 0x178c2f982f104ee)) (q (w 0x1bbc56581230552 0x1f4c3bc81a3038a 0x8a4387878f077a 0x9442b641a391c2) (w 0x23840d182bf038b 0x1f3a0d1c3bd0fa6 0x1de4114822d00fa 0x25bc387407d8ec2))) (q (q (w 0x1c3c653857691c3 0xafc2f4878f0d9a 0x1f4c3bc81a311c2 0x68e03e878f077a) (w 0x15de1e6836f1279 0x11bc07280eb00a6 0x206451d843508da 0x17ac2c2863510fe)) (q (w 0xcf43e381330552 0x1f243d08ab90f8a 0x10ec38787a30e5a 0x2386091893a8bd3) (w 0x394075804b0ae9 0x7bc2bd893b93c2 0x17ac2d385850292 0xbcc17882790552)))) (w 0x1d8439687c90f42 0x2384091843b0f1e 0x1c3c3b085e90dde 0xbd3))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(15,20771215915279992755492794126762762269),(18,41210976687880461586802561360968769567),(21,16443097184),(30,6825840278565533507609),(50,8670879537985821442187),(52,1541626551262151097847801211600902),(62,58035302350048965559738400),(64,13024194045784655093786),(78,11677818966),(81,1425454),(87,133606435250206),(95,8458230325792717672424338740191258),(96,16980582430),(97,139104597401788),(101,14564114486),(124,12215058583),(125,1099011912359174291),(144,123615100178952994481725446),(147,16712040649),(194,702614870398582801),(198,9664208929),(207,10994736874783114616842),(209,66498004466298507070455840),(210,1819509227992186914),(215,10847144907794660253702),(221,10551924952167558144022),(222,1121524411998199942),(224,2028448957264014187369993070764066),(226,139102986404019),(232,128452205509049651562856456),(234,1621353597059530792),(261,96218676338727),(277,7674750854956036858001),(280,1378133375436873746),(281,1378164161762451474),(282,1378164162030886930),(291,8670987639222433071242),(292,4464548965583463874585),(319,13872496536165005320233),(338,127008761110663),(373,309521584107519482296655028257),(374,35063091961346952054325290),(381,869298643676774561),(398,156547503123621811077211596800598703620128),(399,14794739153262386675778),(409,1468229558448218118),(411,114362766925959),(413,8486439133692984574086),(416,111829918476942290041921591),(422,869298094524391520),(424,15839338672),(426,136903694885065),(427,864788446979563676),(431,127008090169480),(433,106115489857689),(434,1486246156249423882),(437,128656552321162),(448,134703195054263),(450,13624279181),(455,56825417187140972093505674),(468,116562259886225),(478,837769597994115158),(479,136905506881729),(480,12470512453668838203410),(482,16242082003),(483,14228807826),(484,16242073746),(490,616563959642325039357987618847),(504,106115489800225),(522,12765583798204147130397),(524,12953477295),(531,16644776088),(532,511805285337479959051515661745160391819330),(533,11745411217),(537,127558852329607),(556,9664380975),(562,16913244316),(563,1094477526070411414),(565,12987070831177367224400),(569,299616551934913576221182001177),(571,194620672491619),(573,8375664079363223412871),(574,16242229475),(575,16242262243),(576,139104932823197),(589,128106460790951),(597,299613227610234533880162254882),(598,128654538793115),(599,1675407238955417684),(608,133605830836370),(609,69293514628534381390676508779802746962),(611,9002857885867223261337),(613,139104597278899),(624,1639370194860736556),(633,213862125977646),(648,127558852468871),(649,1396207697397170198),(656,13872496542212319518776),(657,15705358422),(659,36272091640008663909163026),(660,1621353595046060072),(678,1950155949793017888),(680,14020088509751603503195),(691,1585388571379564576),(697,1062978719843827886),(698,14351864145614343323654),(699,136127736113469058633904520795587931619334),(700,14647012050793696149510),(701,1747451633954258978),(702,14942159955973048975366),(703,15089733908562725388294),(704,1842027226129039394),(705,3449143),(706,3514655),(707,3547451),(708,1445753894462185570),(709,123315045737123898500644930),(710,15532721526545035624504),(711,139104530170013),(712,19948973277228446670471174),(715,3350805),(717,3449113),(718,3514649),(719,3547417),(721,3350811),(722,3416349),(723,3514653),(724,3547421),(725,950360688727310483),(728,29319845736440270149992480),(729,3547423),(730,31738066351074600693334050),(731,1787984030600593442),(732,1805998429110075426),(733,14499591248083033849922),(734,34760233285634986286137366),(735,102816082608267),(736,14352026281799475060742),(738,222108463185966),(739,12953297049),(740,27506309415048039130251290),(741,2711851),(742,3186995),(744,11326598117525976858630),(745,3350835),(746,240188176162094098593387642902),(748,29319845686869884500394006),(750,3547447),(751,1409681661901471778),(753,3383611),(754,2810171),(756,5131996857256391099027747913482272),(758,14020088512500852293692),(759,1427696060410953762),(760,15705358563),(766,3547457),(767,3187043),(768,1053948428294750304),(769,3187015),(770,14647165200672710262850),(771,1666466560019677234),(772,14942313105852063088706),(773,15052993570294320398402),(774,3318087),(776,3318097),(778,32040223946946570214768650),(779,1121531011081502914),(782,3318105),(783,36272091640008665385730114),(785,136905506963639),(787,284755528881373903497283764246),(788,3514711),(790,124804368777350),(791,3383643),(792,2842911),(794,3514715),(797,828762947891437703),(798,80273610948643),(802,106114683740217),(803,80273610948675),(805,80273610948709),(806,80273610948638),(812,34760011924706101771681818),(813,32947139744644018567708706),(815,1035908187906162790),(816,1089951383434608754),(817,702641815480746012),(818,1116972981198831736),(819,1053922586415644778),(820,1135043453391888414),(821,3416435),(822,3449203),(826,136901546647641),(827,657604719695413264),(830,36573843403009611417452576),(831,3579060201952221806617),(834,2454419176951518759556780346638370),(835,1292566082363998234),(837,136905506832567),(838,11585118278274758623261),(841,127008761045127),(851,12618090910408166268950),(864,136904701657289),(886,86441553801713006451875865),(912,74962440810703444522991810),(917,11806208973589243494429),(926,1094478076094660755),(927,1139545409590984898),(930,117570471080879847869915142),(932,12618090910408166268998),(934,106115221422237),(935,309521584070535900715876286496),(936,73449401725068866288173190),(938,27808651550416138681237526),(983,4464634531228745654297),(1020,15705358383),(1030,121510599205058),(1031,1035907085977903135),(1032,3383583),(1033,2629919),(1034,1445673074652561430),(1035,1116998272918749241),(1036,10551947470165694996502),(1037,86447346525242053827764246),(1038,1950094376537817120),(1039,102816283074587),(1040,3449209),(1041,71334297747781722267123744),(1042,1445722008624889912),(1043,36574286156377732283760672),(1044,837722313356206107),(1045,1094503917638443206),(1046,136905506963643),(1047,36574286124865180886564896),(1048,12986944725439260139551),(1049,2892063),(1050,3088695),(1051,27808651491857247890653210),(1052,1589803657770450970),(1053,1589803657770385434),(1054,247613398103517356856353030178),(1055,126453501706287),(1056,129758144315587),(1057,15839617219),(1058,100617260548153),(1059,309521584070549424160954171448),(1060,129205167055014),(1061,1094477526070378553),(1062,828762948495417479),(1063,139104932790456),(1064,86441553801713007995387935),(1065,708131022280062442320593084447),(1066,96719821358681035907727392),(1067,1058439924568932382),(1068,828762948696744083),(1069,101167351095319),(1070,100067236249654),(1071,103366643761299),(1072,34458075451054093767082002),(1073,11437526296992653131814),(1074,136355079839911),(1075,1058470170803429515),(1076,134156727763133),(1077,37781330205425513064038426),(1078,1445688469694595114),(1079,139103993397456),(1080,1044962122311065775),(1081,75263971064079190686351406),(1082,139103993348298),(1083,1715924790516842528),(1084,1139513522008596634),(1085,80273610948694),(1086,1715935237420761138),(1087,3514721),(1088,2892097),(1089,309514329630138468605683433504),(1090,1715907196183052336),(1091,873801142584434822),(1092,544755278406032920444406988938),(1093,2842939),(1094,3416379),(1095,2580767),(1096,80273610948698),(1097,707150362641645626),(1098,37783211917454912755327005),(1099,53332555776029),(1100,1134987379708313724),(1101,864771402066083904),(1102,80273610948704),(1103,837749804301860922),(1104,29319845722916825407553568),(1105,3383607),(1106,36574286084320138514333728),(1107,2629943),(1108,1445686270402805782),(1109,1414228693312036890),(1110,2810167),(1111,1292563883072208918),(1112,3449175),(1113,2810143),(1114,26599578080260235488083990),(1115,3383639),(1116,3088727),(1117,2547999),(1118,1292563332980850710),(1119,100065961238662),(1120,819735405792378934),(1121,1116998272918667321),(1122,1040432131183337622),(1123,136351656386614),(1124,2892119),(1125,3416445),(1126,106115556360250),(1127,14315123807345938333762),(1128,32039338462675541940060166),(1129,1139516820946133145),(1130,1139547611231617208),(1131,103366643826827),(1132,6899852479376994861102),(1133,1062978718233223343),(1134,106115490054319),(1135,1400652473420890154),(1137,8966180598543021457582),(1138,127005875372207),(1139,3416411),(1140,2842967),(1141,916151800326586246175534833719),(1142,1094503917571162290),(1143,1135044010932404326),(1144,12765664863547799822362),(1145,1135013220848730158),(1146,136904834859094),(1147,126457260597382),(1148,1044962120432017583),(1149,127005875364010),(1150,1035891143059628115),(1151,1089997560506671187),(1152,1134992872366907451),(1153,8486340029205837258813),(1154,8929061886975671803965),(1155,6457108103609828458526),(1156,15503745190),(1157,783706608773414958),(1158,85768349671451),(1159,102816149790859),(1160,136355281420464),(1161,103366643867818),(1162,842274297670213779),(1163,9187523495984113320089),(1164,136351119515694),(1165,15704899680),(1166,16912711773),(1167,710595718614070529746301829142),(1168,11806208971939372072977),(1169,11745411121),(1170,95663954321425),(1171,101552757562481950083915817),(1172,3383667),(1173,1715907196183052320),(1174,37783211921949166198521888),(1175,2842935),(1176,3039543),(1177,103366643761203),(1178,12550873242),(1179,20771337617174625256993328191460687903),(1180,104579573337762635197145119),(1181,64639512227614097568493367376658800653),(1182,2028448957264014187361744988487686),(1183,247607956756593337525648572422),(1184,1693481561117065272),(1185,13872496542762679066649),(1186,309514329630138465305336471574),(1187,102816283836477),(1188,15839395889),(1189,1400686011545747512),(1190,4464580488031405129753),(1191,1053944579131490442),(1192,1116976274834137143),(1193,139104932823228),(1194,7708187234437712904646561622360096),(1195,14228791490),(1196,11585073224686030372890),(1197,3121467),(1198,14020088509751603503133),(1199,11806461178466844147744),(1200,139103993348266),(1201,11745411115),(1202,129205167063215),(1203,139102985822269),(1204,139104597401820),(1205,864757652734271518),(1206,1116999922856960055),(1208,79171280035871),(1209,9664462895),(1210,139100838338653),(1211,16980476124),(1212,11585073225236054728730),(1213,129757875929289),(1214,76473745668182069678317762),(1215,2028463815567242959403672777801746),(1216,139104530170044),(1217,1693481561116835896),(1218,1139544860908855483),(1219,1396207697464320022),(1220,9150449786876590481433),(1221,15503999177),(1222,7084252354570109820987),(1223,995414828352340162),(1224,1117022465396703432),(1225,139104530301116),(1226,8560284662281073656002),(1227,16712007896),(1228,13872496542762007986201),(1229,129204361674891),(1230,684627416971264024),(1231,12953452704),(1232,1094477526070509718),(1233,1094477526070542490),(1234,5050894460773731803735194545209366),(1235,85767678812187),(1236,134156727894237),(1237,1400655221998616608),(1238,819734300642893855),(1239,819750799357165599),(1240,309517654212968340240143351840),(1241,1292586425544015904),(1242,29319845722898681519357974),(1243,10551929440923711389721),(1244,11585118260681431556122),(1245,1094498968359362743),(1246,133056142303399),(1247,101167351906451),(1248,27808651491856696322809878),(1249,693282995252667918627511648273),(1250,1099011915513651410),(1251,1292566082363932698),(1252,11806479192865420607517),(1253,9298280538115193675984),(1254,136904701509808),(1255,1544788004408262688),(1256,29319698144468883111936022),(1257,869298094524833945),(1258,2028466291749516060052333485178886),(1259,13960085609),(1260,931027631282565655659077369888),(1261,931027631282565655659077173273),(1262,16443203754),(1263,29319698112917294823981078),(1264,10551803340134145040406),(1265,1896081970556502072),(1266,12765709902292852490266),(1267,1562802403186245664),(1268,29319845736440270149648410),(1269,10588994098295986184221),(1270,869298093920854161),(1271,9335174018565091754189),(1272,1099011914909311159),(1273,1990851),(1274,1585381974309830688),(1275,106115221422225),(1276,227808473501008997628787286042),(1277,1396214294534086678),(1278,1292563883072307222),(1279,16926990841650492131721238),(1280,284754017687187864519253942298),(1281,1121530463943147736),(1282,26599578080272879938953242),(1283,1121530463540412625),(1284,37783211944479808718872593),(1285,1589839395724034140),(1286,106115422724249),(1287,869297544366366874),(1288,8486452634594785419411),(1289,106114684551321),(1290,37782510927659966457446429),(1291,1121530462130856089),(1292,86441553801710807428620317),(1293,37782916796570231252451357),(1294,1950088878576943126),(1295,109413756493959),(1296,1035929081647349934),(1297,76171514181751013419450544),(1298,1562802403186180128),(1299,10551929453568162258970),(1300,134702725218458),(1301,307044495029306091031447011394),(1302,10588976081698453446681),(1303,29319845722928921511723030),(1304,136905574113496),(1305,1099011915513651378),(1306,129758143275051),(1307,15839133801),(1308,1711502556964552764),(1309,12765561280205473407007),(1310,1099011913835569335),(1311,1058462474289348802),(1312,12765561280206010277917),(1313,116009685147786),(1314,133606435250386),(1315,57128644878783260614418486),(1316,11437373169657520209951),(1317,136905037242576),(1318,101167352135815),(1319,1121530462130938039),(1320,309514329630174497402702397472),(1321,133605831123122),(1322,571996609764109550677930729494),(1323,123617277192009961460531234),(1324,37782916774058281436413978),(1325,111612913737874),(1326,616563959642325039907743432736),(1327,14228807831),(1328,134156727894228),(1329,1040432681274515591),(1330,139102986404025),(1331,1058470171474723010),(1332,1441249191900184608),(1333,1032515441575152628765896966170),(1334,20106601840634950078078412002041085958),(1335,936836693155217457),(1336,100615380738099),(1337,1139540462862344379),(1338,1950094376806318112),(1340,37783211994021605724012570),(1341,299616249518986732073845473305),(1342,1292583676697788442),(1343,14020462341507164897340),(1344,940939013525403965817992208413),(1345,1292568831210225696),(1346,114852565067372739238002739),(1347,1139544860908806301),(1348,12618009843415447429145),(1349,1062978718233125003),(1350,13318999627365622546498),(1351,12617969311018800898073),(1352,849303339624973870246088081440),(1353,269902968788159846498022473772),(1354,269902968788159846498022473789),(1355,13651113095330674655303),(1356,15772434637),(1357,7626953570371634206016490371997718),(1358,10551929440373620023313),(1359,86748101947868244244430873),(1360,212523165492200682788326650029407069528578917757329434),(1361,1288114707726852118),(1362,10552235715936553009183),(1363,136903694680181),(1364,12765709898993713274909),(1365,16980467932),(1366,35063091961364546388115530),(1367,15839395945),(1368,8523418194081480040614),(1369,29319845722916825340444701),(1370,63475320946320323218677814),(1371,4612122915974116933661),(1372,1139532215182966941),(1373,9335115460773275992221),(1374,9150404751430072582169),(1375,1058448728716075162),(1376,11806461196059701379097),(1377,75264598447103409489559705),(1378,19647073926779507122053142),(1379,134702792401050),(1380,262474119626695508612178575426),(1382,1558361479949549659),(1383,106115489857681),(1384,1139516819335520401),(1385,873792346357121158),(1386,1094503917571096746),(1387,1441249191900151840),(1388,1094504467595583690),(1389,873796744135131270),(1390,139104530219186),(1391,122105972343539085047332898),(1393,2515266406971510306941989988876316),(1394,114859759342610675168288800),(1395,37783211944482009621430304),(1396,1445708812874612768),(1397,29319845722916825407619104),(1398,2068969201561778894192116961984518),(1399,1693481565412073560),(1400,12550750362),(1402,207993875130454222513822056454),(1403,846779545692643467),(1404,1058449279075721355),(1405,100617059221639),(1406,1135035764461666505),(1407,247607956941060778262744113158),(1408,1094477526137757862),(1409,123615100291544634567647238),(1410,1044962122311057582),(1411,139104597278925),(1412,12282282134),(1413,136905573728345),(1414,12064621030353373036610),(1415,47283362340895),(1416,103366643630227),(1417,1121515617918664857),(1418,16711876809),(1419,1121523865061171353),(1420,11806479192865622130720),(1421,11806479192865622065184),(1422,139104932921527),(1423,139104597278907),(1424,139104932823227),(1425,3579060207452397232153),(1426,62871522110307307938218118),(1427,842273746773524627),(1428,136905506881719),(1429,136903694917815),(1430,103366643867802),(1431,102816619405466),(1432,139103993200745),(1433,122407096840658888262115334),(1434,1860098252708995154),(1435,616563959642325039907743424544),(1436,9298212982471246872743),(1437,29319808829428677921341469),(1438,1445708812606111776),(1439,10551785325185745502233),(1440,1094478076094898330),(1441,136905506832571),(1442,129757204816048),(1443,8966153550553824026798),(1444,14905419607257471377442),(1446,136903694917816),(1447,130306088214726),(1448,13960265803),(1449,136905573990553),(1450,1058473471016304838),(1451,1896150141418405944),(1452,8560117965864955469854),(1453,16443203738),(1454,103375185313602399407587400),(1455,139104865837273),(1456,121509726724252),(1457,93696068076206599713513494),(1458,37783211921949165929889821),(1459,106113610784913),(1460,127006881923177),(1461,15975290227836303171606),(1462,517249969341432039186687935647780430217282),(1463,29319808829438021958082586),(1464,102816082509963),(1465,8633913996643820191879),(1466,136905507004632),(1467,1139539912905294018),(1468,15703859230),(1469,133605831155925),(1470,1040432681274695830),(1471,14564352146),(1472,134703127920800),(1473,1540340479873966102),(1474,12953444522),(1475,16711999704),(1476,32039522930116279035576326),(1477,129206576586950),(1478,1049465722005487791),(1479,11745443985),(1480,1058449279075868826),(1481,1058460824954691759),(1482,1094503917571219669),(1483,1035927981598785670),(1484,8523413684433464967302),(1485,941305103041044527),(1486,127008157278374),(1487,130306960687260),(1488,626471413319534461378024931483),(1489,129205167054887),(1490,129206173646957),(1491,11437499272096421175334),(1492,19647258430258388293517350),(1493,96718677547955175890878481),(1494,1098993769745629280),(1495,136904701657254),(1496,139104933011682),(1497,136905574211810),(1498,12617969311018801094687),(1499,12886081569),(1500,12987070831177165439005),(1501,702614872546091038),(1502,8929021365024385925136),(1503,284755528881373903497283764250),(1504,824256599484997767),(1505,824256600088977543),(1506,133605830893746),(1507,138554170474672),(1508,36574286124867380446691360),(1509,1040422783455133831),(1510,1094503917571063974),(1511,12550873258),(1512,127008760971335),(1513,14832787602),(1514,138548934877277),(1515,837755298839748666),(1516,6715317457704702402614),(1517,139103993397424),(1518,9297978721614351261750),(1519,1139547611231781052),(1520,106115422945440),(1521,127005338452103),(1522,1058470170803527855),(1523,1058448728514551943),(1524,9002956969457071571008),(1525,1932097572630626336),(1526,127005405601927),(1527,96768768532615),(1528,58639691477384140665700490),(1529,9335115465721481019580),(1530,100616522227742),(1531,100616521998366),(1532,16443203723),(1533,1139516821147680944),(1534,136905037242544),(1535,139104597409979),(1536,139104932954299),(1537,136904834859038),(1538,15704317982),(1539,1053945129558458539),(1540,1139547611365777602),(1541,139104932921560),(1542,68725987057694),(1543,139104060145757),(1544,34760011924705551143452694),(1545,1121523865061171383),(1546,10201538649),(1547,136349643120727),(1548,139101174423728),(1549,16644243545),(1550,134702523932838),(1551,1053925882802675799),(1552,1089954680358510679),(1553,129204428857483),(1554,76472675504782428916056208),(1555,129208119345182),(1556,129200267509790),(1557,58639839069350577686372486),(1558,7969822190145430036616),(1559,75263159416379038799962248),(1560,74961998034774437586477204),(1561,14564303000),(1562,130305752514731),(1563,106115490046128),(1564,9298276036165035147440),(1565,1053944579198673031),(1566,11812593703),(1567,9150648010689123573927),(1568,136904768463032),(1569,133603012305062),(1570,1540294300922478614),(1571,1540364119910842390),(1572,1134973634403524694),(1573,1135040155125456982),(1574,1058466871597039680),(1575,129205569806511),(1576,85772310077578),(1577,128103306305670),(1578,114909770907800),(1579,130302598029450),(1580,6567734527056520831059),(1581,846779546229465235),(1582,8633923006042299809963),(1583,1139539913106530491),(1584,9150404784419448447030),(1585,9150675031733708955702),(1586,914334090999971996),(1587,103367400738063698075312153),(1588,56524071293057988377526302),(1589,126039704146252481790967868),(1590,102816619511962),(1591,1094478076094898346),(1592,1094477526137757831),(1593,102816686727318),(1594,842274297670189191),(1595,6494042126903478927390),(1596,100617126535303),(1597,103367622207080622914215958),(1598,1040434330542137483),(1599,1040432681274720431),(1600,15237528568874922598422),(1601,68725718106141),(1602,127001244287006),(1603,11437499272096421175318),(1604,136905574121665),(1605,139100771729562),(1606,8966135536155247394970),(1607,1121523315976356014),(1608,309521584070553915114385702944),(1609,1121530463540150449),(1610,139104932602040),(1611,101167352037523),(1612,15705358510),(1613,85765866643483),(1614,1139547611231748280),(1615,126456320319546),(1616,16980582593),(1617,1035908187906162735),(1618,1139544861982597307),(1619,100065758928919),(1620,15435743279),(1621,126454038126616),(1622,15435776047),(1623,133056342933551),(1624,136354877866031),(1625,702641815480746077),(1626,66498447197151379519078544),(1627,85768014356507),(1628,6862891406993494630427),(1629,102264782405655),(1630,79167052046361),(1631,102264245534767),(1632,15704653871),(1633,136347495292945),(1634,15570698385),(1635,13087752347),(1636,869292041304399903),(1637,11437373169657520111647),(1638,10551803352778528759833),(1639,1058448729051619463),(1640,11806208974138932191257),(1641,3914970574575776663767414210813974),(1642,6899789433930282745942),(1643,623985859804967667872587481233),(1644,846779546229514387),(1645,15435825199),(1646,5940558740995055149087),(1647,1058472918575931567),(1648,102816686727334),(1649,65288783485255803557019783),(1651,20771337617174625072525887454365171743),(1652,68725987057750),(1653,963137300016918435382201303046),(1655,616563959642325036609208541216),(1656,136905574113464),(1657,8560329705971848175787),(1658,136905507004600),(1659,11745443889),(1660,15975673097578183352346),(1661,15772262570),(1664,5030413952051843145603268814831641),(1665,869248060168085535),(1666,136904834900054),(1667,11437274089915626496022),(1668,963137299869344482792256454666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076497,get4 s2076497 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076497 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39407580510aed 0x28ec21a846d08de 0x18bc43f8167055a 0x17cc2fd88110bc6) (w 0x222c51d45778266 0x15d40288053055a 0x4cc0b380e501d6 0x11b41da841c80a3)) (q (w 0x2044473863f086a 0x23543e780510b5a 0x10842bd81a50c3a 0x9dc461827d04f2) (w 0x1d8439687c90f42 0x1e3c099833d01fe 0x63c1d7822a80a7 0x1442bd821d0d52))) (q (q (w 0x84c39687c90f42 0x69430c892680a3 0xf341b786090b76 0x28ec21a846d08de) (w 0x16b440888e70c7e 0x15dc02982f500a2 0x1f1419e87c70266 0xb0416186ef1572)) (q (w 0x1cb43e487a10bd2 0x1c3c3c787610f46 0xf340e040518876 0x10d4130846d0582) (w 0x18fc66882f506de 0x15dc2ec88e70b06 0x27042d685af1022 0xcf43e381331032)))) (q (q (q (w 0x1f243d08ab90f8a 0x9ec21d87a30e5a 0x48c3438ccc80a7 0x329c02986ef0586) (w 0x1f40d180510d9a 0xef43e987610ef2 0x1c3c587870f0f1e 0x14744b440518f1e)) (q (w 0x1f61cd89da80a7 0x142075c52b0ad9 0x299417f41a38442 0x27d428041c185c2) (w 0x1440d181c08457 0x2e9a0e0c3bd0fa6 0x1f4a130c4a91296 0xcf602883bd05c2))) (q (q (w 0x11b432485b30375 0x1f1c21d8ca71836 0x340c19e82ff0532 0x7040d180510ef2) (w 0x144650870f0f8e 0x233a028c3bd0fa6 0xf6449d837b0686 0x51c0a4846d08de)) (q (w 0x48c2d3858510fe 0x136c0e98ce68347 0x1f2c012893908f2 0x13bc278862f0f9a) (w 0x1e8446182f10be6 0x1e3c0be82c50f92 0x13c467787ca804b 0x13741cd8a4a8377))))) (q (q (q (q (w 0x14741ff85611062 0x1f2c47a8cf10ab2 0x14741ff8a308383 0x13741cd85611062) (w 0x1f2c47a8bfd0a06 0x23d45118bfc867b 0x921bdc7cb0f46 0x1d1c3e3817d0376)) (q (w 0x1de438787d30f1e 0x11e4647402580a2 0xed62548cc48377 0x2c4c27283ad1495) (w 0x12243d188f50ab2 0x68e0d185ea875b 0xef609184530556 0x64c1ecc0770d51))) (q (q (w 0x5a41de86ef083b 0x1d8439687c90f42 0x237c13145778f8e 0x145c5e28b808b4f) (w 0x8b43e785e988f2 0x1d842bb85a70452 0x1f2c27787cd0fa6 0x20844a0457789e2)) (q (w 0x105e20b85288c3b 0x943bc82050aed 0x98a2bbc0510e8e 0x2b541148939125e) (w 0x15da343c7d30bd2 0x15de02887470406 0x5a40c883bd0ddd 0x1f1c39687c90f42)))) (q (q (q (w 0x8941d5808e877b 0x2b5412386a900b6 0x17ac31a893900ee 0x11e42f48229054e) (w 0x13bc3e687790fa6 0x17a63a384f10f96 0x1e403d80e50af9 0x179c327858304d2)) (q (w 0x8b417682a708ee 0x1e842f487cf1896 0x943bc87610e5a 0x1443a384f109de) (w 0x1f4c1de82050fa2 0x1d1c3e380250ef2 0x15dc14086cd00a2 0x80c3b087d10e1e))) (q (q (w 0x77a176c0510e8e 0x8941d5808f00b6 0x1dc10286a90d0e 0x13bc3e687c70ec2) (w 0x1bbc20e84f10f96 0x1c3c3e982ed0592 0x1de40288747004a 0x152420b8546877b)) (q (w 0x11dc47589290cf2 0x1f242c086510cae 0xb1c27884ef0e5a 0xed220bcc4b0fa6) (w 0x19e43548547044a 0x6a413188a300ee 0x1f3c625822d082e 0x943b08779077a)))))) (q (q (q (q (q (w 0x1443a387c70e1e 0x2c120d4c2ed0fa2 0xef623c88e309ee 0x9dc17e822507b1) (w 0x1bbc20e82bf0352 0x1c3c3e982ed0592 0x1de40288747004a 0xf641128cc48353)) (q (w 0x1d1c27881a911ea 0x96387802500a2 0x33aa0d4c8f51989 0x39468442ed8256) (w 0x105e14d830081cb 0x11da20ec62f13c9 0x1d1a2bbc57b0bfe 0x17fe02885e989e2))) (q (q (w 0x1f34328c4e311c5 0x94028874709de 0x2ea40fc85a68caf 0x1de432b87cf045a) (w 0x169e02887470ec2 0xbba343c6570f95 0x8b40fe820110da 0x1de42d386870f9e)) (q (w 0x1f2c02887470ec2 0x169e2ff878f1186 0x138c5258c0912f9 0x1f343e587a311ea) (w 0x1443a3886d89de 0x11e45d848df804a 0x17fc46f85a691c3 0x1d1c27886868b4f)))) (q (q (q (w 0x12cc390468780a2 0x15bc2b5845d1572 0x1e8c27787cd09c6 0x13c43e5868711bf) (w 0xafc01280510e8e 0x1de42d382c30dde 0x13bc3e645a78f1e 0x238e278886c8d0f)) (q (w 0x9402887470b4e 0x23ae17188de8b4f 0x269c0b481a312f1 0x10ec12b83010e1e) (w 0x1bbc170856f0ad6 0x1f343e784e311d6 0x1f243d084ef0cae 0x1d1c3b087790e5a))) (q (q (w 0x1f1c2d3802500a2 0x1443a384f10f96 0x68e2d380251942 0x169e03d80790af9) (w 0x23ae1b384970731 0x1c844ab84631532 0x138c2b7856b07de 0x13bc32b88df0f9a)) (q (w 0x9402887470f46 0x15b20d1c1a3057e 0x68c3e545318a62 0x17fc43641a38bfe) (w 0x940d180510e8e 0x1462718500804b 0x29aa0d1cca70e1d 0x21aa2ffc4410266))))) (q (q (q (q (w 0x9c232bc21303a6 0x195c107486d978a 0x17fa32bc1b311f6 0x84c17985f50476) (w 0x1e8449b81d3041a 0x5f43bc82c50f92 0x249e25d80250f8e 0x1f3427686570f95)) (q (w 0x1de43e28133124e 0x943e3870f02fa 0x13bc1018ce68caf 0x1d1c3bc87c90f42) (w 0x1f4c3e3870f0cae 0x1a441098cf88caf 0x110409985ed1922 0x1f1c3e2817d058a))) (q (q (w 0x249e3e887cf0ef2 0x110449b81f91921 0x1f14277817d058a 0x1f243d089270e8e) (w 0x1f3c3e887790f8e 0x195e3e986570e1e 0x17fe09988ab0bfd 0x187a115c4dd0455)) (q (w 0x15942b1837907ae 0x29442fa83431196 0x110416282f31106 0x8ae115856487af) (w 0xaac15380a510c1 0x1d405088d090c3 0x1594154837900ae 0x220c49b88191476)))) (q (q (q (w 0x232c3e284410266 0x17d440885e30c5e 0x88c17986a90be6 0x1cb43e487a10426) (w 0x1de43e982c50f8e 0x2e942b240a18976 0x74c31b86911272 0x1104099893719f2)) (q (w 0x1f1c3e487a10f8a 0x1f4c05084bb058a 0x702050c7470ef2 0x17ec465887f09da) (w 0x84c17982910bea 0x1de43e982c50f8e 0xcf2455c0250cae 0x17ec465887f09da))) (q (q (w 0xcf616287c70bea 0xbc413b84ed06f5 0x2843e688ab067a 0x195c3bc87d3058a) (w 0xa4401240a18e1e 0x1e3c455c657067b 0x234427881c091a3 0x17d42fd88cb10fe)) (q (w 0xb143e3821305e6 0x28432b87790fa6 0xdea0e0c70f0f1e 0x195c0e088ab09e2) (w 0x1c3a050c78f0142 0x1e3c05081c182fa 0xa3c36640a18f8e 0x1f440128779007a))))))) (q (q (q (q (q (q (w 0x216c154403d8e1e 0x17cc40885e31032 0x264a1bdc13305e6 0x2fc232bc4e3057e) (w 0x1f12455cc3f1846 0x1de432b88d186f6 0x23443bc4657804a 0x81c4b048d1804a)) (q (w 0x94463f826f08fa 0x195c46882bf0ad6 0x1e8c27188ab0426 0x13dc2b54657804a) (w 0x944126847f10e2 0x6cc472826f0476 0x195c3e684ed0f96 0xf63878025007a))) (q (q (w 0x195e12b82530ad5 0x146413883e314bd 0xbd2455c23b0a66 0xf43c748d195be) (w 0x2acc377403d8142 0x155c21d8ab907fe 0x2c7429c8aab096e 0x943bc87a30426)) (q (w 0x35444b85d8924f 0x1bbc11c812304e2 0x2fcc0d882e510f6 0x308c1a8839b17e2) (w 0x1e8c271892700a2 0xcf619e80250ef2 0x1f340128d051639 0x1f1c01e870f067a)))) (q (q (q (w 0x21ea01ec0a10f1e 0xf43a3433d81e6 0x2b7244bcca9007b 0x10da493c4790476) (w 0x178c31782ab146a 0x1bbc16182f30be6 0x1e8c55c87c5134e 0xebc4bd492f8876)) (q (w 0x84c113892f1273 0x20ea49dc4e30f1e 0x11bc15f89a703f2 0xe6c5f98ab9125e) (w 0x10ec49d805106a2 0x1f1c3bc87a31556 0x138c01e81f70f1e 0xf434388970142))) (q (q (w 0x20ee49c8aba807b 0x1e3c3e381c10079 0x934129826e807b 0x6a60d486a8912f) (w 0x13fa497c28f1859 0x7d403444ff9446 0x35c06d837f009a 0x27840a482ab0aca)) (q (w 0x16cc2d485871196 0x48c16486490c82 0x12c41108a20809b 0x218c3b64069852a) (w 0x9f417840db8f36 0x24ee13e86e486ff 0x1da40da823d1181 0x8a4431876b09da))))) (q (q (q (q (w 0x83c0d382d90572 0x177410681d703b2 0x8d24a0c46d0c92 0x4b403a85d18ba2) (w 0x289c13486a7009e 0x1e443ad894b81de 0x16cc393878b0e12 0x18fc45b86490bba)) (q (w 0x69c150894112df 0x1c724a0c46d041e 0x1ce43ef876f1296 0x177445b89410f7a) (w 0x11b4324863f0b66 0x250610781a70542 0x17cc238808305e9 0x332c2ed88a310fe))) (q (q (w 0x1e443b1871104fa 0x289c2168bb48107 0x332c2ed85850c52 0x1e7c3b8871f04fa) (w 0x1f7a4a5c0830882 0x252c4bec80b0882 0x250610781a71282 0x19e4178855d0a91)) (q (w 0x2fbc0168118934f 0x146a4fac8c10196 0x289c326871b08f6 0x27a41d883b713ea) (w 0x11b432485b303ae 0x11ee0d380831296 0x199427681b50ff9 0x53423d880313eb)))) (q (q (q (w 0x250408e82b50276 0x75c0ec820f02d2 0x8f4332447b841a 0x288e27687fd036a) (w 0x288c15c813b13e9 0x11ec204880305b2 0x83c10681d903ae 0x25945e3447b8332)) (q (w 0x9f42a584a913eb 0x257e10c895e9447 0x257a51ac0770e09 0x1c44384844115d2) (w 0x28d651a8a5f80ee 0x28d4532c0770e3d 0x10246614a779986 0x5a423d80a314ee))) (q (q (w 0x2b2e1db850c9577 0x8a411f876d18c6 0x18fc15f89290572 0x84c220846d1142) (w 0x1cc49f4add8ec6 0xee42fe82f5050a 0x22844f486490596 0x1d8c00b844108da)) (q (w 0x47409e813b1182 0x1d743ad870515ba 0x2b7610987670e46 0x2ed42d180a70271) (w 0x1c443058073144e 0x113c220839f0f4a 0x11b4238848307b6 0x208443f854b0a92)))))) (q (q (q (q (q (w 0x17dc2fd8811116e 0x168e13e82f50be6 0x12940d784a904fd 0x12542be87970b86) (w 0x1cc03a812d065a 0x20840d38a2707f6 0x190c4b785b3116e 0x110423686490c7e)) (q (w 0x1e2c384879101de 0xa8456e85a30e4e 0x6be0fb82130286 0x2ed4236842d0fc1) (w 0x204445b887f144e 0x9f417a85f30bf6 0x9fe3cf87710e3e 0x9fc0d78a350145))) (q (q (w 0x2ccc0d241af8426 0x168e513827904ff 0xb2c2fe85b305ea 0x110423688a10c92) (w 0x1dbc38e80750fbe 0x1fd439c879d1016 0x6be10981af0f7a 0x289c13c82cb04fd)) (q (w 0x17f42d982f505e6 0x4b44fc45c38c92 0xe7430589d50afe 0x1f7c22085c308de) (w 0x202c38e807300ea 0x1ef43fa87390f3a 0x10242038401118e 0x5a455d8213035e)))) (q (q (q (w 0x243c63449f98332 0x1c6418e8c28946b 0x28c55dc4ef09e2 0x1c2c3888441146a) (w 0x13b43334add8e02 0x6cc0ec865f8cbe 0x243c107820d0362 0x245456e80770146)) (q (w 0x2b7e09e8c6c95bb 0x2ba644c8ae183ae 0x1dc0514af398f2 0x2b7438f8af3161f) (w 0x81c6364add922a 0x8dc5e1826f1126 0x2bce150846d0882 0x198257bc1d715ed))) (q (q (w 0x9cc06a80f50d4e 0xae415d8245040e 0x6c43304b4b922a 0xedc1388273048a) (w 0x4740b3843501aa 0x224448a84411696 0x213448a8af718d2 0x16cc45b862f05b2)) (q (w 0x2ba457986490c7e 0x2aea574c915109a 0x1c2c38087110882 0x2ba40518b0f1577) (w 0x2ba40518a6515ba 0x1dc3844a6595ba 0x2134570866495bb 0x102438e8b0f122a))))) (q (q (q (q (w 0x5a40cc89f914ca 0xbc42ae846c93f3 0x17cc31f8a658a92 0x2ba62d788111042) (w 0x21fc2f9867914c9 0x332a532c5db1146 0x1d3c11a4af3987a 0xae400382bf0b9e)) (q (w 0x13c0108229014a 0x289c6658265023a 0x2ba4532869901de 0x5a4150869f04fa) (w 0x1a8c35c869b0d4a 0x2b8433b4b4b8812 0x91423c84c095c3 0x1acc358831d0d6a))) (q (q (w 0x1aac22084ef09e2 0x1a745c0c69b0d4a 0x24544268ae08d3b 0x24540b481990d3a) (w 0x1ae435b84091696 0x289c3b6469d93f2 0xec41db85190e36 0x2ba4041894b13d2)) (q (w 0x289c45d8cca8107 0x95c041876f0e3a 0x83c08e82b5034e 0x29dc0518941041a) (w 0x289a041c277035e 0x332c08e85db0b0a 0x69c12582b91177 0x27e613b820f05b2)))) (q (q (q (w 0x17cc49a88111549 0x2b8613b821305ea 0x2b8403b89f91231 0x20c20488c70e3a) (w 0x25040d388ba8107 0x2b8453b8757041e 0x202c3b8871f0812 0x11b2041c2770106)) (q (w 0x83c0d3896f1296 0x102452f81af0e82 0x20c3cf879d0eb6 0x1a740b482a10332) (w 0x1d5e5a586b68107 0x20e34e828f0106 0x289c236814505e1 0x228c2c2887f0be6))) (q (q (w 0x2aa43b141458bb6 0xae412c85190762 0x114c236863f0c5e 0x39c57f469d847e) (w 0x4740b3814901da 0x232c2f6876d0d3a 0x192432085b30b52 0x114c1668ab708da)) (q (w 0x1c8c3ae86e50e0a 0x102413e82850ece 0x1a743a7876c9177 0x2bca34ec6e5059a) (w 0x1024532869d0446 0x285436f86e5154a 0x1a7620488bb15d2 0xe6c41085f313b1)))))))) (q (q (q (q (q (q (q (w 0x59c4ef85af1022 0x22ec09287e09177 0x1bfc38f827d01de 0x102434e89198ee2) (w 0x250650c87de8d3b 0x2044465863f0455 0x1c740b489410b5a 0x202c0c786fd08a6)) (q (w 0x1bf43b7880b059a 0x5a4041818f0d3a 0x1e42115c0830446 0x11b432485b31432) (w 0x1ba43ad840908a6 0x1a76384879f0f3a 0xeac2808c570119 0x232c1d58a7e9297))) (q (q (w 0x2adc23682130c82 0x10243728453059a 0x15e42d0813892df 0x29941028cca8273) (w 0x25be204896f04fa 0x1c1436f827d1429 0x24644b7c40912de 0x47c2d349198812)) (q (w 0x19245a485b3144e 0x27662298ab708da 0x2d2430483790ac9 0x17cc31f82f308de) (w 0x25042d688111196 0xb344ec84070802 0x1bf43b7871d08a6 0x1ef43fa87391016)))) (q (q (q (w 0x1a7411580a31232 0x8ae041818f02d2 0x198c4ecc1d7171d 0x17c44f8866093f3) (w 0xae40ec81d704b2 0x83253fc237057a 0x59c06a8271056a 0x6cc53f8a35023a)) (q (w 0x16cc46585ed041e 0x11b410986490c82 0x27e422982cd156e 0x22824fcc84d122a) (w 0x8dc15b82bf123a 0x22640eb820d0426 0x213448a840913f2 0x28d606a8aa293f3))) (q (q (w 0x17cc13882bd1022 0x83410982f3046e 0x1c7433282cd03ae 0x21344fc880b0dfa) (w 0x77459c49f9922a 0x2d1c15e8015191a 0x91458089f318e2 0x2cb253fc5ed0df6)) (q (w 0x19044658a7f057e 0x29fe48a891d08da 0x9143788bbf0df5 0x16cc0b380d504e2) (w 0x2474552c46d0c92 0x24fa574c409023a 0x5941fc8285014e 0x22dc17a807900f6))))) (q (q (q (q (w 0x192431f82cb0bfa 0x10242368aa51142 0x247437086f50dd6 0x1b7c5748a7f0426) (w 0x29fe20489f90146 0x146439b87f3127d 0x1ec08f83b1061a 0x9640b383f900f2)) (q (w 0x2a9613882b901aa 0x3d432681dd0e31 0x8dc13882bd154a 0x15f45a44aa5922a) (w 0x1cdc3f987b915d3 0x3540738271048a 0x2aec0b3807900f6 0x17b42778aa5023a))) (q (q (w 0x19042d988b71196 0x85c10a86490c7e 0x114c1668ab708da 0x10244fc80a314fe) (w 0x2a961d88a3c94ff 0x1e403d811f15d1 0x35415f81671142 0x16cc11b82710572)) (q (w 0x1f04051846d0c92 0x1c7c37f873b0fee 0x29fc20489f9123a 0x1f845df880895d3) (w 0x59c06a8271048a 0x2bfe23686490b66 0x1c7c574811d123a 0x200a53fc40914fe)))) (q (q (q (w 0x3d400a81dd09de 0x1efc48a8271057a 0x29fc4fc80a3046e 0x16b2574c169031e) (w 0x3540b387df14d6 0x2d1e08e824504e2 0xbca5a5c4ed1005 0x18dc5d2c5fd03fe)) (q (w 0x201c3ef83b71552 0x114c1668ae9168e 0x29fc40586fd0e3a 0x63c0b489f90146) (w 0x17b41d88be893f3 0x35412c82bf07f2 0x2ba63cf82710572 0x12f40e6848b0aed))) (q (q (w 0x15242858545059e 0x1e6c28f85ed12ba 0x1c9c3ca8229048a 0x1904465863f1252) (w 0x114c23686431042 0x9c451a8ae88917 0x22dc32485b30916 0x11b432088cb0c7e)) (q (w 0x1e7c37484530812 0x8ac4fc87090f3a 0x8ae041818f02d2 0x1b943718ae115e5) (w 0x285436f8a6512de 0x122e14782770812 0x28f41d88aa90f21 0x152428e851f0f36)))))) (q (q (q (q (q (w 0x18fc321862f1042 0x1ba434e845308da 0x102413b848b0e12 0x15de08e89348917) (w 0x102413b80ef1176 0xa3c3b8469d8f3e 0x122e245871f0d3a 0x204414789410edd)) (q (w 0x1bf438e89c90be6 0x9dc245879d1016 0x5a4041818f0456 0x14641d88bb48107) (w 0x1fa42f9851d116e 0xafc3a782f1114a 0xae2115c7130572 0x9fc3ea448b85b2))) (q (q (w 0xbc417a82cb043a 0x1d42c285f3144e 0x1f8c13285db1146 0x1c4c07787a90e62) (w 0x1a76114848a84ff 0x28a13fc7ed04fe 0x257c17a81a71246 0x20442c185f31996)) (q (w 0x9fc08e8a270b5e 0x1c4c3f58765102e 0xedc3ea427f8f26 0x1a12371c9290a1a) (w 0x1584179837d03e2 0x24921bec5f30d12 0x4ec44e828f109a 0x1c4c13f8b2f027a)))) (q (q (q (w 0x1a1604186ad02d2 0x147c1db887d0bd9 0x21f611482450fd2 0x17b2342c6850331) (w 0x103411a860b08ae 0x1c11585cf0806 0x47408f81210452 0x332c132804f0042)) (q (w 0x204445188cb144e 0x3bc4e485f30bea 0x1f8c1508765102e 0x1c4c3f587a90e62) (w 0x1fb43c986f3059a 0x75c0ee891a800f 0xaf413880f5002a 0x1512115c9150f56))) (q (q (w 0x84c26e837d146e 0xbcc2b18561050a 0x17cc33c86891392 0x9143f4851f0dc6) (w 0x1f8c115837d8452 0x1bcc16687a90e62 0x8ae14787ed0f26 0x17b4201ca6b0fd1)) (q (w 0x16b4465891d0faa 0x1fb413880d502ce 0x1cc43f1837d023a 0x1fb437982cd0f52) (w 0x14940258af486fb 0xb344968149028e 0x24744e485f50b4a 0x4743d4873101fe))))) (q (q (q (q (w 0x3b407386f30fda 0x27242f9881102ce 0x8ac08e837d04ee 0x63c3798713000e) (w 0x1e4c3f587ed0d0a 0x2552025c1690106 0x204431f85ad1196 0xc2418683fc8107)) (q (w 0x7ec10780a2881b 0x17420fdc213034e 0x1aaa052c1a1014a 0x174605185cf80ee) (w 0xe62342c23f0fb9 0x17cc371c8b71706 0x3bc06548a585e6 0xe441c58949114a))) (q (q (w 0xe1402d806f07fe 0x94415d81610aae 0x63c24582d9019e 0x14324a4c1690096) (w 0x1a143d281390776 0x13c0ce84410aba 0x18fc513826908da 0x22dc2d985dd0cd6)) (q (w 0xcb41fd862b0c4a 0xe2c00a80170732 0x16c03783ff0642 0x8f40b08557070a) (w 0x5a415080cf04a2 0x8a40c781430096 0x122c07782bf0576 0x9442ab405b9292)))) (q (q (q (w 0x16c1ddc0cb0643 0x162a02dc04b0916 0x1a162368471073e 0x84c0fe82090145) (w 0xde42af4949834e 0x10042c5860b08de 0xd44494955880e 0x11b41fd8441065a)) (q (w 0x69c1ff810b021e 0x8a412882690aae 0x22c42c180ef0542 0x289c408863f0b5e) (w 0xbd24aec169023a 0x1a1210ec279043a 0x1cbc10e858112aa 0x2a4a342c6ab0fae))) (q (q (w 0x1004242896f897e 0x11bc2af836f080e 0x1a1422089e508da 0x27e628e868595ca) (w 0x5340c7895d04ba 0x16b446588e7029e 0x1034408863f0be6 0x47451385af1162)) (q (w 0x25ba4aec0ef02d2 0x279421a855f0766 0xe741cf88e71196 0x11040b385d90b5a) (w 0x28d41658082946b 0x143251ac44102ce 0x182c33685d30462 0x10d420384010c66))))))) (q (q (q (q (q (q (w 0xcac1db836d13d2 0x104297853b0eda 0x28d406a80e70232 0x110406585570a3a) (w 0x1a7c4608763001a 0x5344ae87670eba 0x16c08e813d0276 0x12c0c781690542)) (q (w 0x16e27880a28083 0x155c1db83ff13d1 0x8c611f82510e36 0x8742b18a5712a9) (w 0x18bc2fe863f0d12 0xedc4f484350c6e 0x97428e852f0e36 0x53c38884410462))) (q (q (w 0x1c040b4811d029a 0x63c34c87150e16 0x13bc05142318e0a 0x25762768c028ba7) (w 0xffc55d88570e32 0x28de12885570aaa 0x8c416c82bb0572 0x10402581690542)) (q (w 0x3bc4fe8a268083 0xedc30f86848463 0x17cc31f8435081a 0xe7447388cb1162) (w 0x17642d685af1022 0x100420380ef144e 0xa74020461f8882 0xffc45040418096)))) (q (q (q (w 0xb462f782d08d0b 0x10f424a8b0d0665 0x11b41fd836d073e 0xc841ff8b1313be) (w 0x8a41348017001a 0x160c07787f70f82 0x204431f85af1162 0xdb63b8811d144e)) (q (w 0x10fc24884c51591 0x14241fe84070802 0xedc35384350872 0x97428e852f1012) (w 0x3bc3fb87c106da 0x22c42d6866b11ce 0x1dc408e8a270b5e 0xbc410d82d086db))) (q (q (w 0x8741b6827705ea 0x22643f088110be6 0x4ec0a6814f144e 0x5a4150811d027a) (w 0x1ae439d87f70286 0x5363b8871f031e 0x17cc134894905e5 0x86e2d788110b06)) (q (w 0x1774134849311dd 0xffc5da85bd0c56 0x20242ab8555076e 0x3bc114823f04a2) (w 0x1dc43f0848b0e3e 0xa740258041029a 0x147451a40418096 0x19dc44986470c96))))) (q (q (q (q (w 0x35408580f50aae 0x47409e823704e2 0x24540c781690542 0x11042b1414d852e) (w 0x12c0a68b2e85a3 0x2fd4139414d8082 0x245409e864d01ea 0x10414b814d165e)) (q (w 0x13c43ff414d8096 0x9cc05181b706db 0x4f444c80f5109a 0x5345978297122a) (w 0x4fa020c04b0082 0x16cc513414d816e 0xe94678833a8927 0x9442ab84211626))) (q (q (w 0x534004801100c2 0x53602580410332 0xedc44a867513d1 0x289c372876d0ec6) (w 0x280437845bd8106 0x16f416686e50df6 0x192e05c8b7e8bdf 0xafc2ab85bd1686)) (q (w 0x16f608e82b713ba 0x4fc05c8b430bdd 0x47448e85bd00be 0x1040258169029a) (w 0x16ec30c83a0829b 0x1f0421b836f0b7b 0x1fc08e86198fee 0x23c440446758fc2)))) (q (q (q (w 0x101c20086749293 0x3bc48e85d908da 0x204431f85ad11ce 0x53408e8771144e) (w 0xa74020819902d2 0x215c5c7414d8096 0x13c427680a30e32 0x320c1668a5d0e2e)) (q (w 0x1c7c33ac6df0542 0x5a40cc814d13fb 0x155a0a6c0410096 0x11b41ff8a018a5e) (w 0x289c2f788110c7e 0xffc51745ef923a 0x14bc5a185570762 0x247451ac0ef145f))) (q (q (w 0x13c452e86f69593 0x255413c8a5695c3 0x21fc34482650ac6 0x19c433789290bba) (w 0x8a451449558a1a 0xffc2ab851d12aa 0x1bec37883b70c4e 0x1bd637586f50dc2)) (q (w 0x228432481fb1439 0x9442ab83ff08da 0x2a145da4a298452 0x177445b88cb04d2) (w 0x192431f864103f6 0x155c1ff846d1142 0x1f7451482b904b2 0x3bc37a82cd024a)))))) (q (q (q (q (q (w 0x17be48e85ef1592 0x17ba37ac8b71769 0x12c020814d02d2 0x1a3c1fa8bea8bdf) (w 0x155c28e8563112a 0x1d8c09281670196 0x1b9422982cd0106 0x10402581690bde)) (q (w 0x28221fac04b053a 0x15542ac851d07fe 0x13c452e87168bdf 0x43c111894a9413) (w 0x43e1288b710aae 0x96438c895d0aa9 0x43c15e82b903b2 0xb340cc8a090146))) (q (q (w 0x155a087c1690dbe 0x43c025494b9626 0xa741fa814d0082 0x114c36f410f8096) (w 0x1041fa810f12bb 0x8fc4738948821f 0x1f840928a190b5a 0x18621fac2bf0572)) (q (w 0x10d423683d3080e 0x1694473863f028e 0x28642ec85ad1022 0xfd407787e1024a) (w 0x1bfc0b4819900fe 0x43c3b8891d0e3e 0x181a087c041029a 0xffc31985570cda)))) (q (q (q (w 0x5361db89e9086a 0x31bc37882290df6 0xf4e15f82cd056e 0x1bac3708ae10b21) (w 0xffc63585f487eb 0xfd40ff8ab705e6 0x3b40738b8f0146 0x17c1e9808302ce)) (q (w 0x47448e813f0092 0x3b614b891500fe 0xf4e0b481990cea 0x914138810b1651) (w 0x42c2ab43f5852e 0xa5c15c827104b2 0xf4e1e982370b23 0xffc2ac84f111dd))) (q (q (w 0xedc4ec89e90146 0x202408e87e1027e 0x181e14b8915048a 0xadc07a805f1131) (w 0x181a30cc91504e2 0x27742ab4607923a 0x9c430c810b0566 0x66430383d3052e)) (q (w 0x532159c3d302d2 0x1bfc3f0814d824a 0x5a438f891d0452 0xfd44048591052e) (w 0x10408783d30566 0x2d0c3cd40418096 0x239c21a83b1076e 0x59c3c885ad0882))))) (q (q (q (q (w 0x174c3cc410f823a 0xf4e51a875a8567 0x189c1fac3ff0641 0x1e441e9879b0c0f) (w 0xa743ad870901de 0x1866220879087a7 0x43c245879f07a6 0x1e7c384875b01de)) (q (w 0xf4e0cc810f82d2 0xdbc0e184071079 0x9a423682cf0766 0x18fc0418aa9086e) (w 0x204413b88e70b06 0x176411885ad0b5e 0x3bc22981251432 0x1e540b482290f22))) (q (q (w 0x1e7c374878b0e4e 0x29ac0f9896e859f 0x101c3cd867596da 0x11b41d983b706de) (w 0x232c31f8aa9086e 0x17642d6881111ce 0x1e2c3ca81251432 0xb3c3c880ef08a6)) (q (w 0x1e7c374854102d2 0xa7451742cf8e12 0x1d6c08782ce907b 0x226a087c0410096) (w 0x42c07a855717f2 0x8dc14b891504e2 0x106020810f0096 0x15ec21a83b90e89)))) (q (q (q (w 0x1f9419c8bcc821f 0xb3e3a5891b09e2 0x8441678acb0fd1 0x9a40d3810f0aba) (w 0x239c33585830596 0x16bc13c821b002e 0x8c444e87d50b5a 0x4f409d82b502ce)) (q (w 0x1ea439887e3023a 0x43e114871301de 0x1f9213cc5830a25 0x1f9c1cc84ed0672) (w 0x7641c2806f0716 0xb6406782bb02c2 0x28c5b8823d113a 0x43c38986ad00ee))) (q (q (w 0x43e3b286ad02d2 0x1f9425881b50865 0x28c0ec87e709da 0x53c44e82b700ee) (w 0x1c4c245813d0276 0x1e4c0258199021e 0x43e02086ad0fda 0x232c3f28a3919e1)) (q (w 0x8c42d684f104ee 0x24743ea890d1432 0x1fa20b0c6f30fda 0x29ac55482cf876e) (w 0x8a41c2c5ad11ce 0x1f5448681611432 0x58637987ed123a 0x10dc2b284bf0fcd))))))))) (q (q (q (q (q (q (q (q (w 0x86c47388cb03b2 0x1f544868a190b5a 0x1fb437982cd123a 0xb340b080a301de) (w 0x86e0b487ed0de6 0x1f5448683851431 0xe2e37987ed123a 0xb340b4821b0452)) (q (w 0x1c4c10dc7ed0de6 0x12c3b2810f031e 0x1f92087c0410f26 0x1434278851d19e2) (w 0x8a412287e9076e 0x3d444e44338ce2 0x122c138813d0a1b 0xa5c0208237122a))) (q (q (w 0x144e0cc810f0096 0x1f541668ba50865 0x21344ec889c8867 0x24543f684330146) (w 0x24742b14433852e 0x155c2d6851d1196 0x354085811d02ce 0x5a421982710b22)) (q (w 0x1bcc1668713052e 0x144c3f68793031e 0x106087804b0082 0x1f64025c25119e1) (w 0x1f6431387fa821f 0x9442ab8cf107fe 0x144e05184f1053e 0x1b943b1814d0ed9)))) (q (q (q (w 0x8a411f851301de 0x16ba0a6c91d053e 0x4fc0b385bf04f2 0x9e6114811d016e) (w 0x237217dc2fb0575 0x3bc13c82fb055e 0x6441dd827982d2 0x5a40c8814d053e)) (q (w 0xbee18e871a829b 0x2aec1ddc8dd0145 0x53438f82d307ea 0x28620a6c169053e) (w 0x201a1fac4091366 0x2aa411f8513876e 0x18fc23684090dfa 0x15762d6881111ce))) (q (q (w 0x164650c80770d2d 0x11b4204855d1015 0x173c2c888110c7e 0x157605189af123a) (w 0x9e23a2c40908d9 0x1db213cc1910532 0x4944f483b7047e 0x9e446386e50ec6)) (q (w 0x6440b4891d0aba 0x1c0a13cc14d032a 0x1c7420484191576 0x5a40a682790e3e) (w 0x2c009833a829b 0x4fc25884b706c2 0xadc08e805f13ca 0xa7c04182bf0572))))) (q (q (q (q (w 0x11bc1cd85ad11ce 0x18fc23683ff162e 0xffc58b88ef1022 0x204431f846d09e2) (w 0x26bc05185cf0b22 0xb4c15c4279923a 0x289c381c11d0abb 0x25be16988dc9293)) (q (w 0x6540a68279053e 0x1da213cc1690322 0xd7402249d98962 0x2c05880ad0232) (w 0x2aec09f83ff16b2 0xae415b805f0776 0xa7c13c871f05a6 0x5340ca819102d2))) (q (q (w 0xedc476880684f3 0x202c37e8aa90762 0x13c420488030ffa 0x239c31f846d09de) (w 0x173c2c885ad1022 0xeee051891d135e 0x17b42b185250781 0x48415c8621057e)) (q (w 0xfe403a811d023e 0x16cc45b88cb144e 0x11b4324863f0c82 0x1aac39787a50812) (w 0x47e07787df0de2 0x27941db8675100d 0x1adc0928aa9073a 0x101c20087f50dfa)))) (q (q (q (w 0x1034237846d0812 0x239c46588b10c7e 0xf062d685af1022 0x5a4077811f1292) (w 0x12fc1b9865a823f 0x157c2b181cd03e6 0x279455a85490a8a 0x18bc46588210762)) (q (w 0x18fc320864313d2 0x1dbc3b1846d024a 0x1d9c39188c70dca 0x47e48e8169023e) (w 0x1bfc3b883f50fc1 0x5a448e811f1016 0x8845778bc6823f 0x2aec051885711ba))) (q (q (w 0x102423686431042 0xb4c38e895d056e 0x53413c811f0e3e 0x6540c881690542) (w 0x2fe409f855c823f 0x644138810b149e 0x53611b8293122a 0x2efa0e6c041023e)) (q (w 0x1aac35a8409024a 0x59a13cc6b70d2e 0x1bf43ef81250782 0x1c0c0b343738812) (w 0xdcc23686490b66 0x8dc48e827101aa 0xf0609289b486e7 0x1bfc40587e10812)))))) (q (q (q (q (q (w 0x9c406a891d06e6 0x6440b481cd046e 0x10408f8293032a 0xadc07a8ad2839b) (w 0x1c3411b82710572 0xa4c48a81cd05a6 0x1fa208fc041023e 0x239c55483b7047e)) (q (w 0x1fb43ea8a190b5a 0x73638987650de6 0xd341d888ed0fc9 0xe2c15f860119a6) (w 0x334a1a6c0ef0fda 0x1f541c583b7057e 0xd343f487ed01de 0x47c0e687130eca))) (q (q (w 0xa640b480410322 0xb4c46b41cd8082 0x245413880f5113a 0x47c0e682370526) (w 0x125457640418082 0x1d403980a7033a 0x9a45da840d07f6 0x177445b821d144e)) (q (w 0x192431f85fd0b66 0xffc065846d01de 0x10ec11480770642 0xffc5538954823f) (w 0x1ad43558627076e 0x1a6c3528229047e 0x10ec34f80ef0d5e 0x181c404411f823e)))) (q (q (q (w 0x3bc3f0823f0876 0x5a41e9811f0ee2 0xe7449e411f8082 0x170c30f846f025a) (w 0x1ef43fa87390fbe 0x6bc20484070802 0x1d4039847b0426 0x5a4020843b0332)) (q (w 0x1024313879080e7 0x2c3a0cec79d0f36 0x5a4077819d00e6 0x1daa039c0410876) (w 0x764285855f097a 0x190405189291196 0x318c2368a770c7e 0x8fc039876d118e))) (q (q (w 0xaec114843b02d2 0x1040cc815902a2 0x9f42ea4073823e 0x1dc440580ef0812) (w 0x8a408f80730f3e 0x1d5c0b480410876 0x63c2324073823e 0x28da039c04100e6)) (q (w 0x54415d871f0542 0x47e0b4819902b2 0x5a408f818f13f9 0x47e03987090082) (w 0x297c1098a230145 0x20840c782f50d32 0x192432186df0bfa 0x102413e846d142a))))) (q (q (q (q (w 0x1c24382811f0e3a 0x10ec0b480730e3e 0x54415c40738082 0x6be232811f82b2) (w 0x6ba039c04100e6 0x8dc02080730496 0x73603b86b680e7 0x6ba10ec4ef0f31)) (q (w 0x1192039c04100e6 0x10403983218322 0x13b402587e480e7 0x1ab449281d90fce) (w 0x5640c781510576 0x12e02080730e26 0x1cc389821b0f25 0x54449a804a82b3))) (q (q (w 0x1d92025c04102b2 0x12e039804b046e 0x1c13f818f0d59 0x12c11b807302d2) (w 0x1041908041035e 0xfa41ac84248083 0x189a025c5570aaa 0x33c43ec40738882)) (q (w 0x340dc890882b3 0x254455e86c2835f 0x25444c486c68437 0xc86220867c84ff) (w 0x11b432481ff1039 0x329c07186bc869b 0xe2e0ff82f486e7 0x1ad21e9c1511641)))) (q (q (q (w 0x14e45a943f580ee 0x1a8a23dc04108cb 0xffc23d44bd80ee 0x327424b8ba08abb) (w 0x110c32c871b0a56 0x32c50286df0e22 0xe9419d8399065a 0x44400480111626)) (q (w 0x6646328421083e 0x2dc1e9847b027e 0x5a408e82b50562 0x138c0f041118082) (w 0x300455c80110563 0xaec23284211642 0x2e7c5ef42b585ba 0x2e7c60043d381d6))) (q (q (w 0x104232841f1642 0x15740888041056a 0x286422189b28223 0xffc11f8c46856b) (w 0x28642d788b108ca 0x1d940778cdd0de6 0x5a408887130faa 0x15ba088c0410146)) (q (w 0x47c15b88d70562 0xc4c51f42b185ba 0xffc232447b89aa 0x1d8c18e876c892f) (w 0x16cc51387230eba 0x11f423684890c92 0x139c2b7847b0876 0x1a9a23dc1e10976))))))) (q (q (q (q (q (q (w 0x1fa40778a271166 0xf4c23d87d50eca 0x1194210841f1626 0x4fc009811d056e) (w 0xb6c06082b911ae 0x5a408882b1092e 0x13c460141118082 0x11ee11b811087a7)) (q (w 0x15ba273c3d30ab1 0x42c232455d89d2 0x44414b847b04e2 0x157419541118082) (w 0x63c1ec447b9572 0xf543e5455d8146 0x1bbc16687c709e2 0x1e3c3e2870f0fa6))) (q (q (w 0x1c3c051855d11c6 0x63c37841118222 0x3bc13285cf028a 0x1d8c3c8840904fa) (w 0xf560b487110fbe 0x2b642aec3931045 0x1acc204827d09c6 0x13bc40780770d6e)) (q (w 0x138c60745d589e2 0x1ad435984090c4e 0x1754300c0770d6e 0x26bc16e80ef09de) (w 0xcca303c0a302d2 0x181c25e460f8c1e 0x25d423646078146 0x17ec410887f0a92)))) (q (q (q (w 0x9f44af861f8bee 0x1c1438e86990812 0x63c16e86070e12 0x8a41ea804102d2) (w 0x1bf2303c0a30222 0x17cc50c82f504fa 0x9a42ed88a30b0a 0x188607781ff040a)) (q (w 0xedc1b08ad9100d 0x188233ac435086e 0x138c56c467d8452 0xd843b4876b01b6) (w 0x13c42778205076e 0x19242ee8435086e 0x494236863f0c5e 0x231c3b786e50886))) (q (q (w 0xad206dc2290cfa 0x1ba43ad867d8812 0xed206dc0db0f3a 0x208417a854b0426) (w 0x11b432486430bfa 0x1b7c204827d0886 0x36c38487050e3a 0x5a41ea86070332)) (q (w 0x8a402081110146 0x13bc27187da876b 0x181e271880287ab 0x138c359470389de) (w 0x203e27780770eaf 0x207627784e30f31 0x215e27784e30e31 0xc72471c36909b1))))) (q (q (q (q (w 0x1ed439a88ed8886 0x138c492c8010df2 0xed24a4c6070812 0xeac41143b5846e) (w 0x10244aac27d12a3 0x1f7c3b1879107aa 0x16b4473867492bb 0x200c4a08443024a)) (q (w 0x1c7437e86070ffa 0x110c1a646758ede 0x10243b586f904fa 0x25d627784e31283) (w 0x2e624aac9550ed1 0x2b6426083970016 0x23b4372439788f2 0xe5c391875d0eda))) (q (q (w 0x2504411895504fa 0x13bc33a840912ea 0x19d605183ab09e2 0x3bc22183970339) (w 0x1d6c40e87970f32 0x257433a87090dd2 0x67605184f109de 0x23b62fe81fb05e9)) (q (w 0xfec2a5832d16d1 0x1f64476862b0d06 0x51466581a7035a 0x1bc4077840904fa) (w 0x1c443ef87630f22 0xac40ce8198828b 0xed4020811102d2 0x1c440c785d0835b)))) (q (q (q (w 0x22440ee84d68563 0x24541378a4d0932 0xeac437895104ee 0x13bc1ea87d90fb6) (w 0x77447145d189e2 0xac42e8819891c7 0x5a43ef87910812 0xed402081110146)) (q (w 0x203c42b42b1835a 0x63c08f82dd0ade 0x1c0c051411f8146 0xb6c1c0856a8ba3) (w 0x17463df85d1101f 0x27a41d883810a31 0x1be43db8443024a 0x215c4a484e311db))) (q (q (w 0x250605184f109de 0xf024aac28f04e1 0x10244a043c18886 0x13c447689249283) (w 0x198a476c0a309de 0x25d64aa80f501e6 0x25d41e080d512a9 0x2f22476c8ed11c6)) (q (w 0x15ac2b7851d0876 0x23b620488ec92eb 0x2504476870d101d 0xac408f81690ba2) (w 0x10408883b5035a 0x332c0fe82f4823f 0x20442c185f3035b 0x63c3798a190b5e)))))) (q (q (q (q (q (w 0x1d9440b80770d5a 0x246a158c79302d2 0x174640783b589c6 0x1eac38987d50562) (w 0x4440518041023e 0x312c11f8a6a823f 0xb344e4892d0bea 0x1aa40c786ef024a)) (q (w 0x1e3c0b488c300ee 0x23b63e984410fa2 0x1474625847913e1 0x158c5d286909283) (w 0x1f2c3e689419282 0x1bbc16684f109de 0x23b403b86a9031e 0x1e3c0b487d30882))) (q (q (w 0x2d5c2b548ed8fa2 0x84c17a82db0bee 0x138c43780510952 0x262627787cd0756) (w 0x1e3c0b488c308b2 0x1f1438788ed0fa2 0x28c088811f0f8e 0x1f34271880e936b)) (q (w 0x26d44f8c7a309de 0x1f1c3e2870f11da 0x4460518111023e 0x156208fcc5d056d) (w 0x3d463a48ed87fe 0x110435549b5852e 0x303438f49fd8d72 0x28a616c8ac69447)))) (q (q (q (w 0x1136228844d0c15 0x1146122847910d9 0x1ae2436c23712a9 0x1a9435786a1126e) (w 0x13bc03b85cf0406 0x28d652587f8945f 0x27f251bca2f0145 0x28dc4b84a3f80ee)) (q (w 0x256252bc1110146 0x23842d686b5111a 0x1ac435988190266 0x1dc10180ef0d42) (w 0x256627784f1135e 0x80613482010559 0x173a53bc0ef045a 0xf4051895992b2))) (q (q (w 0x44452b8169150b 0x288c1628a0894af 0x1c1c55ac0c10e3e 0x28c0b48a570e26) (w 0x2cdc3ec4a578222 0x28c278877b0fc2 0x2b1e1668a5c957b 0x2b263c486e70f02)) (q (w 0x17cc15581f905e5 0x2b4e2d68811111a 0x1d743b88203126d 0x4cc5698a270ece) (w 0x13bc55e8ac91202 0x58256cc0a309e2 0x1fb43b286f3059a 0xf4051891d15b2))))) (q (q (q (q (w 0x2b862718a4a95b3 0x1e043c18ae58756 0x1f641d58a4a95d3 0x2412576c4f107aa) (w 0x240c53b86f911c2 0x2b4c44685830586 0x13c442885ad0b5e 0x1daa470c13309de)) (q (w 0x2384577c76915ca 0x13c42778ae915da 0x238601e8ad90146 0x110c50480c10e3d) (w 0x1c4436f87070586 0x295c0c788e10e26 0x282608880a302d2 0x1a843c4840914bd))) (q (q (w 0x202a52bc7590f0e 0x2b4c16286b912be 0x206409988110be6 0x2aea52fc0ef0b9e) (w 0x2ba638e871f0812 0x295c5748a5f1359 0x1a8252bc973007a 0x17544034a5f80ee)) (q (w 0x175413e81ac8bab 0x16b4446813314ee 0x20442f985af0b06 0x208a0d6c5cf10a2) (w 0x21fc23885d58736 0x9f44af85fb10ae 0x6b438e86990812 0x6b44d68704835b)))) (q (q (q (w 0x1c4c15887d4835b 0x5a452b8cbf035a 0x44401e8a090146 0x1e1c33e86e68563) (w 0x1884114819c935b 0x4cc4288ad31202 0x6760518145135a 0x243442882c3123d)) (q (w 0x205c3be86f30faa 0x67605180ef033a 0x1b943b181ff1675 0x6743b28759118e) (w 0x2baa0cec03d0146 0x110c48fc40904fa 0x1c1438387110586 0x67436f871d0e26))) (q (q (w 0xac40c7819d807a 0xac608881691412 0xac43518add0145 0x1e64561879a9413) (w 0x13bc53b83ff0f2e 0x16b444682b509e2 0x48c51385af0b06 0x2b76384875b0f22)) (q (w 0x1e7420482b50f21 0x1c243ad86e915ba 0x1e4c3b98a09031e 0xf405181690562) (w 0x21044ab42b18222 0x210643785370726 0x1e0c2588cf109c6 0x282627884ef0f02)))))))) (q (q (q (q (w 0x2b760888cbf0145 0x2824564c4f11591 0xa5c0b4877b17ae 0x4440518add031e) (w 0x12c43ec4add8562 0x12c44204af389e2 0x1ac4359875719e2 0x28dc57ac0771083)) (q (w 0xa5c05184f109de 0xdea586c2b10222 0x240455e8b1783fe 0x1be255ec0a3123a) (w 0x2c5c161890315ca 0x13c42778abd15da 0x2c340c78ae58146 0xac414b811102d2))) (q (q (w 0x5a455a4b0d95ba 0x2cee6428716962f 0x28c56e8b0d162d 0x2e6c4e68cda95bb) (w 0x1fb4162837b0426 0x2c363ea829702d2 0x1f946788c091495 0x2c5e3d584f1076a)) (q (w 0x13a45a3cb1308c9 0xdec1098b9b0a02 0x25c40c786f30586 0x28c0b487d5161a) (w 0x1df43d582b1052e 0x2b74389811115ba 0x1b9c0ff8ab695bb 0x102403b86a1031e)))) (q (q (q (w 0x2d4e21d8aaa961b 0x19443c28b57863a 0x1e0c586878916d3 0x5a427884ef0f02) (w 0x1dec3ba87250146 0x44401e87870812 0x232c5404b0d95ba 0xf5c37e85e30c5e)) (q (w 0x17d43de87df1016 0x228417984090be6 0x7fc1ebc90117aa 0x2e0e0b48a2f031e) (w 0x89c137849917b5 0xb942b582510ae6 0x1dc3ab86b30d62 0x2e7e05184ef09e2))) (q (w 0x1024411839b1061 0x21fc03b86b70eae 0x2e7c13b82f50bf6 0x7fc418c0a309de) (w 0x2e0c15881690332 0x28c01e8add161a 0xb9f8222 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,5111781296415045738977725579452448),(15,20771215915279992755492794126762762269),(18,12483739734),(21,16443097184),(30,12886425686),(32,1135009921240342615),(37,1121530462466408600),(38,480499473145944359174848778923432426545168),(40,139103993200816),(41,139103993299061),(45,1425511),(50,8670879537985821442187),(52,9187527993535688491185),(57,309519770017737215563647942678),(62,931027628072683564197621268505),(64,13024194045784655093786),(65,710652844971044110869247524896),(78,11677818966),(80,138551351525462),(81,1425454),(82,34456821090471478885957638),(87,133606435250206),(95,8458230325792717672424338740191258),(96,16980582430),(97,139104597401788),(101,14564114486),(109,2821381859627273138975555333018452540388540447),(114,117570471175457090184601610),(117,1139547611231649980),(118,188591533959582168973266237538345421138101641507242015),(124,12215058583),(125,1099011912359174291),(135,1121497474298331226),(136,864793944470593689),(143,1053945679448522926),(144,123615100178952994481725446),(147,16712040649),(156,1825580289944514897476308764278790),(162,5030513005692580464679752128913440),(166,9187347846252058648729),(172,1121530459982708826),(176,41875732573482468949118597175949131807),(194,702614870398582801),(198,9664208929),(206,5030513006902465861799673284010016),(207,10994736874783114616842),(209,100065759379479),(210,1819509227992186914),(212,1121493071084306448),(214,42041865854933369303292783118577426464),(215,127006680727726),(221,9187573052624927637678),(222,1121524411998199942),(224,53332085841953),(226,139102986404019),(230,1116971880478531615),(232,128452205509049651562856456),(234,1621353597059530792),(253,401447),(256,777520038599202472565867233302),(261,96218676338727),(269,1116992773347090489),(270,128655745876015),(277,343036531121468538243061365381928395137056),(280,26296202859679909463449626),(281,1378164161762451474),(282,1378164162030886930),(291,8670987639222433071242),(292,4464548965583463874585),(304,576916632556178036795283791910),(316,41210976598737292929888115818592722960),(319,1116998270905163831),(338,127008761110663),(344,864791195691524249),(345,128655746777152),(346,240187873930778806523334483997),(359,1089923892489412691),(360,14020088509750865256508),(373,309521584107519482296655028257),(374,117570471193471488694116358),(381,2698534465695404445832035511303675535685845022),(398,156547503123621811077211596800598703620128),(399,14794739153262386675778),(400,309521583664748077786442694688),(409,1468229558448218118),(411,114362766925959),(413,8486439133692984574086),(414,6752197464743073595478),(416,111829918476942290041921591),(422,29319845722916825139109920),(424,15839338672),(426,136903694885065),(427,864788446979563676),(431,127008090169480),(433,106115489857689),(434,1486246156249423882),(437,128656552321162),(438,138553901154351),(441,819738700904062999),(445,3732416480631746550397719739105311),(446,2810148456801271348098847036128369129912795167),(447,11806461178467179749408),(448,134703195054263),(450,390673735083682483186779305448989354336282),(453,1441187618644942880),(455,56825417187140972093505674),(459,73450951463264431512109230),(468,116562259886225),(470,75264303281157988875903062),(474,139104127139936),(477,343045835616014610675760420805399843962911),(478,73450914551737146571890862),(479,136905506881729),(480,29319808829410534100279318),(482,16242082003),(483,14228807826),(484,16242073746),(489,136904834408478),(490,139104126451759),(491,5111781285531392520620800425197600),(492,79170608947231),(504,106115489800225),(506,1089950282311655455),(513,8458205549159870315165983231672346),(518,188022327369750),(522,12765583798204147130397),(523,136902151209120),(524,12953477295),(526,15237573608169932406810),(531,16644776088),(532,511805285337479959051515661745160391819330),(533,11745411217),(537,2810232847326728296201767635031340724865204253),(550,123314123386407213708361757),(552,8966176092741418016918),(556,9664380975),(562,139104932790425),(563,1094477526070411414),(565,12987070831177367224400),(569,299616551934913576221182001177),(571,194620672491619),(573,9335007374382219100317),(574,16242229475),(575,16242262243),(576,139104932823197),(581,102816283861146),(585,15975272211238770434074),(587,139104932274265),(589,128106460790951),(597,299613227610234533880162254882),(598,128654538793115),(599,1675407238955417684),(606,864770297587687455),(608,133605830836370),(609,69293514628534381390676508779802746962),(611,9002857885867223261337),(613,139104597278899),(624,1639370194860736556),(627,1121515066819469342),(633,213862125977646),(639,9298280537013198717104),(646,6752197464743610499168),(648,127558852468871),(649,9150674997646566547539),(656,13872496542212319518776),(657,15705358422),(659,36272091640008663909163026),(660,1621353595046060072),(664,1139544311153205436),(678,1950155949793017888),(680,14020088509751603503195),(686,71334113280340985171607584),(691,1585388571379564576),(697,1062978719843827886),(698,14351864145614343323654),(699,12550873115),(700,14647012050793696149510),(701,1747451633954258978),(702,14942159955973048975366),(703,15089733908562725388294),(704,1842027226129039394),(705,3449143),(706,3514655),(707,3547451),(708,1445753894462185570),(709,123315045737123898500644930),(710,15532721526545035624504),(711,139104530170013),(712,5801155427461321985286155127750687),(715,3350805),(717,3449113),(718,3514649),(719,3547417),(721,26125456928427054446523688106842994351275981922310),(722,3416349),(723,14942159963120948469778),(724,3547421),(725,950360688727310483),(728,29319845736440270149992480),(729,3547423),(730,31738066351074600693334050),(731,1787984030600593442),(732,1805998429110075426),(733,14499591248083033849922),(734,30226244908203468663570448),(735,102816082608267),(736,14352026281799475060742),(737,32245773806316022298375644657554082278776754135046),(738,222108463185966),(739,12953297049),(740,27506309415048039130251290),(741,2711851),(742,3186995),(743,79170877382687),(744,9334926302441362538592),(745,1425515),(746,71331087865690260811218976),(748,29319845686869884500394006),(750,3547447),(751,1409681661901471778),(753,3383611),(754,2810171),(756,11677786198),(758,14020088512500852293692),(759,616564264050621847800773845009),(760,15705358563),(766,3547457),(767,8458542304514273450104985848602655),(768,23112760262124091149664150535929759686868068458518),(769,3187015),(770,14647165200672710262850),(771,1139547061072363626),(772,14942313105852063088706),(773,15052993570294320398402),(774,3318087),(775,1765467133854670854),(776,3318097),(778,32040223946946570214768650),(779,1121531011081502914),(780,864759854442192960),(782,1896143544348737592),(783,794833976715825522382461141024),(784,41209232150561945405444437908773928991),(785,136905506963639),(787,284755528881373903497283764246),(788,3514711),(790,124804368777350),(791,3383643),(792,2842911),(794,3514715),(797,828762947891437703),(798,80273610948643),(802,106114683740217),(803,80273610948675),(805,14564352155),(806,80273610948638),(808,9335147005214604083374),(811,16980476089),(812,34760011924706101771681818),(813,32947139744644018567708706),(815,1053968766440915078),(816,1089951383434608754),(817,702641815480746012),(818,1116972981198831736),(819,1053922586415644778),(820,1135043453391888414),(821,3416435),(822,3449203),(826,2821381857965657002226597263267650052630781984),(827,657604719695413264),(830,299610809315886946104511815709),(831,3579060201952221806617),(834,65587804796810836253736992),(835,15704178735),(837,136905506832567),(838,11585118278274758623261),(841,127008761045127),(846,102814874550323),(851,12618090910408166268950),(864,136904701657289),(881,15237947464663163396118),(886,86441553801713006451875865),(890,15237406969485557424159),(897,1139547061072363567),(912,74962440810703444522991810),(917,11806208973589243494429),(926,1094478076094660755),(927,1139545409590984898),(930,12987052816778924843040),(932,12618090910408166268998),(934,106115221422237),(935,309521584070535900715876286496),(936,73449401725068866288173190),(938,27808651550416138681237526),(939,1139541007517171728),(983,4464634531228745654297),(1020,15705358383),(1030,121510599205058),(1031,1139540461117464759),(1032,3383583),(1033,2629919),(1034,1445673074652561430),(1035,1116998272918749241),(1036,10551947470165694996502),(1037,86447346525242053827764246),(1038,1139541010738053167),(1039,102816283074587),(1040,3449209),(1041,71334297747781722267123744),(1042,1445722008624889912),(1043,36574286156377732283760672),(1044,837722313356206107),(1045,1094503917638443206),(1046,136905506963643),(1047,36574286124865180886564896),(1048,189339731509799208957213607017572472007212983799513119),(1049,2892063),(1050,3088695),(1051,27808651491857247890653210),(1052,1589803657770450970),(1053,76473265994266265376759953),(1054,5050921686691285837946682813448214),(1055,126453501706287),(1056,76473745397915506044616720),(1057,15839617219),(1058,100617260548153),(1059,309521584070549424160954171448),(1060,129205167055014),(1061,1094477526070378553),(1062,828762948495417479),(1063,139104932790456),(1064,86441553801713007995387935),(1065,708131022280062442320593084447),(1066,96719821358681035907727392),(1067,139104126099486),(1068,828762948696744083),(1069,101167351095319),(1070,100067236249654),(1071,103366643761299),(1072,6368958896100940945218756199923752),(1073,11437526296992653131814),(1074,136355079839911),(1075,1058470170803429515),(1076,134156727763133),(1077,37781330205425513064038426),(1078,102816619372694),(1079,139103993397456),(1080,1044962122311065775),(1081,75263971064079190686351406),(1082,139103993348298),(1083,1715924790516842528),(1084,1139513522008596634),(1085,80273610948694),(1086,31074416525650194245387629942215991356),(1087,3514721),(1088,2892097),(1089,309514329630138468605683433504),(1090,1715907196183052336),(1091,873801142584434822),(1092,544755278406032920444406988938),(1093,2842939),(1094,3416379),(1095,2580767),(1096,80273610948698),(1097,707150362641645626),(1098,37783211917454912755327005),(1099,12685074598),(1100,1134987379708313724),(1101,864771402066083904),(1102,80273610948704),(1103,837749804301860922),(1104,29319845722916825407553568),(1105,3383607),(1106,4219241351934996799569719168598038),(1107,2629943),(1108,1445686270402805782),(1109,1139544311220076727),(1110,2810167),(1111,1292563883072208918),(1112,3449175),(1113,2810143),(1114,26599578080260235488083990),(1115,3383639),(1116,3088727),(1117,2454411749008239845541545320333334),(1118,1292563332980850710),(1119,100065961238662),(1120,819735405792378934),(1121,1116998272918667321),(1122,1040432131183337622),(1123,136351656386614),(1124,2892119),(1125,3416445),(1126,106115556360250),(1127,14315123807345938333762),(1128,8194885798074113179568266415456288),(1129,1139516820946133145),(1130,1139547611231617208),(1131,103366643826827),(1132,6899852479376994861102),(1133,1062978718233223343),(1134,106115490054319),(1135,626472622208483092661764014127),(1136,41376116052018114823975899425145094175),(1137,129758144192651),(1138,127005875372207),(1139,3416411),(1140,2842967),(1141,8671019180365495009485),(1142,136904768421977),(1143,1135044010932404326),(1144,12765664863547799822362),(1145,1135013220848730158),(1146,136904834859094),(1147,126457260597382),(1148,1044962120432017583),(1149,127005875364010),(1150,1035891143059628115),(1151,1089997560506671187),(1152,1134992872366907451),(1153,8486340029205837258813),(1154,8929061886975671803965),(1155,6457108103609828458526),(1156,15503745190),(1157,783706608773414958),(1158,85768349671451),(1159,102816149790859),(1160,136355281420464),(1161,103366643867818),(1162,842274297670213779),(1163,9187523495984113320089),(1164,41874373652053834883035719709359464480),(1165,15704899680),(1166,16912711773),(1167,299610809352780439751368302624),(1168,11806208971939372072977),(1169,11745411121),(1170,40213893342610292201050490906226647072),(1171,1139544312159985847),(1172,3383667),(1173,1715907196183052320),(1174,37783211921949166198521888),(1175,7969817686545802666120),(1176,3039543),(1177,103366643761203),(1178,12550873242),(1179,20771337617174625256993328191460687903),(1180,129757875871889),(1181,6715317470896962609180),(1182,2028448957264014187361744988487686),(1183,247607956756593337525648572422),(1184,23021271439974529761266258262343421747518738128928),(1185,13872496542762679066649),(1186,309514329630138465305336471574),(1187,102816283836477),(1188,344406966300789012231338767720013768613920),(1189,9187577539179641766041),(1190,4464580488031405129753),(1191,1053944579131490442),(1192,71331973458028434863620128),(1193,139104932823228),(1194,100617260572822),(1195,14228791490),(1196,42041886147257980905587892866034958367),(1197,3121467),(1198,42041865879703656655219208411884675104),(1199,96718529974000387191210001),(1200,139103993348266),(1201,11745411115),(1202,129205167063215),(1203,139102985822269),(1204,139104597401820),(1205,864757652734271518),(1206,1116999922856960055),(1207,106115422945455),(1208,79171280035871),(1209,9664462895),(1210,626468993438280442822187745312),(1211,16980476124),(1212,11585073225236054728730),(1213,129757875929289),(1214,1135043453593067613),(1215,2028463815567242959403672777801746),(1216,139104530170044),(1217,1693481561116835896),(1218,1139544860908855483),(1219,1396207697464320022),(1220,5131912663126590809922917982658592),(1221,15503999177),(1222,7084252354570109820987),(1223,995414828352340162),(1224,1117022465396703432),(1225,139104530301116),(1226,8560284662281073656002),(1227,16712007896),(1228,13872496542762007986201),(1229,129204361674891),(1230,684627416971264024),(1231,12953452704),(1232,1094477526070509718),(1233,1094477526070542490),(1234,5050894460773731803735194545209366),(1235,8357145076113027251948350610014240),(1236,134156727894237),(1237,1400655221998616608),(1238,41209840783785283336580440055691345951),(1239,819750799357165599),(1240,309517654212968340240143351840),(1241,1292586425544015904),(1242,1121499123834626183),(1243,10551929440923711389721),(1244,11585118260681431556122),(1245,1094498968359362743),(1246,133056142303399),(1247,101167351906451),(1248,27808651491856696322809878),(1249,693282995252667918627511648273),(1250,1099011915513651410),(1251,1292566082363932698),(1252,11806479192865420607517),(1253,9298280538115193675984),(1254,136904701509808),(1255,1544788004408262688),(1256,29319698144468883111936022),(1257,869298094524833945),(1258,2028466291749516060052333485178886),(1259,13960085609),(1260,1121524412534538294),(1261,931027631282565655659077173273),(1262,16443203754),(1263,29319698112917294823981078),(1264,10551803340134145040406),(1265,1896081970556502072),(1266,12765709902292852490266),(1267,1562802403186245664),(1268,29319845736440270149648410),(1269,10588994098295986184221),(1270,869298093920854161),(1271,9335174018565091754189),(1272,1139513522343559215),(1273,1990851),(1274,1135034661996986543),(1275,106115221422225),(1276,284381915453586273115894354248816093917975116148637722),(1277,1396214294534086678),(1278,1134986277444886544),(1279,16926990841650492131721238),(1280,136905506881720),(1281,1121530463943147736),(1282,26599578080272879938953242),(1283,1121530463540412625),(1284,9335173999871178260527),(1285,1589839395724034140),(1286,106115422724249),(1287,869297544366366874),(1288,8486452634594785419411),(1289,106114684551321),(1290,37782510927659966457446429),(1291,1121530462130856089),(1292,86441553801710807428620317),(1293,37782916796570231252451357),(1294,1950088878576943126),(1295,109413756493959),(1296,1035929081647349934),(1297,138544975421470),(1298,1562802403186180128),(1299,10551929453568162258970),(1300,134702725046426),(1301,307044495029306091031447011394),(1302,10588976081698453446681),(1303,76169189473088734977450015),(1304,136905574113496),(1305,1099011915513651378),(1306,1121526065292509231),(1307,76169189608222564469448735),(1308,1711502556964552764),(1309,12765561280205473407007),(1310,1099011913835569335),(1311,9297807584828510822431),(1312,12765561280206010277917),(1313,116009685147786),(1314,133606435250386),(1315,57128644878783260614418486),(1316,11437373169657520209951),(1317,136905037242576),(1318,101167352135815),(1319,1121530462130938039),(1320,309514329630174497402702397472),(1321,133605831123122),(1322,571996609764109550677930729494),(1323,5111781296415008845482979009880096),(1324,37782916774058281436413978),(1325,111612913737874),(1326,616563959642325039907743432736),(1327,837748699420811295),(1328,134156727894228),(1329,1040432681274515591),(1330,770036487831918451533405421600),(1331,1058470171474723010),(1332,1441249191900184608),(1333,1032515441575152628765896966170),(1334,20106601840634950078078412002041085958),(1335,936836693155217457),(1336,100615380738099),(1337,1139540462862344379),(1338,1950094376806318112),(1339,6369444173130808762021906334605338),(1340,37783211994021605724012570),(1341,299616249518986732073845473305),(1342,1292583676697788442),(1343,23021416334928125171809851287303687135701028577312),(1344,940939013525403965817992208413),(1345,1292568831210225696),(1346,5132066181898739086683974035308575),(1347,1139544860908806301),(1348,12618009843415447429145),(1349,1062978718233125003),(1350,13318999627365622546498),(1351,12617969311018800898073),(1352,849303339624973870246088081440),(1353,269902968788159846498022473772),(1354,269902968788159846498022473789),(1355,13651113095330674655303),(1356,15772434637),(1357,7626953570371634206016490371997718),(1358,10551929440373620023313),(1359,86748101947868244244430873),(1360,212523165492200682788326650029407069528578917757329434),(1361,1288114707726852118),(1362,1099011912292032595),(1363,136903694680181),(1364,12765709898993713274909),(1365,16980467932),(1366,35063091961364546388115530),(1367,15839395945),(1368,8523418194081480040614),(1369,29319845722916825340444701),(1370,75259211232127380304953374),(1371,4612122915974116933661),(1372,1139532215182966941),(1373,37782510927672060481372190),(1374,2810232847160595089048124383257668918148595743),(1375,1058448728716075162),(1376,11806461196059701379097),(1377,75264598447103409489559705),(1378,19647073926779507122053142),(1379,616563959642325039907743203357),(1380,41875732647777005562614635268080525344),(1381,13651113095329869389874),(1382,1558361479949549659),(1383,106115489857681),(1384,1139516819335520401),(1385,86742825904327641916506138),(1386,1094503917571096746),(1387,1441249191900151840),(1388,41875732662641356114002146013997170719),(1389,873796744135131270),(1390,9187343335504129237057),(1391,842273747042017419),(1392,1139547610694869200),(1393,2515266406971510306941989988876316),(1394,2776695977874007774198834136397767456898416671),(1395,37783211944482009621430304),(1396,76171476657679193709215774),(1397,29319845722916825407619104),(1398,1139547604653916207),(1399,76473745388908856545689654),(1400,12550750362),(1401,136904834760751),(1402,626472922299723825517500424223),(1403,846779546028187787),(1404,1058449279075721355),(1405,100617059221639),(1406,1135035764461666505),(1407,2810148456801271268853154027532434338948046874),(1408,1094477526137757862),(1409,123615100291544634567647238),(1410,1044962122311057582),(1411,139104597278925),(1412,12282282134),(1413,136905573728345),(1414,475421569299279957738503225375),(1415,11677196305),(1416,103366643630227),(1417,1121515617918664857),(1418,16711876809),(1419,9335173998770995855407),(1420,11806479192865622130720),(1421,11806479192865622065184),(1422,139104932921527),(1423,139104597278907),(1424,139104932823227),(1425,3579060207452397232153),(1426,62871522110307307938218118),(1427,842273746773524627),(1428,136905506881719),(1429,136903694917815),(1430,103366643867802),(1431,102816619405466),(1432,139103993200745),(1433,122407096840658888262115334),(1434,1860098252708995154),(1435,616563959642325039907743424544),(1436,9298212982471246872743),(1437,62679277158430),(1438,1445708812606111776),(1439,10551785325185745502233),(1440,1094478076094898330),(1441,136905506832571),(1442,129757204816048),(1443,1139547608614191257),(1444,14905419607257471377442),(1445,136355146301543),(1446,136903694917816),(1447,130306088214726),(1448,13960265803),(1449,16980467805),(1450,1058473471016304838),(1451,2821364152148832136955164506725185345231798304),(1452,8560117965864955469854),(1453,16443203738),(1454,103375185313602399407587400),(1455,139104865837273),(1456,121509726724252),(1457,93696068076206599713513494),(1458,37783211921949165929889821),(1459,106113610784913),(1460,1551061356335787274020281405316336063361645658607372746784),(1461,15975290227836303171606),(1462,517249969341432039186687935647780430217282),(1463,29319808829438021958082586),(1464,102816082509963),(1465,8633913996643820191879),(1466,136905507004632),(1467,1139539912905294018),(1468,15703859230),(1469,133605831155925),(1470,1040432681274695830),(1471,14564352146),(1472,254561619508853917268165880032996651958288),(1473,343045835697102152779993874071568559497247),(1474,12953444522),(1475,16711999704),(1476,32039522930116279035576326),(1477,129206576586950),(1478,1049465722005487791),(1479,11745443985),(1480,1058449279075868826),(1481,1058460824954691759),(1482,1094503917571219669),(1483,1035927981598785670),(1484,8523413684433464967302),(1485,941305103041044527),(1486,127008157278374),(1487,475421569299279983579174019103),(1489,129205167054887),(1493,96718677547955175890878481),(1494,1098993769745629280),(1495,136904701657254),(1497,136905574211810),(1498,12617969311018801094687),(1499,12886081569),(1500,12987070831177165439005),(1501,702614872546091038),(1502,8929021365024385925136),(1503,284755528881373903497283764250),(1504,824256599484997767),(1505,824256600088977543),(1507,138554170474672),(1508,36574286124867380446691360),(1509,1040422783455133831),(1510,1094503917571063974),(1511,12550873258),(1512,127008760971335),(1513,14832787602),(1514,138548934877277),(1515,837755298839748666),(1516,6715317457704702402614),(1518,9297978721614351261750),(1520,106115422945440),(1521,127005338452103),(1522,1058470170803527855),(1523,1058448728514551943),(1526,127005405601927),(1527,96768768532615),(1529,9335115465721481019580),(1530,100616522227742),(1531,100616521998366),(1532,16443203723),(1533,1139516821147680944),(1534,136905037242544),(1535,139104597409979),(1536,139104932954299),(1538,15704317982),(1539,1053945129558458539),(1541,139104932921560),(1543,139104060145757),(1544,34760011924705551143452694),(1545,1121523865061171383),(1546,10201538649),(1547,136349643120727),(1548,139101174423728),(1549,16644243545),(1550,134702523932838),(1551,1053925882802675799),(1552,1089954680358510679),(1553,129204428857483),(1554,76472675504782428916056208),(1555,129208119345182),(1557,58639839069350577686372486),(1559,75263159416379038799962248),(1560,74961998034774437586477204),(1561,14564303000),(1562,130305752514731),(1563,106115490046128),(1564,9298276036165035147440),(1565,1053944579198673031),(1566,11812593703),(1568,136904768463032),(1569,133603012305062),(1570,1540294300922478614),(1571,1540364119910842390),(1572,1134973634403524694),(1573,1135040155125456982),(1574,1058466871597039680),(1575,129205569806511),(1576,85772310077578),(1577,128103306305670),(1578,114909770907800),(1579,130302598029450),(1580,6567734527056520831059),(1581,846779546229465235),(1583,1139539913106530491),(1584,9150404784419448447030),(1587,103367400738063698075312153),(1590,102816619511962),(1591,1094478076094898346),(1592,1094477526137757831),(1593,102816686727318),(1595,6494042126903478927390),(1596,100617126535303),(1597,103367622207080622914215958),(1598,1040434330542137483),(1599,1040432681274720431),(1600,15237528568874922598422),(1603,11437499272096421175318),(1604,136905574121665),(1605,139100771729562),(1607,1121523315976356014),(1609,1121530463540150449),(1610,139104932602040),(1611,101167352037523),(1612,15705358510),(1613,85765866643483),(1615,126456320319546),(1616,16980582593),(1617,1035908187906162735),(1618,1139544861982597307),(1619,100065758928919),(1620,15435743279),(1621,126454038126616),(1622,15435776047),(1623,133056342933551),(1624,136354877866031),(1625,702641815480746077),(1626,66498447197151379519078544),(1627,85768014356507),(1628,6862891406993494630427),(1629,102264782405655),(1630,79167052046361),(1631,102264245534767),(1632,15704653871),(1634,15570698385),(1635,13087752347),(1636,869292041304399903),(1637,11437373169657520111647),(1639,1058448729051619463),(1640,11806208974138932191257),(1641,3914970574575776663767414210813974),(1642,6899789433930282745942),(1643,623985859804967667872587481233),(1644,846779546229514387),(1645,15435825199),(1647,1058472918575931567),(1648,102816686727334),(1649,65288783485255803557019783),(1652,68725987057750),(1656,136905574113464),(1657,8560329705971848175787),(1658,136905507004600),(1659,11745443889),(1661,15772262570),(1664,5030413952051843145603268814831641),(1667,11437274089915626496022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076497 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c2048b531565 0x2ace27787df0de2 0x24142b7843b0639 0x1be4328840909c6) (w 0x240c37586e10dfa 0xaaa370c2bf0586 0xbcc2f985e30406 0x2acc09986e11207)) (q (w 0x1b8605184ef09e2 0x5a45cf818f03fe 0xf456e8b0d1706 0x21aa559c1110146) (w 0x2c3609981ff0406 0xdea5c1c9710145 0x63c37982c3051e 0x1df43ea81691706))) (q (q (w 0x2e6c0284b9f8222 0x28c48d8b9f0426 0x1df43ea8b0d0fda 0x44405181691566) (w 0x120c2a24ab38562 0x2d5c38d4487890e 0x13bc38b8719015e 0x1c2c380871109e2)) (q (w 0x2ba45cdc71d0812 0x44401e80a302d2 0x2acc3898ab315ba 0x42c0de85589567) (w 0xa5c138826f149a 0x21bc00f879e95bb 0x2b741d584b10452 0x13c427787970f32)))) (q (q (q (w 0x5a425e818f0dd2 0x28c3c587270f2a 0x2acc3b987930562 0x26e43cf42b18222) (w 0x161c3cd86510406 0x19241db87970f32 0x11b44f484f109de 0x12f40c786e90886)) (q (w 0x28c0b487910266 0xac43ce84090ee6 0x2acc3c98111007a 0x1ae2088cab30e12) (w 0x9dc4208cf113f2 0x160c2f9863f1996 0x16bc40888e71196 0x1a940be8a270b5a))) (q (q (w 0x8a44a342b18d62 0x160c2f9826905e6 0xe3a25ec5af1022 0x29721c7caf9019e) (w 0xafc16e86b913fa 0x1acc158811d071e 0x1dc10286a90d62 0x13bc278817d135e)) (q (w 0x12c42ac42b18146 0x15641ff8b80871f 0x1ac442084b10d72 0x235c31648418d52) (w 0x251e1228c710982 0xa5c48a80771081 0x44427884ef0562 0x1d8a158c17d0146))))) (q (q (q (q (w 0x15ba4dcc7c501de 0x10ec4fe82dd0eae 0x1adc204827d069a 0x5f403b86a90d3e) (w 0x114435a49f989de 0x27f45c0831d01e6 0x1a6c35286ab0d72 0x1adc20486b30d62)) (q (w 0x24544a386b488a3 0x25d421d8277063a 0x114416e87570ade 0x1a9434d86b70812) (w 0x27e458786a90d56 0x5f405184f109de 0x2b0c35a42b18562 0x10d435886b3076e))) (q (q (w 0xffc47384f109de 0x49422182b50b5a 0x1aac34f86970b22 0xac40be80a3161e) (w 0x1a5a228c0a307b2 0x1aa42c8c6b70cfa 0x11442e789af00ee 0x1146158817d0146)) (q (w 0x245427884ef1081 0x212c17a4841852e 0x110c0be81ff04f2 0x3542fe86ab0d2e) (w 0x102423683c10c92 0x1a5c22188410d6e 0x28c58786a90d56 0xac6158845102fa)))) (q (q (q (w 0xb6414e810f056d 0xeac58284fd099e 0x13c457987d90fb6 0x184432e410f89de) (w 0x157c1bc84e10742 0x16b404188cb0596 0x158c1bc8a9488a3 0x304405243798abe)) (q (w 0x1774199836f04d2 0x15fc34886130c16 0xc343aa44e186f2 0x2872308c3090616) (w 0xde427086910342 0x12c43f743798c22 0x3bc513812d06f2 0x23bc28e845113b2))) (q (q (w 0xffc23785590aae 0x5f42368401080e 0x13bc278807f053a 0x28c102807900f6) (w 0x68424285a288a3 0x3bc134855f0c22 0x23bc4ec851d0596 0x9dc0be85590aae)) (q (w 0xc341db80a489c3 0x2ed40778a2704d2 0x138432ec3ff0196 0x22dc46582f305ea) (w 0x19042fe85b30bba 0x5f422886490c7e 0x7fc03c807b09e2 0x2752228c0a3040a)))))) (q (q (q (q (q (w 0x10d421b81a106de 0x239c2c1811d04d2 0x12f62d685af097a 0x125e0be849708d9) (w 0x177445b865d08c9 0x125c324863f0b66 0x1ec150817d08a2 0x125e051820500f2)) (q (w 0x133c5898bcf0ab1 0x323c27e84e5062e 0x23bc3ff88050756 0x1976188849e89c3) (w 0x2c842704691862e 0x43c24b843b0882 0x43e05184f109de 0x18aa24bc8a71995))) (q (q (w 0x28a42ab44e1943a 0x212e11f811e9083 0x13bc3e583ad0f99 0x22a1d6c29d09e2) (w 0xeb405148a780da 0x2b1c3f0410f821e 0x2bb437887d917aa 0x12f24a3c0a309e2)) (q (w 0x286415a85d9080e 0x1bdc3f781250886 0x20f24bac0ef02fa 0x323c23c86f90886) (w 0x5f44a380a309de 0x21bc5ea8450907b 0xeac64784b108fe 0x8144a38975107a)))) (q (q (q (w 0xa840be84f103fe 0x3bc051807900f6 0x251e1ff82b4907b 0x13c42778aef08a1) (w 0x1b9422187630146 0x43c150883d0ec6 0xac405183ad0562 0x1f845328cca821f)) (q (w 0x1f7c4ae840904fa 0x201a228c17d0146 0x1d5460883b1138a 0x233c309836f0666) (w 0xde42ba857f0a3a 0x11bc25e8a27025a 0x1ce43fe88030b86 0x102420384010fea))) (q (q (w 0x110430882a102fa 0x16cc2d1437981de 0x192416587f50e72 0xd3423688a104fa) (w 0x5f4220861106f2 0xde603c807b01de 0x125e0be849705e9 0x202c27182dd1075)) (q (w 0x9f44b687fd1006 0x8142288379092e 0x28c27884ef03fe 0x6945998166897b) (w 0xa1432482cb0b66 0x11041a6846d1142 0x6bc41d41a582fa 0x23420d7c2dd09c6))))) (q (q (q (q (w 0x192416585a70bfa 0x69423688a101ce 0x1dac0d787710882 0x13c427781ff0ed2) (w 0x1d74391876702fa 0x1dbc051807b0ec6 0x43c15884bd118e 0x27941b788ce897b)) (q (w 0xd0c0b280e50826 0x21fc237826708da 0x17ec22088a30c5e 0x262417a87d30be6) (w 0x1e840be81ff040a 0x1f1403c872d0f92 0x3963b087d11186 0x43c15880a3097a))) (q (q (w 0x9f433a880a8827 0x188424b83790452 0x13c427781ff040a 0x28c0a2817d0146) (w 0x36c33a437982fa 0x5141bc876f1232 0x104c072817d0146 0x36e15880a3021e)) (q (w 0x18b400a81bd0cb9 0x8dc4da826f1442 0x2cbc14b8915027a 0x31c431684c081cb) (w 0x23b457f410f848a 0x5f408e80ed11de 0x28e447740ed852e 0xffc46585590aae)))) (q (q (q (w 0xafc17988a10bea 0x13c40be81ff165a 0xa5c5ea80ed17aa 0x43423240ed89e2) (w 0x1641d5808b10da 0xa5c48a8111027e 0x43411b8c8a821b 0x39405183ad01da)) (q (w 0x43a072c2b101b6 0x3b609e813b051e 0x1f62086c2450916 0xc721bcc89314c6) (w 0x1ccc3d883ad8812 0xeb2209c7fd0ff6 0x199433086470c7a 0x22621d6c41314c6))) (q (q (w 0xeb422087ff14c6 0x2f2a245c3790827 0x12f601f80f5036e 0x4f409d828f0915) (w 0x122e27784f10542 0x2cba2d1c2371441 0x3352086c10d0916 0x169e597848b827a)) (q (w 0x13c408687cb097a 0x138c07a8666821b 0xeb421d856f18e6 0x4f416e82a106f2) (w 0x13c4076828f0276 0x4344f88b2f09de 0x3382076c17d0146 0x2b5426d8399137a))))))) (q (q (q (q (q (q (w 0x200c02f80610756 0x245453f813f0ffa 0x24005813e821b 0x5f4147810c86f3) (w 0x43605184ef09e2 0x1f2c3e682cd1281 0x4343e886ef0fa6 0x394076817d17aa)) (q (w 0x13bc27882b101b6 0xb6c46b410d8146 0x25522e1c13f046e 0x170c308c24301e6) (w 0x36c07280ed021a 0x12f4333410d8562 0x21ea2e1c4ef0ff2 0x184e48a866514fe))) (q (q (w 0x5f430984bd0b45 0x36c15880e501da 0x1f3453f88028b47 0x184c0ee8c6c8c27) (w 0x394076817d0b46 0x13bc08682b101b6 0x77606d828f0146 0x3d4526824f0225)) (q (w 0xeb444845a3807e 0x43e48a810f1966 0x24921d6c2451915 0x184e40187db0812) (w 0x184c471894907a9 0x13bc4f8810f075a 0x5f405185a309e2 0x4340ee828f01da)))) (q (q (q (w 0x36c158811101ca 0x24005814081b7 0xe0c1b38a3481cb 0x2c4c502832d0732) (w 0x33c08b83ff0196 0x331c051811d0756 0x5f408880e5117e 0xa7406d803d146e)) (q (w 0xfc4538c2e81db 0x136c3db410d802a 0x77c08683170626 0xafc21d8684821b) (w 0x3f40ad815d022e 0x5f4086800900d6 0x2c2c450410f819e 0x57415f82590876))) (q (q (w 0x185c2ab41dd82b6 0x30bc58980430563 0x4c0ee806d0707 0x13bc0be81ff021e) (w 0x29ba0eec0cf0146 0x436086810f00d6 0x33ec0ae89cb0ff1 0x3c0ef838300da)) (q (w 0x33c277810d0026 0x28dc14e80a30756 0x3b607680db0222 0x224444f8b0d1131) (w 0xc8c1c1410d82fa 0xa740ad8cd700da 0x117c4f7410f819e 0x331c14e84650706))))) (q (q (q (q (w 0x77c14e81dc83bf 0x4440be8a850756 0x15b2076c0ed01b6 0x14e4172838308be) (w 0x9640b141dd853a 0xcac25b855883bf 0x33c0ae43ad9626 0x344022811a8b47)) (q (w 0x185e58983ad064e 0x89c4e64621852e 0x191e05b88588c7b 0xc941d1863d0675) (w 0x296c0728cc70c42 0x33c2310c2970c8e 0xcec67d89cb03be 0x22c02180cf0706))) (q (q (w 0x17c02c86210756 0x394323814114b6 0xa5c06d8111198e 0x344671405981da) (w 0xa5c58983ad0c2e 0x44009810c81a3 0x89c280410d801a 0xe341c885a283bf)) (q (w 0x43406883a303be 0xa5c1c140d18146 0x2884126810e8723 0x1b42d1838d1496) (w 0x4340688391074a 0x36c051811100b2 0x19da02cc0ed052e 0x34008801300ee)))) (q (q (q (w 0x33c1728c2481a3 0x3460688b4708be 0x4c18982470b85 0x3440ee83170022) (w 0x36c08880590146 0x5f456c405981da 0x28c470895881a3 0x164068803d02fa)) (q (w 0x5f456440d181b6 0x5f40518abd17aa 0x13bc57a40ed852e 0x43614b80a309e2) (w 0x5f40518ae51411 0x3440768297021a 0xd3202cc0db00b2 0x1e1c220840904fa))) (q (q (w 0x5f43ac87890ef6 0x3b6586880a81a3 0x28c24b845104fa 0x24dc3b1410d82fa) (w 0x4343b3875d0ee2 0x28c27782050406 0x295c05180d103fe 0x34601e817d0146)) (q (w 0x13bc3c184e312a1 0x1d643c3840904fa 0x1ff2086c17d197e 0x9f44b687031076) (w 0x17cc15f838b09e2 0x5f4428881115a6 0x2d5c3b6410f8266 0x231c3b4876b0ca2)))))) (q (q (q (q (q (w 0x257408787230eba 0x4340d684f109de 0x5f405180d1007a 0x26bc03b859081a3) (w 0x5f4051819d028a 0x29b2068c0d1007a 0x228417a80e70596 0x1e40ff85fd034a)) (q (w 0x1024236864900f6 0x1e243bd87870882 0x5f439287750efe 0x5f407687de81cf) (w 0x3240798c5881db 0x22441fc811d0452 0x178c45b886b054e 0x22942f9820306d2))) (q (q (w 0x1f6c1628b1b097a 0x13c40be87e10fb2 0x10fc1d0410d89de 0xfec236861b067e) (w 0x22c431f82c10b6e 0x16bc4088ad3050a 0x277c39d87f71176 0x4340998b0d1032)) (q (w 0x436204807f02fa 0x1f84101816510d5 0x1ac0b1410f82fa 0x10c211841307d2) (w 0x45c15f823b0472 0x33c1bd82710226 0x354087817d051e 0x13c40be83d7021a)))) (q (q (q (w 0x7fc07683ab09de 0x39e05180e7145e 0x1e043c1840916d1 0x1c943ba877b0f0e) (w 0x436172883a81db 0x1c0c3df817d1062 0x1b8405184f10ffa 0x5f4418410f82fa)) (q (w 0x15cc18b810c828b 0x13c41ea87d90fb6 0x187c17a410d89de 0x5960be890282c7) (w 0xf3c19f843f0b79 0x10341fc83fb08da 0x2084458863f090e 0x20644ef85af1022))) (q (q (w 0x7120cec1330812 0x17ac43f846d0876 0x9c41148203055a 0x58c13b819d01aa) (w 0x4340998165057e 0x28c0be814500fe 0x3b408786e10812 0x13c4277811101ce)) (q (w 0xf402c80d10146 0x28c0ff817d01b6 0x139414e838280b3 0x1eac1d58a4b00ff) (w 0xb34379897101a3 0x15aa06dc0a30fda 0xed458b84650a9e 0x13c448d87e501b6))))) (q (q (q (q (w 0x4443f582bf0146 0x3443f240db80b2 0x292a068c4f11236 0x1f940b083ab076a) (w 0x1dc35684f101a2 0x36c3f581110146 0x39e02c87c70eca 0x59a076c0d10145)) (q (w 0x10cc13880d5070a 0x1f5414b87ed123a 0x3b458b890d0de6 0x1f1c051811112e2) (w 0x1643f5829701b6 0x8fc26340db81ce 0x1faa073c2d90056 0x5bc379818d01da))) (q (q (w 0x36e02c80db0222 0x3bc13281ff1355 0x2442f98ad6821b 0x54513803f1022) (w 0x8a415c811d0276 0x1eac48d8af9021a 0xb6405180770d5a 0x43e015856a821b)) (q (w 0x43400383b505b6 0x205c03b86ad0756 0x16405181110eca 0x1645c140078a82) (w 0x22741218cd8821b 0x1f9425e82d915f2 0x51605184f11236 0x17d20b0c7ab0ba1)))) (q (q (q (w 0x24b4178851f0806 0xdf4166887d04ee 0x1f5411587ed123a 0x5140b0890d0de6) (w 0x1f1c06d8007021a 0x24c4565400780b2 0x1fa4114851f04ca 0x33c01580e704ba)) (q (w 0xf241ff83f281cf 0x24e41cb8a550656 0x1b40aa84d109a6 0xfc19c808b0732) (w 0x2f3c125813b002a 0x1eac57c80e7126a 0x1fb43ea87650f8e 0xeac067802b035e))) (q (q (w 0x13c43f282d91236 0x5bc379818d0146 0x205c3e3876501de 0x1c06d85410222) (w 0x4ec44e40db80b2 0x5140c640e7827a 0x164003816f0de6 0x19443f4400781b6)) (q (w 0x13c448d8a770fca 0x36e3be87d50266 0x22342c18b0d0fda 0x28c51385ad0b5e) (w 0x1c3be87d50266 0x43602c87c70eca 0x7fc10288a905dd 0x44416280d1102e)))))))) (q (q (q (q (q (q (q (w 0x34602c87650146 0x13c41da883b0fc9 0x3440a2c7ed0f56 0x1d94077810d031a) (w 0x1c3be87c70146 0x2c343ea416180b2 0x1fb41da810e82cb 0x1df4051810f82ca)) (q (w 0x13020b2c059000e 0x2b2a0d2c27101e6 0x1fa42f3851f0cda 0x974114823b0552) (w 0x1f54147802b019e 0x1f1c16280ed0fd6 0x6340a287d50266 0x28c088816102ca))) (q (q (w 0x3b602c80070efa 0x36e446858301b5 0x3b4379816f021d 0x164003877d0146) (w 0x34417287ec81db 0x1c3be810d031a 0x1f1c3b280ef01da 0x36c2d740d180b2)) (q (w 0xb9c0b78a190b5a 0x28c3b280d10de6 0x1643ea80070f8e 0x17941fe40d181da) (w 0x1fa40e983b70556 0xcb424e81a509b6 0x3cc44e83690732 0x93444b827101aa)))) (q (q (q (w 0x1f941d584bd051e 0x1f1c05184f11236 0x28c4b882bf0faa 0x3b406887d50266) (w 0x1e02c80070efa 0xffc4cb40598e22 0x12c438f8bb71576 0x1c05184f10e2e)) (q (w 0xa744ee894a81a3 0x323c52584cf09ca 0x1c5c38c80d10756 0x1c3405184f109de) (w 0x2cd41cc40d1800e 0x211c2a4832d0cf2 0x2bc38d83b70a3e 0x13bc38b87190756))) (q (q (w 0x9f40c6840909e2 0x288c068871d15d2 0x1c3c38387050e3e 0x16602c80070146) (w 0x36e2bc85a1026d 0x1c5a076c4f10e2d 0x1c3427888571076 0x4360c3818d0dbe)) (q (w 0x1c74204827d02c6 0x1c051870f0182 0x15b426789a8821f 0x43c38241378ad6) (w 0x1932087c059000e 0x2adc36f89b515f2 0xa5c48a84e707fe 0x19320a2cb790e3e))))) (q (q (q (q (w 0x13c438b84bd0c22 0x102438f8abb031a 0x2de457c870f0e3a 0x1c742048ab70dbe) (w 0x5160a2870f0e3e 0x58607a80f30c99 0x58e3868857101d 0x1c1c00380a3028a)) (q (w 0x2d32087c007021e 0x1394195829d1626 0xeac6628501096e 0xa7450041458e1a) (w 0x1c068870e82cb 0x137433482ea81a3 0x2bc28084a90e36 0x1c5c57483ab198a))) (q (q (w 0x86434c821309e2 0x3440d6c71d0e3e 0x1c0518b790e1e 0x138c1d78bf281a3) (w 0x1a645bc80d100a2 0x86410987070e1a 0x34600380a3021e 0x152a0d7c4410ffd)) (q (w 0x6b20e2c27d0812 0x1a643878213028a 0x28c0878b790432 0x58c383410f800e) (w 0x1c05180d1021e 0x43e49d86fc81a3 0x1c1a0a2c40915d5 0x164068800705b6)))) (q (q (q (w 0x58e16c80d080b3 0x1b7c55b83811615 0xa5c38f870d02c6 0x9ba0b1c00700b2) (w 0x84c27f8237037a 0x1c38689b502c6 0x1b7a0b1c059052e 0x102438f8ab705b2)) (q (w 0x29fa0d6c70f0e3a 0x1b7c0c38a1504ee 0xb6438e84090e3e 0x1c3c0d682190d32) (w 0x34400380a302c6 0x1c1c06882db00b2 0x1fc27e4059800e 0x2ad4258818d0756))) (q (q (w 0x13c427787170e32 0x1394525407f8e1a 0x2ad403f8bba81a3 0x16408880070146) (w 0x27c09a8b8880ff 0x10d4218846b004e 0x18bc43f87490d4e 0xedc344868f116e)) (q (w 0x1104057871b0bda 0x13bc38887170e32 0xb14204870109e2 0x28c03f871f0e3a) (w 0x164150803d000e 0x3040868b9a804f 0xa8401e80070146 0x1f6a03fc02700b2)))))) (q (q (q (q (q (w 0x1b7a04fc8050882 0x3045cd818705ca 0x4d61d58500821b 0xf4003810d0145) (w 0x9c03f80590542 0x441898246804f 0x9c3894059862e 0x13c43a04007800e)) (q (w 0x2a641d640278f2e 0x9e003802680ff 0x1552086c5df0515 0x1c15941638a5e) (w 0x6f62598b04835b 0x26920eec1a717a1 0x13f423a84e51626 0x8142588c8f0756))) (q (q (w 0x1d6c3c68741076e 0x1e6a101c7910f1e 0x2ffa101c2030376 0x147428f879f103a) (w 0x1dcc32784770a12 0x9a4117822d0afa 0x18942ee866b040a 0x1c9c1db86a70c56)) (q (w 0x1e3c25d84890f16 0xfc07e422b8f22 0x904125811b022e 0xcac5ca8a5301a6) (w 0x1e6c23c8a99037a 0x80c3ce84090456 0x1d6c3c780ef0f1a 0x1dc351807900f6)))) (q (q (q (w 0x4440d687410e12 0x1ee01380070f26 0x342069c1710dd1 0x44620f8b1312ae) (w 0x6f614b84b10ab2 0x1ec003878d035a 0x24542b94203804e 0x207426a83691136)) (q (w 0x143a115ca630e82 0x22c433686a710b6 0x2d4c21a4241876e 0xedc38487730266) (w 0xa163c8879b0f1e 0xa1448a88e31135 0x11d41208633103a 0x10243a08a630456))) (q (q (w 0x1e443cd879d0f1e 0x137453c422b851e 0xa163b985730266 0x2cbc153c13d1135) (w 0x90431942cb922a 0xa140998475086a 0xedc38482cb0ee6 0xa3c25e87910f1e)) (q (w 0xc740b88bb70dd2 0x8ac3cf851f0882 0x12243c587270f36 0x102438487910976) (w 0x1ec01381ad0f1e 0x1c3c982030f3a 0x11e411d81a4800f 0x9c0d68007051e))))) (q (q (q (q (w 0x3284401400780f6 0x5ec34b4027900a 0xbc08a407b82e2 0x93412c8516835b) (w 0x8ae16983628407 0x15b2120c2e106c5 0x27da142c5331156 0x61434c42cb832a)) (q (w 0x5c44f0407b80f6 0xbae0ca822a830b 0x520b6c16d0de5 0xd361388a4d01e6) (w 0xdf627182510ad5 0x2ba21c1c195133d 0x1fe21c2c0a30776 0x964126838519e2))) (q (q (w 0xe0c66080a2871b 0x1ec1c64391800e 0x28c17080250b8e 0x1c1c8822505ee) (w 0x28c1c8822512e6 0xa6417f42f7800e 0x9c33e86f8871b 0x13bc3ed87190ed6)) (q (w 0xe3411285c700f6 0x156c17b80250146 0x6544b84027800e 0x9c389824105ef) (w 0x2002013c0070146 0x16b4116888d0bfe 0xb240b88185003e 0x1e0c40286f901de)))) (q (q (q (w 0x1cd43ed87190ed6 0x171c27787b50fe2 0x28c013891b004a 0x23ac23e4027800e) (w 0x15cc2e3853308c6 0x15ac1f7895710de 0x16427182e10ade 0xe0e11283828483)) (q (w 0x1c5c14f84b116b1 0xa7e38f8ae91576 0x56437b89470ed1 0xe140acccf10aae) (w 0xa7c1298259049a 0x28c27885c700f6 0x9c1208383004a 0x28c1c18973000e))) (q (q (w 0x171c0034385800e 0xeb4068847c871b 0x14ec297807f12ae 0x160c100407f82b2) (w 0x21442d685af111a 0x3bc2e789ad0266 0x1fc1dd89af0452 0x94165807b053e)) (q (w 0x164120838d09e2 0x1fe00380a3004e 0x1fa068c1710569 0x25c203fc0070532) (w 0xef416741598596 0x3bc3ea82ff19a6 0x13c43f282990eca 0xe1403f87130fda))))))) (q (q (q (q (q (q (w 0x9400380a30482 0xb5c4254027804e 0x184a03fc027000e 0x1c6403f86f902e2) (w 0x9c5068ca10f9a 0x1c05184ef09e2 0x464192804480ff 0x96c1bc88bf08c6)) (q (w 0x15ac14c82b90a7a 0x317c2718b5f06fa 0x283465082d705d6 0x80403f87e68403) (w 0x9c00380a309de 0x8ac020845880ff 0x9c175807f0146 0x1041154027800e))) (q (q (w 0xae446b813e8083 0x9041be891500ff 0x80614988d305c2 0x13bc10086130f99) (w 0x28c03d828509e2 0x234c1708ca10596 0x80600380270526 0xc02120c4f1107d)) (q (w 0xa4c38982e105ee 0x8043a58007004e 0x5a43a6807a8403 0xa7e16f89d284b7) (w 0x17ba15acae90e1d 0x1c1c16482b507a6 0xb2c34c825b0082 0x1b7c100871f0e1e)))) (q (q (q (w 0x1c0138293053e 0x1acc02c81bc84b7 0x13c427780770d62 0x8aa0dec2930596) (w 0x6920a6c1bd029a 0x1acc00f84790452 0x1a6c13c86a10d62 0x1a5c35c86a50d5e)) (q (w 0xf6427784f100ee 0x1041ec41a580f6 0xa4c165814d034a 0x9c2e3891d04b6) (w 0x562020c201000e 0x10401387130526 0x15b2003c0070146 0x5dc36340278096))) (q (q (w 0x62c35e404182fa 0xe9c4bd414d82fa 0x1e5c3cc8aab1572 0x1ba427884ef103a) (w 0x10406f840b0782 0x1c24363878f0f1a 0x5660fb80070f22 0x1bf20d2c0770d29)) (q (w 0x9c20dec7df0782 0x8dc15c88d718a2 0x5dc0b886ba8403 0x1af40c086de8457) (w 0x8940cb422b8456 0xa3412dc30105fe 0x9e60fb800705c2 0x180214ac2951929))))) (q (q (q (q (w 0xa7e2e7828501be 0x1b3c36b8b570db1 0x306c14f86bf0d92 0xa7e14281f7000e) (w 0xa1414f88df0f95 0x13bc27883010326 0xa1613c828d05c6 0x15bc057843b05f5)) (q (w 0x215c38087170e32 0xa14388870f0e16 0x7dc00382951836 0x9e417184ef09e2) (w 0x5a41468300815f 0x56413c82e3015e 0x566148884e815f 0xad213cc51d1595))) (q (q (w 0x106c405428587b2 0x1dc02642958dba 0x1f4c39687a10dde 0x1c15a87790d9a) (w 0x612026c91d03ee 0x1b3c3bd86f101be 0x1f1432485b30e22 0x1a5214fc1f7000e)) (q (w 0x297c0998077136e 0x270c3298528859f 0x37c2dd8c7b0852 0x1f043fb880b073e) (w 0x10f422089fd0dba 0x18fc238846d06ee 0x2044410859b1162 0xa1415a82cf0b5e)))) (q (q (q (w 0xa12175c1f7000e 0x7dc00382eb182e 0x1af42058aba850b 0x16cc22c82cf0e3e) (w 0xb3e0fb80070c92 0x293c609825100d1 0x8ec23c8a2080d3 0x28fc51142eb8c46)) (q (w 0xffc03442f788da 0x1a614282cf05ee 0x1a4142c5cf0e21 0xbfc18081690326) (w 0x1c146825b051a 0x102c3e9406983ee 0x64c100425b8dba 0x9c452680f68403))) (q (q (w 0x65c59782370276 0xc0410081f7000e 0x1b9a034c069051a 0x1341e08077033a) (w 0x306c0de846d053e 0x288406a8cf1056a 0x93412c891d04e2 0x1a40fb800705be)) (q (w 0x136146806905a6 0x1c02682df0455 0x1af2026c06903ee 0x1a52034c17b0312) (w 0x1a6034869902ee 0x158a0cec40b0da9 0x6f63e987d11896 0x4cc22089b3136d)))))) (q (q (q (q (q (w 0x1b1c3cf87910142 0x13438480410ee6 0x2860fb8007015e 0x1b1c050840b0f1d) (w 0x7dc00380af009a 0x16cc5518b2e8143 0x11b41e086490dd2 0x1e443c7840b01be)) (q (w 0x104363879f0c32 0x1c057804d0e12 0x1092026c0a103ee 0x64c56740a18a76) (w 0x806174804c815f 0x206214fc4e30ae5 0xb3e35382b59166 0xbde3c481330fc1))) (q (q (w 0x1dc35581330d41 0x7c37e42fb82ce 0x1ef439c87f51016 0x3cc4df437d8f0e) (w 0x1bf40b8837c870b 0x278440c86f0871b 0x1b1420587788723 0x1aec20586ee872f)) (q (w 0xe9625a84248743 0x316a1b9c25f06e5 0x121454943ad8166 0xed6242865a875f) (w 0x10a200fc171003d 0xd4c1aa43bb890e 0xd5605d8a1086a7 0x28521dec1710781)))) (q (q (q (w 0x1d243d043c1830e 0x2dba1e9c3090f72 0x255c55743d58252 0x239c33584c287af) (w 0x100e06f89e087b3 0x1e82209c3150a29 0x90c00a4429881a 0x1de4204877c8867)) (q (w 0x2ce05980f688a3 0x11de40284ed0ffd 0x1fea24ecbf70e31 0x244225ec80109da) (w 0x5b438944c39872 0x267a0b6c07b0d5a 0x139e05184c78442 0x153e3f684090fa5))) (q (q (w 0x1be22bccc9f0f05 0x1f6a2bec6f709da 0x1bca2c8c7d909da 0xdf43f545a182d6) (w 0x168e09182a886fb 0xa343a645b78592 0x170e22887868b7b 0x1c422e8c4430fbd)) (q (w 0x30aa2efccb71936 0x81c15b45e58162 0x180611b826f0bdf 0x16bc308c48d13c5) (w 0x226c143899c8c27 0x1040a687088c2f 0x2440ab808c8c33 0x187e22082488c37))))) (q (q (q (q (w 0xb46220887705a1 0xa9a310c4430c4d 0x1c240b886e90276 0x10ce21982b8854f) (w 0xaf2069c0d30e11 0x1b7a311c1d90486 0x34e069818702fa 0x191e3cb817d0e2d)) (q (w 0x4ec327c17d0c99 0x226a153c0d3054e 0x84c040464f8c9e 0x1e5c27687988103) (w 0x136c18980148ca3 0x1f2311c62303b2 0x20444ef88210be6 0x2064099807d8b5e))) (q (q (w 0x196e0cd815e8ca7 0x132a05dc0bb0b55 0x301438b44cb84a2 0x66e0cd8cb48b57) (w 0xa9a2a6c54d0c91 0xaa2153c0d3027a 0x17ec2f582f114e2 0x199e0f08bce8cbb)) (q (w 0x158233ac2131879 0xdcc0d146779256 0x2e5a1b9c2670347 0x9fc3ad467d83ae) (w 0x1a16099843484ff 0x922347c8190c62 0x32f43894695858a 0x1e62034c0690da2)))) (q (q (q (w 0x1e4234bc7e702fa 0x1c6234cc71102fa 0xb7c20b469b8d2e 0x1a862fe8b1a882f) (w 0x1ab6388816f0de1 0x1ba4363816b0e11 0x1abe0ba86ba82d7 0x1ace09482c9106d)) (q (w 0x205235cc1750f19 0x1182370ccd101ba 0x2392230c325064e 0x1a643ea46f78446) (w 0x1c0e112899e8d33 0x1aba2ffc88d0bfd 0x5bc38946af82de 0x34e06987930de6))) (q (q (w 0xd423a5c8af02cd 0xc945b0435189c6 0xb0c54189e08e9b 0x203e65b82a8900b) (w 0xbd240ec27d1045 0x2b3c03448318436 0x1af40bf86de906f 0x145a0b5c16b0d5e)) (q (w 0x49459f42af855e 0x1d4657b87508d5f 0x5241dc23f0571 0x2d0402f883d8276) (w 0x4ec316483f98de 0x212e57b8751108f 0x1d42153c2a701cd 0x211a3a8caf7107a))))))))) (q (q (q (q (q (q (q (q (w 0x75c00a413d827a 0x211e67b82f4907b 0x213e3f5817d0e39 0x21663b2817d0e09) (w 0xb5c42dc29911b9 0x21f6106800690ef 0x22965a0805f18dd 0x17b6154895b0bd9)) (q (w 0x177417a820b04cd 0xdf438e420b8bfa 0x8dc5e7827086fb 0x104e18b8412914f) (w 0x68e65381a30e09 0xff2359c4490d65 0x93451048a99166 0x222e4458a409157))) (q (q (w 0x22be0b388191971 0x1602459c06b02b9 0x30742ab48bb8506 0x307467848bf8522) (w 0x3c07b48d18522 0x29c49e48df8012 0x26449e40a7879e 0x2cf449048e187ba)) (q (w 0x40c04c816691c7 0x2034045409981ae 0x22e0aa8153022a 0x35e41084a90389) (w 0xe62023c35b008d 0x11042184153869e 0x71645b83f882ab 0xaf2475c6a70f21)))) (q (q (q (w 0x90c13882430162 0x147c45c89988487 0x239c21848ed98f6 0x23241fd44318c4a) (w 0x245628e8aa49207 0x1e4a48cc1b3094d 0x147c4cc404d809a 0x9a40ee83fc924b)) (q (w 0x2eb20eec5831162 0x1f92495c3b1076e 0xedc21c492d89da 0x24de129856c9263) (w 0x24ee29c86570aad 0xf249ec0c10e39 0x18c421c49419642 0x251e25886908c63))) (q (q (w 0x7ae0f981eb0555 0x1eda0f9c21b04fd 0x12dc281427f9086 0x252e29c8a309293) (w 0x47a4a8c3791269 0x13dc4a881bf041e 0x2c846008ab909c6 0x94c1258c0b096e)) (q (w 0x254629c85570522 0x138c27b820f1931 0x14e42ab8291037e 0x83464c49599816) (w 0x2564004895103c6 0x302c49d84e309ee 0xc4c1cc493b9296 0x9fa49dc93b0622))))) (q (q (q (q (w 0x138c32f427f89da 0x4c13fc7b304fe 0x195a4a8c00d0022 0x255c29b8557140e) (w 0x1f9427687e68a6f 0xe44457877a92b3 0x252c4a88536915f 0x210c5f945379276)) (q (w 0x5d4562493b89c6 0x2f3c2ab494b81ba 0x1b860ba86e092a3 0x2d72423c1d9108d) (w 0x1044547495b8766 0xd942e5819e92bb 0x10e40f4805706e2 0x18d415682a90d0a))) (q (q (w 0x143c338866f0b0e 0x5d44db40578266 0x16cc178881f033f 0x21a20f4c1750bfa) (w 0x180417f436584b2 0xb544f645cb85a6 0x230c44281bc8c03 0x11f40d984990aaa)) (q (w 0xd8452c46718f1e 0x19c426b84db09ba 0xaf43e9811d0892 0x2f3c4ee824d05b6) (w 0x233410981d9057e 0x11260ec82110542 0x115c1a4822f12fd 0x151c285850908aa)))) (q (q (q (w 0x312c22481bd0e9e 0x1f443d087c90f9e 0x232c2f989290fa6 0xbbc2fb88210bea) (w 0x1f1a0dec213057e 0x11265b2834988a6 0x7421a4c3490fa5 0xebc25581ab0076)) (q (w 0x52403381f5076a 0x112429283490aca 0x232c0de84790f96 0x17d42fc81830b4a) (w 0xb6c17786ef0fa6 0xadc08e82bf05b2 0x1cb425d81d9157e 0x1e3c10984750f42))) (q (q (w 0x1f4411186a90442 0xe6c23787c68077 0xfc04840678a06 0x21ec2458b108307) (w 0x6f60b487028357 0x6f43c781c10f8d 0x1f1c0bd870e837b 0x11b20dec1bd0d52)) (q (w 0x205417a41c18882 0x7d60ec852283a3 0x30aa177c22317dd 0xb643d182ef0916) (w 0x312c5e442ef804a 0x2dfc3e985190882 0x22c2b687d10f8a 0x24d412b824b053a)))))) (q (q (q (q (q (w 0x45408983ff04ee 0xbbc0d5800b007e 0x6f43d18af7019e 0x9416c818f0f8e) (w 0x94c620408b800e 0x84c10c81a8822b 0x86604586cc8353 0x7020b1c29b02c5)) (q (w 0x1c21242ef9416 0x115605c83c68693 0x80c15c851b14a6 0x9ec10c4457847e) (w 0x13dc25042198dde 0x110c3e3448b841e 0xe62033c1bd00ce 0x81c03384f510ca))) (q (q (w 0x1bbc3e2836b0916 0x2c007885f0356 0x19e27182db09d2 0x21ec11481d7056d) (w 0x122e0d381b510c6 0xce425184f7041d 0x122c10881d710f6 0x19e2a082db00ce)) (q (w 0x147429e83d70a8d 0x20843d182db0ad6 0x17ec43f80670bee 0x9f417a85f31146) (w 0x27742b54067837a 0x19c01243d785b6 0x7644b040678ec2 0x12ac03385228957)))) (q (q (q (w 0x2cfc3874067804a 0x305423686490b66 0x10ec0a886ef0f8e 0x24d412b811d130a) (w 0xb5c18182ff0d9a 0x19c3c7822110ee 0x19e0128761037a 0x146e43283950a05)) (q (w 0x2fca2fcc4f50731 0xe62338c4f505b6 0x19c428084e906d6 0x83c28d849f0966) (w 0x150448784ab0f46 0x19e0338213004a 0x148a0e5c1cb0b69 0x19e01284ab00ce))) (q (q (w 0xa741a783e90849 0x250429c85551462 0x328429184b1093e 0x9425580670fa2) (w 0x84c4a5870e80cf 0x69c14d8bc70f1e 0x12842aa829d0d9a 0x13fa1a7c7d10962)) (q (w 0x95c12c82510bde 0x1d843d18025069e 0x1f4425884a100ce 0x2f3c4ee8cf0869f) (w 0x943e8834f03b2 0x128627b820c869f 0x76426b84f912c9 0x217c24582108b6b))))) (q (q (q (q (w 0x228c4658561057e 0x230c17a85f30bea 0x6f410982210f1e 0x135c26e85410ec2) (w 0x140a245c02503b2 0x135c24584a10b6a 0x6aa245c02503b2 0x1bba0d5c2d915ee)) (q (w 0x2f8c224c1ab0892 0x6f4110878f1186 0x1f4c1068541004a 0x128c19c84488ac3) (w 0x17dc41085470952 0x81c3c788c305ea 0x6f401282130442 0x20944e444498a82))) (q (q (w 0x15040de878f1186 0xa640d1874a8b6b 0x16d416988dd04ee 0x69c3e2870f024a) (w 0x6f40d586ef041e 0x2fb425487d30ec2 0x11045e441ab804a 0x11240d58bc68bdf)) (q (w 0xd3c625848b0ac2 0x130a0d5c0670fa6 0x2e14110854103b2 0x7d4012434f804a) (w 0x15443e24449841a 0x1374245c8cb0f8e 0xbd40ec84d70bea 0x230c22482130a46)))) (q (q (q (w 0x6f42a0834f0f1e 0x6ac03387d3004a 0x2f3c4ee8c92869f 0x154629181d909ae) (w 0x7d410645618fa2 0xd3c0d580250ac2 0x1f442a88448869f 0x1f4c0d5834f0a3e)) (q (w 0x19e3e7802500ce 0x230c17a85890075 0x6f410982210f1e 0x83401284750ec2) (w 0x33c43e887cf1896 0x76423e8bcf13ba 0x6ae012806708fe 0x7640d584e307ad))) (q (q (w 0x19e012806708fe 0x2fcc1d4822706a1 0x84c25488268357 0x6ac1a7c50109fa) (w 0x1e8c29c87d11186 0xfbc28e878f037a 0xb6c271856b0ade 0x6ae23f8067004a)) (q (w 0x322c0a88007032d 0xc045fd8251044a 0xb5c5398ca50cae 0x19c01284e30356) (w 0xa045e441ab88fe 0x1f1c00386cd1836 0x1f1c67487d1037a 0x1d8452587d11896))))))) (q (q (q (q (q (q (w 0x6ac3e9847d00ce 0xbfc112845887af 0x19c3a384cf179e 0x1b32224c02508fe) (w 0x114c37785c71a02 0x15462a081bd0f8e 0x1b3414c82cb08b1 0x312c3e3855108e6)) (q (w 0xb2e1cd87d3037a 0x32241c7853b0691 0x1f4425883530536 0x1d8422483d70596) (w 0x6ac23e80670e8e 0x19da165c02505a6 0x1f4c0de827d1896 0x20bc0038c148693))) (q (q (w 0x9f403381bd0f8e 0x312c165878f0ec2 0x2f3a1ebc39b0356 0x12c45fe84ff099e) (w 0x9423f847d0f46 0xb2c03382270356 0x140c30e85f68893 0x230c62583d712be)) (q (w 0x1aa411384490fa2 0x19c3a38761037a 0x1126165878f0356 0x11ce2a3848b0cf5) (w 0x30542a4448b8952 0x84c17a85f71042 0x1bbc045848b0a06 0xd3c26e8349059a)))) (q (q (q (w 0x1f444618c4b07ae 0x6ac3e98761037a 0xd2622482cb0f1e 0x17cc49489330a15) (w 0xbd4166821887af 0x8663b081bd05e6 0xf5c28e8bcf19e1 0xeac52584cf0432)) (q (w 0x9423f84750f9e 0xb2c3c781ab0fa6 0xd2425881150892 0x1e3c1a481a908fa) (w 0x1d1c23e84890596 0x13d458241a980ce 0x1d1c27887cb0352 0x1f341c984d500ce))) (q (q (w 0x6a4033874709de 0x2fec6038bce8357 0x6a40338b048433 0x19c3a384f10f96) (w 0x14745ff8c4a8353 0x1a1a165c1bd069e 0x11ca1a4c74709c6 0xd241ebc7d31896)) (q (w 0x1e3c46182cb09ba 0x12a40d58067004a 0xb2e0d484b10fa2 0x12c43e884a907ad) (w 0x9dc0d5850109ba 0x940d482d305fe 0x6a427182188353 0x6ac03380250a02))))) (q (q (q (q (w 0x89422c87468353 0x32a403382cb0352 0x12b2033c0670e8e 0x195c5e7893509c6) (w 0x146407d8bd28353 0xb5c11f8533130a 0x8fc5e985188357 0x14cc2b6821981f6)) (q (w 0x9416d802500ce 0xd261f184548597 0x13bc3e58a330f99 0x93428b43d789e2) (w 0x1f3427887cb08f2 0x92224c06709de 0x12fc21b445585a6 0x1c3c09284598aca))) (q (q (w 0x18bc46587c5123a 0x1bbc3e985f30bea 0x8342f882ae88e7 0x9dc461821319e2) (w 0xb6423982f105e6 0xb2c03381bd0976 0x9422480a3057e 0x1f1a157c4550f1e)) (q (w 0x230c2ab83ff1772 0x122e16587d3037a 0x14641d884390f89 0x2afc08e836100ce) (w 0x236c2f9862f004a 0x84c27b824d05e6 0x1e3c15f81bd041a 0xabc3e681d908aa)))) (q (q (q (w 0x96401284490146 0x208460d854a855f 0x24d408e81670b5e 0x9dc38782990346) (w 0x12a401281bd05fe 0x19a224c7d1055e 0x257c35443d787ae 0x1a0c37785fd0116)) (q (w 0x1d840de85470b6a 0x1e3c25482cb0fa6 0x11560ff88308117 0x99c02780210149) (w 0x2044451816704ca 0x1e8465384550be6 0x14141508761037a 0x230c3c7802500ce))) (q (q (w 0x8fc1eb44558e1e 0x19c22a808b0a3a 0x22e46187d1004a 0x7642618b8d08ad) (w 0x112404580a3041a 0x22e01282cb00ce 0xf5e04584f111e9 0x28c4b285f11059)) (q (w 0x19c04584b107ae 0x7642f8408b804a 0x8fc41683d7856e 0x19c25888f50bd2) (w 0x115a224c2af004a 0x13c43e5845588f2 0x19c0fb823f023e 0x10d208fc2af004a)))))) (q (q (q (q (q (w 0xec43e387c50882 0x17cc28e862f0a32 0x1e3c46182f5069e 0x20ec110823f023a) (w 0x11243e8811f0146 0x22c10984f709f6 0x1f4c03381bd055e 0x11ca045c0250596)) (q (w 0xce442586ef059a 0x6f43d188c305ea 0x11e43e6878f004a 0x47e16587d300ce) (w 0x14bc5a180fb16fd 0x81c252811f16ea 0x884109808b056e 0x940338457047e))) (q (q (w 0xb6423982f2823f 0x11e43e6811f057e 0xb2c03381bd08ae 0x8843c780250426) (w 0x80c08a803a823f 0x1f3411f808b0ec2 0x21fc245806708e6 0x84c15f82f30bf6)) (q (w 0x9640de82cb0f1e 0x94c01282d90dde 0x7d415b403b8442 0x19c11f811f0076) (w 0x1f3404e803b804a 0x1f2c23c8b04813b 0x27401d808b00ce 0xee01d874709e2)))) (q (q (q (w 0x1f2c5828479178d 0x22c01d81f709e2 0x27d2033c0670596 0x1d1c01d82cb0116) (w 0xd02012c02500ce 0x3bc5da8c870a86 0x19b445886370bba 0x1e4201dc3b70c66)) (q (w 0x101c305406790aa 0x19e44ed408b8802 0x13b43b5409d8be6 0x11c446486a6823f) (w 0x2aac3b841f58816 0x640f6893e855f 0x41417a80990392 0x7b64ea83f68393))) (q (q (w 0xb2e1ce839f119d 0x28b20e4c1c905e1 0x1ab43c84435876e 0x1d241db84308893) (w 0xfec4dc87108863 0x9f43b944738e92 0x1124033448b8f0e 0x1043c940678ef6)) (q (w 0x11264f586ae8083 0x172a256c88f0b6d 0x22b4643450b851a 0x14da29dc3fb0a2f) (w 0x2c4c1c7454396ee 0x9ec13e86d9100e 0x1f3a2a3c7bb04ee 0xda4433455181de))))) (q (q (q (q (w 0x11f44b084bc8ac3 0x16d64ee856c8b13 0x263a19ec0f50679 0xd6e089811706b6) (w 0xe622dbc8b71511 0x65404944d189a2 0x1060ba80408127 0x172e30c86d10e26)) (q (w 0x59c2f4c8330381 0x1e3a2fac70f0fa6 0x18763cd861991d6 0x1c4a336c25b0fd9) (w 0x29ec3e346719446 0x1fac3ea891d121a 0x76426b46778fd2 0x2274100890a8cf7))) (q (q (w 0x293413888d7075a 0xa3428582d3046e 0xa3417088dc8a17 0x1c7437687de8d0f) (w 0x1aa623686490b66 0x1aa2356c1670e39 0x64436d87d11836 0x1f7c22085bd02d2)) (q (w 0x1a1c405850b0f0e 0xe741d986148b7b 0x1a3c1de84ed0686 0x3543fe85d91382) (w 0x9c463f80490fa2 0x65c1148293069a 0x11043df87f5071a 0x1f7c2de86fd0252)))) (q (q (q (w 0x142c3c386871016 0xd3638e86b702d2 0x2a41e885070a4d 0xb2422083d515ce) (w 0x6541be8c1b0153 0x1bf412f8169069a 0x1a1c40587df0b7a 0x1b6a1a6c50b0f0e)) (q (w 0x9c40a382930202 0x1a3c31b80d50b52 0x1f42080c129082a 0xa4c18083650a26) (w 0x8a40808c1b0762 0xb24220871d06fa 0x142c3c386fd1016 0x2ee405488388203))) (q (q (w 0x202c164825f0202 0x142c3c386fd0252 0x2a40b8871c8153 0x1f7c2de86fd069a) (w 0x5a427340a98d0e 0xdbc1e686148203 0x1a3c1de84ed0686 0x3543e585d91382)) (q (w 0x7c114827118fe 0x1e8439686ef0092 0xa3443d870f0f92 0x1a3437d401f996e) (w 0x29aa024c2290476 0x59c36f871b0592 0x161c024827101aa 0x192432083b70b66)))))))) (q (q (q (q (q (q (w 0x7c204846d13d2 0x255200fccb7051a 0x35440480498476 0x1f4c4f483bd076e) (w 0x7c2a7871f0dfe 0x171c4268385196e 0x7e14686870152 0x19242d986ed0e3d)) (q (w 0x1b7414a87d308da 0x51e20c82708253 0x16cc146881901aa 0x1c3c149c46d0c92) (w 0xd3600f80a9182a 0x2a041d883650e35 0x32dc36f89e9017e 0x18fc31786490b0e))) (q (q (w 0x2fe23686411196 0x2fc1bec2df11b9 0x4a41a684090526 0x2a4080828d003e) (w 0xbfa00fc0a30d0e 0x110448e82df11e6 0x28c343828d003e 0x28c146837c803f)) (q (w 0x9c406a88ae817f 0x4a6146850b0476 0x4a43c283b70ef1 0x16cc05f86e71552) (w 0x11b431f862f0c92 0x40400f87890882 0x1c1c28580a30d0e 0x7c2e1850b003e)))) (q (q (q (w 0x42c62a401f8a16 0x293c27382210a02 0x20643ea40bf83ee 0x4a64b182ac8203) (w 0x1fb4379892b1551 0x237460c82df04b2 0x1f543e382210832 0x4042d688e7051a)) (q (w 0x1df40b4871301aa 0xa3426381470a16 0x51e14681468203 0xa4e1db84410d1d) (w 0x1bc21a6c4091771 0xe44408863f1772 0x1f143f084090e22 0x2a400f81690ef6))) (q (q (w 0xb7c08081f70a16 0x3541108c1905fe 0x23200fc28d028e 0xca403880bf09ea) (w 0x11c212819711be 0x45452784b70216 0xb7c63c8147003e 0xa3411082ff04b2)) (q (w 0x203a00fc1f709ce 0x1c4c3ea8403111e 0x1df436887c70de6 0x23610080a2808f) (w 0x28c100801f1235 0x7c04640a9803e 0x9bc24c8720811b 0x14cc128853d08fa))))) (q (q (q (q (w 0xb84650829f0186 0x142c00f8059051a 0x15cc27b8c3680b3 0x33c42aa847d1156) (w 0x30da05fc28d05d6 0x40600f80a31992 0x1b4408082df0ced 0xac05f8713000e)) (q (w 0x164285801f011a 0x28cc51040598152 0x23401580590476 0x7e054828d003e) (w 0x5a402cc70300d1 0x2a61488cf4811b 0x102c05fc0e307f5 0x42e14d82fe8203))) (q (q (w 0x26820a3c4ad13c1 0x26ea100c0330062 0xa3600a862d062a 0x7142f9429f875a) (w 0xbae1d886f4838b 0xe12020c0ff0081 0x3413f437d851e 0xa7e452829e84ff)) (q (w 0x29a0e5c4830395 0x4413f40a7861a 0xe16513802484ff 0x13fa1c6c04f0271) (w 0x2a441fc43918962 0xf462048bc8879b 0x1c4a201c96b0e09 0x26120a2c709028a)))) (q (q (q (w 0xb844c044158a3a 0xe464a38390895b 0x1b4210bc2170b71 0x5aa273c22b0b42) (w 0x1dc20b5c16902be 0x1fb440586dd1286 0x144e16e87508a17 0x1e72293c0dd0e95)) (q (w 0x100c38e4573909e 0x122e24587588807 0x1b822d0c27d1631 0x133c10645a9858a) (w 0x16a43c945b98a02 0x16f607d807e8b53 0x16f233bc23f05a6 0x16f611f825704a6))) (q (q (w 0x240437382cd0f11 0x1aa604e86dc8d0f 0x1abe03485c702d9 0x183a376c2c51361) (w 0x103c30a85bb0002 0x22c421c86a707fa 0x16bc222844711ce 0x4cc40c868f0b5a)) (q (w 0x123424a894c8003 0x11044b4879e888b 0x213400a45bb8876 0x1c5a307c28f06fa) (w 0x265230ac76901de 0x921f4c3e9101a 0x2eca01ec03d003e 0x7c42bd46f58a5e)))))) (q (q (q (q (w 0xbcc17881c70aca 0x1af4143871c8af7 0x1c8611d86d88e07 0x52a1a1c3431541) (w 0x16542c080c503de 0x172a062c31f0c16 0xb54115414b8606 0x52a0f7c7130b96)) (q (w 0x52e11181ef02d2 0xc0a0f7c22312c9 0x5a4069821f05a6 0x221c5f685aa8e5b) (w 0xd6a3a3c2230e1a 0x57c036823d18ee 0x1d1c0ad82b9126a 0x1c340b480cf0446))) (q (q (w 0xb6457b81ef0296 0xedc3d7406d8e5a 0x57e13e834e8297 0x1b9a0f7c3ad00fd) (w 0x326c3bd8125196e 0x1cb653e8166869f 0x25e23a3c4110139 0x16b44468c870c8a)) (q (w 0xd02322c5af0b06 0x19ac446897912ce 0x1b3c13d87908ec3 0x1f261bc8af08ef3) (w 0x1af2407c0ef0edd 0x24da40ac71d0822 0x23a4520481f84ae 0x2f82412c3b70d4e)))) (q (q (q (w 0x2d8c1fc48278536 0x273241cc8b71146 0x25221c4cbfd0712 0x2352425c32b12ae) (w 0x14c2075c0eb04a6 0x8c4389453188ba 0x2e8c3b9484f8eca 0x16cc2ee881904ce)) (q (w 0x218e598879e90ab 0x11c40e0854b0736 0x106c42a86490d06 0x37402081f30f3a) (w 0x21563c886c70eb6 0x218a432c86f0f3d 0x1a0c4a1854b0a3e 0x2382431c39b0836))) (q (q (w 0x8403c8867868e 0x59c082810304ce 0x218c2d9859f0bba 0x1e54238846d06ee) (w 0x10420d87270f16 0x814133404181ba 0x28c02086490bba 0x1e7436380dd10aa)) (w 0x20c1f30eb6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93546610514274449974783049684796350332761666855575574),(3,1425561),(15,1581239),(18,1491030),(19,9335174031757284933784),(21,16443097184),(29,859166961513258265664530341919),(30,1523798),(32,5030619471559233034823523358998559),(35,56220806680831177949331488),(36,133602944950422),(37,1121530462466408600),(38,105565397712943),(40,139103993200816),(41,139103993299061),(43,2332739577330310856679650824142879),(44,106113610743841),(45,1425511),(50,8670879537985821442187),(51,11806781000567619272760),(52,10201727009),(54,842269347316768798),(57,309519770017737215563647942678),(61,85771571437601),(62,47688508760532865180161532891729436694),(63,846779546229506194),(64,13024189478963041935386),(65,710652844971044110869247524896),(69,123314123386405015691821122),(70,12953255969),(73,62871263855890825760309384),(76,708186330525489717430808944659),(78,124527033810825405953998873),(79,1135035756072149085),(80,1121531011953918104),(81,1425454),(82,34456821090471478885957638),(83,2028471242300489109506482273075206),(84,136905507004599),(87,106115489833105),(89,98416492470406),(93,116010826260627),(95,12617969311017995788313),(96,16980582430),(97,139104597401788),(98,1740989771712052234733328252064277186831264102143792185362),(101,14564114486),(104,29319808829440772280672285),(105,12886179873),(107,127248039242166956353658935),(109,1338782645162543749576811622776838),(114,12483518599),(115,842259452384034912),(117,1139547611231650008),(118,15435423774),(124,12215058583),(125,1099011912359174291),(128,12618009843414642122777),(133,136902151209136),(134,297135834935421602510680637464),(135,9150404801458388541468),(136,9187537021627945992345),(138,16712007869),(143,128655075106870),(144,123615100178952994481725446),(147,16712040649),(148,11585343499487813189658),(154,15839133841),(155,9335151513212546416811),(156,1825580289944514897476308764278790),(158,1022419930287661190),(162,475405548486222123813044486174),(163,37781108803955435071840278),(165,36574286205931623916429337),(166,83569393803297),(169,119310971912393),(170,12765709902292852555850),(172,139104932790455),(175,71334297747797115429904416),(176,824242854582894622),(177,136905507012801),(178,136905506881689),(181,66498004475290311619412001),(182,10470162465),(193,7674638256168789745799),(194,10551974491763392094230),(198,9664208929),(205,544755279586764154399802687632),(206,8486186877131357364311),(207,10551929459065653248025),(209,12215058455),(210,684626311351885848),(212,139100771786926),(213,139104529948859),(214,65288156192370657376403591),(215,9298194897145512566875),(221,9187573052624927637678),(222,704545),(224,12987070831177367224352),(226,1445703864736694294),(228,239478555724302879372056982676053456799775627191435274),(229,3874275662226704924706),(230,1116971880478531615),(232,19647110820264355939172374),(234,1621353597059530792),(238,1042415336882693115867868577814),(239,1062963874155053200),(244,1072112597870639041122626953241),(245,1414190210337841178),(246,465522895143708307142464802077541291606022),(247,846779546229506199),(249,1116998272919207993),(250,284755528844462396549617623062),(253,401447),(256,1094484123408851079),(257,16309305533),(261,1072108970797933207916078432278),(267,121198503057942233643057186),(268,1099011914573775035),(269,1116992773347090489),(270,128655745876015),(277,85772108308513),(280,26296202859679909463449626),(281,1378164161762451474),(282,1378164162030886930),(288,15436218415),(289,842274297670353043),(291,8670987639222433071242),(292,4464548965583463874585),(301,1134990677303369817),(304,576916632556178036795283791910),(316,13651694059681800183858),(319,139103657549970),(322,9664413743),(326,8965959893568273334406),(329,2535585955985303265378411156332566),(330,9298275989428407902297),(335,8965964399369407094918),(338,127008761110663),(339,7084391983756851855393),(343,1058466870925951030),(344,9187451438390478127288),(345,128655746777152),(346,12654876294568583880726),(357,117269494288329120636485649),(359,284753715345052498618726211606),(360,37783211944481459865616416),(373,15237960912789815353375),(374,117570471193471488694116358),(375,309520072655047512639608127520),(379,1135009369000501275),(381,86445058939785592957034518),(398,156547503123621811077211596800598703620128),(399,14794739153262386675778),(400,309521583664748077786442694688),(409,1468229558448218118),(411,114362766925959),(413,8486439133692984574086),(414,824242854582894678),(416,111829918476942290041921591),(417,25942769225122153660669548427196984680334556897306),(420,14832787611),(422,106390084357094681826557981),(423,102265050619931),(424,139103993143472),(425,16711819465),(426,1035943925121343635),(427,864788446979563676),(429,547231159739103878495264227476),(431,127008090169480),(433,106115489857689),(434,16309174461),(437,128656552321162),(438,138553901154351),(441,11437801064398745690150),(444,10470252679),(445,3732416480631746550397719739105311),(446,12282175635),(447,11806461178467179749408),(448,134703195054263),(449,12953264273),(450,10552357295532762456090),(452,136904701485232),(453,1441187618644942880),(454,222849156487367541195838472198),(455,136904701575352),(456,1135044010798678192),(459,837753100084912186),(464,702645111263797276),(466,9187528014428691398808),(468,116562259886225),(470,103366643605651),(471,32947139672586426409041964),(474,4021867631413578498082),(477,62476231120297846563851675032787419202),(478,3579078226246335963158),(479,136905506881729),(480,4612122915974116999197),(482,16242082003),(483,14228807826),(484,16242073746),(486,42041297796418856933272514776873041942),(488,36574286124867380379582496),(489,1540364119575298115),(490,29319808829438023770046493),(491,8486524694388450672815),(492,1032479775976032704315389599826),(500,1044956624149086402),(504,106115489800225),(506,1089950282311655455),(513,1116998272918429726),(518,188022327369750),(521,16376553667),(522,1139531664957333621),(523,136902150979741),(524,12953477295),(526,15237573608169932406810),(531,16644776088),(532,22951780374),(533,11745411217),(536,34760011924706101771714630),(537,58639839069354975732777094),(538,86744892187379471762055193),(546,4464575984432851640345),(548,37782289539703984942719001),(550,123314123386407213708361757),(552,102262702284858),(554,133606435250363),(555,16309305531),(556,940939006552453628518105317402),(560,16913244361),(562,139104932790425),(563,1094477526070411414),(565,12987070831177367224400),(569,12618392664777339625542),(571,138554170458236),(573,9335007374382219100317),(574,16242229475),(575,16242262243),(576,139104932823197),(579,206716307021912),(581,9150449853955188408377),(585,15975272211238770434074),(587,240186664156269352916145717279),(589,128106460790951),(590,128655142739998),(592,130307765690538),(597,1139539913509134511),(598,139104530170049),(599,1675407238955417684),(606,133056612319346),(608,133605830836370),(609,1135043461244567728),(611,12953444512),(613,16980345011),(616,1067482318263337131),(624,1544764912113598486),(627,85772107784223),(633,213862125977646),(639,9298280537013198717104),(645,113648325319781065383968884),(646,6752197464743610499168),(648,127558852468871),(649,76473524082046261934661766),(651,12654984380961251581974),(653,136352797950119),(656,13872496542212319518776),(657,15705358422),(659,16926990787607296603275289),(660,1621353595046060072),(664,1139544310683238557),(667,16980582616),(669,284752808613717738307371589654),(673,1139547610694648002),(675,73148535401244119391477815),(678,1589867979603378208),(679,138546787590233),(680,1089933785677684759),(686,71334113280340985171607584),(688,129207784300683),(691,1585388571379564576),(697,136352327729185),(698,14351864145614343323654),(699,12550873115),(700,128658297012282),(701,64475265903537215234865257122017591328),(702,128658296766492),(703,15089733908562725388294),(704,1842027226129039394),(705,3449143),(706,3514655),(707,3547451),(708,1139543762068127858),(709,123315045737123898500644930),(710,15532721526545035624504),(711,139104530170013),(712,15705358426),(715,3350805),(717,3449113),(718,3514649),(719,3547417),(720,96718677800160054364004384),(721,11584825526706189361181),(722,3416349),(723,842273746169413718),(724,475406757559489587491872391193),(725,15705358366),(728,29319845736440270149992480),(729,3547423),(730,1139531664621789354),(731,15237447501882203758617),(732,1058470720961904815),(733,73753145830951484157288512),(734,133603213648028),(735,102816082608267),(736,14352026281799475060742),(737,136351924822074),(738,222108463185966),(739,12953297049),(740,27506309415048039130251290),(741,12886147105),(742,3186995),(743,79170877382687),(744,1116958684795871261),(745,1425515),(746,71331087865690260811218976),(748,29319845686869884500394006),(750,3547447),(751,10469466139),(753,3383611),(754,58639839069350577485013126),(756,10588994101595125514272),(758,309521584070553912365539541018),(759,309521584107469935555471933472),(760,15705358563),(762,623951099608661098770139922454),(764,130307765911750),(766,3547457),(767,1032515439619671655611281924127),(768,869297544165040273),(769,3187015),(770,14647165200672710262850),(771,1139547061072363626),(772,14942313105852063088706),(773,15052993570294320398402),(774,3318087),(775,873798944769122442),(776,15532703502249109282872),(777,10588976090494949449784),(778,1035927976699158551),(779,58034047809302028981575737),(780,12618437700773613142038),(781,7674696811760307019912),(782,12618662923086179336214),(783,37783396411922195417628697),(784,284755528844466903997535723542),(785,581900129672843494267743715462),(787,284755528881373903497283764246),(788,3514711),(790,124804368777350),(791,3383643),(792,1292583126337929242),(794,3514715),(797,828762947891437703),(798,9187518994583374905488),(802,710635919714376543991970873366),(803,1035933474257379361),(805,14564352155),(806,80273610948638),(807,7084207325725359611937),(808,128658297061440),(809,20106541055310092706014396098122293270),(811,16980476089),(812,34760011924706101771681818),(813,544751652661591744684886229136),(814,1059731987518848873676346228762),(815,1053968766440915078),(816,1089951383434608754),(817,702641815480746012),(818,1116972981198831736),(819,1053945129558458506),(820,1135043453391888414),(821,3416435),(822,138548666663001),(824,16912195614),(826,11744452647),(827,1099011912694718620),(829,1062978719843836079),(830,8486344547104015343750),(831,3579060201952221806617),(834,12765561280206010277919),(835,1135009371148263485),(837,136905506832567),(838,11585118278274758623261),(839,27808651527885493341773846),(840,15571148995),(841,127008761045127),(842,37783396411922745173434393),(843,1053947873034772511),(844,12885639201),(845,128655746220065),(846,102814874550323),(848,15975443353523980730400),(851,12618090910408166268950),(852,8356976741354039034996821630394400),(854,10552654568842296770582),(855,12953190433),(857,4612095886679368613917),(860,878307482668359705),(864,136904701657289),(880,2398346975798534291481),(881,15237947464663163396118),(886,37782916774043986778521632),(890,16712098018),(891,127005875363985),(897,1116976274834137118),(912,824257148300967960),(917,11806208973589243494429),(918,27808651527870649867649046),(926,1094478076094660755),(927,1139545409590984898),(930,12987052816778924843040),(931,124527033810824856198184985),(932,12618090910408166268998),(933,16926990787607296603275286),(934,14832705692),(935,309521584070535900715876286496),(936,73449401725068867697614982),(938,27808651550416138681237526),(939,1139541007517171728),(944,8458391268877788209022059355234330),(956,864774697379110967),(983,4464634531228745654297),(996,102815746982023),(1020,15705358383),(1026,19647221536757595215470614),(1030,121510599205058),(1031,9150404781668655423511),(1032,3383583),(1033,2629919),(1034,1116976276444995614),(1035,1116998272918749241),(1036,10551947470165694996502),(1037,86447346525242053827764246),(1038,71334297747781722267115552),(1039,16980345017),(1040,3449209),(1041,71334297747781722267123744),(1042,284754017687192385712879280150),(1043,136902151200928),(1044,837722313356206107),(1045,1094503917638443206),(1046,136905506963643),(1047,36574286124865180886564896),(1048,96723215973969593341706272),(1049,2892063),(1050,3088695),(1051,869298092914180129),(1052,1022573837773095336522956595222),(1053,133603280773274),(1054,7158178969948368552070),(1055,73449401725068868234485894),(1056,9187451429043555246234),(1057,15839617219),(1058,100617260548153),(1059,96722736381154319414001696),(1060,129205167055014),(1061,1121512869139595440),(1062,828762948495417479),(1063,55009666959171736945557530),(1064,86441553801713007995387935),(1065,708131022280062442320593084447),(1067,139104126099486),(1068,100059920646177),(1069,106115489980569),(1070,100067236249654),(1071,103366643761299),(1072,6368958896100940945218756199923752),(1074,8671014664119134421056),(1075,136128400686889749762659555718424179056646),(1077,37781330205425513064038426),(1078,102816619372694),(1079,139103993397456),(1080,1044962122311065775),(1081,75263971064079190686351406),(1082,139103993348298),(1084,1139513522008596634),(1085,80273610948694),(1086,11812552857),(1087,3514721),(1088,2892097),(1089,309514329630138468605683433504),(1091,873801142584434822),(1092,544755278406032920444406988938),(1093,11621863147636018077725),(1094,3416379),(1095,2580767),(1096,80273610948698),(1097,707150362641645626),(1098,37783211917454912755327005),(1099,12685074598),(1100,1134987379708313724),(1101,864771402066083904),(1102,80273610948704),(1103,837749804301860922),(1104,29319845722916825407553568),(1105,3383607),(1107,102816619511958),(1108,1292580927314640918),(1111,10552375365456609140758),(1112,3449175),(1113,66496823744058005491163275),(1114,26599578080260235488083990),(1115,3383639),(1116,3088727),(1117,123616354697175889837572121),(1118,1292563332980850710),(1119,136903694672038),(1120,819735405792378934),(1122,1040432131183337622),(1123,136351656386614),(1124,2892119),(1125,3416445),(1127,14315123807345938333762),(1128,136904701304998),(1129,1139516820946133145),(1130,1139547611231617208),(1131,103366643826827),(1132,6899852479376994861102),(1134,106115490054319),(1135,10201784459),(1136,16617236399593237087901235419493253126),(1137,240186966941167111731060932625),(1138,127005875372207),(1139,3416411),(1140,2842967),(1142,309521584070549423609117614102),(1143,1135044010932404326),(1144,12765664863547799822362),(1147,126457260597382),(1148,1044962120432017583),(1149,127005875364010),(1150,1035891143059628115),(1151,1089997560506671187),(1153,1589819052812451862),(1154,8929061886975671803965),(1155,6457108103609828458526),(1156,15503745190),(1158,85768349671451),(1159,102816149790859),(1160,136355281420464),(1161,103366643867818),(1162,1094477526070108243),(1163,9187523495984113320089),(1164,1040455772025577647),(1165,15704899680),(1166,16912711773),(1167,299610809352780439751368302624),(1168,11806208971939372072977),(1169,11745411121),(1170,113643639274792352479641625),(1171,1139544312159985847),(1172,3383667),(1173,9002812801486598889555),(1174,15435915360),(1175,7969817686545802666120),(1176,12765664862997775466522),(1178,12550873242),(1180,129757875871889),(1181,1139539912368390332),(1182,16979525662),(1185,13872496542762679066649),(1186,309514329630138465305336471574),(1187,16711999683),(1189,2398324453952576544793),(1190,4464580488031405129753),(1191,1053944579131490442),(1192,1121530462130888874),(1193,139104932823228),(1194,100617260572822),(1195,14228791490),(1196,15705358432),(1197,846849518089044367295929557064),(1198,12618117929806504124441),(1202,129205167063215),(1204,139104597401820),(1206,1116999922856960055),(1207,106115422945455),(1211,16980476124),(1212,11585073225236054728730),(1213,129757875929289),(1214,1135043453593067613),(1217,1693481561116835896),(1219,1396207697464320022),(1221,15503999177),(1222,7084252354570109820987),(1224,1117022465396703432),(1225,139104530301116),(1227,16712007896),(1228,13872496542762007986201),(1229,129204361674891),(1230,684627416971264024),(1231,12953452704),(1232,1094477526070509718),(1233,1094477526070542490),(1235,8357145076113027251948350610014240),(1236,134156727894237),(1239,819750799357165599),(1243,10551929440923711389721),(1244,100061598179351),(1245,1094498968359362743),(1248,27808651491856696322809878),(1250,1099011915513651410),(1251,1292566082363932698),(1252,11806479192865420607517),(1254,136904701509808),(1255,1544788004408262688),(1256,29319698144468883111936022),(1259,13960085609),(1261,931027631282565655659077173273),(1262,16443203754),(1263,29319698112917294823981078),(1264,10551803340134145040406),(1266,12765709902292852490266),(1267,1562802403186245664),(1268,29319845736440270149648410),(1271,9335174018565091754189),(1273,1990851),(1277,1396214294534086678),(1279,16926990841650492131721238),(1281,1121530463943147736),(1282,26599578080272879938953242),(1287,869297544366366874),(1289,106114684551321),(1291,1121530462130856089),(1292,86441553801710807428620317),(1293,37782916796570231252451357),(1295,109413756493959),(1297,138544975421470),(1298,1562802403186180128),(1299,10551929453568162258970),(1300,134702725046426),(1301,307044495029306091031447011394),(1304,136905574113496),(1309,12765561280205473407007),(1310,1099011913835569335),(1313,116009685147786),(1314,133606435250386),(1315,57128644878783260614418486),(1316,11437373169657520209951),(1317,136905037242576),(1318,101167352135815),(1320,309514329630174497402702397472),(1322,571996609764109550677930729494),(1328,134156727894228),(1331,1058470171474723010),(1332,1441249191900184608),(1338,1950094376806318112),(1341,299616249518986732073845473305),(1345,1292568831210225696),(1347,1139544860908806301),(1348,12618009843415447429145),(1349,1062978718233125003),(1350,13318999627365622546498),(1352,849303339624973870246088081440),(1355,13651113095330674655303),(1356,15772434637),(1357,7626953570371634206016490371997718),(1358,10551929440373620023313),(1359,86748101947868244244430873),(1361,1288114707726852118),(1363,136903694680181),(1364,12765709898993713274909),(1365,16980467932),(1366,35063091961364546388115530),(1368,8523418194081480040614),(1371,4612122915974116933661),(1372,1139532215182966941),(1375,1058448728716075162),(1376,11806461196059701379097),(1382,1558361479949549659),(1384,1139516819335520401),(1386,1094503917571096746),(1389,873796744135131270),(1391,842273747042017419),(1392,1139547610694869200),(1393,2515266406971510306941989988876316),(1395,37783211944482009621430304),(1400,12550750362),(1403,846779546028187787),(1404,1058449279075721355),(1405,100617059221639),(1406,1135035764461666505),(1408,1094477526137757862),(1409,123615100291544634567647238),(1411,139104597278925),(1412,12282282134),(1414,37782289463144991374442527),(1416,103366643630227),(1417,1121515617918664857),(1418,16711876809),(1420,11806479192865622130720),(1421,11806479192865622065184),(1422,139104932921527),(1423,139104597278907),(1424,139104932823227),(1425,3579060207452397232153),(1426,62871522110307307938218118),(1427,842273746773524627),(1428,136905506881719),(1429,136903694917815),(1432,139103993200745),(1433,122407096840658888262115334),(1435,616563959642325039907743424544),(1436,9298212982471246872743),(1437,62679277158430),(1439,10551785325185745502233),(1440,1094478076094898330),(1441,136905506832571),(1442,129757204816048),(1444,14905419607257471377442),(1445,136355146301543),(1447,130306088214726),(1448,13960265803),(1449,16980467805),(1450,1058473471016304838),(1453,16443203738),(1459,106113610784913),(1461,15975290227836303171606),(1462,517249969341432039186687935647780430217282),(1464,102816082509963),(1465,8633913996643820191879),(1466,136905507004632),(1467,1139539912905294018),(1469,133605831155925),(1470,1040432681274695830),(1471,14564352146),(1475,16711999704),(1477,129206576586950),(1478,1049465722005487791),(1479,11745443985),(1480,1058449279075868826),(1481,1058460824954691759),(1484,8523413684433464967302),(1486,127008157278374),(1493,96718677547955175890878481),(1495,136904701657254),(1498,12617969311018801094687),(1499,12886081569),(1502,8929021365024385925136),(1503,284755528881373903497283764250),(1504,824256599484997767),(1505,824256600088977543),(1507,138554170474672),(1508,36574286124867380446691360),(1510,1094503917571063974),(1511,12550873258),(1513,14832787602),(1514,138548934877277),(1515,837755298839748666),(1516,6715317457704702402614),(1518,9297978721614351261750),(1521,127005338452103),(1522,1058470170803527855),(1523,1058448728514551943),(1526,127005405601927),(1527,96768768532615),(1530,100616522227742),(1532,16443203723),(1533,1139516821147680944),(1543,139104060145757),(1544,34760011924705551143452694),(1546,10201538649),(1549,16644243545),(1550,134702523932838),(1551,1053925882802675799),(1552,1089954680358510679),(1553,129204428857483),(1555,129208119345182),(1560,74961998034774437586477204),(1561,14564303000),(1562,130305752514731),(1565,1053944579198673031),(1569,133603012305062),(1570,1540294300922478614),(1571,1540364119910842390),(1572,1134973634403524694),(1574,1058466871597039680),(1575,129205569806511),(1577,128103306305670),(1578,114909770907800),(1579,130302598029450),(1583,1139539913106530491),(1584,9150404784419448447030),(1587,103367400738063698075312153),(1592,1094477526137757831),(1593,102816686727318),(1598,1040434330542137483),(1599,1040432681274720431),(1600,15237528568874922598422),(1603,11437499272096421175318),(1605,139100771729562),(1607,1121523315976356014),(1611,101167352037523),(1612,15705358510),(1616,16980582593),(1617,1035908187906162735),(1618,1139544861982597307),(1619,100065758928919),(1620,15435743279),(1621,126454038126616),(1622,15435776047),(1623,133056342933551),(1624,136354877866031),(1629,102264782405655),(1634,15570698385),(1637,11437373169657520111647),(1639,1058448729051619463),(1640,11806208974138932191257),(1645,15435825199),(1647,1058472918575931567),(1648,102816686727334),(1656,136905574113464),(1657,8560329705971848175787),(1661,15772262570),(1667,11437274089915626496022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076497 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1203cc2970c75 0x6b231dc3b70076 0x6c4215403f807e 0x7c02680a3035b) (w 0x132a42ac01f1136 0x172a431c26f0096 0x4cc21c4869803e 0x21de00f804c8873)) (q (w 0x28a10ec01f0439 0x7c44d821d16e6 0x7c0998708843b 0x1b1c1148bc0910b) (w 0x16cc2c38a9d055a 0x3132452c1d3003e 0x1e6a455c43b0882 0xedc3ce83ff1652))) (q (q (w 0x22ac342874508da 0x192400f8793176e 0x8443b986a3114a 0x87400f889b0362) (w 0x1e4438488a50c6e 0x6c410887730d46 0x1e4210ec01f1136 0x1dcc10e801f110a)) (q (w 0x21dc051421d803e 0x1a8a10ec21d0d47 0x215410e889b199e 0xacc351c01f0f1e) (w 0xa9432842b3803e 0x66a442c01f08fe 0xf9c2de88970652 0x28f45e183c707c6)))) (q (q (q (w 0x6c400f8c71048a 0x2214452cc7104ae 0x215410e86a30566 0x87600f878f1136) (w 0x1f3438c819f0dad 0x215620483f68567 0x9d2442c01f176d 0x6dc64c4275846e)) (q (w 0x3382455c2750362 0x22ae455802f0522 0xa9423f866718e1 0x28c3fc86678012) (w 0x230e11b8a4c915b 0x16442918c810be5 0x9ac17a84c1097a 0x2c06a88c304ee))) (q (q (w 0x9d460d85f10426 0x2430781b1041e 0x229423f426b801a 0x22ac456826b054a) (w 0x2214004800b043a 0xedc396871284d7 0x277c3f448a58c4e 0x17d43e348ab8e36)) (q (w 0x10ec14288ab114a 0x9544ab811d07e6 0x3449a81a90702 0x2f341e480a3110a) (w 0x109c00581b70672 0x9ac66780071836 0x9d406a88c30736 0xce415284d30732))))) (q (q (q (q (w 0x136212ac26b036e 0x77a142c39309ea 0xa141cc84cd003e 0xce42888ccf04aa) (w 0x144425882a504d6 0x9ac66780a30482 0xe9c269833683bf 0x9562f884b9179e)) (q (w 0x9541d5820116a9 0x31c412284c10be2 0x77a100c1df0016 0x319c38e42558756) (w 0x1f4440387df0db6 0x1b6c0ba871c84d7 0xedc4ae80ec850b 0x3b445b809c81db))) (q (q (w 0x306c6568ca9195e 0x2c10e8cab10d2 0x28c12a8cb10012 0x9ba04ec0070402) (w 0x199c2698237179e 0xce415282550732 0x77c0d6809d036e 0x27414888c2813b)) (q (w 0x3b62588510813b 0x247434388a1008d 0x10ac025865a835b 0x93c1288897003e) (w 0xa440d880e504de 0x51c35e40e5813a 0x96c1d0840b072e 0x39434381ad008e)))) (q (q (q (w 0x83c109803d043a 0x9cc06a800b10d2 0x274148826f0452 0x94443180090362) (w 0x1e40d8829104de 0x1e600380478362 0x39627880ed0f01 0x51e58c88131031)) (q (w 0x1b7438f82f7136d 0x6de58687d8835b 0x3941b684f117ea 0x3b4128804b0996) (w 0x274004800b043a 0x1e443480470146 0x436a41df949a 0x1c5c3ec88ff0ff6))) (q (q (w 0x12ec27887b10fde 0x394194836d06d6 0x218c2aa8359084a 0x2407682510aae) (w 0x11c051809d007a 0x354526807910d2 0xe640ef8c4304e6 0x6dc38b4001943e)) (q (w 0x77e278836d036f 0x32aa000c2910001 0x80666d803d0816 0x1ac42a18bab0ffd) (w 0xe8c07284f10ff2 0x11c432485fd0756 0x21a4006820119b6 0x87403c80470146)))))) (q (q (q (q (q (w 0x3b404e80090016 0x2dca000c0010736 0x2d423340478012 0x9144dd84c10172) (w 0x3961b48a8a80f3 0x2f8a076c0090cf9 0x289c36f420183b2 0x9ce1ae84a484ab)) (q (w 0x18ac45b85fd134d 0xcde07a8afa854b 0x1f921acc8811631 0x8ec260419d833a) (w 0xfce1108bc68743 0x59a25cc2d310b5 0x99a26cc11d0346 0x6d44ce88c101ba))) (q (q (w 0x16bc2c1820f034e 0x193226cc13b09b2 0x9dc26c44f597da 0x2bdc261813b09ea) (w 0x7c25c8419141e 0x10662ad82d511ba 0x92190c41b0641 0xc8436c851f07a2)) (q (w 0x10640cb44d98882 0x42a20cc1690972 0x1fa2085c41905a6 0x2cfc07d85af0b1a) (w 0x1b443f5890d11b2 0x7dc38986f30eca 0x11241db80248833 0x1dbc37e871d100e)))) (q (q (q (w 0x1d2a26cc4d90db6 0x106406e8209034e 0x1c4c3b286d1121a 0x95c5f6867709b2) (w 0x12a400f829b0986 0x42c0ca860102d2 0x2f1c4cf82f904ee 0x1faa085c96f0ab6)) (q (w 0x6563b286d1129a 0x1d60b3807505d9 0x198220cc4ef1001 0xb5405744d98672) (w 0x8940c9899e89eb 0x1f3c61080d10df6 0x1fa400f876d000e 0x1c6c1fa87dd0e36))) (q (q (w 0x30843e741938ea6 0x41c04b80c687eb 0x72c1a58525020a 0xc842a485951392) (w 0x20244038217050e 0x84c10a8051139a 0x1f743a987f30e6e 0x19242cf85fd0912)) (q (w 0x62c23686431042 0x20220e5c1930f36 0x21bc26e851d0abe 0x201c2588a4b19e2) (w 0x72c17a8277050e 0x192432085fd1196 0x64c3cd818b08da 0x110455588088397))))) (q (q (q (q (w 0x10643ee81cb0876 0x1d4c1d58caf0ea6 0x201a0e5c6d907ea 0x64c3cd82870c7a) (w 0x8563a984f10ff6 0x152c1ed8a8d0a51 0x11b431e88070a92 0x17dc2fd882110fe)) (q (w 0xe7c1fa82151242 0x1fcc3dc839b073a 0x64c3cd86d90316 0x13c43fd81cb0d6a) (w 0x106c47142158ea6 0x1f7210bc18b050e 0xf6e404846f0882 0x9dc67883eb071d))) (q (q (w 0xf6c32485fd1242 0x18f44ab83a30a86 0x1fec10a8217100e 0x1eec27784f11002) (w 0x1e6c36c818b0ea6 0x8560e586b50326 0x19cc06383c1095d 0x152430586090b2e)) (q (w 0x41c40383dd012e 0xfd431e846d020a 0x1ee41cd839d073e 0x166c41080390fe6) (w 0x24842fd887f0bee 0x62c35a84f10ff6 0x1b640e582150506 0xe60c9879b0ea6)))) (q (q (q (w 0x201c1ff853707b5 0x21fc01c821708e2 0x85414189210bf6 0x1d4c0c581cb0d6a) (w 0x1fa436c81930f36 0xbcc3cd4039800e 0x41e110810a812f 0x198456d80b1157d)) (q (w 0x42e01c8be70f76 0x245a0c9c28104cd 0x27742aa41cb853a 0x278210ac1d9179e) (w 0x1db42f585850aa2 0x83c0e981b30556 0xb240b48039041a 0x289c3e742178246))) (q (q (w 0xaac2f58585073b 0x48c01c820d03a6 0x5a43c288090592 0x21121cfc71b0df6) (w 0x1e6c33082f10472 0xe7c3b6801f0362 0x16142f989e101aa 0x12f42f585e303b6)) (q (w 0x83410781d30556 0x48c16481690072 0x202437d871b042e 0x8841ab41b18f0a) (w 0x25a0d8c1b10072 0x2fa04bc2130442 0x7644ee40bf8822 0x9f41c48806842f))))))) (q (q (q (q (q (q (w 0xb26472876d0a8e 0x1c6a1abc2210071 0x6c44cf439d873a 0x1c6c29386d88363) (w 0xe446e85c704ee 0x69c16f801f0eda 0x156c15081b1041e 0xed20d8c3570072)) (q (w 0x15941b781f1097e 0x71c4f2844108de 0x17cc34487dd05e2 0x17ac2f1863510fe) (w 0x1e6c43582c50556 0x6c639b87e90362 0x1441cd8b5308dd 0xd5c16484bc86af))) (q (q (w 0xe72164c03905e2 0xd5e00f876d0b0a 0x1e6a1cfc4090f9d 0xb2643f82c906ae) (w 0x1fa204bc0970071 0x178c2f980970592 0x6c440482ab0bd6 0xd5e1ce876c8593)) (q (w 0xed610784bd0366 0x201a1edc03900a2 0xe7e1ff8537073e 0x11c21a8c3511275) (w 0xd441da439f873e 0x1fa21dac03907b6 0x15b21cfc39b073e 0x12cc1958ab90a7a)))) (q (q (q (w 0x140428184bd09d2 0x204431f839f00a2 0xafc3dd8905076a 0xa642c18372876b) (w 0x83c1ed81a70b5e 0x237413b801f0eda 0x7c1ab43738072 0x204431f839e86af)) (q (w 0xed43cd837306ae 0x14f42b84357857e 0x13e41d389571572 0x57c3b643738f76) (w 0x94463f880702bf 0x12f428e82570a72 0xe7e01c8aab0ae2 0x1474128826f02bd))) (q (q (w 0x201c10380c30cae 0x25ec0938589097a 0x1e6c3dd839f1572 0xe720afc0390442) (w 0x151c17a85f31022 0x11fc25e88710eda 0x57c27b84e309d2 0x8843cd890506e6)) (q (w 0xb2415f83570426 0x6c440482a10072 0x151c63f876c82bf 0x9c20d8c2770072) (w 0x2ef450942c9852e 0x5f40bd86d90f36 0x5ee01c816902ee 0x12f45f6823d0cc1))))) (q (q (q (q (w 0xe448789650572 0x49437d811d05b2 0xd5e3ee81330f0a 0x1b643b6828f16f9) (w 0xe406a80df01de 0xaec23f8cf286e7 0x1364253439d9722 0x2e44103823d08fe)) (q (w 0xb6415d82b916e2 0x49409986fb0f0a 0x1f741ab811d0072 0xe7e16c8b9086af) (w 0x49409986fb0f0a 0x4741ab84bd0fba 0x9f424b43578072 0x8543b681a7100e))) (q (q (w 0x42c27b88a71092 0x1fa42b081d90cf6 0x8843cd82130f9e 0x42e23e84bd0072) (w 0x137440484410dd9 0x57c0e984d70b12 0x8843cd810b0f0a 0x11f41ab80390426)) (q (w 0x1fa40bd87dd097a 0x7640af87848217 0x5ec085820d03a6 0xd5c01c84bd0fd2) (w 0x10fc19f83ba8217 0x22d44ef81c1087a 0x201c25484090e8a 0x5ec3dc89cd0a06)))) (q (q (q (w 0x202446986fa82bf 0x11042218c210f36 0xe8c2ec88ab0362 0x9a4114815f0736) (w 0x9dc41085830c7e 0x289c3a585af1022 0x69c0d9876d01de 0x1f743e7817b041e)) (q (w 0x42c1ab80390fd2 0x201c14e838e82bf 0x5ee1ff8c210812 0xcfc16588b112b5) (w 0x59c45a89df0b5e 0x1f743e7837302f6 0x1fa42e284f30c1a 0x7dc3f987b90976))) (q (q (w 0x5e4085848906ae 0x88c35a82210f36 0x20220d8c15f0072 0x11b427b82bf181e) (w 0x18fc24f80970382 0x22d4408832d0be6 0x1f3c1b9817b02ce 0x6c423f87e90fba)) (q (w 0x88435a879b02f2 0x42c1ab80390446 0x92c462403982be 0xe601c871a812f) (w 0x142085c4b1178d 0x6cc07e415f86a2 0x5ee5f6800f041e 0x21fc22582cb08e1)))))) (q (q (q (q (q (w 0x2c6c16285fb1142 0x9d60d982748363 0xd4619284e91321 0x16cc21d816b1031) (w 0x1874099862b14f6 0x1b1c20887090f22 0x1e744e280390f1e 0x2ac1488257112e)) (q (w 0x226c05a80b101e6 0x1dcc0d988fb03b6 0x231406a801f19be 0x2c351416b98fe) (w 0x5ae11c816b0012 0x6cc0b5899b0d45 0x21ca0b5c01f0e82 0x5ac23f848904be))) (q (q (w 0x102445a4357803e 0x1e4c5db813306e7 0x88c3c787910e12 0x3541ab879d076b) (w 0x6cc3b9820f1612 0x5ac23f8919065a 0xf6e11b801f0e82 0x75c00a88970bc9)) (q (w 0x83a1eec01f0f1a 0x1dcc06a879d076a 0xf6c462803107ba 0x5ac23f8919065a) (w 0xd5c00f87410366 0xd5e00f874111f6 0x8721dac23b18fd 0x2c044d089350162)))) (q (q (q (w 0xa3c1da43db929e 0xf6c007800901ee 0x5ac3a081b306ae 0x8ec462416b803e) (w 0x5ac00f874106ae 0xd5e1c6816682d7 0xe361f783e30a31 0xeb21edc2231989)) (q (w 0x2f3401c43ad85b2 0x10f421f88ce87bb 0x10660a686d087eb 0x2c92225c5ff0071) (w 0x315c0cb837918aa 0x24d440f81510e9a 0xb5c17f82990606 0xbfc5e781d70cae))) (q (q (w 0xc020a8c2d70442 0x6a417f41978352 0x10520d4c2d7044a 0x54442e43018876) (w 0xc0e0a881a9003e 0x189a0d4c1510351 0x1c4c388814b0602 0x3292180c6bd127a)) (q (w 0x13bc28e80770eae 0x6940e685cf0296 0x54401280a30602 0x6a40b48303003e) (w 0x6ac01c8ca11836 0x1f7a03bc01f0346 0xff41db86cf0822 0x38c62341a587f6))))) (q (q (q (q (w 0x1dc0cb41a98da2 0x544003815105ae 0x65e451859880ef 0x12c4647816308fd) (w 0x19140b34163803e 0x73621d87608357 0x292411482d3056d 0x7c3b785af0b06)) (q (w 0xb5c13b896e85af 0x76408387de85af 0x9403b82d71016 0x1ff216bc71d003e) (w 0x5c43f543019696 0x229c0df43038dfa 0xde600584890422 0xbc41ba81c70189))) (q (q (w 0x1e740a4843705e6 0xb5c2d288e70be6 0x101c20085ad1022 0x1dbc0688a270816) (w 0x1ef41bc87fd118a 0x25408e87390fea 0x1c7418180b70162 0x110c42f82bf0fa2)) (q (w 0x1f7c09d86fd0fd6 0xb4c179879c816f 0x9a411482b7057e 0x16bc40885830be6) (w 0xaf408e86ac818b 0xbcc12685f31022 0x1e7415f820d0426 0x936489814985a6)))) (q (q (q (w 0x1ab20a4c1490575 0x9343b781a7018a 0x5241068213023a 0x2dc57840c58422) (w 0x229c40787d0816f 0xb6418180c501aa 0x31407787d08293 0x1e7410f86b6818b)) (q (w 0x44c36d828502e6 0x2bdc332802f005a 0x1dbc06281690606 0x83411b824b049e) (w 0x2dc0a482b70422 0x3443c840b78e3a 0xffc0b240c58dd2 0x1024205879d0d8e))) (q (q (w 0x1e4c3c7875b018a 0x1024594879c818b 0x1b1a089c78f07fe 0xef406a80df0092) (w 0x1ba406287910226 0x31638487930f1e 0x44e47388cb08b1 0x8aa0a4c4190d8d)) (q (w 0x6fa0b9c169082e 0x24544cc403f807e 0x7a4315868312ba 0x1bd2126c039048a) (w 0x8ec01c428588f2 0x8fe11f80388477 0xe215bc52f0071 0x14cc01c42bd8a6a)))))))) (q (q (q (q (q (q (q (w 0xc0e28a803885af 0xe21bac5190071 0x141429f437988f2 0x105e282847e882b) (w 0xe222cc52b0071 0x14141e243c38786 0xf2628283c8878b 0xe2122c2450071)) (q (w 0x141423e44798a5a 0x11fe345803888fb 0xe224bc82b0071 0x2ca401c44af94c2) (w 0x13665bd8038897b 0xe2277c82d0071 0x3ec01c45118e7a 0x1456638803881f7))) (q (q (w 0xe228cc9f30071 0x2d0c01c4525947a 0x14a646a80388a4f 0xe2295c9270071) (w 0x6ec01c44c18982 0x14b656a80388377 0xe2101c2030071 0x14141e94137826e)) (q (w 0x14be3a8803887a7 0xe2299c83f0071 0x2dd401c45359076 0x14fe4d180388a7b) (w 0xe2209c4130071 0x115c01c43bf877e 0x86610c803888af 0xe22a3cb410071)))) (q (q (q (w 0x2a401c436586ca 0x15464d480388153 0xe2146c28d0071 0xa7c01c446788ce) (w 0x144e2898038853f 0xe2256c4ad0071 0x16f401c45718b1e 0x14c629880388b13)) (q (w 0x9aa1d0c3a10071 0x3ac01c426b8a0a 0x1636501803881d7 0xe7203cc0790071) (w 0xed401c439d8a0a 0xe361c68038876b 0xe20d4c5050351 0x59401c45059326))) (q (q (w 0x126024803882cb 0xe2062c0c50071 0x291401c445588aa 0xe614280388b1f) (w 0x30720f3c1e705e5 0x8841c8428584ae 0x17443f545979942 0xa5614a87ec8b7b)) (q (w 0x1446288883d0575 0x11b22e2c88b0d19 0xae2040c8a10102 0x1cfa2e7c1e30996) (w 0x17462b7856d09d2 0x178e3ea84090fbd 0x10243a288c90e91 0x10d44db45e58886))))) (q (q (q (q (w 0x17d603b8770886b 0x1d6c34f8ad10dc9 0x5a40c581890302 0x1d920c0c6c30eca) (w 0xd8a0c4c70502e2 0x1b9442c875b05c6 0x6060b481810312 0x1d920c4c1890dc9)) (q (w 0x62e361870502ee 0x62442c85c70eb5 0x13aa0c5c18b0313 0x331409a849b169e) (w 0xf421b1c20f0756 0x126e3c3877d0916 0x1df422880d10e0d 0x97c01286e70ef6))) (q (q (w 0x13ae2de86fc88a3 0x1f9226fc4df0ac9 0x1abc5db45bd8c8e 0x4432787aa8bff) (w 0x10ac0034011801a 0xd7c497803f0c03 0x3c271836b02a6 0x10c064845d0752)) (q (w 0xfe0098ab908be 0x13f409386571861 0x2ae40b4803f1272 0x11740098bb70752) (w 0xd6a01fc5cb0192 0x2c40a9c0130532 0x1a403780c902b6 0x117c01f82e315a2)))) (q (q (q (w 0x24a01fc00f02d2 0x8941d4832b0086 0x24e31d837480df 0x2d437780770dce) (w 0x3c009800b15b6 0x54a064cca10dfa 0xfbc37880c9019a 0x4c21d807100de)) (q (w 0x13a45a240c9801e 0x24c228415b844a 0x54c56d81bd00ee 0xf8c1f787d50fd6) (w 0x3240378171019a 0x4c005843b09ce 0x5a40b6815b00e2 0x7c0c08ca1001e))) (q (q (w 0xdd2049c03f01a6 0x1dc2288409104a 0x1c4406a8adb037a 0x3341f183ef02a6) (w 0x1c4c36f822b00de 0x56c0388093127a 0x34c0b6801f0302 0x2c009800f007e)) (q (w 0xbf201fc43b02d2 0x1c4c115829905c2 0x34c0b4816d044a 0x1bc50984e680df) (w 0x5a4069816d044a 0x1bc17183f080df 0x1bc171883680e3 0x1c6038809382d2)))))) (q (q (q (q (q (w 0x172c02181690121 0x88c0034043976e 0xea45db85cb0086 0xfc008832b176e) (w 0x1c4037845d08be 0xfa44378460807f 0x1ac00a4043901a 0x1be1118183011e)) (q (w 0x9a038c3e10789 0x1eba048c53905c2 0xa8c28740c98a3e 0x13142fe892905e2) (w 0xc742d886490c7e 0x10241db874513d2 0x54e0ec8416819b 0x56e24f8215082d))) (q (q (w 0x1ba0c0caa70681 0xe2419541838736 0x5aa10ac423128e 0x10ec1e6422b809a) (w 0x62c43542fd8c4e 0x6a20c5c75b0ee2 0xd06314887f08da 0xd6e25a8b9d132d)) (q (w 0x9ec1db8a890f25 0x25f43f543898ef2 0x102c0158556878b 0x54c349402b87fe) (w 0x26343cf415397c6 0x4c07b43e38d0e 0x440a43ef801a 0x1a520b0c64d02c2)))) (q (q (q (w 0xf341f8c71f0ce2 0x27438e87030e0e 0x1af40a681610002 0xec406a88df01ee) (w 0x1c4c387801f0e12 0x34a0b0c0b517a6 0x11ac0b48bb70306 0xa3c13741838382)) (q (w 0x1c7c4b484cb093a 0xfe445b863f0306 0x1c3c00f871d0812 0x5840038a170e26) (w 0x2dfc5e983c707ca 0xec418a80d50e22 0x22e42a54161816a 0x4cc318418387f2))) (q (q (w 0x328c051445f9032 0x6dc4b4836c88c3 0x28c27887f90f02 0xbd460d81c4836f) (w 0x84c11d826f04ee 0x27401e81b7041e 0xec406a80f70002 0xf945e9821d1486)) (q (w 0x6de05a83c9078e 0x3d43168adb0981 0x2d418a83c9036e 0x1e0c09989de836f) (w 0x174c48d8c1b0fb6 0x11c1b583990736 0xf1c1e4832907ba 0x129c316809d0002))))) (q (q (q (q (w 0x6dc253862d01ea 0x290c0b080b501aa 0x5f428685ca81eb 0x7c05a821d01ea) (w 0x1840ae40f582c2 0xa3c08d405d80ba 0xe82043c08700c3 0x46e611817b0be2)) (q (w 0x21e46f8007010e 0x24043804500c1 0xf1c1f3832716fe 0x3d446f80b50792) (w 0x55c0a78064808b 0x8ec1d0825d0be2 0x18600f8199076a 0x19613685f10981))) (q (q (w 0x42403080890235 0xf941f38399008a 0x1c05a83c9078e 0x842022c0f511be) (w 0xda403188fb00ca 0x3d446f8007008a 0x22ca022c0b50792 0x20f40034061831e)) (q (w 0x47403088af0a7e 0x31f4003406382ce 0x1a5a043c03d00cb 0x17c29688fb0ba6) (w 0x5a4069805d00c2 0xff431585b300c6 0xec419683e7003e 0xf1c19388f7010e)))) (q (q (q (w 0x17618a8bd30792 0xf405188a905f5 0x17c14783b480bf 0x7c5db832d0762) (w 0xc9c47b805d00ca 0x58406a83c70792 0x11405a803101ee 0x1140188315002a)) (q (w 0x153c4054045816a 0xf8c343877280bb 0x10244e783f880bf 0x18e444816c80c3) (w 0x134c61a858d1321 0xc401783dd0732 0x11bc204897c80cb 0x2044458863f07f2))) (q (q (w 0x206c3ce40878b5e 0x18604380610113 0x1fb43be813310d5 0x154c03087d50f26) (w 0x2edc032839b09f6 0x844109822103a6 0x2f9c01780d517de 0x18e0b4806280c3)) (q (w 0x941d88061000d 0x25a45bf832701f2 0xf245e983c707ca 0x18602280b501fa) (w 0x13ec25285f108ad 0xe640038bef129e 0xc4017800906d6 0x1c241cd8882810f))))))) (q (q (q (q (q (q (w 0x844109822100ca 0x504383806317de 0x1c4438f805b17ce 0x25a403087170e26) (w 0x2407c808707ba 0x11407e8031005e 0xc9c1e48bd316fe 0xf1c1f283e70652)) (q (w 0xbc3004009816a 0x2d407e80f90012 0x117c3ac4009808a 0xca41e3402f8ec6) (w 0x1cd404f831c8063 0x64a022c7db0f6a 0x42c0df406181c6 0x24b2031c01f1942))) (q (q (w 0x1f9c6508bc70962 0x16141c240658442 0x8340e982ab0bd6 0x1df416f86f30246) (w 0x5a4389876505a6 0xafc00f8221098e 0x4cc3ea408791ba 0x37410781a70e96)) (q (w 0x1c4c3be885b0da2 0xbe413b822102d2 0x7c3b284c7010e 0x65401240b582a2) (w 0x83c254885b034e 0xbe4032801f178e 0x21c11080b5098e 0x21e28e837480cb)))) (q (q (q (w 0x14ba05ac69d1491 0xafc10980f597da 0x228c2f982f105ea 0x3bc40240b5816a) (w 0x219c08240fd82de 0x2cea084c3770206 0x42e05185d309e2 0x167c082803706bd)) (q (w 0x12a447c81a30c92 0x190c41086bd0a96 0x1c1201bc5ab066a 0xdc25988f90502) (w 0xde35e85ab066a 0x1c1c169829b11b9 0x1b6036818c8237 0x48e21d8b210ce1))) (q (q (w 0x60a0a0c1f70ba5 0x12a413b80e30822 0x12e45e388dd0d92 0x5043a1822105a6) (w 0x12ec18680770f42 0x12c41f985d28283 0x12ec0a087bd1942 0x1d5423485c88283)) (q (w 0x1e84077813308be 0xc2438587a90f4a 0x5043ba830d0616 0x67c1518a488283) (w 0x14d20a7c27b19a2 0x289c28e811d0a12 0x16cc33582dd150e 0x18943ba87c10dd6))))) (q (q (q (q (w 0x10ec22084430c56 0x1d540be840d08be 0x1e943d487a101de 0xc240a0878b0e16) (w 0x506186830f0616 0x546051827b0715 0x1f0421d8c5f0f15 0x102c0e0846d02a2)) (q (w 0x4741cf80070d92 0x286451387750dd6 0x1e940a087b510a2 0x18fc31585b30bfa) (w 0x1e84077840d116e 0x1bac2e386c88283 0x5f40b881770f16 0x165a0a0c7a90282))) (q (q (w 0xafc0af41578536 0x9f417a837f0426 0x586105862a82bb 0x5be186830b0871) (w 0x5520a0c1410e15 0x1e2a0aac30d0616 0x140c109822105ea 0x11c42a5839b0952)) (q (w 0x22dc2fe863f0cf2 0xc2420483f70c56 0x22dc3a34171861a 0x1dd40b787a482f7) (w 0x332c0d3870b1092 0x18ac31285dd11ce 0x1e8438580ef0852 0x63e0b7870a831b)))) (q (q (q (w 0x6340c9c4f10e85 0x1ec20c6c1410f62 0x245a0cac14109e2 0x67e0ec8cfb060e) (w 0xcac23e84790aad 0x76425084b70cf6 0x1ef43648b13033e 0x8843c5827d04f6)) (q (w 0x1d0c0ec8cfb12ca 0x9dc0a08307032a 0x12dc1584195831a 0x63413b8559033f) (w 0x1e920dbc3071626 0x74c0e2c6eb0d66 0xc1410687c10322 0x9f43c5822100a2))) (q (q (w 0x9dc18581b70f7a 0x1460ca8775031a 0xb8426e8a1b0f81 0x64437582211222) (w 0x88446e830502d2 0x5043de827d0f16 0x6543ba818d04ee 0x1440db87a90736)) (q (w 0x74c16f81c480a3 0x23743ba830b041a 0x1e2c2a182210f82 0x1b24140827b0f7a) (w 0x63413b830700a2 0x3bc22f4051832a 0x1a940bc87a50f42 0x884111870b0f16)))))) (q (q (q (q (q (w 0x1441d184e50a02 0x6543ba830d0616 0x1460a087b10326 0x1440bcc4ed0f69) (w 0x2152028c1410f62 0x1ed20a0c30d0612 0x2a43ae418d8ba6 0x5f438540a980a2)) (q (w 0x55447481408323 0x6563e087a90327 0xed413b819102e1 0x7c3c587a9031a) (w 0x1ef43d080510eba 0x14ac0ca41718152 0x2a43de87a102e2 0x2a63d280510eba))) (q (q (w 0xffc2058a170d91 0x12ba0b8c0510eba 0x5e43d8419189b2 0xb941c6846282f3) (w 0xb5c2b4856b0476 0x1d74054817909c6 0x61c1ea417980a2 0xd44375877502e2)) (q (w 0x15ac1c38ab905b6 0x1e2c1868307160e 0x1e8405487a5003e 0xc94028875d0f52) (w 0x2a616b817909d2 0x1ea40c982b70f79 0x5c40f641798f4a 0x64c31987bd1162)))) (q (q (q (w 0x1f040bc87a902aa 0x1eb418d83090152 0xc6400280030e52 0xe3a001c7a10f4a) (w 0x102c3de86c9052e 0x1e841fb814107fe 0x1443ae830d0612 0x2a616185a2800b)) (q (w 0x1b240b882510591 0xf4c0a080df0f7a 0x1ea43d287a10852 0x1443ae80030e16) (w 0x63c42387748283 0x5f413887a504ee 0x1ea400f878b0e16 0x143c11480510eba))) (q (q (w 0x18942fe88e70cd6 0xc3418781410c56 0x1d0c27687b50006 0x1f020a0c7b109e2) (w 0x304422087750956 0x3543d287a108be 0x13c43da87430282 0xc34185830909da)) (q (w 0x7c3c5870b02fa 0x1ec43d480510eba 0x120a0c00308fa 0x5bc0b8c6331162) (w 0x1e940a087a90e16 0xe6c570416f8eea 0xc2400386c91646 0x7dc0a0870b0f52))))) (q (q (q (q (w 0x61e57c843282f3 0x1bac2e482dd023a 0x5e43de85e50812 0xc34183830b0612) (w 0x7c3c5870b02fa 0x1d7404e87a50f52 0xc0b787a100a2 0x1f040b8815482df)) (q (w 0x5043d487a502de 0x120aac1f7031a 0x8a4287866f0c52 0x1ea4001830d061e) (w 0x248c17a40038282 0x18ac002416f8bfa 0xc63f827702de 0x7c3c5870b02fa))) (q (q (w 0x1443ae81b30f52 0xe0a081550e86 0x163f680770f25 0x1e5c2e981bb0f31) (w 0x4cc3a581f309e2 0x1b1c06f87730f22 0x1343ad85cb0f1e 0xe6c43240518146)) (q (w 0x6ec31381f50882 0x11520a0c40b0962 0x1e643cb81410082 0x1e4c3c785d309e2) (w 0x1343ad80dd0b96 0x1063c886c70146 0x14411688bd1031 0x3743c880410ee6)))) (q (q (q (w 0x69c051804d0eb6 0x1e72020c5cb0d8e 0x16ec3cf83bb08b2 0xcfc24683b3087e) (w 0x277c1fc846d0382 0x1e3c20588b50c32 0x204441088b10c7e 0x4cc40c86510b5e)) (q (w 0x13600187970f22 0x1e7a028c2d91621 0x14142048a270bd2 0x17fc3c9878f0f3a) (w 0xce425284b109ee 0xb6415c852f023a 0x1e34107842b047e 0x1e440fb816b0eb6))) (q (q (w 0x4f416c85108283 0x1c243c68141036a 0x55616c85348283 0x13020b5ca8302cd) (w 0x274122813b027a 0x5e616d815e82e3 0x2bc20c6c1bf1091 0xd54107418f83b2)) (q (w 0xbfc1df836516fe 0x271c45741938536 0x59a0cac2a10bbe 0xf0c19541b7938e) (w 0x155c25b8b7f0377 0xadc129811506ca 0x9a402780a4837f 0xc2d985dd144e))))))))) (q (q (q (q (q (q (q (q (w 0x1c3435c86ca838b 0x846009801083db 0xbba128c133036d 0x10f4515426d8882) (w 0xd14137c003087e 0x11b4238854b052f 0x1fdc3f682950a16 0x1caa14ac54101fe)) (q (w 0x332c012417f82fe 0x7fc17a85f31146 0x20f2155c27b040a 0xaca158c2bb00a2) (w 0x16cc08e89e5097e 0xace31f862f0c92 0x6cc1da827702dd 0x1492164c7830ba6))) (q (q (w 0x14741648547159a 0x15942af82bf058a 0x232c31f862f0c92 0x2429242ef8c82) (w 0xafc2b182f98a3a 0x232c159854708ce 0x8ac0a682ef0c82 0x28a159c441003e)) (q (w 0x7c4472886103f2 0x2c6458d8213038e 0x121415982c9058a 0x534220825f05de) (w 0x161c2fe801f0456 0x14f460d41c78c92 0x5340e3846d07fe 0x536220801f0456)))) (q (q (q (w 0x306a0cec19d0f95 0x11c20e3c3ff097a 0x4740c741f18816 0x2d2405141f9944e) (w 0xb2a159c2f5108e 0x15ea03ac00300ea 0x20cc3a242c9858a 0xbbe41a85488597)) (q (w 0x2a60c2888f0151 0x2c32089c1130b59 0x704137418582fa 0x208431f854908da) (w 0x277c2d78811067e 0xbee0778a27140a 0x152c23681c1052d 0x2044410863f0a92))) (q (q (w 0xa5e0b389df0b5e 0x2b8a182c0030afd 0xc30243078006 0xc2e001831e8613) (w 0x233a186c0030c11 0xc305430f8006 0xc660018574862b 0x2cca18dc00316d9)) (q (w 0xc18e431f8006 0xc960018b02863b 0x482193c0030775 0xc1d741218006) (w 0xd46001858a8653 0x1132176c00305d9 0xc09c43558006 0x29600180a48273))))) (q (q (q (q (w 0x238206dc00301b5 0xc0e4435f8006 0x22e001808a8393 0x6c21a1c0030685) (w 0xc1ab41b18006 0xdb600183f486af 0x422066c0030199 0x5c429f40038006)) (q (w 0xce01983988213 0x8aa1c2c2a10079 0x16e42f8422b803e 0x6a60d487c6870f) (w 0xe2e07788a9144d 0x51620181450e39 0xc3a1c6c2810005 0x994290822f0632))) (q (q (w 0xa4405d8b7e845f 0x1a9a05dc4bd08fe 0x6b42d788b10cda 0x35405881750c46) (w 0x9c436e871f08fa 0x3c11c837d18fe 0x1f8400f879f0016 0x23ec23e400b8fa6)) (q (w 0x23420bac1db0ac2 0x5d405d439f8366 0xebc0008014875f 0xa443e180bb0016) (w 0x145414f82708017 0x9f454d4245848a 0xeee2668398875f 0x7ae16381eb0ac9)))) (q (q (q (w 0x2641fd801d06ad 0x16742c28629020a 0x7606e8a490bb6 0x41404c80190271) (w 0x10fc1af4099809e 0x11b423883470032 0x167443f81050206 0x9944ff804f0bb6)) (q (w 0xa09cc0dd02ee 0x11b423880190262 0x161443f810502ce 0x6606e81770b3a) (w 0x4c421f850713d1 0x173418c830b046a 0xf7c06385930b2a 0x40c1a5801b0136))) (q (q (w 0x29204dc177020a 0x8421f8345045e 0x59c23684710262 0x16642cf88110c92) (w 0x250c2a582670136 0x4e400c86810bb6 0x8620d817701ba 0x172a04dc21f133d)) (q (w 0x1a2046c0ff011a 0x2965db807b0b8e 0x3763b9817d0e0d 0x520bbc1d91731) (w 0x13dc26a417d8a32 0xc44251894f041e 0x4cc3d3422f8626 0x9a42eb888d055a)))))) (q (q (q (q (q (w 0x8bc0d3864d01de 0x8b400a862d03a6 0x97c44f88c102fa 0x79612381e4845f) (w 0x18b40f2822f0079 0x792117c0150626 0x18b4117875f1232 0x79600a83130622)) (q (w 0x1932117c9190ba5 0x1efc44c851f112a 0xc4c316894710ea 0x198c43d87a7076e) (w 0x79400f889b051a 0x18b4188891903c2 0xa3c12e4235802a 0xc843d54247819e))) (q (q (w 0x91c0f6899d0c2e 0x21d43df84151132 0x7c1898323128e 0x224c34884a90c5a) (w 0x8dc11a82d90572 0x18b4146891903c2 0x79415080150622 0xc4c18885f883db)) (q (w 0x91e1e8887a846b 0xfc28e8bfb12da 0x25dc2b586570876 0x129c103889d046a) (w 0x1efc16d88c10d22 0x7b44a3887503c2 0x18b400a83110626 0x147c123403f83ca)))) (q (q (q (w 0x444a387bf12da 0x11043168457020e 0x18b40bb8b99113a 0x23040f280150622) (w 0xfc44c889103da 0xfe12781168023 0x23c20bbc01108c1 0x2940998441144a)) (q (w 0xe6c1d5889110f6 0x76444f889d0732 0xc4413f865f1132 0x5432680110626) (w 0x2df2008c17d02ee 0xe6c54f4097812e 0x9dc0d3826282ef 0xafc0e982ff0412))) (q (q (w 0x176c2f58979055a 0x2aac3c4417d845a 0x17420f0c43b0882 0x1dca0f2c2e51572) (w 0xac20f6c7910266 0x8d60da820985b2 0x1ee10f85c700f5 0x1c03d8169133d)) (q (w 0x95c125837480f7 0x8b422085ec848f 0xb8c36286dd0266 0x1a2127c2bf05aa) (w 0x28a057c24f015e 0x3743be4263840a 0x11e04e804681bb 0x178416384df0615))))) (q (q (q (q (w 0x1004203828b021a 0x9a43a2846d0386 0x232c2c1863f190e 0x8b42d685af1022) (w 0xcfc01180a6821b 0x3bc29d8bb508e2 0x21fc3148231009e 0x70e1168a490bb6)) (q (w 0x22c1fd833f08e1 0xdd2045c44f06a2 0x192428e85dd13f6 0x1702118c46d07a2) (w 0x6c0e7836d091e 0x1843a2854b068e 0x177431f8679020a 0x274431588b70b3e))) (q (q (w 0x18614080e3017e 0x15b405fc2bf06fd 0x20bc324851d0bfa 0x2adc3ea41cf88e2) (w 0x9a637887910fc2 0x9fe06a80970345 0xa2e14883810aad 0xa36012803d0f46)) (q (w 0xffc51884f10339 0x6760518c1b04ae 0x96c1ff85371835 0xd2429342578da2) (w 0x35432e425b926a 0x1a14162868f0c6a 0xa2c1cb42b98266 0x7c0a486c70572)))) (q (q (q (w 0x11043658c1b07fe 0x1b341db82570da2 0x155a145c6bd0d9e 0x28a460d83ff126a) (w 0x1aec3478397023a 0x1b341db872d024a 0x68c12b86d10882 0xa2e35e86cf0516)) (q (w 0xa2c163c1730291 0x2102145c6d11836 0xa2c0e34311926a 0x7ac25f83288647) (w 0xdbc44688cb0636 0x21444e089450b5a 0x1b4c35e81a30266 0x110436684070802))) (q (q (w 0x1b4460a83230d86 0x7ae14582570d9e 0xec42ab85770e59 0x68c18dc527056e) (w 0x306c22083ff0d7a 0xa2c0f58397038e 0xb1c36882570d9e 0x1b420e3c6d11836)) (q (w 0xa6c01541eb858e 0x87e034899f043e 0x9212bc25b0a51 0x102c1ff8c1b097a) (w 0x95c075425b838e 0x1c4c13d81e881d7 0xffc1df823f0f26 0xa3212bc7650f8e))))))) (q (q (q (q (q (q (w 0x71c60d83ff0816 0x11f458a8a668517 0x22fc01581b312b2 0x306c1ff82911656) (w 0xae3e387ab038e 0xa0c58c817f08b5 0xc5418485810c72 0x1a3c40883710be6)) (q (w 0x5fe06f845f1032 0xb042f981e704a1 0x172c40c817f1022 0x37c3f187310f26) (w 0x19ac0c0417f8e26 0x206442785ad04ee 0x8b438981330f8e 0x5a410f41818eca))) (q (q (w 0xffc0bf801f0302 0xedc202840f1836 0x71c38980df0faa 0xaa0c0c28b0f8e) (w 0x13dc33d402b8516 0x256423e80a312ca 0x265c199848909e2 0x5c223830f0c06)) (q (w 0x474073872d0716 0x1fb422486f30622 0x1f8c60d83ff0a6e 0x1f541db8405081e) (w 0x1f1c0e3871301be 0xac3b281810efa 0x209c2e5402b8516 0x6043be802b02d2)))) (q (q (q (w 0x24aa015cc1b0516 0xadc0bf85570496 0xffc3be87c7077e 0x101420787d51836) (w 0x71c015825b0f8e 0x5c276833282ff 0x7640738603183e 0x6745e78935061e)) (q (w 0x18ac48e844707fa 0x95c18d83b10aae 0x1f8c29384bd056e 0x37c202840f0faa) (w 0x1fb43e381c70e26 0xffc60d817f01d6 0x172a075c02b04b6 0x306c01580eb077e))) (q (q (w 0x2d6c2ab402b87fe 0x124402b40eb926a 0x85c4a8417f8716 0x474075418183b2) (w 0x71e1bb8306833b 0xf20f3c6a70fbd 0x31242f7421f8b4e 0x87c377424b8fa6)) (q (w 0xf4387809d077a 0x174a128c7c50f8e 0x30c29187cd04ea 0x9245e482bf0a3a) (w 0x35410f86ef0886 0x1f141258251013a 0x7c3c78287007a 0x9e210fc7d10f8e))))) (q (q (q (q (w 0x1bf443c8a870452 0x22408e843b078a 0x26dc33586270c42 0x18ac31280df0b66) (w 0x1fac3ef826b0e3a 0x92e015821f003e 0x722128c3b705f9 0x95e2fe85b30b3e)) (q (w 0x7c44ef8649025e 0x1f6c196822e84b7 0x22dc27183fb082e 0x96c1cd87471046) (w 0x1cbc3eb87110ef6 0x8be115828704a2 0x1c24026c04d0ee5 0x96c27185d484eb))) (q (q (w 0x1f5c388877b0b22 0x9d414382510e5e 0x1aa2117c01f045e 0x7d447688b70736) (w 0x7d6143802b0d4e 0x1f8413cc2c50e9d 0xac14381f50ef6 0x1c24115804c8507)) (q (w 0x7c015822f0506 0x105c24e84a6809b 0x2a441fb832d16a6 0x1c0424480cd0876) (w 0x1c441db801f0e12 0x21d4271855c819b 0x1c24066847d0b56 0x9e438f40cd803e)))) (q (q (q (w 0x32ec3848287019a 0x92c02680df003e 0x89a026c02b043e 0x208c1c983ab1726) (w 0x692066c17909c6 0x24640b7832d0c56 0x105c3ed85d30366 0x5e600f802b019a)) (q (w 0x16443ec84ab00b5 0xa1c128817908fa 0x11f4255405b8056 0x21dc11586510146) (w 0xac10f801f00b6 0x26da02dc04d0496 0x1a0c2d9859f0132 0x1c443f089250782))) (q (q (w 0xac14381f50e5e 0x1e44039879e82f3 0x87c00f805b02f2 0x134150824b0056) (w 0x174c593890680b7 0x2741508719093a 0x19a43388bc8834b 0x1c2414381a5019a)) (q (w 0x7c02d80d501be 0x134125802b043e 0x4c412b862a809b 0x37c21a828707f2) (w 0x1f543898793076e 0x92c02687310fc6 0x136015821f003e 0x1dc11481f30271)))))) (q (q (q (q (q (w 0x206408e878710f2 0x16cc37e83c5144e 0x38c31580d10c4e 0x1ce43b7826b0e3a) (w 0x9401587df0fea 0xe6c3a3405b809a 0x4e6643825b1146 0xcb41ca817b08e5)) (q (w 0x33420b859114aa 0x1c443b181390ef6 0x94128872f0fae 0xa840bc413985d2) (w 0xac10d81390506 0x1d6209cc1a3004a 0x189c09984410bea 0x7cc3828763086a))) (q (q (w 0x5e60d180250502 0x120c01787250041 0x10d40c1842f0266 0xbe1db86270c42) (w 0xd040f883770385 0x1dec64385db10fe 0xbc39787d70ec6 0x1c1c28b86a6805f)) (q (w 0xbe01787050e22 0x1d6c3ca86210041 0x5ee38487910e4e 0x60e39d87f70041) (w 0x70e31088ed0ee2 0x167c2298099144d 0x147c3418bc90b66 0x1cbc3b187e1124a)))) (q (q (q (w 0x19a40a540998386 0x1dc04c87050e22 0x5e401782a102f6 0x9401581a30272) (w 0x12017c05b009a 0x17cc2cc85b30392 0x4c441c862b0efa 0xa040d480c90266)) (q (w 0xedc21a814b0346 0x1f5438987eb0eca 0xac01787310fc6 0x57a002c04d004a) (w 0x234002402f85c2 0x13616e8532800b 0x40a02dc3590381 0xaa406382c11176))) (q (q (w 0xc2c18a82330b2a 0xecc1dc83770b9a 0xcfc1fc846d06da 0x22342cd88b10c7e) (w 0x16bc408867f13be 0x1e1c04481330b5a 0x1e7439c87f504be 0x1f7c06f83bd003e)) (q (w 0xbe457340898e3a 0x202c4be8467057e 0x274026813d0a66 0xef437e808900f2) (w 0x1efc3e8871d01be 0x37c13a40898fbe 0xf400f822b0e12 0x20640bb825a8133))))) (q (q (q (q (w 0x174c08587350fe2 0x2412340c7850e 0x31a064c3b5012e 0x174c085878301be) (w 0x40e01e802b0192 0x3242e941398a56 0x4e609c852b0fb6 0xafc32485fd1581)) (q (w 0xe6c1d3893b03e2 0x4f614384e31046 0x16ac2bc80df0ca5 0x16420a5c03d027a) (w 0xf409c814b027a 0xe544ed41398056 0x190c24b85fd1042 0xc840e084a90c92))) (q (q (w 0x1f40d6414b850e 0x309c06f814b05ee 0x240a03ec03d0056 0xc840e0815f891a) (w 0xfc20bcc7810f12 0xa1c01e81790ca6 0x37c1f88cba82f3 0x1f4081417b807a)) (q (w 0x26409c817b02f2 0x1f601580050112 0x4bc1fd80230005 0x9240b588b70b36) (w 0x2c6416285f30bee 0x1c443bd87e104b6 0x5ec03e872f0fae 0xf404c82870272)))) (q (q (q (w 0xe002802b0112 0x27a428e83b10a49 0x1f622181251792 0x14cc3e982bf0c3d) (w 0xa1c03e86ef009a 0x7c3c787c50e1e 0x93203ec079062e 0xafc14f4103850e)) (q (w 0x4f422181a50492 0x40c04e804d0dbe 0xafc29986de8273 0x19c438f82490782) (w 0xa1c08187110272 0x27403e8079062e 0x4240ec865080f3 0x21dc062822b0146))) (q (q (w 0x22400f800300f2 0x125a001c02b000a 0x16bc19688211306 0x37c0998819116a) (w 0x1f1c03ec71300f3 0x7c3c987eb050e 0x184c45a40898faa 0x1c4c06f81331032)) (q (w 0x246a084c7c70fca 0x1df408480890192 0x1fac14380050056 0xc3ea801f0f26) (w 0x22408187128113 0x1e4c3f587c7000a 0xe434801f0006 0x1ff2044c37914a9)))))))) (q (q (q (q (q (q (w 0xcb40d3849507ba 0x1c740998a050e96 0x19d441841038fbe 0x6409985fb0e96) (w 0x40c40185d30e3a 0x1ce43b7878701c6 0x1401587df0fea 0x40e001821b004a)) (q (w 0x1c1c09cc1430041 0x1d64392877f08a2 0x4f4329871e82f3 0x5ee012817900b6) (w 0x4042cd80290719 0x17dc124812f04ce 0xb1451388a3116e 0x1f8454f87471632))) (q (q (w 0x1dec12d813d0736 0x1cbc3eb87110ec6 0x9408181a302f6 0x5ee001821b0056) (w 0x7942b880370acd 0xb0c12440378056 0x1c7c01b86df0886 0x5e402d8653018e)) (q (w 0x940818519084e 0x140bd821b0056 0x92201bc0030346 0xa4151859b071a) (w 0x99c13281010bee 0x228c45b812f029e 0xe6c54f8747144e 0x1c443b1877b04b6)))) (q (q (q (w 0x68c01b872f0fae 0xc10d80250056 0xec42db40378206 0x31e23682310c7e) (w 0xf1417186070add 0x1bf431f846d0876 0x12ec40c83bd1022 0x1e1c071871d0fbe)) (q (w 0x40e012876f0f3a 0xc9c32a848d03a9 0x7041d9843f061a 0x18fc19f83f908da) (w 0x19fc4ef88211162 0x206409985af1022 0x1d9c3b187590e0a 0x1da20bdc2810512))) (q (q (w 0x1e42d7867f0c22 0x1d6438288190266 0x121a03cc17b0ec6 0x4cc2d782971042) (w 0x111403041a99032 0x309c085871703ee 0x5ec0bc81a90e2a 0xe32030c02500f2)) (q (w 0x414133846d0036 0x4bc2cf85dd0c7e 0x2814591862b116e 0x11143ec401b8202) (w 0x1dec00d832d0112 0x18439787d70e22 0xac0d1817b00f2 0xd1c1374061804a))))) (q (q (q (q (w 0x11b40e084871332 0x167c31f8679020a 0x4044e8862b116e 0x184081407981c6) (w 0xdc00180050056 0x10ec2b883c480c3 0x204437e863f08da 0x1e1c38e8819077a)) (q (w 0x275c2a541038fbe 0x277c11088210736 0x206409985d30b5e 0x1d643ad87050ed6) (w 0x12b433841058ec6 0x5ec0bc81a90e12 0xfca0bcc43b004a 0x88452a84ad171a))) (q (q (w 0x164400d85d3065a 0x1c443c8877b0fb6 0x10ec0bc872f0fae 0x40c0bd8105018e) (w 0x94002802b0346 0x6e03080370006 0x211c13381fd0145 0x642fd85db1062)) (q (w 0x1fd439c876f0e3a 0x1da201bc21b0fbe 0x52c19081c102be 0x943b1813d0ee2) (w 0x21fc0e0829480c3 0x40e2fb85fb1042 0xef43f787330041 0x86051810b09e2)))) (q (q (q (w 0x84423813d0205 0x9403c832d0112 0xec404341058542 0x18ac3418a891286) (w 0xf0400e822903d2 0x1cbc388813d0fc2 0x68c01b8061020a 0xa8401280050056)) (q (w 0x76001821b0036 0x176c418867504cd 0x1c742e980190bf6 0x1fd439c876f1006) (w 0x68c10d802b0fbe 0xd4139847a806f 0x144c29881b50672 0x84c5e3403585ba))) (q (q (w 0x40c19088310952 0x1b943b480350ee2 0x1dac1de84ed0ba6 0xac3af87630e0a) (w 0x3e40d180050436 0xc00d801d006e 0x2a7c01a825480c3 0x289c42b80a2810f)) (q (w 0x10b454f8823010e 0x10ec0e783cd0736 0xcb452a83170886 0x1c7a043c02500f2) (w 0x2a7c51341038306 0x21c1cd842d0b56 0x110c08181cf079a 0x31c21d82a10882)))))) (q (q (w 0x8c0904087804a 0x2a7c19f8b3f06aa 0xd41cd81010de2 0x1cbc21d81cf1522) (w 0x289a082c7a70fae 0x2d408e89df02ee 0x16442e98105123a 0x21c3d387110fb6)) (w 0x3e401b8061018e 0x94002802b0346 0x74001821b0036 0x3b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711606407),(1,136351724011545),(2,136349643333657),(3,1425561),(4,1728663),(5,9298280538661727887484),(8,94018043199622),(12,71281879755114352782148243267682295833),(13,9150422813660022046745),(14,9150269661033974202393),(15,1581239),(16,2564822554465284505576720908827948542689746966),(18,1491030),(19,9335174031757284933784),(21,1245273),(23,139103993077936),(24,14161649810),(25,114362766647431),(26,626467482502664133881225199730),(28,136904970133618),(29,859166961513258265664530341919),(30,1523798),(31,7969822200590991827094),(32,7084333442459052277791),(33,1058473470613725378),(34,5111746610819134987888069523988512),(35,128655142805639),(36,100615582826610),(37,1121530462466408600),(38,76471716269599640775606386),(40,102814874550419),(41,139103993299061),(43,2332739577330310856679650824142879),(44,106113610743841),(45,309514329630174497402702463008),(46,138555109113945),(47,1135012671697158205),(49,9187532497134846009478),(50,128655813894240),(51,11806781000567619272760),(52,10201727009),(54,842269341948059678),(55,515041695702050591933662904465),(56,14564352115),(57,309519770017737215563647942678),(58,389299645075102643614248539636182877913105),(59,16980123835),(60,164715609056293214608402239853931062886425),(61,106113140531233),(62,2620652001841269034924349775479909378337013785),(63,846779546229506194),(64,3549661868815204458824508392079386),(65,710652844971044110869247524896),(68,4766938245002585091763329097457686),(69,67797768039999964398932169738355474454),(70,270361),(72,1139547607875911832),(73,139101174169633),(75,127005875363990),(76,6863013007482371178521),(77,106114617442449),(78,12550856839),(79,1135035756072149085),(80,1121531011953918104),(81,1425454),(82,9664471073),(83,2028471242300489109506482273075206),(84,29318849468124207614500886),(87,262724076445607648772488292746084145684504),(89,98416492470406),(90,21102593315809458855999822205345799060664980078623),(91,1116995523670524024),(93,16711606386),(95,11806767454028502065184),(96,16980582430),(97,139104597401788),(98,105563586183232),(99,164715609056295690488480747563534778572822),(100,127005875363954),(101,14564114486),(102,5132031519577675714757562707935264),(104,29319808829440772280672285),(105,12886179873),(107,127248039242166956353658935),(109,143611321533501596293037899782),(110,105565598990369),(114,129758144094347),(115,842259452384034912),(117,136903694704794),(118,1035930730847658123),(122,571986937988915038132246913138),(124,12215058583),(125,1098981675721973874),(126,26296534919090934823247901),(128,12618009843414642122777),(129,41873197185626512119358834124607684633),(131,8633945524040234934363),(132,4665253819346968634056115275169817),(134,214770315859922824072605582366658976892848930784739350),(135,9150404801458388541468),(136,9187537021627945992345),(137,86745039725303814443991066),(138,16712007869),(141,1121502421831860254),(143,128655075106870),(145,136901747777566),(147,16712040649),(148,11585343499487813189658),(154,15839133841),(155,9335151508811345649778),(156,213717433028266750145567800494174752727065),(160,571996911774500810861650526272),(162,614076294639919340379128987678),(163,309512515282083774287235506198),(164,105563317084184),(166,579425760603833660335813566555),(167,6491138682434297600114784385359897),(168,11806699869247094652953),(169,1040434330004938867),(170,102814874550386),(171,136904701386927),(172,139104932790455),(173,75264192600701245481934963),(174,96723400680084068257685536),(176,849279763726564758434236071958),(177,1121524965579432110),(178,136903694426226),(181,19647258430245742634549270),(182,10470162465),(183,15975668589031089176608),(184,842273746169585778),(185,1121502420288675873),(186,1058446529491198067),(190,1059735010793124028277760385050),(191,10505725098022843752266862011004689251791003705370),(192,1121525514328563887),(194,37782510941170765541007391),(195,581890458303198084178522620038),(196,100065826226209),(197,623979814954053745647871672346),(198,8671005645374336917638),(199,129205167055002),(200,134155586969714),(201,9187514482736336593010),(202,47150320839994852866514966),(203,2547993),(205,544755279586764154399802687632),(206,136903694704667),(207,9187528006181481627832),(209,12215058455),(210,1053945129424044062),(212,20106885871129542798751118056910741526),(213,3914940843157395123115444261830678),(215,9298194897145512566875),(216,64470093344386203849759068954793607185),(219,18136064199188913963876374),(221,7785444843393597464690),(222,704545),(223,1121508470421954674),(224,12987070831177367224352),(226,71946777681972486200700469567958466566),(227,307039356319764441765715181596),(228,29233222134314316329594321042099601097795785900042),(229,1121523864255873177),(230,8458391237142673787398800298926106),(232,19647110820264355939172374),(238,1042415336882693115867868577814),(239,9298194876801996939296),(240,8670807437506735988794),(242,139101644275869),(243,103372307702606537484328982),(245,136899398475800),(246,864793387331739675),(247,846779546229506199),(248,12986944724889504055321),(249,1116998272919207993),(252,708172733763010338040922243103),(253,401447),(256,1058472918575865991),(257,15168151666),(260,7158178969947429093510),(261,1072108970797933207916078432278),(264,13087801377),(266,1040450825162916016),(267,134705946517679),(268,1098999817731268722),(269,1116992773347090489),(270,100615112966208),(277,15503646784),(280,285857295099459439154265002365190611927062),(282,69822624261714782939488410),(285,12282388594),(287,12550824050),(288,15436218415),(289,842274297670353043),(290,846779546632380530),(291,14094377074),(295,262729393459079590550726792921093025030168),(296,344385862230143264171385650368692571340822),(304,576916632556178036795283791910),(305,1425447),(308,9298023790046016634928),(310,37783211994024354503131168),(314,569510453373242108424310956054),(319,127005338304535),(322,16443170982),(329,2535585955985303265378411156332566),(331,164715609117155299606559870824600372985878),(338,849264650346164774728439889952),(339,7084391983756851855393),(341,55008523116919029867208729),(343,1058466870925951030),(344,58639839069350577887723654),(345,8194885832531708929689356968673312),(346,12654876294568583880726),(347,16712114290),(348,3711990470286728560539865455001631),(350,16443416690),(356,64475265903537215234865257121950482464),(357,10588976087196683132960),(359,284753715345052498618726211606),(360,37783211944481459865616416),(363,16980549746),(373,15237960912789815353375),(374,14351832620417824284678),(375,1400686012351053880),(379,1135009369000501275),(381,1349350269887736214376939605601358411091664922),(384,136355147202680),(385,134155586912370),(386,1841990940500246534),(396,1751918947952836614),(398,19109802627395240610011181250072821792),(399,14942272545964605792262),(402,15089702383366206349318),(403,7626493056676983223126425174900808),(411,100617059246215),(413,8486439133692984574086),(414,824242854582894678),(416,1062198497131167148275352920096),(417,3166841946426044148029137236295895989476368410),(422,106390084357094681826557981),(423,102265050619931),(424,15053106169082507141192),(425,16711819465),(429,136904701452454),(433,9298212955529789431953),(434,14094409842),(437,128656552321162),(438,14315123814493904920648),(441,299610809168236419676719235094),(442,134154512908402),(444,129208120270962),(445,3732416480631746550397719739105311),(446,12282175635),(448,134703195054263),(449,12953264273),(450,704571),(451,1035952722825052335),(452,846809020918869770428819628057),(455,136904701575352),(456,1135044010798678192),(462,574474000631317234551666983027),(463,136904701305007),(464,124257096056946),(466,9187528014428691398808),(468,116562259886225),(470,102814874525843),(471,7626953570371634206016490975977494),(477,1067482319538487494),(478,3579078226246335963158),(479,136903694753906),(480,4612122915974116999197),(482,138555109081181),(490,29319808829438023770046493),(491,8486524694388450672815),(492,1032479775976032704315389599826),(493,15570690193),(500,1044956624149086402),(503,13087473815),(513,1116998272918429726),(521,16376160370),(523,15705333875),(524,83567246057496),(526,15237573608169932406810),(536,34760011924706101771714630),(549,1032479775902164654429017956383),(552,837755300718526519),(554,129208119943282),(555,15168135282),(562,139104932790425),(563,842273745968218226),(569,12618392664777339625542),(571,138554170458236),(574,15436898419),(576,139104932823197),(581,9150449853955188408377),(585,15975272211238770434074),(589,5030513006902465600555706632060960),(590,128655142739998),(592,130307765690538),(597,1139539913509134511),(604,106115422871705),(609,1135043461244567728),(611,12953444512),(613,16980345011),(616,1067482318263337131),(624,1544764912113598486),(629,136349911810141),(631,136904365793394),(633,213862125977646),(634,106115422724241),(639,9298280537013198717104),(652,1597554),(653,136352797950119),(657,15705358422),(659,136903292051570),(663,58639839069350577887559794),(664,1139527816330846322),(666,103366643630194),(667,16980582616),(670,136904701575282),(673,1139547610694648002),(678,1589867979603378208),(679,138546787590233),(680,134155587002482),(688,129207784300683),(696,139102986150002),(697,136352327729185),(700,128658297012282),(701,64475265903537215234865257122017591328),(702,128658296766492),(705,3449143),(706,3514655),(708,102816753614962),(711,129208120131698),(712,15705358426),(715,1121523313761779887),(718,3514649),(719,3547417),(720,96718677800160054364004384),(722,3416349),(724,475406757559489587491872391193),(725,15705358366),(728,29319845736440270149992480),(729,3547423),(730,1139531664621789354),(734,126456722931745),(735,102816082608267),(737,136351924822074),(738,37782326473739374294351901),(739,12953297049),(741,12886147105),(743,76473192157747074961719434),(744,1139531665427153084),(745,1425515),(748,29319845686869884500394006),(750,3547447),(751,10469466139),(753,136345482371159),(754,299616249703454172813558284317),(760,15705358563),(762,869297544634531894),(766,3547457),(767,1179681),(768,11141324945),(775,873798944769122442),(778,1035927976699158551),(780,12618437700773613142038),(781,7674696811760307019912),(784,284755528844466903997535723542),(785,581900129672843494267743715462),(787,284755528881373903497283764246),(790,124804368777350),(791,3383643),(797,299616249518986732075724759071),(805,14564352155),(806,80273610948638),(808,128658297061440),(811,16980476089),(812,34760011924706101771681818),(815,1053968766440915078),(818,1116972981198831736),(820,1135043453391888414),(824,16912195614),(829,1062978719843836079),(841,127008761045127),(844,12885639201),(845,128655746220065),(848,15975443353523980730400),(851,12618090910408166268950),(864,136904701657289),(880,2398346975798534291481),(881,15237947464663163396118),(891,127005875363985),(912,824257148300967960),(918,27808651527870649867649046),(930,12987052816778924843040),(932,12618090910408166268998),(933,16926990787607296603275286),(934,14832705692),(956,864774697379110967),(996,102815746982023),(1020,15705358383),(1032,3383583),(1033,2629919),(1035,1116998272918749241),(1036,10551947470165694996502),(1038,71334297747781722267115552),(1040,3449209),(1041,71334297747781722267123744),(1044,837722313356206107),(1047,36574286124865180886564896),(1048,96723215973969593341706272),(1054,7158178969948368552070),(1057,15839617219),(1059,96722736381154319414001696),(1060,129205167055014),(1061,1121512869139595440),(1062,828762948495417479),(1064,86441553801713007995387935),(1065,708131022280062442320593084447),(1069,106115489980569),(1077,37781330205425513064038426),(1078,102816619372694),(1079,139103993397456),(1080,1044962122311065775),(1082,139103993348298),(1084,1139513522008596634),(1085,80273610948694),(1086,11812552857),(1087,3514721),(1091,873801142584434822),(1094,3416379),(1096,80273610948698),(1098,37783211917454912755327005),(1099,12685074598),(1100,1134987379708313724),(1105,3383607),(1112,3449175),(1114,26599578080260235488083990),(1115,3383639),(1120,819735405792378934),(1122,1040432131183337622),(1123,136351656386614),(1125,3416445),(1131,103366643826827),(1134,106115490054319),(1135,10201784459),(1139,3416411),(1143,1135044010932404326),(1149,127005875364010),(1150,1035891143059628115),(1155,6457108103609828458526),(1156,15503745190),(1158,85768349671451),(1160,136355281420464),(1164,1040455772025577647),(1165,15704899680),(1166,16912711773),(1167,299610809352780439751368302624),(1172,3383667),(1176,12765664862997775466522),(1178,12550873242),(1181,1139539912368390332),(1182,16979525662),(1187,16711999683),(1189,2398324453952576544793),(1193,139104932823228),(1194,100617260572822),(1195,14228791490),(1196,15705358432),(1202,129205167063215),(1214,1135043453593067613),(1219,1396207697464320022),(1221,15503999177),(1224,1117022465396703432),(1227,16712007896),(1239,819750799357165599),(1243,10551929440923711389721),(1244,100061598179351),(1248,27808651491856696322809878),(1262,16443203754),(1263,29319698112917294823981078),(1267,1562802403186245664),(1268,29319845736440270149648410),(1271,9335174018565091754189),(1279,16926990841650492131721238),(1282,26599578080272879938953242),(1291,1121530462130856089),(1292,86441553801710807428620317),(1297,138544975421470),(1299,10551929453568162258970),(1309,12765561280205473407007),(1315,57128644878783260614418486),(1317,136905037242576),(1320,309514329630174497402702397472),(1322,571996609764109550677930729494),(1332,1441249191900184608),(1338,1950094376806318112),(1348,12618009843415447429145),(1355,13651113095330674655303),(1356,15772434637),(1359,86748101947868244244430873),(1361,1288114707726852118),(1364,12765709898993713274909),(1365,16980467932),(1366,35063091961364546388115530),(1368,8523418194081480040614),(1371,4612122915974116933661),(1372,1139532215182966941),(1375,1058448728716075162),(1391,842273747042017419),(1400,12550750362),(1403,846779546028187787),(1406,1135035764461666505),(1411,139104597278925),(1417,1121515617918664857),(1422,139104932921527),(1423,139104597278907),(1424,139104932823227),(1425,3579060207452397232153),(1429,136903694917815),(1432,139103993200745),(1435,616563959642325039907743424544),(1436,9298212982471246872743),(1448,13960265803),(1459,106113610784913),(1461,15975290227836303171606),(1464,102816082509963),(1467,1139539912905294018),(1471,14564352146),(1475,16711999704),(1477,129206576586950),(1479,11745443985),(1480,1058449279075868826),(1486,127008157278374),(1495,136904701657254),(1498,12617969311018801094687),(1499,12886081569),(1503,284755528881373903497283764250),(1511,12550873258),(1514,138548934877277),(1515,837755298839748666),(1516,6715317457704702402614),(1518,9297978721614351261750),(1522,1058470170803527855),(1523,1058448728514551943),(1526,127005405601927),(1532,16443203723),(1544,34760011924705551143452694),(1553,129204428857483),(1561,14564303000),(1565,1053944579198673031),(1570,1540294300922478614),(1575,129205569806511),(1577,128103306305670),(1584,9150404784419448447030),(1593,102816686727318),(1599,1040432681274720431),(1603,11437499272096421175318),(1605,139100771729562),(1607,1121523315976356014),(1611,101167352037523),(1619,100065758928919),(1637,11437373169657520111647),(1656,136905574113464),(1661,15772262570),(1667,11437274089915626496022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076497 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x71201bc5f50eb5 0x4040518023040a 0x18fc2d988b703f2 0x202c38e81c10c92) (w 0x1dbc3ce80e300ee 0x26ba030c2a1004a 0xb5427a811d1722 0xef42d986e5136e)) (q (w 0x7040d187050c92 0x94015875b006e 0x21e00e801b0006 0x1e5406281390e11) (w 0x313c080c2810e4e 0x38c150802b0042 0x28a010c281004a 0x2240104105989e))) (q (q (w 0x38c1408079065a 0x140158061010e 0x7400d8003004a 0xdc08385d28043) (w 0x202a01bc75b0ed6 0x200c03b85d3020e 0x1dc08140618f3a 0x31c22084430202)) (q (w 0xdc07180610502 0x94002802b0042 0x7400d82a10006 0xde27881048043) (w 0x18600284550fb2 0x247411082d301e9 0x1f6c2c880c70ba6 0xa04071807700c2)))) (q (q (q (w 0x1e9c3ef87630f22 0xac00d801d0042 0x6e0018025000a 0x1f543be807d0211) (w 0x763b28281004a 0xafc4ab85310fd9 0x1b8454f85a90de6 0x1c4c40c813301fa)) (q (w 0x7448d80650f26 0x38c3ea87ab0efa 0x7601287650502 0x86423881303f1) (w 0x11543f284f10146 0x1863b280250e26 0x1e4c22a80370fc9 0x2ac452a403780c2))) (q (q (w 0x1d2c54f832d034e 0x1bcc4868a19140a 0x1c4c07182810faa 0x6d45588a9e80c3) (w 0x39c51386930672 0x1c4c03080b5023a 0x246c4ac80650f26 0x1d94140801d006e)) (q (w 0xac00d87ab0fd6 0x2340018025000a 0xb7404e81868007 0x59c40c811d0d8a) (w 0x1a9c10d862b0b66 0x1b3436d86cb04a2 0xc01583bd0d76 0x10fc5988326800b))))) (q (q (q (q (w 0xe6c1fc846d0766 0x2084458863f067e 0x16bc40888b513be 0x6e2ad88190266) (w 0xbba00ec09d0099 0x8a409b82650a3a 0xa5c08e88790576 0xb7400e86c303e6)) (q (w 0x1b4c002801b0d8a 0x1b1c36686db0d96 0xac36783bd0d76 0x91410d40058006) (w 0x15ec15982bf04ee 0x8c3628319063e 0x20641fd8131025a 0x16cc45b88cb02ce))) (q (q (w 0x192431f86410bfa 0x1b7422081c10c4e 0x1afc369802b000a 0xc36786c70d9a) (w 0x27a421d84ca800b 0xedc01586c50266 0x9c463980030d9a 0xc35e80d504ee)) (q (w 0x1174029401d8346 0xe6c4ab86bb105e 0x138c362882307aa 0xac1db801d019a) (w 0x1b1c36686db0d96 0x1c84138401d8006 0xc0d180d504ee 0x192415f8a74806f)))) (q (q (q (w 0xe6c1d384711276 0x7401b84e31046 0xc36386db0056 0xc7454b8748803b) (w 0x22dc22083b70a3e 0x1360e0863f1252 0x1b1435d817108cd 0x13401b805b0782)) (q (w 0x3540d1801d0dba 0xac3688419000a 0x12ec36d86cd0d7e 0xc36786bd0d8e) (w 0x22c41d783f8800b 0x16bc00ec8210b06 0x18ec0e685ac806f 0x68c42881330036))) (q (q (w 0x1b3401586cf0d7a 0x1b4400f86c30db6 0xc00280770d8a 0x13200dc0050126) (w 0x12ec36d86bf015e 0x34435d801b0dba 0x1b3435e802b0da2 0x1400f86c30d9e)) (q (w 0x63c13140538006 0x8c08e86c5038a 0x22dc0b3881907f6 0x704324863f0b66) (w 0x5a45b380688047 0x34435d80530046 0x1b4436786bd0346 0x7c361801b0dba)))))) (q (q (q (q (q (w 0xc366802b000a 0x1b542658c7e800b 0x86c21d84ed0ba6 0xac128862704ee) (w 0x1436b86cd0db6 0xc36784190da2 0x174c13f86d48037 0x1b1c36b801b09da)) (q (w 0x190200dc003000a 0x14e22081c107b2 0x1b3401586cf076e 0x1b6c28f80050dae) (w 0x1b7436884190006 0x6e00186c70036 0x3e40d480350d89 0xef435d80c903e6))) (q (q (w 0x6c36d86cb0056 0x1b3c36384190da2 0x13b436a85d30d7a 0xd600180050dae) (w 0x3540d1823b1189 0x13b42e986d5006a 0x6c00180050dae 0x20c40fd8cca806b)) (q (w 0x1b540a686c303e6 0x192427685fd0bba 0xac36786bd0382 0x1b1c00286d70d9a) (w 0xc01a86dd0036 0xc0a480030da2 0x9dc12788dc8037 0x146c0688a550d76)))) (q (q (q (w 0x88410786cf0da2 0xac27685d30daa 0x1b0c36b86db0d9a 0x68c35e8005082e) (w 0xd600d801f0006 0x1b1417f82770351 0xd436d807705c6 0x1aec0d185d30442)) (q (w 0x1af401586d101a2 0x1436b86cf0d9a 0xc00d801f0d86 0x19245b586c4806b) (w 0xd436e81c1020e 0x1b3c36886bd0346 0x1436b802b0ba6 0xd600d801f0006))) (q (q (w 0x1436b84c70ba5 0xd40b4801b0006 0x2aaa002c0bb0007 0x6e00185390096) (w 0xd63bd80730f11 0x18604b80b318fd 0x13f436083350775 0x89c1f583a9084a)) (q (w 0x12c41c88cf1071e 0x40308003128e 0x135a034c0030522 0xc92039c4f7040e) (w 0x18fc1fd808b0662 0x16bc40880831162 0x1aaa03cc0030056 0x1cbc1cd80750c36))))) (q (q (q (q (w 0xd442bd40758fae 0x17f4465830505da 0x1924320832f0662 0x1e403a81f11646) (w 0x8340e981b7025e 0xfb412e82e700e6 0xcac1e58b2b07d6 0xf406f84b718a6)) (q (w 0xb1454c82910002 0x1f5c39780030016 0x66c13440738f4e 0x45410982230086) (w 0x1cc27f80ab132e 0x25464b823904e2 0xa4c3d387d91122 0x264000800b1532))) (q (q (w 0x37c01a80030522 0x5d423e802b007a 0xc148801b00d2 0x2c0ef80a28017) (w 0xac00d803500d2 0xa4404c803d01be 0x18842c8400b8006 0x9c17284b10afa)) (q (w 0xa440158539163a 0x174c022401b8006 0x11da013c48900c2 0xd401385910526) (w 0xac148800b0036 0xc000803d01be 0x1f5415a877c8017 0x37c015800b188a)))) (q (q (q (w 0x722005c005007a 0x167c13d89b70262 0x1c943bf85fd0b66 0xb3c31587590ee6) (w 0x72200dc0df0d4e 0x4bc2ce85850be6 0x321c4ff85db1146 0x1d8c3bd827b045a)) (q (w 0x6c39787d70f22 0x84c425401b81be 0x91c2fd83e105ea 0x14f467880191866) (w 0x1dcc392877f04f6 0x146401587590efa 0x4a2013c003056e 0xdd42aa82290932))) (q (q (w 0xfe41d882470606 0x16b42d7888d1162 0xac01381331032 0xc15b803d01be) (w 0x3c0f18160804f 0x91c1d88b7f07f2 0x1d8c13d853d19e2 0xadc06f80270f22)) (q (w 0xf4005801b0072 0x1e62013c0030056 0x28c2e9876b0556 0x2c00d8039004e) (w 0x9e001802b007a 0x176c021c98702dd 0x9ec23680190c92 0x1dcc392877f03c2))))))) (q (q (q (q (q (q (w 0x37c3ac877d0af2 0x9d43c94019807a 0x8a468380ca808b 0xec412383750aae) (w 0xac2c188b107f2 0x62034c003056e 0x6601e80df1032 0x1de40a781970391)) (q (w 0x1cbc3eb87630ef6 0x13e06f89b7009e 0x206400c81510eb1 0x1a42fb85af009e) (w 0x6c06f8027008a 0x2e015803d0016 0x31cc1f7838119e1 0x21ea00cc0030522))) (q (q (w 0x28c0ec85610486 0x148c14887cb09e2 0x18844ac401b8002 0xeb4311857d0b22) (w 0x9c446f80f70162 0x40158291046e 0x11f400d847d0006 0x6bc31340278006)) (q (w 0x1f943ec8543008b 0x1fe42788a990f66 0x37c013804f8146 0x11f4001802b0036) (w 0x211a00dc00b0032 0x22c42f986190712 0x32c0fc85af1022 0x2c001802b0302)))) (q (q (q (w 0x9e00d8ca7004a 0x1ce67880a1071d 0x10941f6823d0179 0x3ac5b8801100e2) (w 0x56a038c00315e2 0x47445a832d0962 0x9c20b86c100e2 0x329c01280030056)) (q (w 0x2c0a9801b01f2 0x2f3c2678a4a80e3 0xd6c2528073072a 0x252a03ac0030962) (w 0x1d40d3804103fe 0x12c464789970196 0x28c00d800b0006 0x6c0018c8f082e))) (q (q (w 0x2c8423b404180e2 0x2564313843b0882 0xc01580270b22 0x6c65380250016) (w 0x10423e804f0082 0x329c01280030056 0xe942aa401b8036 0x474075893507c2)) (q (w 0xfe431585b3136e 0xac15b85270762 0x1465380250006 0x602013c01b0016) (w 0x13bc2f88abf0c96 0x6c005823f0a4e 0x542005c0270006 0x1403487690bee))))) (q (q (q (q (w 0x28c27887cb01be 0x2c05184f10f2e 0x19c2005c01b004e 0x1c042e9831d0182) (w 0xa44030401b8e26 0x321c38340018002 0x189c31585dd0246 0x1c140d1827b1512)) (q (w 0x1c4c244801b0002 0x1c24388870f076e 0x6e00580030056 0x2f9418c82c90e0d) (w 0xd8402a85fd1196 0x192432080d901c2 0x70431385b113d2 0x28c060871f0ce2))) (q (q (w 0x1c5c1db85ab09e2 0x1c3c38a87010e12 0x6c23e87110e26 0x6e00580030056) (w 0xadc2098b07037d 0x94c025402792a6 0xc15b80270186 0x7040348642804f)) (q (w 0x304002871f0346 0x1c3c00187130056 0x2c384801b0e22 0xa6c048400b8b96) (w 0xd43be401b8006 0x1c4c5118626806b 0x133401981b88083 0x58c1a98127173a)))) (q (q (q (w 0x165c039838f191e 0x2c001829b003e 0x1f9402287d88067 0x32c1a0817c808b) (w 0x247401a85570bbe 0x88416f82d304b2 0xa6c012802b11ba 0x7c0d1801b0006)) (q (w 0x68c02284f10146 0x6c00f80250056 0x28a022c0330016 0xbfc46e82250482) (w 0xa6c6198413037e 0xcc00183bf056e 0x2a019c0450016 0x2e019816900b2))) (q (q (w 0x28c36281850db9 0xc0008019163a 0x600586cf0d7a 0x10ec22089530db9) (w 0x45400081a30c4e 0x2c36786cd0006 0x1b4400184b10056 0x600581490d8e)) (q (w 0xd840998be50d89 0x1b7200cc5b113d2 0x6454c84410a86 0x13c427680a30dae) (w 0x1af436886cb0006 0xac36686cf076e 0x52400086d508fa 0xcd41cc40018016)))))) (q (q (q (q (q (w 0x3c212895706d6 0x30cc1238b7f07c2 0xadc01c853d19e2 0xc000800b0d96) (w 0x8c01386dc8033 0x1b0c0d184ed0dae 0x524368802b000a 0x6436a86cf0002)) (q (w 0x600586bd0d9a 0x110436280770db9 0x1b3c3668627059e 0xac35e81730346) (w 0x7c00586d10006 0x41c36240058002 0x1b5c2d985d310a2 0x1b740e080230c92))) (q (q (w 0xac35e81a30036 0x400f86c30da2 0x2c36780050d9a 0x6005800303d6) (w 0x1f52001c03703f1 0x17cc0ae40059052 0xf419e886c8017 0x5d430740198002)) (q (w 0x1c0d989090037 0x170c01a40238002 0x3542df856b007a 0x25c3078285112e) (w 0x105c438820f09ee 0x1c0d989090046 0x9443c440278002 0x122c3ac804d01de)))) (q (q (q (w 0x170c3c387730e4a 0xaba015c0250ef6 0x1c8c18e804d0876 0xce20484bb0ec6) (w 0x1862001c0ef0005 0x7e400185af1162 0x16d43b8400381de 0xc74026843b148e)) (q (w 0x102400187630e46 0x12ec01581d9016e 0x942448001000e 0x94401a402b804e) (w 0x1dcc245875901de 0x943bd85c30f0e 0x4ec275872c806b 0x4943964037823a))) (q (q (w 0x14464586fd12fa 0x2dc41e823d006e 0x102407783b70f7e 0x400388c70bc6) (w 0x2a8c1584037804a 0xef4315810f0b66 0xe601286a704a2 0x47409d8bd913d1)) (q (w 0xfa022c23d1916 0x235c57b8bcf0332 0x114460883d171e 0xdc16d803901aa) (w 0xac20b8693006a 0x1d6c3b78001000e 0x1d8c1db875f0196 0x14a01cc027004a))))) (q (q (q (q (w 0xe43b8403f98c2 0x1d8c3b583b7007e 0x1a4c01a8037004a 0x4003802b082e) (w 0x740f34039804e 0x173c578401d9162 0x11b408e843b16e2 0xb6c2d7864302ce)) (q (w 0x22c400e8618808b 0x2bc40288010803b 0x190c2368045123a 0x16bc0b3811d16e2) (w 0x74025c001000e 0x9401b803901de 0x1c01584170d26 0x9e01380350002))) (q (q (w 0x6cc484801b0001 0x15ac435805c8037 0x23ec142889703a6 0x21c410784f70426) (w 0x6cc115801b082e 0x178c0998001000e 0x1a84315402b870a 0xb3c01bc3fb0fc2)) (q (w 0xa1444b80d50ad6 0x13dc1968213012e 0x105c4388919041e 0xac0d983850036) (w 0x6e00080070456 0x4cc3fa836d0e59 0x102420380ef076e 0xae1c288c70bc6)))) (q (q (q (w 0x1f82019c0330edd 0x1e442fb85a102ba 0x3bc167801d0fbe 0xac0198039870a) (w 0x1c0fb84bb09e6 0x6c1c284890002 0x7742d7402b804e 0x3bc11683b710a2)) (q (w 0xce1c288c70bc6 0xfc37281e50ee1 0x1d7c3b583b707aa 0x7943f0403f8ec6) (w 0x17dc13e85a100ce 0x743ef87910f4e 0xa8401f80ef059e 0x105c019898b070a))) (q (q (w 0x6e013801b0056 0x8b41db847500ad 0x7dc46385e30066 0x761c28001000e) (w 0x1df4002886b0fd9 0xa1444b81d70ad6 0x23ec27b81d30c1e 0x105c438820f0426)) (q (w 0x400381b30046 0x7416740238f56 0x1c25d80210efa 0x1d9407787d50002) (w 0x10ec396401d8f8e 0xb6c0f285d1121a 0x822010c7ab0faa 0x147c44a86f301ce)))))))) (q (q (q (q (q (q (q (w 0x400380210fda 0x3bc3ea83b70f56 0xb3a010c7c70eca 0x262c010877d0066) (w 0x3bc00e84170d26 0x1e4c0118765102e 0x6c3e387eb0faa 0x2e1a00dc001000e)) (q (w 0x7600089470222 0x2ae424040218036 0x9e0658b868047 0x1e22015cb870035) (w 0x292c58984e90096 0xe6c1ff8001128e 0x22c4220863f08e2 0xffc3538627116e))) (q (q (w 0x3bc20b86930056 0xe7c0128021004e 0xae00080070036 0x12c19688b108e5) (w 0x12c45c3849f07fe 0x105c349802b0ef6 0x94010802701de 0x4003801b073e)) (q (w 0x281408e839c8057 0x107c1968215022a 0x12c45c3849f07fe 0x94013802b0efa) (w 0x8420b86c1073e 0x9e00d8001000e 0x3bc11684e108e5 0x69c1ff80cb065a)))) (q (q (q (w 0x12c45d78b87093e 0x940108417004e 0x4003801b073e 0x10ec55586708037) (w 0x1c0424484bb063a 0x1c4c38784090e22 0x3cc48340218036 0x1c1c00081b3034a)) (q (w 0x127c06b8642804f 0x1794221832d0e8a 0xce09d80508057 0x1b7c16c8af7002a) (w 0x1c1c01387050056 0x1a4c388870f0e1a 0x79438f4027882e 0xae386821314a2))) (q (q (w 0x127c20182610e09 0x83c28d81a7093a 0x9c1ea86df0056 0x102401084171316) (w 0x1c2400080070e3a 0x1c3c38883b70e26 0x9e00e80218036 0x3a4078805501b5)) (q (w 0x19642188ab7166e 0x84c338871f0082 0x8544ab89ef065a 0x32c58983e9093e) (w 0x12c424e83ff083e 0x105c3608baf170e 0x1c3c3888021004e 0x1c3438087090e26))))) (q (q (q (q (w 0x63a00dc0010036 0x40038201054e 0xab2010c01b01a6 0x7740e980278bce) (w 0x15c1b0847509b6 0x3bc01d822d1262 0x1a640c483b70266 0x12ec01080dd0dee)) (q (w 0x6f4000800703ee 0x8600d8573176e 0x1c30088870469 0x1324013402b8002) (w 0xec116893103ba 0x3bc01580dd0266 0x1a4c34c8189076e 0x8434d84170dee))) (q (q (w 0x6f400080070ae6 0x6c1088bb701a6 0x8425883da8043 0x6c5db8001000e) (w 0x2e3c28d84d08043 0x88c1d58601026a 0x2edc013c001000e 0x78a00ec01d0036)) (q (w 0xeac106808f00d6 0x1c24036801d0446 0x5a40698bb70042 0x6e00080070036) (w 0x200cc0190049 0x4426d401d8c1e 0x72a009c0130626 0x86589829d033e)))) (q (q (q (w 0x2015c0010eee 0x34009403b8042 0x138c421801c801b 0x1ddc30740138ac2) (w 0xdf444c401d8002 0xb14393403f8002 0x102428f804d05a2 0x419b803e8083)) (q (w 0x43d3860e807f 0x193415c821c8097 0x419b844106fa 0x6402583b7003a) (w 0x743d5860e803b 0x11f42b08013007e 0x4e00080070036 0x30444e084910e2d))) (q (q (w 0x1d8a00ec3b7155a 0x1e442f187df103a 0x147406a849b003a 0xb9406780c30232) (w 0xd7421d874d0cae 0x150c43789911556 0x210c1b0839316ee 0x6454c84e310ea)) (q (w 0x1c00d847d0ac2 0x1c1a00ec0130002 0x3bc1494035806a 0x231c204805d0e3a) (w 0xe45ee89e8807f 0x13438f404b8266 0xfc02587010e3a 0x1d8a025c4bb076e)))))) (q (q (q (q (q (w 0x12c38885e30072 0x11f42b08019006a 0x4c00080070036 0x8b40bf4013803a) (w 0x1584006860e803b 0x4003801b08fa 0x340108012806b 0x6c23e8a990ac2)) (q (w 0x72009c001000e 0x1f943be8765076e 0x4c3ea8713000a 0x158400c84bb03ee) (w 0x4003801b08fa 0x19c45df4013806a 0x32c00187110e26 0x2dc067811907fe))) (q (q (w 0x4743e48be7005a 0x2bc40c688490396 0x19ec2558bcf0942 0x6401a801303b2) (w 0x1c2b0800d1532 0xe00d847d0002 0x1ffa009c4cb12a9 0x10ec22089550996)) (q (w 0x416789e901aa 0x110415c40198266 0x1ff42ac815911de 0xa3c00c83ff0812) (w 0x1e5c3ec88fd0f02 0x6601e80010e2e 0x11dc21d80d50025 0x102402089e9059e)))) (q (q (q (w 0x4e09983b70002 0x164423b809f0571 0x7941ea86f8803b 0x2c7429b84b707fe) (w 0xedc0098803003a 0x16ac2bc85910f6e 0x6c00c84ed0ca2 0x6c4ac803d0006)) (q (w 0x444ee40138006 0x19940eb80b68023 0x285c5fc80108033 0x3cc1ff84090032) (w 0x15f2008c00110da 0x197c31081d715be 0x35407980110b22 0x1c291804710da))) (q (q (w 0x6c00989590002 0x3bc08f40118006 0xc02009c5ab0c2a 0xffc20484770a6e) (w 0x16ac00982cf0526 0x6c01285790b22 0x6c4ac80110006 0x67439640198006)) (q (w 0xc0429b84770882 0x256400c83ff0812 0x16441db80130b56 0x44012801b0006) (w 0x22c40228476803b 0x7431386a70882 0x25642c885ab0026 0x1c00880250032))))) (q (q (q (q (w 0xe001801b0002 0xeac037800f03c5 0x9a007c001171e 0x844008ca990076) (w 0xc00d847d014a 0x1a6c27685bc8027 0x4e001801b0026 0x1eac5db801112b1)) (q (w 0x6c23e80030026 0x1dc442887888007 0x2f544f440118fc2 0xedc3b288c7005e) (w 0x4e001801f004a 0x3bc0d58bd70e59 0x7c01283b70026 0x1dea009c34f0006))) (q (q (w 0x4c3b189b90356 0x55c1108965069e 0xc00f80010b8e 0x5a404d85fe8033) (w 0x170a00cc0030032 0x941db89e9007e 0x1f840868a268037 0x1f5c3b189b90ef6)) (q (w 0xb8448e801b0e5e 0x3fc14c885b0b2e 0x19400f802505d2 0x42e3834f0032) (w 0xc00084b90006 0xc000806500f6 0x6600080070032 0xafc4dc81950ef5)))) (q (q (q (w 0xec2e3885b0026 0x7c611800d1532 0xc110820d03a6 0x4003801908fa) (w 0x83c03184c2801b 0x88442d82e11876 0x34009c001000e 0x2006c0030032)) (q (w 0x5b400640198706 0x400185c70032 0x1c25c8002801b 0x1c72006c00d0002) (w 0x1c7c1ff840908ca 0x8b422185c507aa 0x1c1438386df076e 0x7c01287130e22))) (q (q (w 0x400185c7001a 0xc03d87128033 0x6400dc001001a 0x19041ec804c8033) (w 0x1c74334834d0812 0x46c38f8671076e 0x1c0438885c70dbe 0x3400f80250e26)) (q (w 0x1dc1508001000e 0xe00d80030032 0xffc0b2400d8192 0x1144373878701a2) (w 0x43be877b0eb2 0x20200cc03d0006 0x1b9446382c30886 0x6e1a78001000e))))))) (q (q (q (q (q (q (w 0x43c37e84090351 0x1fd41a1401d81de 0x9f417985d90342 0xb0c22180d10152) (w 0x16942f9801d01fa 0x3bc51385ad1022 0xd3c01e80030036 0xa7415b8cf08037)) (q (w 0x3f200ec0030002 0x1d8c37887df04fa 0x205c07e86f2803f 0xf400f801b0eca) (w 0x3400c801d0037 0xc0628001000e 0x8342f98a68803f 0xb5c0ed881100be))) (q (q (w 0xdd42f8862d02ce 0xe8442680d50012 0xa3c1be80490476 0x1c1a780030002) (w 0x255c5c540218002 0x64450285f1065a 0xffc065841f1626 0x6400d8165056e)) (q (w 0x14641a7803d0002 0xc062801f0042 0x400680068033 0x170c13687888037) (w 0x17200fc77d0ef6 0x4cc1bd88b5058a 0x842f180368043 0x7b41b9879c8043)))) (q (q (q (w 0x8601e80210f26 0x8419684f90731 0x84c28e82d7003e 0x76c106837509ba) (w 0x242f880e506d2 0xe84426862d01aa 0xa3c1be80490476 0x6c00080070006)) (q (w 0x5200dc0030176 0x2a64349898b0376 0xc1bc858f0ac2 0x1924103820a802b) (w 0x12cc3a284a50a06 0x79421d8335074e 0x7e07780030ae2 0x70411882eb0c7d))) (q (q (w 0xc00f87890882 0x8601e80ef0f0e 0x82016c5dd0085 0x1d643b9848b0b86) (w 0x146400080070efa 0x8600180190036 0xcd41d38b511475 0xc2b881e50876)) (q (w 0xd6162844a805f 0x16b4473802f00ba 0xde00188c710a6 0x15c4017843b13cd) (w 0xb1404040398006 0x4003880b078a 0xd4008403b8266 0xc32486410b66))))) (q (q (q (q (w 0x9f414b4011807a 0x7043b887f701de 0xe401d8011006b 0xf40018519006e) (w 0x7043cf40378266 0x102440880390c7e 0xdc3ad879d10a2 0xde0018519007a)) (q (w 0x1e7422082cb10a1 0xba01cc79f0eb6 0x51c2d687ed11ce 0x1d9440b80ef10a2) (w 0x146401e80370f26 0x112c2d6402f8006 0x231c02e8853058a 0xd401d40378006))) (q (q (w 0xf40018011006e 0x4601e80390266 0x6400d802f0041 0xcfc01480a68043) (w 0xfec5da826708e2 0x113c09788a310fe 0x5ac2f985fb054a 0x9f416285a1123e)) (q (w 0xa400f87e08053 0x1dec3ef85e304fa 0x1f5c3ea87631372 0x1c01087910e5e) (w 0xc28c80190002 0x154200fc01b007a 0x15c416b80c30be2 0x1d12010c00305ca)))) (q (q (q (w 0x18ac3248bb5085a 0x170c07782fb005a 0x1dcc3bf87870916 0x1c001877d0eb2) (w 0x42017c03d0002 0xbc00f80190042 0x2c3f640118036 0x3bc42881471022)) (q (w 0x1d9440b87eb12b2 0xf401780110f26 0x71a005c01f0036 0x11c43a2833f079e) (w 0x18ac32483fb176a 0x178c13e8029005a 0x1d8c4dc877b0fbe 0x1e4439787d70faa))) (q (q (w 0xf400080070016 0x2e00d80190286 0x7041b386e30c7d 0x6443c483a30be2) (w 0xadc010802b07fe 0x1dec001800102ca 0xf43ac80ef007a 0x2a008c77d003a)) (q (w 0x28140c5401f803a 0x1aac18c81b08043 0x4ac17b872f0fae 0x140f68133025e) (w 0xcec19680170042 0x140410982230732 0xd9c272895703a6 0x64401185f119f6)))))) (q (q (q (q (q (w 0xffc210841f1626 0x40038165056e 0x440018519007a 0x6400d800b003e) (w 0x1c013800e800b 0x34c0b4800b8002 0x3e0028bb70422 0x88c1c34011803a)) (q (w 0xadc20f81910752 0x5e001800102ca 0x2edc108800f0022 0x160008007000a) (w 0x1c2416184430289 0x1534281400f8e26 0x10ec25983a708da 0x3c36f857103ca))) (q (q (w 0x34201805b0e3e 0x1c2400080070006 0x1c4c38e84090e1a 0x1401e87070e22) (w 0xb5c136871e8023 0x3941ba84dd0a3a 0xe8430780090be2 0x41be80490476)) (q (w 0x1024388870d0006 0x16aa00cc71d007a 0x1c7c16b82e50186 0x100c007805b0dbe) (w 0x400380110032 0x1c1c38887090006 0x1c4c01e871d0812 0x2c5db400f800a)))) (q (q (q (w 0x1c34007816901a6 0x3e00e800b800a 0x1c7c1c3821314a1 0x107c0c8893d12ae) (w 0x40b282b707fe 0xc2a087110e1a 0x1c240008007001e 0x2c00287070e26)) (q (w 0x2edc00780168023 0x14386800b0022 0x2ce2002c001000e 0x54107820305c2) (w 0x1464000822110b6 0x1400080070006 0x202c2a780d08017 0x80a007c7710dfe))) (q (q (w 0x4c43e8911099e 0x1c001822110b6 0x46002800b0002 0xc00582210325) (w 0x440028001000e 0xb5c10c8b1e800b 0x2862005c00305b6 0x200c16681250226)) (q (w 0x102402e871d0dfa 0x247401285e3118e 0x3c554810e8023 0xd940a282f10762) (w 0x3140698025057e 0x2141b1400f8006 0x108c08b81190332 0x3ec15e895715fa))))) (q (q (q (q (w 0x14d403f81ef015a 0x542c4823f001a 0xc002800b0a32 0x1d8a009c001000e) (w 0x3c0a283b1176a 0x18bc00982bf06ca 0x192431f85fd116e 0x9400a801108da)) (q (w 0x146406280d3001a 0x14001800b123a 0x18da007c001000e 0x102421b871d0926) (w 0x4601285e3118e 0x208421b85450fbd 0x11b431f86430c5e 0x10743b840118022))) (q (q (w 0x151413e86790ec6 0x441e284091046 0xdac01883750a3a 0x12a45db839906c2) (w 0x129411184f709f6 0x47419c8bed036a 0xde40aa8af70a5e 0x2c16c83170282)) (q (w 0x9422b823f0066 0xc0078005001a 0x552005c001000e 0x74005400f8006) (w 0xcc5bf81648017 0x4600180010a4e 0x2409f886d01d9 0x85c55f83750172)))) (q (q (q (w 0x422b823f0be2 0x1400080070006 0xf5a00ac00b0013 0xc22b823f05b2) (w 0x140058015002f 0x1faa005c001000e 0x1e4c00e8013017e 0x1bcc50c88110be6)) (q (w 0x1c4c3ea800d0eca 0x1f1c000800701a6 0x2edc0e840138016 0x205c5f682130446) (w 0x3c008852f023a 0x3bc3d5879305b2 0x14001800d0eca 0x1c4c3e38001000e))) (q (w 0x24001c0130016 0x1c00b80048013 0xe00180090002 0x1400084b9000d) (w 0x6 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h7 h55 h59 h61 h90 h95 h103 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076497 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4159,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u55 Z1142 55),Z2224,Z3632⟩,⟨(R u7 Z357 7),Z1404,(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨Z569,(R (R Z1655 u95 95) u128 128),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z3961 u79 79)⟩,⟨Z790,(R u98 Z1936 98),Z3328,Z4059⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z1217 120),Z2269,Z3706⟩,⟨(R u1 Z420 1),Z1447,(R (R Z2642 u119 119) u123 123),Z3902⟩,⟨Z620,(R u98 Z1731 98),Z2968,Z3981⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2034 u39 39) u56 56),Z3445,(R Z4081 u107 107)⟩⟩,⟨⟨Z176,(R u90 Z1271 90),Z2332,Z3759⟩,⟨Z460,Z1502,(R u55 Z2704 55),Z3922⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1801 34),Z3071,Z4019⟩,⟨(R u18 Z971 18),Z2089,Z3498,Z4101⟩⟩,⟨⟨(R u65 Z238 65),(R Z1362 u31 31),(R (R Z2376 u109 109) u112 112),Z3820⟩,⟨Z521,(R u90 Z1539 90),(R Z2776 u56 56),Z3941⟩,⟨Z722,Z1852,(R (R Z3199 u61 61) u64 64),(R Z4039 u107 107)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2145 98),Z3585,(R Z4132 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4166,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1177 u95 95) u119 119),Z2229,Z3639⟩,⟨Z399,Z1414,Z2594,Z3873⟩,⟨Z597,(R u34 (R u1 Z1663 1) 34),(R (R Z2933 u59 59) u61 61),(R Z3966 u79 79)⟩,⟨Z795,(R u98 Z1943 98),Z3341,Z4064⟩⟩,⟨⟨(R u1 Z104 1),Z1235,(R (R Z2274 u107 107) u112 112),Z3722⟩,⟨(R u1 Z426 1),(R (R Z1470 u31 31) u61 61),Z2647,(R Z3907 u107 107)⟩,⟨Z628,(R u98 Z1739 98),(R Z2990 u26 26),Z3989⟩,⟨Z922,(R u103 Z2044 103),Z3458,(R Z4085 u112 112)⟩⟩,⟨⟨Z194,Z1280,Z2339,Z3764⟩,⟨Z486,Z1510,(R u55 Z2716 55),Z3926⟩,⟨Z695,(R u34 Z1813 34),(R (R Z3094 u59 59) u64 64),(R Z4024 u109 109)⟩,⟨(R u18 Z982 18),(R (R Z2116 u107 107) u109 109),Z3524,(R Z4116 u107 107)⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1367 u31 31) u59 59),Z2448,Z3833⟩,⟨Z528,Z1606,(R u120 Z2793 120),Z3946⟩,⟨Z777,(R u103 Z1894 103),(R (R Z3224 u125 125) u128 128),Z4044⟩,⟨(R u18 Z1081 18),(R u98 Z2154 98),Z3594,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1181 u71 71) u95 95) u119 119),Z2233,Z3649⟩,⟨(R Z404 u71 71),(R u90 Z1424 90),(R u55 Z2606 55),Z3879⟩,⟨Z610,(R u98 (R u65 Z1689 65) 98),Z2946,(R (R Z3971 u79 79) u109 109)⟩,⟨Z815,(R u98 Z1950 98),Z3385,(R Z4069 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1256 u26 26),(R (R Z2297 u47 47) u61 61),Z3735⟩,⟨(R u65 Z443 65),Z1479,(R u120 Z2678 120),Z3912⟩,⟨Z633,Z1766,Z2997,(R Z3999 u112 112)⟩,⟨Z960,Z2064,Z3465,Z4091⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u90 (R u82 Z1323 82) 90),Z2344,Z3774⟩,⟨Z498,(R Z1525 u26 26),Z2736,(R Z3931 u112 112)⟩,⟨Z701,(R u98 Z1828 98),Z3117,Z4029⟩,⟨Z995,(R u34 Z2125 34),Z3560,(R Z4122 u107 107)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1390 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3841⟩,⟨Z532,(R (R Z1629 u31 31) u64 64),(R u63 (R u55 Z2824 55) 63),(R Z3951 u109 109)⟩,⟨Z781,(R u34 Z1910 34),(R Z3229 u128 128),Z4049⟩,⟨(R u18 Z1089 18),(R u98 Z2163 98),Z3613,Z4143⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1190,Z2241,Z3690⟩,⟨(R u1 Z411 1),(R u90 Z1432 90),Z2624,(R Z3897 u79 79)⟩,⟨Z615,(R u34 Z1714 34),(R (R Z2961 u123 123) u125 125),(R Z3976 u79 79)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R u103 (R Z2007 u71 71) 103) u119 119),Z3432,Z4074⟩⟩,⟨⟨Z158,(R u90 Z1264 90),(R (R Z2302 u47 47) u61 61),Z3745⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R (R Z2697 u84 84) u114 114),Z3917⟩,⟨Z643,(R u103 Z1791 103),(R u90 Z3004 90),Z4013⟩,⟨(R (R Z964 u81 81) u84 84),Z2077,Z3491,Z4097⟩⟩,⟨⟨(R u65 Z225 65),(R u90 (R u82 Z1332 82) 90),Z2354,Z3806⟩,⟨Z516,(R u90 Z1532 90),(R (R Z2750 u119 119) u125 125),Z3937⟩,⟨Z713,(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128),Z4034⟩,⟨Z1064,(R u34 Z2132 34),Z3575,(R Z4127 u109 109)⟩⟩,⟨⟨(R u7 Z314 7),Z1399,Z2525,Z3858⟩,⟨(R (R Z561 u79 79) u107 107),Z1644,(R u120 Z2901 120),Z3956⟩,⟨Z785,(R u34 Z1917 34),Z3321,(R Z4054 u107 107)⟩,⟨(R u55 Z1133 55),(R (R Z2193 u47 47) u59 59),Z3617,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4160,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u55 (R u7 Z1145 7) 55),Z2226,Z3633⟩,⟨(R u7 Z363 7),Z1411,(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨Z588,(R (R Z1656 u95 95) u128 128),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z3963 u79 79)⟩,⟨Z791,(R u98 Z1937 98),Z3333,Z4060⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z1218 120),(R (R Z2270 u107 107) u112 112),Z3716⟩,⟨(R u1 Z421 1),Z1453,(R Z2643 u119 119),Z3903⟩,⟨Z621,(R u98 Z1732 98),Z2971,Z3983⟩,⟨(R u18 (R u1 Z840 1) 18),(R u120 (R u103 Z2040 103) 120),Z3449,(R Z4082 u107 107)⟩⟩,⟨⟨Z185,Z1273,Z2333,Z3760⟩,⟨Z472,Z1503,Z2706,Z3923⟩,⟨Z671,(R u34 Z1810 34),Z3087,Z4020⟩,⟨(R u18 Z972 18),Z2100,Z3505,Z4102⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u31 31) u59 59),(R (R Z2377 u109 109) u112 112),Z3823⟩,⟨Z522,Z1542,(R u120 Z2781 120),Z3943⟩,⟨Z723,Z1872,(R (R Z3200 u61 61) u64 64),(R Z4040 u109 109)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2148 98),Z3589,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4167,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1178 u71 71) u119 119),Z2230,Z3641⟩,⟨(R Z401 u71 71),(R Z1420 u26 26),(R u55 Z2595 55),Z3874⟩,⟨Z598,(R u34 (R u1 Z1666 1) 34),(R (R Z2934 u59 59) u61 61),(R Z3967 u79 79)⟩,⟨Z796,(R u98 Z1944 98),Z3355,Z4065⟩⟩,⟨⟨(R u65 Z116 65),Z1247,Z2281,Z3724⟩,⟨(R u65 Z434 65),(R (R Z1471 u31 31) u61 61),Z2655,(R Z3908 u109 109)⟩,⟨Z630,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2992,Z3990⟩,⟨Z926,(R u120 (R u103 Z2047 103) 120),Z3460,(R Z4086 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u90 (R u82 Z1316 82) 90),Z2341,Z3765⟩,⟨(R u90 Z488 90),Z1515,(R Z2725 u61 61),Z3927⟩,⟨Z697,(R u34 Z1815 34),(R (R Z3096 u59 59) u64 64),(R Z4025 u112 112)⟩,⟨(R u18 Z983 18),Z2117,Z3525,(R Z4118 u107 107)⟩⟩,⟨⟨Z275,Z1370,(R (R Z2456 u47 47) u64 64),Z3835⟩,⟨Z529,Z1620,(R (R Z2804 u86 86) u114 114),Z3947⟩,⟨Z778,(R Z1903 u109 109),(R (R Z3225 u125 125) u128 128),Z4045⟩,⟨(R u18 Z1083 18),(R u98 Z2157 98),Z3595,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,Z2235,Z3651⟩,⟨Z405,Z1426,(R u55 Z2607 55),Z3881⟩,⟨Z612,(R u98 (R u65 Z1692 65) 98),Z2958,(R (R Z3972 u79 79) u112 112)⟩,⟨Z817,(R u111 (R u103 Z1986 103) 111),Z3412,(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1259 u26 26),(R Z2298 u47 47),Z3737⟩,⟨(R u65 Z446 65),Z1481,(R u120 Z2679 120),Z3913⟩,⟨Z634,(R Z1769 u39 39),(R u90 Z2998 90),Z4005⟩,⟨Z961,Z2065,Z3467,Z4092⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u90 (R u82 Z1325 82) 90),Z2345,Z3794⟩,⟨(R u90 Z501 90),(R u90 Z1527 90),Z2745,Z3932⟩,⟨Z704,(R u98 Z1836 98),(R (R Z3118 u123 123) u128 128),Z4031⟩,⟨Z1023,(R u34 Z2126 34),Z3561,(R Z4123 u107 107)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z1392 u95 95) u123 123),(R Z2461 u64 64),Z3848⟩,⟨Z541,(R (R Z1630 u31 31) u64 64),(R (R u55 (R Z2829 u39 39) 55) u56 56),(R Z3952 u112 112)⟩,⟨Z782,(R u34 Z1911 34),Z3317,Z4050⟩,⟨(R u18 Z1094 18),Z2166,Z3614,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1196,Z2242,Z3691⟩,⟨(R u1 Z414 1),(R u90 Z1433 90),Z2630,Z3898⟩,⟨Z617,(R u34 Z1715 34),(R (R Z2964 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨(R (R Z828 u79 79) u112 112),Z2011,Z3434,Z4076⟩⟩,⟨⟨Z160,(R u90 Z1265 90),Z2329,Z3749⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),Z2700,Z3918⟩,⟨Z650,(R Z1796 u107 107),(R u90 Z3007 90),Z4015⟩,⟨(R (R Z965 u81 81) u84 84),Z2080,Z3493,Z4098⟩⟩,⟨⟨(R u65 Z226 65),(R u90 (R u82 Z1334 82) 90),Z2355,Z3813⟩,⟨Z517,(R u90 Z1533 90),(R (R Z2752 u119 119) u125 125),Z3938⟩,⟨Z718,(R u98 Z1840 98),Z3177,Z4035⟩,⟨Z1065,(R u34 Z2134 34),Z3578,(R Z4128 u109 109)⟩⟩,⟨⟨(R u7 Z317 7),Z1400,(R (R Z2537 u81 81) u114 114),Z3859⟩,⟨(R (R Z563 u79 79) u107 107),Z1646,(R u120 Z2904 120),Z3958⟩,⟨Z786,(R u34 Z1918 34),Z3323,(R Z4055 u109 109)⟩,⟨(R u7 Z1135 7),(R (R Z2195 u47 47) u59 59),Z3618,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4161,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u55 (R u7 Z1148 7) 55),Z2227,Z3635⟩,⟨Z396,Z1412,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z590,(R (R Z1657 u95 95) u128 128),Z2912,(R Z3964 u79 79)⟩,⟨Z792,(R u98 Z1938 98),Z3337,Z4062⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1228 120),(R (R Z2271 u107 107) u112 112),Z3718⟩,⟨(R u1 Z423 1),(R Z1468 u31 31),(R (R Z2645 u119 119) u123 123),Z3904⟩,⟨Z622,(R u98 Z1735 98),Z2977,Z3985⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u103 Z2041 103),Z3452,(R Z4083 u109 109)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1274,Z2335,Z3762⟩,⟨(R (R Z483 u2 2) u26 26),Z1504,(R u55 Z2712 55),Z3924⟩,⟨Z681,(R u34 Z1811 34),(R (R Z3092 u59 59) u64 64),Z4021⟩,⟨(R u18 Z974 18),(R (R Z2111 u107 107) u109 109),Z3512,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R Z244 u71 71),(R (R Z1364 u31 31) u59 59),(R (R Z2378 u109 109) u112 112),Z3824⟩,⟨Z524,(R u90 Z1545 90),(R u120 Z2782 120),Z3944⟩,⟨(R u7 Z735 7),(R Z1875 u39 39),(R (R Z3201 u61 61) u64 64),(R Z4041 u112 112)⟩,⟨(R Z1075 u81 81),(R u98 Z2151 98),Z3591,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2231,Z3642⟩,⟨(R Z402 u71 71),(R u90 Z1421 90),(R u55 Z2600 55),Z3875⟩,⟨Z600,(R u34 (R u1 Z1668 1) 34),(R (R Z2935 u59 59) u61 61),(R Z3968 u79 79)⟩,⟨Z797,(R u98 Z1948 98),Z3375,Z4066⟩⟩,⟨⟨(R u65 Z117 65),Z1248,Z2283,Z3730⟩,⟨(R u65 Z437 65),(R (R Z1473 u31 31) u61 61),Z2656,(R Z3909 u112 112)⟩,⟨Z631,Z1746,Z2994,(R Z3995 u107 107)⟩,⟨Z935,(R u120 Z2053 120),Z3462,Z4087⟩⟩,⟨⟨(R u1 Z200 1),(R u90 (R u82 Z1319 82) 90),Z2342,Z3767⟩,⟨Z489,Z1516,Z2732,(R Z3929 u107 107)⟩,⟨Z698,(R u98 Z1826 98),Z3111,Z4026⟩,⟨(R u18 Z985 18),(R u34 Z2119 34),Z3553,(R Z4119 u107 107)⟩⟩,⟨⟨Z288,Z1381,(R (R Z2458 u47 47) u64 64),Z3837⟩,⟨Z530,Z1623,(R u63 (R u55 Z2817 55) 63),Z3948⟩,⟨Z779,Z1905,(R (R Z3226 u125 125) u128 128),Z4047⟩,⟨(R u18 Z1087 18),(R u98 Z2158 98),Z3596,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1184,Z2236,Z3661⟩,⟨Z406,Z1427,(R u55 Z2613 55),Z3895⟩,⟨Z613,(R u98 (R u65 Z1694 65) 98),(R (R Z2959 u123 123) u125 125),(R Z3973 u79 79)⟩,⟨Z820,(R u111 (R u103 Z1989 103) 111),Z3417,Z4071⟩⟩,⟨⟨(R Z139 u71 71),(R Z1260 u26 26),(R (R Z2299 u47 47) u61 61),Z3739⟩,⟨(R u65 Z447 65),Z1490,Z2681,Z3915⟩,⟨Z638,(R u103 Z1778 103),(R u90 Z3001 90),Z4007⟩,⟨Z962,Z2070,Z3488,Z4093⟩⟩,⟨⟨(R u1 Z212 1),(R u90 (R u82 Z1328 82) 90),Z2348,Z3799⟩,⟨Z512,Z1529,(R (R Z2747 u119 119) u125 125),Z3934⟩,⟨Z706,(R u98 Z1837 98),(R (R Z3119 u123 123) u128 128),Z4032⟩,⟨Z1046,(R u34 Z2128 34),Z3572,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1393 u95 95) u123 123),Z2488,Z3849⟩,⟨Z546,(R (R Z1631 u31 31) u64 64),(R u120 Z2897 120),Z3953⟩,⟨Z783,(R u34 Z1912 34),Z3318,Z4051⟩,⟨(R u18 Z1095 18),Z2174,Z3615,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1199,Z2247,Z3694⟩,⟨(R u1 Z415 1),(R u90 Z1436 90),Z2636,Z3900⟩,⟨Z618,(R u34 Z1719 34),Z2965,(R Z3979 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2026,Z3437,Z4077⟩⟩,⟨⟨(R Z164 u2 2),(R u90 Z1267 90),Z2330,Z3756⟩,⟨Z455,(R (R Z1499 u95 95) u125 125),(R u55 Z2701 55),(R Z3919 u79 79)⟩,⟨Z652,Z1799,(R u90 Z3010 90),Z4017⟩,⟨(R (R Z966 u81 81) u84 84),Z2086,Z3495,Z4099⟩⟩,⟨⟨(R u65 Z227 65),(R u90 Z1337 90),Z2374,Z3816⟩,⟨Z518,Z1536,Z2753,Z3939⟩,⟨Z719,(R u98 Z1841 98),Z3196,Z4036⟩,⟨Z1069,(R u34 Z2135 34),Z3579,(R Z4130 u109 109)⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z1401,(R (R Z2538 u81 81) u114 114),Z3860⟩,⟨(R (R Z564 u79 79) u107 107),(R Z1653 u95 95),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3959⟩,⟨Z787,(R u34 Z1922 34),Z3325,(R Z4056 u112 112)⟩,⟨(R u55 Z1136 55),(R (R Z2196 u47 47) u59 59),Z3619,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4165,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1156,Z2228,Z3637⟩,⟨Z398,Z1413,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z591,Z1659,Z2922,(R Z3965 u79 79)⟩,⟨Z793,(R u98 Z1942 98),Z3339,Z4063⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1229 u84 84) u86 86),(R (R Z2272 u107 107) u112 112),Z3719⟩,⟨(R u1 Z424 1),(R (R Z1469 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3905⟩,⟨Z625,(R u98 Z1736 98),(R Z2989 u26 26),Z3987⟩,⟨Z917,(R u120 (R u103 Z2043 103) 120),Z3456,(R Z4084 u109 109)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1277,Z2337,Z3763⟩,⟨(R (R Z484 u2 2) u26 26),Z1509,(R u55 Z2713 55),Z3925⟩,⟨Z694,(R u34 Z1812 34),(R (R Z3093 u59 59) u64 64),(R Z4023 u107 107)⟩,⟨(R u18 Z981 18),(R (R Z2112 u107 107) u109 109),Z3521,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨Z262,(R (R Z1366 u31 31) u59 59),(R (R Z2379 u109 109) u112 112),Z3830⟩,⟨Z525,(R Z1550 u86 86),Z2787,Z3945⟩,⟨(R (R Z747 u31 31) u47 47),(R u103 Z1881 103),Z3223,Z4042⟩,⟨(R u18 Z1077 18),(R u98 Z2152 98),Z3593,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2232,Z3644⟩,⟨(R Z403 u71 71),(R u90 Z1423 90),(R u55 Z2601 55),Z3878⟩,⟨Z609,(R u34 (R u1 Z1669 1) 34),(R (R Z2938 u59 59) u61 61),(R (R Z3970 u79 79) u107 107)⟩,⟨Z814,(R u98 Z1949 98),Z3384,(R Z4068 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),Z1251,Z2285,Z3733⟩,⟨(R u65 Z441 65),Z1478,(R Z2670 u56 56),Z3910⟩,⟨Z632,Z1754,(R u90 Z2995 90),(R Z3997 u109 109)⟩,⟨Z940,(R u120 Z2056 120),Z3463,Z4089⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u90 (R u82 Z1322 82) 90),Z2343,Z3773⟩,⟨(R u90 Z497 90),Z1520,Z2733,(R Z3930 u109 109)⟩,⟨Z700,(R u98 Z1827 98),Z3113,Z4028⟩,⟨(R u18 Z986 18),(R u34 Z2122 34),Z3559,(R Z4121 u107 107)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1389 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3840⟩,⟨Z531,(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2821 55) 63),(R Z3950 u107 107)⟩,⟨Z780,(R u34 Z1906 34),(R (R Z3227 u125 125) u128 128),Z4048⟩,⟨(R u18 Z1088 18),(R u98 Z2160 98),Z3602,Z4141⟩⟩⟩,⟨⟨⟨Z88,Z1187,Z2240,Z3670⟩,⟨(R u1 Z408 1),Z1430,Z2623,Z3896⟩,⟨Z614,(R u98 (R u65 Z1695 65) 98),(R (R Z2960 u123 123) u125 125),(R Z3975 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R u111 (R u103 Z1995 103) 111),Z3420,Z4073⟩⟩,⟨⟨Z141,(R u90 Z1262 90),(R (R Z2300 u47 47) u61 61),Z3741⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R u120 Z2690 120),Z3916⟩,⟨Z639,(R u103 Z1779 103),Z3003,Z4011⟩,⟨Z963,Z2076,Z3489,Z4094⟩⟩,⟨⟨(R u1 Z213 1),(R u90 (R u82 Z1329 82) 90),Z2349,Z3800⟩,⟨Z513,Z1530,(R (R Z2748 u119 119) u125 125),Z3935⟩,⟨Z711,(R u98 Z1838 98),(R (R Z3120 u123 123) u128 128),Z4033⟩,⟨Z1063,(R u34 Z2131 34),Z3574,(R Z4125 u109 109)⟩⟩,⟨⟨(R u7 Z308 7),Z1394,Z2511,Z3854⟩,⟨(R (R Z560 u79 79) u107 107),Z1643,(R u120 Z2898 120),Z3955⟩,⟨Z784,(R u34 Z1916 34),Z3319,Z4052⟩,⟨Z1129,(R (R Z2191 u47 47) u59 59),Z3616,Z4151⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1216,Z2265,Z3697⟩,⟨(R u1 Z417 1),Z1439,(R (R Z2641 u119 119) u123 123),Z3901⟩,⟨Z619,(R u34 (R Z1729 u2 2) 34),Z2966,(R Z3980 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2029,Z3439,Z4078⟩⟩,⟨⟨Z172,(R u90 Z1268 90),Z2331,Z3758⟩,⟨Z459,Z1500,(R u55 Z2703 55),Z3920⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1800 34),(R Z3012 u114 114),Z4018⟩,⟨(R (R Z967 u81 81) u84 84),Z2088,Z3496,Z4100⟩⟩,⟨⟨(R u65 Z237 65),Z1341,Z2375,Z3818⟩,⟨Z519,(R u90 Z1538 90),Z2773,(R Z3940 u79 79)⟩,⟨Z720,Z1850,(R (R Z3198 u61 61) u64 64),Z4037⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2137 34),Z3582,(R Z4131 u109 109)⟩⟩,⟨⟨Z353,Z1403,(R (R Z2539 u81 81) u114 114),Z3861⟩,⟨Z565,(R (R Z1654 u95 95) u128 128),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3960⟩,⟨Z789,(R u34 Z1924 34),Z3327,Z4057⟩,⟨(R u55 (R u7 Z1139 7) 55),Z2223,Z3620,Z4157⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
