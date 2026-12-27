import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 63225610018867) (lf 68725987057693) (lf 3375485)) (node (lf 17044108140551) (lf 1414163272303001626) (lf 129758144512202) (lf 10604027934)) (node (lf 1288046537603203086) (lf 1663051) (lf 3260675) (lf 15435874368)) (node (lf 7046897705) (lf 14564368595) (lf 3178821) (lf 7046897705))) (node (node (lf 1400975) (lf 4094074931) (lf 133606435250403) (lf 119856431841296)) (node (lf 117658348617879) (lf 68723570860061) (lf 843823) (lf 15704342563)) (node (lf 53328528777241) (lf 7315529805) (lf 3490073) (lf 15369683030)) (node (lf 12550791339) (lf 1540279456911376406) (lf 3359067) (lf 12550791339))) (node (node (lf 96217938927759) (lf 1396146674501828646) (lf 7047274535) (lf 119856968712216)) (node (lf 32437673631771) (lf 680003) (lf 1666395090623021106) (lf 11677958190)) (node (lf 352291) (lf 53331750395921) (lf 3326245) (lf 15435874400)) (node (lf 12685025453) (lf 66526426882073) (lf 3342691) (lf 12685025453))) (node (node (lf 3422724115) (lf 66524279136297) (lf 66527500754985) (lf 10469769244)) (node (lf 120409073901723) (lf 126458200129735) (lf 66528306077785) (lf 117660227125306)) (node (lf 30239724199943) (lf 133605092925651) (lf 3506487) (lf 133056342933606)) (node (lf 96768768688270) (lf 121510733439131) (lf 3359091) (lf 96768768688270)))) (node (node (node (lf 2617368583) (lf 92484965266054652776169490) (lf 121510666338460) (lf 3506557)) (node (lf 30238650327059) (lf 846779546229620890) (lf 129207784521898) (lf 133051511095326)) (node (lf 87421510402190) (lf 1679563) (lf 3350935) (lf 1015872)) (node (lf 15637749927) (lf 14832836821) (lf 3342661) (lf 15637749927))) (node (node (lf 1663147) (lf 7852236853) (lf 827491) (lf 128652524994576)) (node (lf 31338296188951) (lf 103916399665309) (lf 1941681) (lf 100067235512366)) (node (lf 35736342700049) (lf 14832738507) (lf 3522845) (lf 14362280022)) (node (lf 1053944579064430763) (lf 119311441649815) (lf 3539291) (lf 1053944579064430763))) (node (node (lf 1302671) (lf 101717107957927) (lf 13208337187768711561254) (lf 128653061865496)) (node (lf 50029859659795) (lf 11953940565911115726914) (lf 134156727894194) (lf 117659958689846)) (node (lf 434217) (lf 1712329) (lf 3309867) (lf 1015904)) (node (lf 26941189349415) (lf 66526963769369) (lf 3309929) (lf 26941189349415))) (node (node (lf 5570224147) (lf 35737953443865) (lf 1049465172316979368) (lf 133051376877596)) (node (lf 51131384569877) (lf 7047094345) (lf 1693419988130136120) (lf 15369453626)) (node (lf 127005338443943) (lf 133055269994707) (lf 3359035) (lf 15704457322)) (node (lf 35737416622125) (lf 120960977551514) (lf 3539315) (lf 35737416622125)))) (node (node (node (lf 22541666230281) (lf 133602945179827) (lf 1585320401323098192) (lf 85771570872336)) (node (lf 47830836371463) (lf 102816283967642) (lf 68726792233005) (lf 12214255651)) (node (lf 35736342749213) (lf 1794251) (lf 3383707) (lf 15435874371)) (node (lf 58827831894059) (lf 16443416725) (lf 3342667) (lf 58827831894059))) (node (node (lf 918828892453732493) (lf 16443154611) (lf 1876195) (lf 85772107743256)) (node (lf 84628054252200188107210760) (lf 35738222010401) (lf 15638077617) (lf 117659421818926)) (node (lf 88521357631641) (lf 8707854109071898132620) (lf 3473695) (lf 15369715802)) (node (lf 4094042157) (lf 118761685827734) (lf 3408225) (lf 4094042157))) (node (node (lf 82209907429036952849072140) (lf 101167352135830) (lf 127008828350631) (lf 86871887822876)) (node (lf 10671595675) (lf 1876181) (lf 68727597867123) (lf 15369420854)) (node (lf 1876137) (lf 63228026200147) (lf 3162419) (lf 15705350250)) (node (lf 3288719375) (lf 119311374647496) (lf 3309933) (lf 3288719375))) (node (node (lf 1220629) (lf 94300641405253634983526424) (lf 7315742763) (lf 95668115193886)) (node (lf 8117288054694580748428) (lf 7047028745) (lf 1711436585663037500) (lf 12483231802)) (node (lf 126455515512999) (lf 6241820755) (lf 3522875) (lf 1015928)) (node (lf 35737416572945) (lf 53332555817037) (lf 3375481) (lf 35737416572945)))) (node (node (node (lf 1171597) (lf 133053122248883) (lf 1859683) (lf 102264245534736)) (node (lf 118208171548823) (lf 35738222026781) (lf 15906480301) (lf 14362001443)) (node (lf 35736342749201) (lf 5436448843) (lf 3277077) (lf 1015875)) (node (lf 11745468587) (lf 48934106488855) (lf 3408215) (lf 11745468587))) (node (node (lf 25840603750407) (lf 16443220149) (lf 1892455) (lf 102264782405656)) (node (lf 7969714099905612644488) (lf 1441187618644951072) (lf 64329148424243) (lf 126455514972206)) (node (lf 88521290514576) (lf 13960298638) (lf 3195173) (lf 14630715482)) (node (lf 7315365933) (lf 53332287348809) (lf 3539297) (lf 7315365933))) (node (node (lf 7674638256168252850316) (lf 35737953558581) (lf 127558852591782) (lf 10469507100)) (node (lf 14698127515) (lf 14430052551) (lf 112434528969722038816768052) (lf 12214796342)) (node (lf 125356406571176) (lf 63228026183699) (lf 3326259) (lf 1876088)) (node (lf 11142049619144025096206) (lf 1558296054712647706) (lf 3244399) (lf 11142049619144025096206))) (node (node (lf 117108525703317) (lf 33539064487963) (lf 7181262891) (lf 10603749406)) (node (lf 1302559) (lf 13490512009) (lf 3162371) (lf 14630469696)) (node (lf 3288670247) (lf 5973385237) (lf 3440961) (lf 3288670247)) (node (lf 11879702673) (lf 68725718605901) (lf 3506553) (lf 11879702673))))) (node (node (node (node (lf 1006706695) (lf 63225878454323) (lf 105180088500219139439820828) (lf 3391869)) (node (lf 30238650343447) (lf 1414163272302936090) (lf 129758144512170) (lf 15369224222)) (node (lf 87971601793174) (lf 1486246156249423938) (lf 3285391) (lf 15704342592)) (node (lf 11879653543) (lf 14832804051) (lf 3195205) (lf 11879653543))) (node (node (lf 1663119) (lf 7852171315) (lf 128658297356515) (lf 9664462864)) (node (lf 117659959230615) (lf 68723839311925) (lf 201217742258222) (lf 16241279011)) (node (lf 35736342732817) (lf 7315628109) (lf 3522841) (lf 126458199326806)) (node (lf 129205167055019) (lf 1540278906820018198) (lf 3391835) (lf 129205167055019))) (node (node (lf 10671497359) (lf 1396146674501828630) (lf 6913024071) (lf 10201333784)) (node (lf 50029859676187) (lf 811075) (lf 134706483716275) (lf 102266795671606)) (node (lf 417827) (lf 53331750363153) (lf 3211559) (lf 15704342624)) (node (lf 15906250925) (lf 66526963769429) (lf 3359079) (lf 15906250925))) (node (node (lf 5570207763) (lf 66524279136281) (lf 13282128667113555558440) (lf 15369207836)) (node (lf 14698373275) (lf 5436416071) (lf 66528305946681) (lf 119859250413626)) (node (lf 56628540203047) (lf 133605361361107) (lf 3522871) (lf 15436021862)) (node (lf 96768768655502) (lf 120960977617098) (lf 3391859) (lf 96768768655502)))) (node (node (node (lf 2617434119) (lf 92487031301390908245950482) (lf 121510666272924) (lf 3539325)) (node (lf 47830836371475) (lf 103366643826858) (lf 1941613) (lf 10604183582)) (node (lf 1318945) (lf 129207314784459) (lf 3449251) (lf 14362001475)) (node (lf 12416589993) (lf 16443449557) (lf 3162439) (lf 12416589993))) (node (node (lf 909820593553129612) (lf 12416622771) (lf 860261) (lf 133050571571216)) (node (lf 48932092846103) (lf 103916399599773) (lf 15906513073) (lf 102266258800686)) (node (lf 53328528744465) (lf 15906480331) (lf 3359007) (lf 14362312790)) (node (lf 3288703019) (lf 118211661586583) (lf 3244381) (lf 3288703019))) (node (node (lf 1433743) (lf 100617327796375) (lf 128108608643271) (lf 133051108442136)) (node (lf 50031738740763) (lf 1679561) (lf 134156727763122) (lf 119858981978166)) (node (lf 10773348927599370633250) (lf 14027399313) (lf 3326251) (lf 15435874405)) (node (lf 3288719403) (lf 66526426767385) (lf 3342697) (lf 3288719403))) (node (node (lf 3422773267) (lf 66524816023593) (lf 1925227) (lf 10469965852)) (node (lf 85837127663781805736280084) (lf 5436416009) (lf 1693419987324829752) (lf 126456320278586)) (node (lf 127005875314855) (lf 133055538430163) (lf 3391803) (lf 15704490090)) (node (lf 35737416622121) (lf 120410617757850) (lf 3309941) (lf 35737416622121)))) (node (node (node (lf 92919001391241) (lf 133603213615283) (lf 1585320401323098144) (lf 86871082516496)) (node (lf 47832447049751) (lf 1548349) (lf 13429720636300764741676) (lf 12482723875)) (node (lf 53328528793629) (lf 1925323) (lf 3457297) (lf 15704342595)) (node (lf 10994736874783114616866) (lf 9003002018649834406036) (lf 3162451) (lf 10994736874783114616866))) (node (node (lf 1171471) (lf 12685090997) (lf 1908965) (lf 86871619387416)) (node (lf 84628054252200188107194376) (lf 1441187618913452080) (lf 1712305) (lf 119858445107246)) (node (lf 88521357631633) (lf 14027415751) (lf 3490079) (lf 126458467762266)) (node (lf 3288702989) (lf 118211594469526) (lf 3440993) (lf 3288702989))) (node (node (lf 82209907429036952849072136) (lf 101167352037526) (lf 127558852821190) (lf 95667980976156)) (node (lf 102815008792731) (lf 125358554317000) (lf 66528306159701) (lf 126456051843126)) (node (lf 1482925) (lf 63228026216531) (lf 3195187) (lf 16241279077)) (node (lf 3154468903) (lf 119311374549144) (lf 3342701) (lf 3154468903))) (node (node (lf 10182981059645284720658) (lf 101717107974297) (lf 59930564976683) (lf 100066161770526)) (node (lf 8117414157133615939732) (lf 14027399367) (lf 1711436585662906428) (lf 12483264570)) (node (lf 126456052383911) (lf 7852433491) (lf 3350935) (lf 126456052383911)) (node (lf 11215841098488869093392) (lf 68725987057755) (lf 3408249) (lf 11215841098488869093392)))) (node (node (node (lf 1400973) (lf 133053390684339) (lf 106993846205060452603936802) (lf 9664200720)) (node (lf 118209782161559) (lf 68723839311931) (lf 1067481769849749676) (lf 14630469667)) (node (lf 53328528793617) (lf 6241755211) (lf 3326229) (lf 119861129461846)) (node (lf 129204361732267) (lf 1540279456911474758) (lf 3424599) (lf 129204361732267))) (node (node (lf 10671497359) (lf 1499191) (lf 7047274595) (lf 10201071640)) (node (lf 7969822190145161576596) (lf 11806208974138999439392) (lf 1666395641519816786) (lf 128654538260526)) (node (lf 88521290481808) (lf 13960265870) (lf 3227941) (lf 14630748250)) (node (lf 11879686315) (lf 66526963769431) (lf 3162467) (lf 11879686315))) (node (node (lf 7674638256168252850312) (lf 35737953558569) (lf 127008761233574) (lf 10469531676)) (node (lf 120409073885339) (lf 15503794375) (lf 112434676543674628493180980) (lf 12214829110)) (node (lf 1368103) (lf 102158438002440724053245970) (lf 3359031) (lf 1015909)) (node (lf 97318524510351) (lf 1558296054712582170) (lf 3285391) (lf 97318524510351))) (node (node (lf 117110136316053) (lf 33539064422427) (lf 130307900334283) (lf 117658348077086)) (node (lf 1288047087694594070) (lf 14564335817) (lf 3187075) (lf 786496)) (node (lf 3825606697) (lf 7852499029) (lf 3506497) (lf 3825606697)) (node (lf 11879686289) (lf 68725718605853) (lf 3539321) (lf 11879686289))))) (node (node (node (node (lf 1543577607) (lf 63225878470707) (lf 121510733455517) (lf 3416479)) (node (lf 47830836387863) (lf 1414162721943142426) (lf 1062978719843958954) (lf 126454441230366)) (node (lf 87971601793166) (lf 14698520779) (lf 3293443) (lf 16241279040)) (node (lf 12416524455) (lf 16443416787) (lf 3227973) (lf 12416524455))) (node (node (lf 1400987) (lf 3825639445) (lf 133056343867619) (lf 15369109520)) (node (lf 117659959279767) (lf 68723839311917) (lf 15906709713) (lf 983075)) (node (lf 53328528777233) (lf 6241755149) (lf 3244315) (lf 128657222615126)) (node (lf 15772016811) (lf 119311441748167) (lf 3440987) (lf 15772016811))) (node (node (lf 11745239183) (lf 1396146674501730326) (lf 6913024039) (lf 15369175064)) (node (lf 50031738724379) (lf 598083) (lf 133605898215603) (lf 12214337590)) (node (lf 811043) (lf 1712333) (lf 3309863) (lf 16241279072)) (node (lf 15906349229) (lf 66526426865689) (lf 3178857) (lf 15906349229))) (node (node (lf 1812127763) (lf 35737953542169) (lf 15638257865) (lf 126454307012636)) (node (lf 1286173) (lf 5973286983) (lf 1693419988130267224) (lf 12483035194)) (node (lf 88859811084653856798556166) (lf 133605361377491) (lf 3211577) (lf 15436054630)) (node (lf 96218677297294) (lf 990912328639266970) (lf 3424627) (lf 96218677297294)))) (node (node (node (lf 4764917767) (lf 92487031319405306755432466) (lf 121510263619740) (lf 3383707)) (node (lf 47832446984211) (lf 103366643826842) (lf 68726792478797) (lf 10604216350)) (node (lf 18144022470681) (lf 14698520779) (lf 3514795) (lf 14630469699)) (node (lf 1400875) (lf 14564368533) (lf 3342663) (lf 1400875))) (node (node (lf 10537279629) (lf 12685058227) (lf 893029) (lf 9664659472)) (node (lf 48932092846101) (lf 103915929829532) (lf 1908945) (lf 11677466670)) (node (lf 53330676293657) (lf 14832771277) (lf 3408159) (lf 14630518874)) (node (lf 4094009387) (lf 118761685926086) (lf 3318163) (lf 4094009387))) (node (node (lf 11745353871) (lf 828762948696850582) (lf 128108608643239) (lf 10201530392)) (node (lf 50031738707987) (lf 1745097) (lf 133605831098546) (lf 12214599734)) (node (lf 1417385) (lf 1712273) (lf 3359023) (lf 15436914790)) (node (lf 26941189316623) (lf 119311441764505) (lf 3178861) (lf 26941189316623))) (node (node (lf 5570256915) (lf 66524816023577) (lf 7315742819) (lf 10469998620)) (node (lf 85837127663781805736280076) (lf 7047159881) (lf 68727329235005) (lf 128655343566906)) (node (lf 127005875364007) (lf 133055538446547) (lf 3440955) (lf 16241328242)) (node (lf 35737416622097) (lf 1810525) (lf 3342709) (lf 35737416622097)))) (node (node (node (lf 110511187435657) (lf 133603213631667) (lf 1585320401323032608) (lf 95667175669776)) (node (lf 47832446984199) (lf 35738222026805) (lf 15906726093) (lf 524323)) (node (lf 35736342749209) (lf 15772377291) (lf 3522833) (lf 16241279043)) (node (lf 10994736881380184383522) (lf 1761367) (lf 3342675) (lf 10994736881380184383522))) (node (node (lf 17043571204103) (lf 16443187381) (lf 1941733) (lf 95667712540696)) (node (lf 119307817394327) (lf 1441187618913452064) (lf 129757943038128) (lf 11677728814)) (node (lf 88521357598865) (lf 14027415695) (lf 3522847) (lf 128657491050586)) (node (lf 7315267629) (lf 1777753) (lf 3490145) (lf 7315267629))) (node (node (lf 114910844690577) (lf 100617260679318) (lf 127558852821158) (lf 100066027552796)) (node (lf 120407194837147) (lf 1630279) (lf 68727597867093) (lf 128655075131446)) (node (lf 1876141) (lf 50033618214931) (lf 3277107) (lf 16242221170)) (node (lf 3154468879) (lf 1794139) (lf 3162479) (lf 3154468879))) (node (node (lf 10182981059645553156114) (lf 101717107875993) (lf 7181459531) (lf 102265185058846)) (node (lf 8117414157133615939724) (lf 14564270279) (lf 1711436585126035516) (lf 548928)) (node (lf 126456052433063) (lf 6241853525) (lf 3375425) (lf 126456052433063)) (node (lf 11879702701) (lf 53332555816989) (lf 3424633) (lf 11879702701)))) (node (node (node (lf 1663117) (lf 1482805) (lf 106994141352965631956762658) (lf 9664225296)) (node (lf 118209782210711) (lf 68723570860085) (lf 876647) (lf 786467)) (node (lf 53330676293663) (lf 7315497035) (lf 3375385) (lf 14362083414)) (node (lf 12550774955) (lf 12617969311018801217558) (lf 3490135) (lf 12550774955))) (node (node (lf 11745239183) (lf 31339772796951) (lf 57731273482279) (lf 10201096216)) (node (lf 7969822186296669536392) (lf 581699) (lf 1666395641519816754) (lf 133052584837166)) (node (lf 88521156264080) (lf 13557612686) (lf 3260709) (lf 827488)) (node (lf 12684992683) (lf 53332287348761) (lf 3228003) (lf 12684992683))) (node (node (lf 1543675923) (lf 35737953558553) (lf 1908841) (lf 117658213859356)) (node (lf 12550660251) (lf 127008023060679) (lf 134706483601589) (lf 12482773050)) (node (lf 30239724216359) (lf 102158438020455122562727954) (lf 3408183) (lf 1876092)) (node (lf 97318524477583) (lf 1558295504352788506) (lf 3342703) (lf 97318524477583))) (node (node (lf 1237015) (lf 32439015923739) (lf 130307900137643) (lf 119857371365406)) (node (lf 1288047087694594062) (lf 15638143177) (lf 3195139) (lf 827456)) (node (lf 7046832169) (lf 6241820693) (lf 3522881) (lf 7046832169)) (node (lf 1466419) (lf 68725987057749) (lf 3187075) (lf 1466419))))) (node (node (node (node (lf 2617319431) (lf 63225610002451) (lf 121510733389981) (lf 3441021)) (node (lf 47832447000599) (lf 102816351084699) (lf 129758144315562) (lf 128653464518686)) (node (lf 87971601760398) (lf 15772262603) (lf 3326211) (lf 983104)) (node (lf 11342766217) (lf 14295916693) (lf 3293509) (lf 11342766217))) (node (node (lf 1663131) (lf 7852204085) (lf 133056612303075) (lf 126453501706256)) (node (lf 1253401) (lf 68723839311901) (lf 1941713) (lf 1015843)) (node (lf 53330676293661) (lf 14027432139) (lf 3391773) (lf 133055269191766)) (node (lf 15772115115) (lf 119311441748119) (lf 3490139) (lf 15772115115))) (node (node (lf 11745353871) (lf 1396146124410372118) (lf 6912794663) (lf 126454038577176)) (node (lf 32437673615379) (lf 630857) (lf 134156727894226) (lf 12214362166)) (node (lf 368681) (lf 14027432081) (lf 3244331) (lf 983136)) (node (lf 1433647) (lf 66526963769417) (lf 3211625) (lf 1433647))) (node (node (lf 3422740499) (lf 66524816023605) (lf 15638257833) (lf 128653330300956)) (node (lf 33537319477275) (lf 5973352521) (lf 1693419988130267192) (lf 12483076154)) (node (lf 100617059377319) (lf 119861130461395) (lf 3277113) (lf 133056611369066)) (node (lf 1450033) (lf 120960977617050) (lf 3506547) (lf 1450033)))) (node (node (node (lf 4765048839) (lf 102816619602099) (lf 53332555800657) (lf 83572547584016)) (node (lf 30238650327047) (lf 103366643761306) (lf 68726792478765) (lf 11677319203)) (node (lf 18144022470673) (lf 15772377291) (lf 3547567) (lf 786499)) (node (lf 32438747504683) (lf 16443482325) (lf 3162443) (lf 32438747504683))) (node (node (lf 95118293082253) (lf 12148170901) (lf 958565) (lf 9664692240)) (node (lf 84628054252200188107210772) (lf 35738222010417) (lf 1908913) (lf 11677491246)) (node (lf 53330676293649) (lf 15906513101) (lf 3440927) (lf 14630559834)) (node (lf 7315234859) (lf 118761685926038) (lf 3375457) (lf 7315234859))) (node (node (lf 1187857) (lf 101167352135846) (lf 128108608413863) (lf 10201563160)) (node (lf 10404369013426366930962) (lf 1745101) (lf 2007157) (lf 12214640694)) (node (lf 1482921) (lf 1728595) (lf 3211569) (lf 15704342629)) (node (lf 3288719399) (lf 119311441666201) (lf 3244397) (lf 3288719399))) (node (node (lf 5570453523) (lf 94298575369917379513745432) (lf 7315742795) (lf 10603487262)) (node (lf 121508719763613) (lf 5973286921) (lf 1711436585663037532) (lf 133053390143546)) (node (lf 100067236446375) (lf 1744981) (lf 3506491) (lf 16241361010)) (node (lf 35737416605713) (lf 53332555817045) (lf 3252619) (lf 35737416605713)))) (node (node (node (lf 109962438246537) (lf 102266796671155) (lf 1585320401054597152) (lf 100065222246416)) (node (lf 100615985504407) (lf 35738222026797) (lf 15906726061) (lf 548899)) (node (lf 53328528793625) (lf 1679437) (lf 3178773) (lf 983107)) (node (lf 102816082665643) (lf 48934106587159) (lf 3359063) (lf 102816082665643))) (node (node (lf 25840603766799) (lf 12685058197) (lf 2007269) (lf 100065759117336)) (node (lf 6789122479188201341064) (lf 1441187618913386528) (lf 1990771) (lf 15369355310)) (node (lf 88521223381137) (lf 13960298694) (lf 3178789) (lf 133055537627226)) (node (lf 4094009357) (lf 53332287348821) (lf 3514795) (lf 4094009357))) (node (node (lf 7674566190327676371080) (lf 1515577) (lf 1044962122311188646) (lf 102265050841116)) (node (lf 12550643867) (lf 12027736542807803314182) (lf 68727597867061) (lf 133053121708086)) (node (lf 1876149) (lf 63227757748243) (lf 3309875) (lf 983141)) (node (lf 3154436111) (lf 1558296054712647754) (lf 3211631) (lf 3154436111))) (node (node (lf 99516339658901) (lf 1531963) (lf 7181459499) (lf 10603724830)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 14020088509751603462204) (lf 14362001472)) (node (lf 1384489) (lf 7852466261) (lf 3408193) (lf 1384489)) (node (lf 11879702697) (lf 68725718605909) (lf 3449251) (lf 11879702697)))) (node (node (node (lf 1269903) (lf 3825639475) (lf 106994141370980030466244642) (lf 117657408552976)) (node (lf 100066162573463) (lf 68723570860077) (lf 876591) (lf 15435874339)) (node (lf 35736342732825) (lf 6241787981) (lf 3424537) (lf 14362124374)) (node (lf 15772000427) (lf 1540279456911474710) (lf 3539287) (lf 15772000427))) (node (node (lf 1187983) (lf 30239992635415) (lf 7047274567) (lf 117657945423896)) (node (lf 1269787) (lf 614467) (lf 1666395641519685682) (lf 11677925422)) (node (lf 319523) (lf 1712209) (lf 3309861) (lf 1876064)) (node (lf 15906218155) (lf 66526426882121) (lf 3309923) (lf 15906218155))) (node (node (lf 1812111379) (lf 66524816023607) (lf 66527500755017) (lf 119857237147676)) (node (lf 14698143899) (lf 15503909063) (lf 134705476960436) (lf 12482797626)) (node (lf 56628540153895) (lf 120410953392339) (lf 3424567) (lf 128658296356966)) (node (lf 96768768688294) (lf 121510733439179) (lf 3482023) (lf 96768768688294))) (node (node (lf 17044108140563) (lf 1414163272303001642) (lf 129207851638955) (lf 10603986974)) (node (lf 1288047087694561294) (lf 14564270217) (lf 3227907) (lf 1876032)) (node (lf 3825541129) (lf 7852433429) (lf 3547567) (lf 3825541129)) (node (lf 32439284441139) (lf 68725987057741) (lf 3219847) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce23b9c2fb05a5 0xbcc19c4775867e 0x18342e14777867a 0x1de6306852a8b87) (w 0x1df607d877b8aea 0x15d23bfc3c90c8d 0x1dec15b47818c1a 0x1e1606580fa8f07)) (q (w 0x1d022bec50f0af9 0x15ea3bfc7630efe 0x1e1e29982b90a1a 0x15e43c4c5f70be9) (w 0x1e3606586e48f17 0xb4a3c7c42108a5 0x18342a64791879e 0x1e4e2fb85b28a9b))) (q (q (w 0x13a420b87958bea 0x1e6608e84168f2f 0x3fc3cdc7790b5d 0x1e7e30685f08f3b) (w 0x15a23d0c60d0b5d 0x1e8e2d785698c1a 0x52c2c385ad0a7d 0x1e7c2ad47a58592)) (q (w 0x1e9e18783e28f3f 0x1dca3d4c25704a1 0x1eb619d87ab864e 0xd1e1a3834b05a5) (w 0xb823d7c30905a5 0x14d23d8c33d0eee 0x32c07e87b38a1e 0x1ede0c684828f6b)))) (q (q (q (w 0x1e123dcc1a303c9 0x1f412847bb8126 0x1efe06580fc8f7b 0xfa23d6c7ad0679) (w 0x1f06188833d003e 0x1f0e08e81190c45 0x82c29b85fd0aa1 0x27408445518296)) (q (w 0x1f1e12f82408f8b 0x1f2617b844f08d1 0x137a3e5c29b0565 0xa742784235846a) (w 0xbec1d847cd89ae 0xd1416947cf85e6 0x8c24347d185e6 0x20c07f47d383c2))) (q (q (w 0x15a42ba47d5822e 0x1eae1c087aa8faf 0xb242d585ef0b09 0x5b422a44038806) (w 0xadc3bd80fe8b0b 0x180c30285b08b57 0x1f6e04c81068fb3 0x19c435880990205)) (q (w 0x25c04c86c88fbb 0x13408247df8206 0x1f8e02686a88fc3 0x16d23f2c5110c01) (w 0x1fa62bd87e78b6e 0x142c2af47eb882a 0x10522afc2450a17 0x18142bb47ed8f36))))) (q (q (q (q (w 0x1fc615b87ef8c06 0x16bc3f9c60d0b41 0x1fde286856e8feb 0x14b42b5c6050ad5) (w 0x1fde3fb85a68ff3 0xada3fdc7f30c01 0x176c29e47fd8fd6 0x1ce039814b0a32)) (q (w 0x1e423ffc2df066d 0x1fa415b4791879a 0x200e306855a9003 0x15d2402c78b09d1) (w 0x202612288079006 0x1582405c1fd0501 0x14cc122880d8a1a 0x20462fb859a901f))) (q (q (w 0x20561d088138a5e 0x17c440bc60d0b2d 0x206e285852e9033 0x2076299880d048d) (w 0x1bdc364825f0e51 0x20860b68254903f 0x1b3436483bb0db1 0x209640b85ae9047)) (q (w 0x14ca413c6050c05 0x97c3a3450d8a1a 0x412299c6cd0df6 0x20ae06e88298092) (w 0x1552416c04d03c1 0x140e29e820d0a06 0xb22417c72102b1 0x1d740ac48318b02)))) (q (q (q (w 0x20d625084629067 0x14260a585090a81 0x7922a0c04b03c9 0xa3c1458249003e) (w 0x165c1d04249832e 0x20e618883e8906f 0x20ee21884370991 0x20f614680250515)) (q (w 0x42241fc1a303bd 0x68c2434841808e 0x211621084829087 0x1664423c6050b45) (w 0x212e21084cc9093 0x1162426c35307b1 0xcda427c16908ce 0x214e19d88518046))) (q (q (w 0x116242ac31107c5 0x5b40f2485782da 0xce4170802910b3 0x19b242dc04b0676) (w 0x199242ec29b0532 0x1bba42fc6eb0532 0x1b02430c6690532 0x1daa431c653054e)) (q (w 0x3fa432c667054e 0x10dc26348678f0e 0x6840f048698862 0x12d2436c04b10d7) (w 0x109a24cc3450932 0x1afa437c027090e 0x1d0a438c6b10776 0x21d635a8873893e)))))) (q (q (q (q (q (w 0x19843a483fb0e59 0x6f40e2848690ef 0x21e60f682b8838b 0x15b42f2c5f70bc9) (w 0x21f630685e090f7 0x4c4081487f8aea 0xad2441c0991103 0x221e27988858fde)) (q (w 0x178c444c6050ab9 0x17863f285e09117 0xcfc19d47e589e6 0x126e21a849a911b) (w 0x223e11582330519 0x224615a87d70501 0x139a449c5fd09f1 0x134c274489588ba))) (q (q (w 0x225e1e484e889a7 0x178a44cc4d10d15 0xbfc00b45e38c0a 0x1da412f870285ff) (w 0x226644c868c9137 0x13e627d84f90001 0x13aa27dc4d1097d 0x10323cfc2450f3e)) (q (w 0x97c326440d8706 0x1f5c141489d84ba 0x1bc40c886be913f 0x1aa412f86ac9143) (w 0x229612e86c29147 0xb4a453c2b90df5 0x143c2b848a98692 0x15c626884f28a1f)))) (q (q (q (w 0x109244bc263112d 0x15a430044258862 0x9401384889157 0x840118488915b) (w 0x22c612f82b8915f 0x792459c79509d5 0x78245ac15b031a 0x97c33b48b78346)) (q (w 0x22ee10284c09173 0x22f615a88070485 0x22fe0de81c103c1 0xa02460c18303c1) (w 0x17f42c948c3840a 0x163a462c5810b27 0x117422b458f8bfa 0x231e0ad824488af))) (q (q (w 0x1c1a464c1fd04a1 0xb641d848cb84c6 0x233e1b283ea919b 0x1962468c2df0679) (w 0xe2416948d38542 0xcb43e783af11ab 0x2366026833891af 0xb4a46dc2d9066d)) (q (w 0x1eac1d848dd860a 0x222644485a28f57 0x166246fc38305a5 0x1f9425f48e18c0a) (w 0x238e0d281e48fcb 0x5c2472c04d0679 0x239e12a8251030a 0x1446288860109e9))))) (q (q (q (q (w 0xb2400088930b01 0x224e01d81048b03 0xa42474c21504a9 0x31432e48eb842a) (w 0x10c421148ed8e36 0x200640084128847 0x102620482cf0815 0xeba477c0270679)) (q (w 0xe3c26348f186ca 0x23d61b183e711e7 0x52a47bc30f066d 0x204c1cf45038a06) (w 0x23ee3cd841291f3 0x2fc1f688fd81f6 0x23fe1b288cf07c6 0x1092480c2150999))) (q (q (w 0x1814296490388a2 0xf644448242920b 0x131a444c353040a 0x1fe414149078842) (w 0x90c40d80fe9213 0x243615382b49217 0x1682402c8050569 0x105a288c3d70a22)) (q (w 0x24461d0890f904a 0x1e142d1c9050b45 0x13a2482c0cb07b6 0x562158c4130562) (w 0xa2a489c1690332 0x105a48ac2310472 0x246607e89178f36 0xeca48dc0c101f5)))) (q (q (q (w 0xfcc1ed491d85be 0x230646081e4923f 0x2486013801f0671 0xac626882b109e5) (w 0x248e1ec87f50825 0xc0c28385730b21 0x85435549258002 0x41401387b0924f)) (q (w 0x1322494c043026a 0x125c0ac492b842a 0xc4c244492d89ba 0x24c60fe84ca925f) (w 0x1ab2406c80d0b39 0x133c4984933825e 0x24de149828e926b 0x7f412149398d56))) (q (q (w 0x206e40d82429277 0x1e4c209493d81f6 0x111c12347938b36 0x24c2da85b70ac2) (w 0x24fe1f986c0888f 0x204c07f49418826 0x3ea4a2c39f1287 0x205407d4917922e)) (q (w 0x69c47548158126 0x5ac2338454928f 0xa7c0c982849293 0x18243e684f50416) (w 0x104c2da85b70ade 0x15242ab86c107e6 0x22c00085050b5a 0x11ac34786af0122))))))) (q (q (q (q (q (q (w 0x25023e6c0cb0916 0x1e14295860d0b5e 0x20da295c6710d56 0x16bc22388378c1a) (w 0x250609686ac888f 0x111e04984470825 0x18d22c4c5890591 0x95c054810b0176)) (q (w 0x166427484130742 0x180c30285f30b62 0xe4436083f309de 0xe82054c4cf0716) (w 0x13bc03e860311c2 0x133c36083f30152 0x238645184e88153 0x2482496c14d1259))) (q (q (w 0x69c10a8291094e 0x19c408b852a9297 0x252e4a586b5129b 0x18d44a583c90d69) (w 0xebc03e809b013a 0x248a4a5c6bf0716 0x15cc2ca835b127e 0x20403f80010a0e)) (q (w 0xf3431a894d022e 0xdbc34786af075e 0x1aac33880cb072a 0x26c4a686348103) (w 0xce2040c08100fa 0x2042cac049094e 0x253604d86348103 0x2041da83c9075e)))) (q (q (q (w 0x252c26582150d6a 0x912040c4b70d7e 0x157445184e70882 0x13bc30186050be6) (w 0x1ae4354848b07e6 0x1ad4360807d099e 0x156a301c38b075e 0x1e8612184130f42)) (q (w 0x4224a5c083022e 0x254606e894f8092 0xad44a9c7ef09e9 0x1aac356829b025a) (w 0xfcc4a5867112a2 0x98c0fe848b0d82 0x2556024833c9297 0x18d44a583a9013e))) (q (q (w 0x132c35483b5079a 0x4743d0409f8c06 0xfcc35486ad1146 0x16540fe86710d82) (w 0x10522cac3af00fa 0x1e8619c85af067e 0x242c2ad80330c1a 0x1ab4451811d0486)) (q (w 0x1b041f9855b8d52 0xf2431a80990ce2 0x27c1d7807d0b2a 0x1afc30184cb03fa) (w 0x20635a86b30102 0x104404fc7d909dd 0x165626786c107e6 0x1aaa301c11b088d))))) (q (q (q (q (w 0x19c44a886ad0536 0x16dc30484f50c06 0x18541f984110b6a 0x1ae4245834d0d82) (w 0x292301c1fd067e 0x1aa4301894b8092 0x14aa301c8710d62 0x19c430a811b0f9a)) (q (w 0x8543558049007e 0x12dc26586030476 0x21c42ca86bf0d62 0x1ab2295c48b067e) (w 0x14ac19e45958536 0x20435a82e1066e 0x4b448840818d66 0x42c081452b810e))) (q (q (w 0x16762db859c8c07 0xa8414088ab09e9 0x2fc0fe80e30d56 0x1b0426580d90ca6) (w 0xfac1f183ed071e 0x206189848b0102 0x1f362dc857d1219 0x13d22b1c57f0ac5)) (q (w 0x25462da85b70c12 0x1f1a4abc2a10501 0xe824acc4eb0882 0xa2c355495b887e) (w 0x257e3c983a092bb 0xe2c4b0c2df0759 0x258e0408421098e 0xb5435a88710151)))) (q (q (q (w 0x24b40ac846708a6 0x122c35989630d62 0x131c35f84dd0d6e 0xf8a054c0810842) (w 0xe3c05488f5004e 0x2060408421098e 0x2a630a80430ce1 0x93a496c2e1066d)) (q (w 0x1254169496382e2 0x2572040c6b70102 0x194a4aec2930536 0xa4c05f80e701e6) (w 0x129c49640e78216 0x1adc24a82d306c2 0x3ea040c3130102 0x16b42f540f38126))) (q (q (w 0x259616484db0b0e 0xce24b3c2390519 0xc4c24489698042 0x129c4b6c42112d7) (w 0xc0449640818102 0x10441eb896f867e 0x18342fb85af0b4a 0x9fa2cbc5970b36)) (q (w 0x133c27945958b2a 0x25c606583da8c1b 0x25ce1d088250821 0x137a2c3c5870591) (w 0x25d626384cd0462 0x2a24bbc79509c9 0x121a054c11d025e 0x25ee1a2897992d2)))))) (q (q (q (q (q (w 0x1adc1698081060e 0x19c4068865292fb 0x42c08e81270fba 0x231416447dd872a) (w 0x169e2db85a6918b 0x16824bfc0e307d5 0x24c12145a18f02 0x1e140d386aa8f03)) (q (w 0x10542dc857f0a6a 0x14d630a83f30236 0x228c121839909d5 0x252c08243998d52) (w 0x252e10a80d30206 0x24b2223c11d088d 0xa3c295847f067e 0x252c09880ef0c6a))) (q (q (w 0x1aa4223867101a6 0x7f435886b9042a 0x104c3d182808a57 0x10424c0c11d0196) (w 0x63419f827f0f46 0x257a4c1c487125a 0x260a4afc087025a 0x2616355829b0626)) (q (w 0xf54040840b0a56 0x14ae35a83f303fa 0x854355829b1301 0xfcc0fe84470d52) (w 0x1f363e68412888f 0x1e430a8653024a 0x228c4af86351252 0x257e35686b10d52)))) (q (q (q (w 0x257c4c0c2151309 0x25f4167852b0726 0x111c33883f303fa 0x131c35a88710d5a) (w 0x1ac426580810d7e 0x69c147452b8d72 0x2614069894b01de 0x1ad40fe80810816)) (q (w 0x31435540ef8d5a 0x14a41cc80eb042a 0x16dc2bf85f90ac2 0x104c21f85b50b72) (w 0x7f43298863024e 0x22ca1ccc6ad07e6 0x9b40968413087e 0x1c41cc80790c6a))) (q (q (w 0x19c429580ef0726 0xfcc43886ad088e 0x1afc4be82cf0d6a 0x132c35883d50d72) (w 0x39c27940ef8d82 0x16943038413123e 0x1202073c3f30b66 0x130c1ccc4830052)) (q (w 0x39c4b784108817 0x256a261c3f30b66 0x95c451825100fa 0x166c2fa84e509d2) (w 0x21c420584c30bee 0xe441c786c10d6a 0x25f404080ef099e 0x3be35886b90d7e))))) (q (q (q (q (w 0x1ab435488a312b1 0x17e42b089810817 0x4bc20985b50b6e 0x111c33889290c2a) (w 0x1ad41e983f30d5a 0x1ac435c86bf0102 0x132c36081fd076a 0x3be4be80ef0716)) (q (w 0x26404d855b0ce1 0x15bc2ca43d380fa 0xf2420885b50b6e 0xce419f83d30c6a) (w 0x6340d380210d56 0x2041d78313090e 0x132c0fe86b50d7e 0x102c14d892687a7))) (q (q (w 0x15ec2fc8561056a 0x4b420985b50b6e 0x1e4431a86ad04da 0x132c0fe83d3076a) (w 0x1afc4be82cf0d6e 0x3bc35a83f30d72 0xcfc1a685348817 0x19c424380210672)) (q (w 0xf2431a80990626 0x9b44a6444780fa 0xce2261c6ad1146 0x104c180833f0152) (w 0x17dc2d980e70822 0x111c26184e90bea 0xe441c783af0d5a 0xfcc20584cf0716)))) (q (q (q (w 0x1afc4be80810d6a 0xad2073c6c101de 0x260c35540ef8f16 0x121c1f58863050e) (w 0x1e9c18783ed080a 0x7f435a88710d5a 0x1acc4be80810996 0xe3c3d3428781ce)) (q (w 0x1acc4be82870723 0xe241e9428781ce 0xa1c36087a707da 0xe444be80e70d66) (w 0x39e4be80e70d66 0x108424080291089 0x13ca073c0e70102 0x9b440242879156))) (q (q (w 0xf4e21987c88723 0x137a11ac4370469 0x10cc234440b886e 0x64e0a08192888f) (w 0x136a231c42b08c5 0xafc1814469885e 0x6560a081948607 0x83226cc42f09b1)) (q (w 0x50c105420d8286 0x8260a182088417 0xd72249c42d0925 0xb041ad435d8582) (w 0x59609f816486b7 0x107216bc2bd05ad 0x51420d441d828a 0x5160a2841e8837)))))))) (q (q (q (q (q (q (q (w 0x238a20fc42b1069 0x50c2a844db808e 0x14ae15f892489bf 0x2282c5050001) (w 0x13f400045078a0e 0x13fe27f800089fb 0x52a000c5010001 0x14e40a545018a6e)) (q (w 0x14de29d814a8a6b 0x52a29cc53d0295 0x160c164414b8a7e 0x14ee2ec84a28593) (w 0x128a29ec5d70945 0x1754251453f8bba 0x149e30285268947 0x144a28fc5f70a3d))) (q (q (w 0x16dc29045138bbe 0x14562bf85148a43 0x14a2291c57f0a45 0x17f42dd45298afe) (w 0x156e2fe858a8aa3 0x154a251c5fd0945 0x17fc27e45538bfe 0x14d62ff853489fb)) (q (w 0x16f2164c5ff0591 0x17bc27f457f8bde 0x14de2f7853689ff 0x14e2000c5db0001) (w 0x16b428245398bb6 0x160e2d685868a0b 0x152a28dc5730a35 0x15cc2ac454b8ae6)))) (q (q (q (w 0x141e2b985068ab3 0x106a20ec2c30839 0xb0c0a2441b8586 0x1076214841c828b) (w 0x51220dc4290835 0x10c421341458852 0xf4e0c483d2884f 0xcda2b9c02510dd)) (q (w 0x127435d458785aa 0x165606289568b17 0xad22cdc8ab09e1 0x11843d245ad8532) (w 0x11cc27b45b588be 0x211c413828307b6 0x168c07e44f78ad6 0x155e28285568b6f))) (q (q (w 0x16ee2748819073d 0x90a2dec49d0d71 0xe0c47945d58ac6 0x13241c284cc8baf) (w 0x176e07e86708bb3 0x141a2eec5a307b9 0x177e07f80910116 0xf6a2f7c2a50a11)) (q (w 0xfec06284f50ff6 0x141c2e045f58542 0x17f61a784ca8bef 0x17fe22e815b08b1) (w 0x7f43d4460585aa 0xa6c06d86aa8f53 0x1fee3fd83d88f93 0xf622ddc0870b75))))) (q (q (q (q (w 0x1fec27945a38b46 0x13ca3fdc2a1018a 0xfec15387f18fe2 0x21c1cf483589a2) (w 0x1ef60fe87bc90df 0x17222ddc2630b75 0x160c2e845c98b06 0x22ce0dc85d18926)) (q (w 0x14d42e3c5c708c5 0x17de2fb841a91c7 0xe6c221c4430975 0x249618783e891e7) (w 0x2f2494c02707cd 0xc74295494b802e 0x1fee1fd87fa929b 0x13c24abc1fd0979))) (q (q (w 0xd3c1d74959904e 0x257e2f285a492b7 0xd6a4b7c1271001 0x20941cd435b918a) (w 0x25f60c08462918b 0xad24c0c4190981 0x209c2774983825a 0x1f763ee8634930b)) (q (w 0x124a4c3c36b0759 0x262627784f30372 0x1b022e7c5cf0925 0x1f72158c6ad0562) (w 0x12023eec6ad025a 0x1a41ae498b8842 0x39a4c6c39b0742 0x263e35b82d306c6)))) (q (q (q (w 0x25f6272897d09d1 0x264625d841908a5 0xc2e24a830b0901 0x25f64c482c712f9) (w 0x13cc4c4c7d90825 0xad43f484129327 0x116c17b8454932b 0x8e611c840a932f)) (q (w 0x866147822d0431 0x1fb407d49998522 0x1aa413182429337 0x267e0fe8215133b) (w 0xa3a4d0c029051d 0x12ea4d1c1a701ae 0x85412749a58832 0x101c20282d2934f))) (q (q (w 0x14dc2a38192880b 0xa844a88414880f 0x5bc22a49518802 0x94c115821a9353) (w 0x1f2443149ab84aa 0x125424047c9856e 0xe241968772935b 0x26be14d82b48ee7)) (q (w 0x5924d8c29b056d 0xa6c40045438a86 0x26d63f484169367 0xb4a4dbc08301f5) (w 0x85414649b9865a 0x26f61b384c69377 0x14024b1c21512c5 0x161a4dfc1450aa2)))))) (q (q (q (q (q (w 0x4cc08249c18602 0x27041eb49c38086 0x270640b87f30736 0x24b24e2c2df08a5) (w 0x1e9a4e3c33705ea 0xb1c16b49c98702 0x194283852b0b1a 0xe6c1eb83d9001a)) (q (w 0x37c2ed42c7873e 0xe6c1a783eb017e 0xcdc19c82d50066 0x7cc29a854e8a57) (w 0x153e01f833c83e7 0xc0419e80210909 0x12161d6834f07ae 0x1fcc24283330901))) (q (q (w 0x121619f84150b5e 0x12142d8848b1309 0xc0a242c33f082a 0x19c22c6c8310b1e) (w 0xef4437458f820a 0x21be011833a8bb7 0x272e16f89858ffe 0x19c44e6c0d10209)) (q (w 0x2a4093811d0ca6 0x1f2436049cf8216 0x274618c83d68f93 0x1ffa4e9c40507d1) (w 0x3416b49d58626 0xb1a006c39f0736 0x13444be42c786a6 0xb3416c898685af)))) (q (q (q (w 0x1216268848492fb 0x23ce40b887d11e5 0xb5a4e4c3891391 0x17142e68961076a) (w 0x1e2425d84a3069e 0x16cc20c887d104e 0x10544e285af0b62 0x10e44e5833f095a)) (q (w 0x1b0426887dd08d6 0x228c46484bc85af 0x13a421d82570986 0x16cc43e878909ca) (w 0x26b2251c4130b5e 0x12144b544c3860e 0x1ae421284a3076a 0x1f7436084d105ae))) (q (q (w 0x1afc35e86b50d66 0xd7c4e4896085af 0x1ffc1a2834905a6 0x121616b830f0d6e) (w 0x128e24084a712d5 0xb5c1878485084a 0x104c4e786ac85af 0x12161a989c10b5e)) (q (w 0xc3c2e6c92107d1 0x1f663ec84f28fbb 0x1ab405488631325 0x1f7420286c109a2) (w 0xc3c19b833905b6 0x1af435b84850d66 0xd5c10444858d62 0x154c14d82a304be))))) (q (q (q (q (w 0x13cc27484bb097a 0x120426884190a7a 0xc3c25386c10d5a 0x209c3c482c70d66) (w 0x16cc40b87f310fa 0xcfc20885af0b62 0x1a3c3578439090a 0x826358846b0d7a)) (q (w 0x16bc2f886010561 0x1b0426888f30563 0x128a1abc6b906a6 0xd5c3598485861e) (w 0x1ac44388209084a 0x1afc35e86b505ae 0x1b0443185708413 0x272a16bc6b7080a))) (q (q (w 0x26421abc9c5095a 0x13441cd84ad05aa 0x1b0440b887d1382 0x104a2a9c3530562) (w 0x273c29547958f2a 0x1ab43bc88170622 0xac62a986b30562 0x13cc27482af0f91)) (q (w 0x1344199812f07d2 0x1ab4229861505ae 0x12b41a683490d82 0x16cc2be88270f12) (w 0xcfc20885b90b62 0x21c42a986b30562 0x1afc35a83570d62 0x16f435e8209084e)))) (q (q (q (w 0x90a104c2090d76 0x24c07f42b18972 0xd5e1a989c085af 0xce226fc21f09bd) (w 0xb6407345538602 0x160c2f584d88f93 0x19c44a088fe8fbb 0x26c04e86350622)) (q (w 0x133c47048c980fa 0x17fe2ff84ea91c3 0x85435488a30f8e 0x1f72479c6ad03fa) (w 0xce21bbc22906ee 0xddc27748ff8626 0x1f241d6437789ea 0x39c1d283368f93))) (q (q (w 0xe040734991860e 0x26b618383369327 0xd1445449cf868a 0x2044bd82d29153) (w 0x1f263e483610d6e 0x104a46dc34911b5 0xb542d7833b0152 0x1ac42cb839b1382)) (q (w 0x1ffa2cbc6b30d5a 0x264435d85bd0612 0x39a4bdc2090596 0x264635b82d306c2) (w 0xbd4428c8510f59 0x162c35b8991059a 0x8244bd89cb0d72 0x98c2ff824492f7))))))) (q (q (q (q (q (q (w 0x1e14338809d0d52 0x17fe16f891d00fa 0x17fc35988c91339 0x247403e899f0d56) (w 0x131c265842303fa 0x1ecc2b187891282 0x16cc31a83610716 0x1e4416989910b72)) (q (w 0xcfc1a283490822 0x82435a86b712f6 0xf422ffc3b50d7e 0x412165c2cb059e) (w 0x232619e82cf804e 0xae427e81790a85 0x1aa445180950f8e 0x7f434786af11d2))) (q (q (w 0x12d227ec6ad00fa 0xa6c0f384f50916 0x13f42a1c6ab1362 0x112c22883a10d5a) (w 0x2704429835505aa 0xd563608439102e 0x132c1aa88550d65 0xe2c1c48381098e)) (q (w 0xbd44294355876a 0x1ac4104835507a2 0x158c2be86bf0bfe 0x16c441385af0b72) (w 0xd561da86b50826 0x1ab44d88939056d 0x11ec23f84b503ce 0x39c16682fd12ea)))) (q (q (q (w 0x27041ed834f017e 0x1b0435b830f0d66 0x162c18087f3076a 0x15f41aa86b9138e) (w 0x1ad420985b90b5e 0x17fc35883b50412 0x474490858e86ab 0x2a608586ad0152)) (q (w 0x264c1e843898d6a 0xd561c483548897 0xa6c27a847104fd 0xe6c03484fc8713) (w 0x228c16a84510486 0x1aac10a88f30d52 0x7f426386ad0712 0x108c49984390996))) (q (q (w 0x205c4138789098e 0x1aec2be85630a1e 0x16c42d9838b0702 0xf4422585b90b5e) (w 0xd341a484110c2a 0x17fc3588355067e 0x1afc10486b5076a 0xd8445443558d82)) (q (w 0x1adc1e8c9611396 0x11ee16c88528897 0x163e3e483071321 0x163c2ffc34908f5) (w 0x112e22586b90b16 0x25b4496830f0b2d 0x162e073834f10e2 0xc0424380210679))))) (q (q (q (q (w 0x1fcc1cd83d705aa 0x263c2d786b3102e 0x162c19f83450822 0x1ac40738081069e) (w 0x2484082408190e2 0x162e1c486aa81cf 0x163e265825511c1 0x163c0fe84fd0b15)) (q (w 0x1aa227ec6ad00fa 0xe243e386ab1202 0x56c22884cd03fa 0xe8403486ad09fa) (w 0x10e442982d50736 0x158c2be86c10d76 0x16bc40b85b90a1e 0x16cc3c485b1104e))) (q (q (w 0x2374295458b8826 0xd3c4e086b306c6 0x16bc3d988170b16 0x2a435b84130b72) (w 0x16f404088710d62 0xcf2295c0810d76 0x24d4279458b8602 0x163e355829b0712)) (q (w 0x13cc2cbc2931079 0x163c47984cb099e 0x163e356849d0d72 0xcf427a802112b9) (w 0x1acc1eb830108de 0x163c1a78363098a 0x1ab424e86b908a6 0xe2449386a88b1f)))) (q (q (q (w 0x11442ec81fd0f8e 0x1a41a784fd02b6 0x163c16a83a10736 0xd1416986ad095a) (w 0x143c2b1857d0d6e 0x209c3f988170b72 0x1ae42d987890b62 0xcfc20885af093a)) (q (w 0x14ac1a686151266 0x1ac436080810d76 0x23ac354406990e2 0x3fc3df80930d56) (w 0x20402486708103 0xd3c05f897508fe 0xc3c35989c107b6 0xcec19b80330602))) (q (q (w 0x942040c7f30d6e 0xe2610a84cb046a 0xad414989a310c5 0x150c35683891146) (w 0xe841cd807d069e 0x1b0404082d505ee 0x1ab440b8349059a 0x1ae416d88528103)) (q (w 0x209c04086bb093a 0x16bc2d8857d0f66 0x21c435884130b72 0x2a422580690692) (w 0xd5422580690692 0x1a635f82090d6a 0xb1a040c32911bd 0x104c2d788170fe6)))))) (q (q (q (q (q (w 0x8262db83d88153 0x105a163c1fd0981 0xb5444643298776 0xa6c10288bc86ab) (w 0x194c06c88388713 0x1b041f986b30802 0x1a603483ed0d6a 0x105a225c38106d5)) (q (w 0x60c0b744fd92ee 0x150e19782d28a57 0xe6a2c7c353073d 0x134440245b786a6) (w 0xcdc16a85b68b7b 0xf5c42483a28c2b 0x1aae3fb82828d1f 0x91235ac0831215))) (q (q (w 0x25c08346b78ac6 0x1aee06283d88d73 0x1b6a360c4d10fe1 0xa3c149880107e6) (w 0x121c25481e08f93 0x1b241d5833c8fe3 0x104c2d78817073e 0xfac1f4834f07da)) (q (w 0xc4406f810900fa 0x218e1f989b28fef 0x79c3e486c30db6 0x121a3e4c02903c2) (w 0x1b542538871834a 0x1b2416f86d3093a 0xcf419f82d51222 0x42403e87c90672)))) (q (q (q (w 0x2002446c7f70d96 0x7841fa829903ce 0x37401286550d86 0x1fdc365888d01a2) (w 0x2a44c586d6911b 0xce436483f3094e 0x1b4c18988d10db6 0x1aa424f84a10daa)) (q (w 0x1243fb86cb111a 0x1ca3fbc6910d8e 0x2b41bc822500c6 0x3ac1ec817b0366) (w 0x1fcc15a82b701da 0x16e42d7857d0a52 0xcfc49040638532 0xfd43fb8063082a))) (q (q (w 0x37c32a86c30d96 0x1a4405f80d101ba 0xec4e640638d9e 0x47430b86550ce6) (w 0x1ce085812f024e 0x2002056c4010f99 0x1b62076c2a70802 0x26431b41b384da)) (q (w 0xde60d18290844b 0x14a61f987eb1361 0x1b6441183c90449 0x1b140398062844b) (w 0x1ce210848880c7 0x78a031c0630d99 0xa8427a47cd83f2 0xa0c0c681e0911b))))) (q (q (q (q (w 0x22f61a6833a9147 0xaea46ec9531361 0x69c14842bb84da 0x42411287f691bf) (w 0x12403181050216 0x1b62031c6cd0d8a 0xd3419c47f789a2 0x12c19c48e1807e)) (q (w 0xf24136899491e7 0x242e25086d29203 0xad2493c49f0da9 0x13ca496c2670546) (w 0x89e15182b5044e 0x24ce0f481eb0a01 0x227e14d889f1361 0xad249ac0c90a09))) (q (q (w 0x52a132c29504ca 0xa4249cc1e903d6 0x254e1478941845a 0x257636a849d0da5) (w 0x12ea4b6c6d102b1 0x1b44428497789a2 0x214617d82f5059a 0x248a295c1dd0a55)) (q (w 0x14ac19d497b87ea 0xe2c1c084c68a57 0x264620c8976931f 0x7824c9c29b0ae1) (w 0x68c147499d83f2 0x26ce210898e933f 0xcf42538021090d 0x1e124e0c8530626)))) (q (q (q (w 0x139247cc35311f2 0x114c22e86d909a2 0x127436986d7084e 0x11e414249c78daa) (w 0x78a23cc0cb12e2 0x782226c44d0962 0x244c4b689d783ea 0x213c368844d08b2)) (q (w 0x11e436182130096 0x271c4c784cb03fa 0x1274369849f0d52 0xd1416983810716) (w 0xfcc28786d110a2 0x1fcc2d987890db6 0xcfc20b85b90b5e 0x1b341a686170236))) (q (q (w 0xed44e086d510a6 0x15f414982ba889b 0x1b142dc80f70db2 0x79c20b8637027a) (w 0x4240f0810b016a 0x9c014801d020a 0x113433987e311ca 0x1aa43b9833f076a)) (q (w 0xe34366834d093e 0x270436a834505a6 0xaee368885110a6 0xc441c6c04b0679) (w 0x127c35482bb0d96 0x215215dc9c10daa 0x21441a282d30702 0x1b4402583390ee6))))))))) (q (q (q (q (q (q (q (q (w 0x1f8e25981e0889b 0x19cc36b893108f1 0x205c3f981090b6e 0x16e42d7807d0a1e) (w 0x1b6c1f9841112e6 0xcfc15d82d5076a 0x1b5436183810716 0x1f8c0d281a1004a)) (q (w 0x12c15d82df0d92 0xd1416986cd0d96 0x79223cc6d110a2 0x694427c8c102e6) (w 0x1b4c24e86d51227 0x1134025833908f2 0x1b343e187c8889b 0x7e436280630ce6))) (q (q (w 0xa401383b503c2 0x12c22683110d96 0x178c3fb84ba889b 0x1b2c2db83530b32) (w 0x1b5c16986db1392 0x121c20c8421092a 0xb5442886d112d6 0xb7c36486d50626)) (q (w 0x127c25082bb0da6 0x25a41da844d0d52 0x1aa424f86d50626 0x4bc3624479889a) (w 0x16dc40b85af082e 0xb541da89b30dae 0x272436586d30576 0xd14366861705a6)))) (q (q (q (w 0x1b2423c833f069a 0x128436a86d305be 0x1b4422686a9093e 0x240a15dc2bb10a2) (w 0x11c4278444d896e 0x1aa626887d888f3 0x16f23e4c16908a9 0x2fc44f47d98536)) (q (w 0x2146026833a8fef 0xf5a498c38106cd 0x271e20987f58fea 0x27661ee88490735) (w 0x77a4edc18902e5 0x30c07e416982d2 0x277e092865093bb 0xcf43b9801f07c9))) (q (q (w 0xcda4f0c311066e 0x56c3cf49e38692 0x2796229845b08ba 0x7044f3c22d0559) (w 0x202640482b893d3 0xfac1f483831371 0x131c11882169373 0x1eac19d49eb899a)) (q (w 0x131c11884cc8f57 0x85c26649ed86ca 0x26624f6c36513da 0x5b412949ef8342) (w 0xb7c014884e93e3 0x20224f9c33b0672 0x124464480984ba 0x116c0c4816e9193))))) (q (q (q (q (w 0x48c15b49f588a6 0xd3431149f78532 0xb7c22d49f983da 0xce417989b893f7) (w 0xb7c4fa49fd867a 0x2806187848893ff 0x53c0c2821b04a1 0x12fa0b8c9ab02e2)) (q (w 0x81425f487b90f6 0x280e1028240897f 0x10c421989c50e99 0x23443d5891c940b) (w 0xe943d647ab85be 0xb7c22c43a58702 0xbf417b83b088b3 0x15d4401824085ef))) (q (q (w 0xb7616e83b0940f 0x26c223dc7cf08f5 0xe0c1f447cf83da 0x154a504c97f06d2) (w 0xe0c1b44553867e 0x58e0b187409417 0x28360ff829d04fd 0x1222507c4d10e75)) (q (w 0x1b32508c4830656 0x24c1cf416382c6 0x19dc08d861a9427 0x10042094a158df6) (w 0x286624b8482942f 0x56250dc5050a91 0x7c0f04a1d8eaa 0x288606e828e943f)))) (q (q (q (w 0x562511ca1f051d 0x1bfc0ac4a258d06 0x13242ec8234944f 0x28ae3ca84e89453) (w 0x1152516c42108b5 0x8cc1454a2f8842 0x62c0c281de9463 0x28d601281e49467)) (q (w 0xa3a51bc38306cd 0x28c20cbc197117e 0xfd43364a318456 0xf243184a3987e6) (w 0xf243204a3b8cd6 0xbdc2234a3d8e72 0x1b941fa865685ef 0x29062688a2a947f))) (q (q (w 0x4f2491c3f31245 0x100439d4a4381ee 0xa3a51cca390cbe 0x291606e81050042) (w 0x17f23c9c7930b1d 0x28e443b45fd899e 0x281e50382b290ef 0x291e34284a10ce1)) (q (w 0x1274034816d0d09 0x66c50c4a49893e 0x28cc01081e29497 0xb4a0c2c18b030a) (w 0x12743434a4d8bb2 0x294624f8686949f 0x19f2529c0db07cd 0xbd43c74a5587e6)))))) (q (q (q (q (q (w 0x5ac10b42fd85fa 0x2966197896a94af 0x296e21083071316 0x104c328810b01e1) (w 0x205c28785af0b2a 0xfcc1dd839b0b3e 0x6c33a868d0cfe 0xc4c24481a7004a)) (q (w 0xd3c1b183870cfa 0x17640fe85d70cf6 0x295c22a4a5d8842 0x6fc0d38a2508ce) (w 0xc4c210898b0912 0x176452e84c709ba 0xb6c3458a5b05a6 0xb54210868305be))) (q (q (w 0x16ee1e085ba94af 0x296e24a846505a5 0x27d451282110bb2 0xa40d2819f1316) (w 0x108422d81890d06 0x102a0cfca570f1e 0x3da52ec4c90bb2 0x17d4328801d004e)) (q (w 0x131c33a83630cfa 0x1374109822d045e 0x296c51285d70bb2 0x624341868d1432) (w 0xc0452b878f08b6 0x67c241848b0912 0xc3c19c41898842 0x17d61a9868e833f)))) (q (q (q (w 0x295e1dd83c10c85 0x295c32683bd0e8d 0x1c741e4863e94b7 0x298652d872914bf) (w 0x1d12531c5e109e1 0x77a532c64b077a 0x86c1274a678042 0x27ce02589f28437)) (q (w 0x78a3e9c1a50fa5 0x6243444a6794ce 0x248401287e294d3 0x43608689b68fc7) (w 0xa3a435c04710d5 0x152c2c849b78342 0x184c097867e8b23 0x49c3fe47c38f86))) (q (q (w 0xe9c49847fd8532 0x1f0e3e18a149263 0x15ca50aca5714bd 0x21a44ba45738862) (w 0xd6e160835a92eb 0x16323eec42f0fb9 0x49c076458d857e 0x16d621585b481db)) (q (w 0x27f2480c12d1201 0x113c4ed4a57861e 0x276e48886fa889f 0x1ec252fc22d04a1) (w 0xc044ec4a6b8052 0x19624ecc33905aa 0x9450f4a6d8242 0x14d42b2826e943f))))) (q (q (q (q (w 0x1316262842484df 0x56229ac0970205 0xc4c3d845658eb2 0x1c9c268872a94df) (w 0x29ce1f9870894e3 0x13aa53ac1a31445 0x66c0ef47958f2a 0x126e195849a94ef)) (q (w 0xf4e0f183d30675 0x28a253cc09b04a1 0xd4c25d4a7b842a 0x1d54268875c94fb) (w 0x5623aec1590eb2 0x83c0ac4a7f8862 0x2a0e1b284c69503 0xa22542c31512fd))) (q (q (w 0xa2a144c2a9041e 0xbd446a4a87842a 0x115a46ac3af0766 0x7c45f445785aa) (w 0x35c1444a898522 0x2a26544828a8513 0xab2545c09b0c65 0x5b41274a8d841e)) (q (w 0x94c0b58a80951f 0x17842b84a9184a2 0xf642fe84f28bc3 0x1aa635484128bfb) (w 0x62634481890d0d 0x98c1e080870f3d 0x2a4e10282428f3f 0x29fa531ca630979)))) (q (q (q (w 0x24aa519ca311466 0x21ec142496792ce 0xfa41f180bf069e 0x1e960bf87a490f7) (w 0x1d7a54ac75102b1 0x197a54bc4a1093e 0x17942974a998182 0x2a660658a988bcb)) (q (w 0x2a6e0ad818d03bd 0x2a7604980830c7d 0x2a7e06280cb0ca1 0x1b22550c0c30cad) (w 0x2a7654e8637010a 0x562551c73f02b1 0x7b415b4aa58e9a 0x2aa60498244954f))) (q (q (w 0x69c24484c50521 0x12d2262c97f01c6 0x45415a4aab869a 0x12a42414aad84ba) (w 0x2ac60c9827e955f 0x219a559c4a10e81 0x12fa55ac1ed006e 0x174c24944bf86a6)) (q (w 0xc8c249c1930a96 0x9fc27981d3035e 0x17a443e850f0c02 0x152e14d84bd14c6) (w 0x82c26c85590bd9 0x85426544d98446 0x17b6020899c8ba7 0x3d2355c6ab07b5))))))) (q (q (q (q (q (q (w 0x127c35840f587da 0x32c01b80fc94c7 0x2ae609887e0956f 0xce41e9847d1555) (w 0xf4e1a6804503c2 0x7f426784c914e1 0x7c41e9861e88fb 0x26fa555c1e70dee)) (q (w 0x1b824dfc4d109ae 0x1cac149829b14ea 0xd0420a4abb8dee 0x18240a587e70b06) (w 0xf0c44384f304ce 0x24b255ec12f078e 0x17440a584f10fde 0x26fc55e83ff0b06))) (q (q (w 0xf4c30f812f03de 0x1cac34c871f0e16 0x1c940f38abb0dee 0x1ca438e83c70786) (w 0x13d40da89be957b 0x2aac55e4abf89e6 0x2af639284a10d62 0x52c55f83fd0b05)) (q (w 0x99c1a08343104e 0x139440284fd0be6 0x187c09781ef137e 0x1c7c385843b07a6) (w 0x1cac38e87290d32 0x2aac0f38abb0dee 0x13f639284a10d62 0x13f22f9c26d1305)))) (q (q (q (w 0x281c36444fd957a 0x29c426481fd0422 0x1e2422284e7099e 0x9ac0ac82b30af2) (w 0x1064390817708c2 0x124427a49838e52 0x5142df858307fe 0xf1c1e184d1137e)) (q (w 0x2aae187871a828b 0x2af624583f30902 0x51455fc4f109e6 0x4bc15b8577104e) (w 0x1c7c38583d30c3e 0x1cac38e87290d32 0x10643928abb0dee 0x13f437b8abb1306))) (q (q (w 0x260e39284191496 0xfcc4b88ab90cf5 0x1fcc0cf871b11da 0x26c444f8575017e) (w 0x1204370812f0602 0x6340ed81a30c3e 0x2abc0fc84a90966 0x1c9420c8a611306)) (q (w 0x13f437b872b0e3a 0xcfc010819e91db 0x1f9c18784170912 0xadc1f9857b0e36) (w 0xf4c30f812f1002 0x2aec395871d0dee 0x4bc4318aaa87a7 0x68c30f84810dc2))))) (q (q (q (q (w 0xf4c55781f90952 0x1c74392841911da 0xf4e27e86f70e56 0x83440180670489) (w 0x13f61598a070aea 0x13f40fe821d14b9 0xa8c2f748ed940e 0xf4c25086b08bdf)) (q (w 0x13ac3c582b287a7 0x68c5578a228f17 0x260e149829b0dc2 0x187c32e80411399) (w 0x47409781270cf6 0x24ac5384ac18216 0x291433d4ac3899e 0xae4149810b023a))) (q (q (w 0xace3e586e10566 0x2b1632e80d31125 0x2aaa1e9c49d07a5 0xff42c44aab923e) (w 0x69c48a4ac787fe 0x2456495821514ba 0x13442b88abd09e1 0x5dc108882e957b)) (q (w 0x28643e385090d92 0x9fc0c681d3031e 0x133c26b84c903fa 0x2afc14d86990e3e) (w 0x1ca429d8abd0e4e 0x15dc4018569104e 0x170439284190aea 0x1c741e9841b0afe)))) (q (q (q (w 0x122c1cc4ac98536 0x3443ef4acb89e2 0x1974394825f0fbf 0x474093863f0cf6) (w 0xacc4d8810b025a 0x2b36370871d1592 0x207c53884d111d9 0x56c0b684f10d92)) (q (w 0x2abc0ef87290916 0x1c8c20c81a30906 0x106c2e085590e4a 0x23b6566827707a6) (w 0x11540a2845d0f15 0x207c27e815b02ba 0x1c2c26b8ac30d92 0x1c8c20c86990e3e))) (q (q (w 0xf4c20d85c10ab2 0x1ac456682770e3a 0x2af455f872911da 0x1c7439284190e52) (w 0x265a0a2c577104e 0xd8c27e82d302b6 0x2b0c26386c9103e 0x106439084cf09ae)) (q (w 0x1c9c13b83d30e46 0x268c32e44fd8e52 0x2b343c5c293054e 0x187a0a2c1450e4a) (w 0x4bc093867b158a 0xada476c10b023a 0x5143c5c8ed0f16 0x516392871d159a)))))) (q (q (q (q (q (w 0xf4c20d857f0a75 0x139c1e384628a77 0x24cc4df8267100a 0x1c7c29d81eb03d2) (w 0x106c2a885c50d32 0x1ca42bc878907a6 0x1b840a2871d11da 0x24cc358453b9592)) (q (w 0x1c7c29d8abb0546 0x106c2a887250d32 0x14ee0a281e707a6 0x207c2bfc16d14cd) (w 0x1c7456085c5856a 0xa6c0f387230d62 0x268e1e981450a76 0x7fc2b181cf0f8d))) (q (q (w 0x197456587df0c16 0x474093863f0cf6 0x24b4085871d0be6 0x7ac0f48933137e) (w 0x1c7c14d87291346 0x154439284190d32 0x14ec0a283d30836 0xad40b6881e9347)) (q (w 0x1ac40d18abb03be 0x1ca4476892d1266 0x14ec4d186e10e3a 0x1c9439186990e3e) (w 0x79c1e9841b0aa2 0x12dc10d4145828a 0xf4c2bf87228a77 0x19ec3ef865c9347)))) (q (q (q (w 0x9fc23e84f08fbf 0xa6c20c847708da 0x1ca42bb88270ad2 0x13f223ec1450aea) (w 0x36c1f48559060a 0x107438d865d0b82 0x13441f683f30802 0x1c7423684f109ea)) (q (w 0x1ca42bb882707a6 0x13f623e86e1028a 0x156624f886d0d61 0x1b840a284fd03ce) (w 0x23d416944fd88fa 0x1c6c18b899701b6 0x1f1c1eb858302b6 0x7f41a785bf078e))) (q (q (w 0x131c20e86c90826 0x135456184ed0992 0x1c2c2678a7109a2 0x1c8c20c87210e3e) (w 0x23b4153865d07a6 0x1c6c06d8838898f 0x131c27783ed07e6 0x200c38e847508da)) (q (w 0x1f9c2bb88270fe6 0x5142ba87290af6 0xa9c32e847d0dc2 0x49c3ef447589fa) (w 0x26c412f810b023a 0x207c15a447d8f96 0x24cc3588ac11346 0x134426b841d0aa2))))) (q (q (q (q (w 0x1ca41e986990e3e 0x2a3c40f441d83ce 0x131e56082b504ae 0x10740a2846d09e1) (w 0x1ca42f9863f08fa 0x11d4370829b0e3a 0x9fc0fe84c6883b 0x143c24f84770d62)) (q (w 0xa6c38e841d0c16 0x5141e987230dc2 0x15fc531441d88ea 0xadc15a81e7103e) (w 0xf4c391871d11da 0x11b620e8475028a 0x11de2c284af0afd 0x298c1e987230832))) (q (q (w 0x11d438e82b3103e 0x119c3e443d3828a 0x298c0d08a2288cf 0x11b414983d303ce) (w 0x24ba0a2c145083a 0x13240fe827f031a 0x596005816487a7 0x1caa20ec7df0c7d)) (q (w 0x4b420e4145828a 0x1076085811d024e 0x270a0a2c1450ded 0x684544446d81a6) (w 0x11f6036835a88eb 0x85a263c0db1249 0x12c3dc44fd829e 0x15060d285408c7f)))) (q (q (q (w 0xfb41f987a70e35 0x1c6c263865c8d33 0x1f261f683f30802 0x2aaa3efc18d0509) (w 0xc0423f828f017e 0x23d603e825488ff 0x165e10a8597056d 0x207a31fc16d0c7d)) (q (w 0x165e37b82b90b2e 0x412492c03f11fd 0x6940f040418082 0x12c0f049a3915e) (w 0x1a62544c1a5137f 0x29c425d84f3069e 0x1cac38e81450e4e 0xd6c1eb46998e52))) (q (q (w 0x33419083c3078e 0x227c294886307e6 0xc04187818d0e36 0x1c7c24584810906) (w 0x15d43f987290e3a 0xd6e37b872b1362 0xf4e27884cf07a5 0x15d42b4829b06b6)) (q (w 0x1cac4d88577104e 0x12dc37b871d1582 0x7f447a85aa8a53 0xcc026827f0cf6) (w 0xa6c0ef81e3031a 0x1cac4d885750ad2 0x23d637b871d1582 0x95c1398a1509d5)))))))) (q (q (q (q (q (q (q (w 0x7d44178211049e 0x1e2439488f503ee 0x2b0439589b10af2 0x1f4a47ac6f70e3a) (w 0x77419d4aab8916 0x112416a8aab0966 0x170c0a288f502b6 0x1a6429484210e46)) (q (w 0x15d443e8577104e 0x2b04395829b1362 0x13ca224c6f70e3a 0x1c6c43183f309c2) (w 0x2aac25981dd033e 0x209c39484490a82 0x1cac14d89b10aee 0x112637b871d1582))) (q (q (w 0x15043e981f702e5 0x14a4210848b0892 0x21f42bb88270d32 0x1cac14d89b10aea) (w 0x112637b871d1582 0x197418780d907d1 0xfb41f984010e36 0x15dc413844909ea)) (q (w 0x2b04395829b1362 0xf5a224c6f70e3a 0xc3c38d891f08fa 0x122c19084870602) (w 0x11f6395871d0e3e 0x2aec23f84a91085 0xf1c23e84f50526 0x1f2420984150786)))) (q (q (q (w 0x1c7456087290e56 0x131223ec1a30dee 0x1f9c23e447f862a 0x15dc2bd87f3104e) (w 0x1c7456085970aea 0x12dc22486e10dee 0x131655789a288fb 0x112437081a308fa)) (q (w 0x21f44ab828a88fb 0xacc44385750526 0x5143e4863f103e 0x68c37b871d1582) (w 0x1ca453884490dc2 0x11f4212872b0e4e 0x122c4ac857689c3 0x13844c18483056e))) (q (q (w 0x1b840d1847d14e2 0x1cac38e8ac10892 0x1c8a224c7290dee 0x112435884210942) (w 0x15a441383d28893 0x26c41ad85750aee 0x1cac37b829b096e 0xf4e06889c286b7)) (q (w 0x49c30f867b0cba 0x1c741ad812f023a 0x25aa1adc4490dee 0x23b43e48415067e) (w 0x207c159857b0fce 0x11241ad86e1122a 0xace395871d0dee 0x15dc43e88270d31))))) (q (q (q (q (w 0x1bdc14d89b10aea 0x152c503435b8e56 0xd6c20e825f040a 0x1bdc38e81450536) (w 0x1c9c3948a7108d6 0x1e2a1adc72b0566 0x1bdc39585e90afa 0x69c145441d8e3a)) (q (w 0xa4c20e84bd03fa 0x29c40a287c90d82 0x1cac15987270e52 0x1bdc1ad86e111da) (w 0x127439142b38e3a 0x1076159835b8e4a 0x105419f802911e5 0x112637b871d1582))) (q (q (w 0xfb41f988390e35 0x2fc395871d0892 0x1bdc14d818d0506 0x12cc19d44498e56) (w 0x11f60f281e108a2 0xb6c18481fd1499 0x207c22988f3140e 0x56c25784b30d92)) (q (w 0x7940f0885908fa 0x15a43f384490096 0x2b044d885750af6 0x1bdc14d871d0e42) (w 0x1386370841d0e56 0xd3c23887f707cd 0xfcc25d84f10e36 0x1b0443e882707da)))) (q (q (q (w 0x1c9c53885750aee 0x1ac456084e11362 0x514370829b093e 0x1c9439486f70e3a) (w 0x11f225dc72b0566 0xa4223ec1a10096 0x7d43f1882f0426 0x119c43681a10096)) (q (w 0x298c20e84bb08fa 0xa4220ec2b30e4a 0x11f60d0804b0fc6 0x12ec0a284bd03fa) (w 0x10743948a710e4e 0x107606b89b6828b 0xadc14982a70cba 0x1cac0a285e90afa))) (q (q (w 0x1c7437b84bb11da 0x516159872514c6 0xace0f38a890e49 0x15a43f38449137d) (w 0x1c8c2e285750af6 0xa6c0f382b3093a 0x1c74560872b0dc2 0x512224c1450dee)) (q (w 0xd3449242b38566 0x187c24f87250977 0x51422486b103da 0x12ec30f44498dee) (w 0x51415986b103da 0x11242ac86f70e4a 0xce20a2c14503ce 0x112601f82b38622)))))) (q (q (q (q (q (w 0x121a270c5370b9d 0xd9a294c495060e 0xf6a266c4cd0bb2 0x17f2239c4f508e6) (w 0x13e229bc827108e 0xfcc4cd454b811e 0xbfc05b45598196 0x8cc11b80b78176)) (q (w 0xbfe1fa86ba846f 0x165e3df803303c1 0x1f7a2e1ca9b04fd 0x170c50145c5817e) (w 0x173e2b588c28b87 0x9022fec3070671 0x13e20aec26102ba 0x2242a5461f818e))) (q (q (w 0x14042a8841a8a97 0x1a6654e867a8c7f 0x1aee1f980cb0a6d 0x1aea128ca2904a1) (w 0xa0a35dc0cb1016 0x70c243447388e6 0x1ac26f41c38376 0x16226fc28304fe)) (q (w 0x1ef4140402f805e 0x15d43bc85690f0a 0x93a360c0cb056e 0x94a116c22d0466) (w 0x8c0e1424f80fa 0xfcc47d8ab684a7 0x19a4268866c8d93 0x1c8612f82b48e3b)))) (q (q (q (w 0x832394c25f0ca9 0xfcc39c420d8aae 0x13b427445578ee2 0x22c2276c5f1056a) (w 0x1494067478b83da 0xc8427a40cf89fe 0x149612c89390b06 0x1da23dec03d1339)) (q (w 0x12843b147c9893e 0x1f7e24e87688fa7 0xe8a3fbc77b01f9 0x1a2405c2bd0582) (w 0x56c0e6881f83c6 0x8320e6c1e70066 0xae2035c14300d6 0x1284034414383e2))) (q (q (w 0x210e24f8068841b 0x206e049881b01e5 0x1a2458c4a10e65 0x12c46048ed90da) (w 0x23ee1f984f291eb 0x16aa48ac4a10ec9 0x210c3334939806e 0x25660ad87b892af)) (q (w 0x24e24c1c8430e05 0x121c54b493983da 0x23f606188fc9347 0x1e4a503c49f0e05) (w 0x6cc31b4a6387e6 0x232c31d41b3913a 0xfcc3ca4637913a 0x2a7404386328f2b))))) (q (q (q (q (w 0x59c0f148cb872a 0x23f61fa88fc94e3 0x185a434c8690ea9 0x1e2a555c62d04be) (w 0xfcc3104aaf8fd2 0x29543464ab78c5e 0xa0c0e582b694ab 0x14b43bc856b0aea)) (q (w 0xeec12f89949577 0x2af60c48684932b 0x227a0b5c16b0435 0x2aec3df81d103aa) (w 0x139255fc29b0196 0x2aea560c42f0856 0x7f453c4abb8532 0x1c6c04986ca9587))) (q (q (w 0x13e40bf85008e37 0x13cc19088b282ff 0x201c55448b389de 0xbe0fd802e958b) (w 0x4740fdcac50571 0x14bc0e7855e958b 0x266a2afc0ff10ce 0x8c40ac4ac980fa)) (q (w 0x228645087688463 0x2b2e139821114f1 0x1a1202bc02d00ad 0x4bc3084acd8942) (w 0xeec2754acf824e 0x1ca43354ad184be 0x25b412f85648e53 0x2b4e03c80ba92db)))) (q (q (q (w 0x2b5610283530981 0x2b5e3b583f30e69 0x1c02066c0cd0a09 0x44c32c4ad98942) (w 0x2b7624b898a95b7 0x277256fc1bb02b1 0x18423f6c3f50fda 0x184a4eec1130236)) (q (w 0x19824eec9dd13be 0x46c36449df821e 0x47408b863a8237 0x47409686328d93) (w 0x2b8e398815895c3 0x2b9631c83c90de1 0x2b9e3b884010cd5 0x108a10dc22d0435))) (q (q (w 0x22bc5374ae9928e 0x1bcc065873a95d7 0x1884065861895db 0x2bbe07f80fb006e) (w 0x153a578c0d907c9 0x53c0b54af38626 0x2bd616f83b082d7 0x1eb257bc1a70911)) (q (w 0x28fc3714af985be 0x6060c0826e947f 0x9be48d87850cbd 0x20a257dc66302b1) (w 0x37c0824afd81a2 0xb3a580c03b15ff 0x8ec46542cf8076 0x259e10789669197))))))) (q (q (q (q (q (q (w 0x297a11bc14f046d 0x10b42e84a5f8466 0x138621684e08ba3 0x2ad249cc1191271) (w 0x12c3f14ab58232 0x23f608988fc8fc7 0x1fb2056c1270159 0xfd430847ed8226)) (q (w 0x6fc0ac4b038c42 0x25ee062897a837f 0x2c162d4850f0501 0x20fa583c80b0e15) (w 0xeec372483f82ce 0x12743b246e18dc2 0x29243434b098ed6 0x1d9c24e87609493))) (q (q (w 0x188c4ef867e9617 0x12c53749dd93ba 0x1d241dd872a93bf 0x1bb424e86ea8e57) (w 0x199424e8666961b 0x1ccc24e8734961f 0x2c4e01b86289623 0xa0258ac36507c5)) (q (w 0x256a58bc2a10182 0xeec551495b876a 0x1e9a2b2c82f0aca 0x1bc258cc34f07da) (w 0xfd439c46e18dc2 0x2c7601481e09637 0x19da58fc16714cd 0x186a590c6c915c2)))) (q (q (q (w 0x259c52e412b8256 0x259e10a89470846 0x26261f9898911f5 0x274a591c03f14dd) (w 0x35c3284b2581b2 0x4ac31d4b2781ba 0x42c29a88930257 0x25c090863a8a6b)) (q (w 0x42c06881070cb2 0x2b6c33b4121803e 0xeec1d7814495b7 0x25c3184b29876a) (w 0xdcc2c64b2b81a2 0x28021b9c3db07b2 0x4743284a01834a 0x1a1256dcadb024e))) (q (q (w 0x228a596c701023a 0xc243d048a38a1e 0xb641ec82d30fe6 0xebc1d8834f06c2) (w 0x1e8602387c48613 0x512597c49d0e05 0xcec40b82d50742 0x4f4209834d0b5e)) (q (w 0x42403e809714c2 0x2c3a598c049020a 0x2cc65988b1107ea 0xa441478a1913cd) (w 0x259c2128b31034e 0x1ac449f87929663 0x1f45308a970d7a 0x1244e681090262))))) (q (q (q (q (w 0x79412582908d63 0x1ec435881090052 0x1ac64b38b310092 0x1ac249fca9700d1) (w 0x1ac64b3842515d6 0x230414481f515c5 0x2cce0d0804710d6 0x2ccc59ac4a10d65)) (q (w 0x1ac659886b10e66 0x127433889df0d0d 0x1ac4338c6850942 0x2cc602487c48d63) (w 0x291c0d084c5149d 0x1ac459884250d0a 0x2ccc4a38a4e9667 0x1ac63588b310d0a))) (q (q (w 0xa441478a191519 0x2cbc3804a19834e 0xb54180838c951b 0x205c3f985b707ae) (w 0x2cbe1a984130b5e 0xeec59783f31611 0x24fc1adcb0b06b6 0x259c2128aeb12ce)) (q (w 0x2cbc5758b10965f 0xc2597c967084a 0xac4ce81f5068a 0x12c43683010672) (w 0x104c2d787f307b6 0xae06183f50342 0x21b40f388350ed5 0x4e405c4031893a)))) (q (q (q (w 0xdac4ce8017070e 0xebc02588f512fa 0x2a34018877f0136 0x2c2c587802b076a) (w 0x3e450c893f0342 0xae2128b2f0d62 0x2a52018c02912d1 0x7d40ac40b9893a)) (q (w 0x1d4443688f50d63 0x2a9241ac1a1093a 0x20d443688f503ea 0xac49f81a10512) (w 0xac0d3892e8057 0x22c4015c967084a 0x6844978b108513 0xac21282890d66))) (q (q (w 0xa244a38b108513 0xfcc520402b8056 0x1ace5848b0b0513 0x2baa41acb350e65) (w 0x2afc34248b1884a 0x1a40b88765013a 0x22c425087010dd6 0x5c60158069127e)) (q (w 0x1aca0a1c26b0285 0x22c632486b384da 0x22c424e86b30c8d 0x2c22359ca8d0136) (w 0xc40f081e710c6 0x2b5c4c948b18096 0x105c2d888270ed6 0x23d624e88b1067e)))))) (q (q (q (q (q (w 0xa6c1f984d109ed 0xcfc20b85b11612 0x32c47a875f1162 0x1e8435989ab1492) (w 0xac586817106b6 0x56227bcb0b151a 0x5c0fa80bd04e6 0x252a00bc7bd03c2)) (q (w 0xc40ac834d04e6 0xe1c0b380170332 0x11ec59489ab06d6 0x192400bc09b0096) (w 0xf241da849d0ea2 0x1d3400b877e86d7 0xd6c27b83b506d6 0x131200bc1710056))) (q (q (w 0x5c400b835b834a 0x11c42034017884a 0x9ac0da84df0282 0xad427a892d1582) (w 0x15f428788270f12 0x16c42d988630536 0xfcc2098a8d0b72 0x8ec1dd81719612)) (q (w 0x5c60e3817086d7 0x11ee3bf849d0c91 0x1316065804b0611 0x13de24e874d0d0a) (w 0x13dc3a884c50d0d 0x1e841f9847b0136 0x5c458483c9076a 0x8ec586836b028a)))) (q (q (q (w 0xac49f81c7096e 0x12843754171802e 0x137a262c06906d7 0xad40f481cb03d6) (w 0x15f4287829b1362 0x12842dc874b0e02 0x1a1227bc3f30826 0x12843808abf1662)) (q (w 0x8ec27b83bb028a 0x5c2628069096e 0x245403440178056 0x12ac2434017802e) (w 0x6941898a8911e6 0x12ae0fb8b1e8057 0x5e0b8802b002d 0x1efa05cc0b91549))) (q (q (w 0x59c0ef41718bba 0xac588416783ee 0x1d8200bc017106a 0x65c05c46b38942) (w 0x2c2c3548b088173 0x2c2c26887e48f43 0xfac1f4834f07da 0x7f410780b90046)) (q (w 0x2c2425581a10522 0x5c49f89b70526 0x120205cc01708fe 0xa6c354447f861e) (w 0x120421a89fc8fcb 0x109454b8315115e 0x2a32457c01700d2 0x20e2458c42506b6))))) (q (q (w 0x2c3414d87a107da 0x10941ad47a19612 0x22a23d0c8b10f42 0x12c3d8833906be) (w 0x22ba458c49d0ea2 0x2e600b80b90f42 0x22c43a687d111e5 0x2ca41d8835f0622)) (w 0x514500847b0136 0x2e41da83bb0792 0x2e62128017115e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(6,103375185313602399407587400),(11,69521278232500717235216416),(21,1925295),(23,7674624745370176069774),(24,1704107),(32,788217906391629969),(43,7674566196924947480712),(49,12215115830),(52,1425454),(53,34456821090472030252523526),(57,1094503917571096746),(64,1026942225236975816),(79,1589839395724034140),(84,156547503123621811077211596800598703620128),(86,4612122915974116999197),(91,55616786528941771532173456),(92,73148498413202373788573728),(102,122407096840672632358789126),(103,222849156487367541195838472198),(115,114359948009614),(118,4612122915974116933661),(119,1697892797673570336),(121,10551929453568162258970),(122,6936696433977169379421),(134,10551785325185745502233),(141,309514329630174494103362068497),(144,6752224488537109037089),(149,684626314707599393),(161,11806461178465904492561),(162,1753174),(165,14905419600110310195234),(174,11437526291494759424041),(177,1035927976296177703),(178,10847144907794660253719),(179,100617059385513),(180,1040428282691272873),(181,8929264565456276480169),(184,225329872859625162811017216014),(191,2028404385679464301660219855937542),(192,2129900615736198756450881027457048),(194,12416573609),(196,1040418382992457758),(201,1342130966160048171),(202,1342130966965354539),(203,842269349196808334),(207,129207314808974),(217,100065759207481),(223,1067478468093370536),(225,129206173704365),(226,129206173802669),(230,3288653839),(249,247603725700719154157431570448),(253,215421213946507966182341214239),(260,27808651527870649867649038),(261,11289920813158069854226),(262,1425511),(268,8929066404873313271962),(269,8929075414271926919334),(274,6715330998190666883126),(275,114859759342597481028821024),(278,103916131229862),(280,1103507265045233832),(282,16443408569),(283,6973684499365963677840),(284,16443408573),(292,6936818046562217615533),(295,101167352037399),(296,1094498966547349654),(297,129204495949967),(306,11806208973589042167833),(311,86446239585456102966550550),(323,1418702609883824188),(324,309521584070576447408052830240),(344,93696068076206599713513494),(345,14698545294),(349,14564114486),(355,1666430276136091730),(356,14499591248083033849922),(357,14564376781),(359,111611168940177),(363,10551929453568162258958),(366,1040450275608436886),(379,1049465171444301974),(382,1094503917571219657),(383,12765583798204147130397),(385,181426532745291),(388,330792348026564890534388949780984653676570),(389,129207784661197),(404,12987052816778589241376),(419,125358554357905),(426,9530122311),(427,124829265238709666251997271),(429,15772434607),(430,12470512453668838203410),(437,126456319918127),(441,7018003432872894728653688978079770),(443,517249969341432039186687935647780430217282),(444,1058448728716075162),(452,309519768837001462063827255318),(454,13557612719),(456,36574286084320138514137113),(460,15839617250),(466,1026940026482221198),(488,1094501718346629335),(489,10671595665),(513,2028478672963555933725056765018140),(514,1026942225773822109),(515,262473513392659557448776220706),(516,14832844956),(517,16443408564),(518,121510196510876),(525,194620672491619),(526,103366643802269),(527,1621353595046060072),(529,15705358563),(530,16242229475),(531,16242262243),(545,13651113095330674655303),(547,128108541313192),(548,14698545297),(549,133055538471123),(550,124807925784691),(551,128106460790951),(555,1040455769877454919),(556,127558852731046),(561,1621353597059530792),(563,127008761045161),(564,13724936101522781667380),(566,102815008792721),(569,63145348290970494991996903881989120026),(570,102816284008621),(571,127008761110703),(572,14020088509751536091179),(574,12550815919),(575,129758144512219),(578,15772434651),(585,4021867631413712748587),(588,127557107581101),(589,130307833028780),(593,15772434634),(597,12282355881),(605,1925265),(607,111829918476942290041921591),(609,15772434637),(610,126456320868410),(611,1058466873409495197),(614,1094498968896454834),(617,13872496542212319518776),(620,36272091640008663909163026),(621,129204361674911),(623,52174511276858908223245567086349860904),(624,32947139636544433371283490),(630,8357145076113027251948350610014240),(635,38217840462296436570683574445521887264),(636,1751936541212688390),(637,13651153631026661179442),(638,102266796662953),(639,1787965338231652358),(640,14315123789751604543522),(641,2312442300355490579888528234397714),(642,1823994135250616326),(643,1842008533760098310),(644,15089887040847405711394),(645,3449143),(646,3514655),(647,3547451),(648,37782916774058281973399612),(649,3481873),(650,3547409),(653,3350805),(655,3449113),(656,3514649),(657,3547417),(658,2329486767356351424437063343924869841002446768916767563810),(659,3416349),(660,15772262570),(661,936857586359476391),(665,12214599737),(666,6752224487987353223201),(667,1032515441575152628765896966170),(668,14794739135668052885538),(669,6863017558368784269427),(670,215511393419310),(671,224307486441518),(672,15772016806),(673,1067478470241165512),(677,14351864157160289329175),(678,3383599),(679,13557612689),(680,3187043),(681,9530122315),(683,119854821285981),(684,309514329630138465305336471574),(685,3187015),(687,160949132097927575430135726094),(689,3547447),(690,963869287847886937),(692,3383611),(693,3416379),(696,14020088512500852293692),(697,133056746512539),(702,3547457),(703,127005875372207),(704,247613398103517356855681761286),(705,14942313105852063088706),(706,1044962122311065775),(707,13960298567),(708,15052993570294320398402),(709,13288718411),(710,3911160149773751246920),(711,12618090910408166268950),(712,2711851),(713,3187027),(714,11585118278274758623261),(715,708154901664426648692720926751),(717,1418702609883955260),(718,3514711),(720,2842945),(721,1292583676697788442),(723,3514715),(725,19647258394216945615552526),(726,11806208973589243494429),(730,2454431560583041301546289728946210),(731,12618090910408166268998),(733,4464634531228745654297),(734,309521584070535900715876286496),(737,52178486817342868605389232924977979442),(738,1414224301640867890),(739,1765468785135386664),(740,13318999627365622546498),(742,120960977600714),(743,15385102504420222361626),(744,32947139672586426409041964),(745,1099011913835569335),(746,1950089428668399638),(747,133605831188693),(748,133605831123122),(749,12618009843415447429145),(750,1292583126337929242),(751,1012721393541574235948188950542),(752,13688047119174080364604),(753,3416435),(754,3039519),(758,96218677239953),(759,123617277192009961460531234),(761,11806461196059701379097),(762,34760011924705551143452694),(763,32040297801471359153487878),(766,129206576586894),(767,1761481),(769,87421510402081),(770,127000640020519),(774,1711502556964552764),(778,103370832332375810365915223),(783,117570471193471488694116358),(795,10201014327),(799,262474119626695491017844785186),(824,126458199785502),(839,27808651550416138681237526),(844,7896026205551489368087),(852,309521584070576447957808676896),(853,27808651491857247890653210),(856,1026919682966675624),(857,133056342933551),(858,16926990841650492131713038),(859,1950089428668301334),(860,824246703410585742),(861,8458542304514273450104985848602655),(864,3732416480631746550397719739105311),(868,83569393541151),(880,117660227149882),(909,8043744286519219970071),(910,1089956879851757596),(912,11806461178467179749408),(916,819740898450939932),(917,117656066662489),(942,1089970077414260853),(953,125359158403281),(954,13557153873),(955,13557637262),(956,3383583),(957,2629919),(958,1445673074652561430),(959,126454038577241),(960,11437373169657520209951),(961,1292568831210160160),(962,10551947470165694996502),(963,1292568830941724704),(964,3449209),(965,96718529974000387191210001),(966,837722313356206107),(967,1094503917638443206),(968,1026940026482163865),(969,284755528881373903497283764246),(970,309521583664748077786442694688),(971,36574286124865180886564896),(972,12986944725439260139551),(973,2892063),(974,1589788262728384526),(975,4464580488031405129753),(977,2892091),(978,16617053857906804222971016431100248073),(979,129207382008018),(980,100615380738099),(981,1040456872677785742),(982,1026940026280788110),(983,125358554308808),(984,126458200146062),(985,3547423),(986,15975290227836303171598),(987,129758144512043),(988,1058448728514674830),(989,86441553801713007995387935),(990,11745443985),(991,10551947470165694996494),(992,14765744326),(993,10604380193),(994,968374535870169230),(995,11437526296992653131814),(996,15704457263),(997,11806479192865622130736),(998,96218408689806),(999,96718677547955175890878481),(1001,15436021807),(1002,10551974489564368805902),(1003,2629947),(1004,309521584070535900715809177632),(1005,968361891486441614),(1006,297140974714950986839901093940),(1007,15704457319),(1008,96218006151322),(1009,1433755),(1010,2535600816706162261670369016897568),(1011,3514721),(1012,2892097),(1013,1445708812874547232),(1014,3579078221848289452046),(1015,3121473),(1016,1058456974851915918),(1017,3383643),(1018,1589821252104241226),(1019,1445673074652561422),(1020,2580767),(1021,4612208486017445355549),(1022,29319845686888028321480733),(1023,127008023118026),(1024,29319845722916825407553568),(1025,3383607),(1026,36574286084320138514333728),(1027,2629943),(1028,19647073926779507122053142),(1029,188022327369750),(1030,2810167),(1031,1292563883072208918),(1032,3449175),(1033,2810143),(1034,26599578080272879938953242),(1035,3383639),(1036,3088727),(1037,26296202859679909463449626),(1038,1292563332980850710),(1039,96768164479022),(1040,1040432131183337622),(1041,117659958714422),(1042,2892119),(1043,3416445),(1044,10738720922),(1045,12550668447),(1046,96768768688287),(1047,963869287847886934),(1048,14315123807345938333762),(1049,98967590600828),(1050,126458468352090),(1051,1860035030454681622),(1052,14765744282),(1053,16309330098),(1054,12617998514),(1055,8670811988390934077609),(1056,96217939001494),(1057,1425515),(1058,1094504467595583658),(1059,3416411),(1060,2842967),(1061,1094503917571162290),(1062,12765664863547799822362),(1063,1035927981598785678),(1064,114362498277535),(1065,1704134),(1066,14765744338),(1067,1044962120432017583),(1068,1040432130981970062),(1069,963884682889846959),(1070,85766269542459),(1071,8486340029205837258813),(1072,8929061886975671803965),(1073,309514329630174497402702397472),(1074,1053928081825734717),(1075,19647110820264355939139598),(1076,15369650290),(1077,102816149790879),(1078,12550799535),(1079,13960306886),(1080,129758144315567),(1081,15704260655),(1082,15704899680),(1083,14631010397),(1084,11806208971939372072977),(1085,544759813427198308464242081834),(1086,3383667),(1087,3039553),(1088,716158662750707862),(1089,968361341596418201),(1090,1715907196183052320),(1091,37783211921949166198521888),(1092,2332704912893443004169322554933270),(1093,3039543),(1094,14020088505352482938909),(1095,102816753819802),(1096,19647258443769736931311642),(1097,87971601793169),(1098,1693481561117065272),(1099,13872496542762679066649),(1100,86869271273502),(1101,128649974456375),(1102,83567246254135),(1103,37781330205425513064038426),(1104,1053944579064004651),(1105,130872714015405558066536474),(1106,6863008486290155315225),(1107,1441204661075181600),(1108,15302557905),(1109,3121467),(1110,15772434587),(1113,63140865388218089759925032312006836290),(1114,96216797241383),(1115,1058448728581857422),(1116,711635265403674654),(1117,13651108582383788974135),(1118,13288743054),(1119,103915594293390),(1120,96218677321870),(1121,11585073225236054728730),(1122,1589819052812550214),(1123,1396207697464320022),(1124,13288865951),(1125,711652309847171095),(1126,118761685852310),(1127,1094495120404332698),(1128,127008023068814),(1129,702630265642000443),(1130,8412710711340798935190),(1131,8412710711340798976150),(1132,114362766712991),(1133,14430060745),(1134,309517654212968340240143351840),(1135,129205167079578),(1136,1654929),(1137,259998239548003133278107533346),(1138,111063963394207),(1139,1035928531555958934),(1140,1094477526070509718),(1141,1094477526070542490),(1142,12550799406),(1143,13288824974),(1144,1094495120471548054),(1145,13960298671),(1147,129207314809030),(1148,284753715345052498618726211606),(1149,14020088509750865256508),(1150,3579078226246335963158),(1151,15772287118),(1152,4464548965583463874585),(1153,133056142303399),(1154,27808651491856696322809878),(1155,1099011915513651410),(1156,1292566082363932698),(1157,126456051449903),(1158,11806479192865420607517),(1159,1544788004408262688),(1160,29319698144468883111936022),(1161,1058472368484507790),(1162,15436054575),(1163,29319698112917294823981078),(1164,29319698112917294823981070),(1165,10551803340134145040406),(1166,127008023134358),(1167,12765709902292852490266),(1168,1704091),(1169,37782510941183411468107802),(1170,15772287121),(1171,128655074705455),(1172,120960977617099),(1173,1099011914909311159),(1174,11806479223652350337056),(1176,119861331779735),(1177,117269494144196338226946082),(1178,122407096840658888262115334),(1179,102815746965565),(1180,2398346971400487747601),(1181,1396214294534086678),(1182,16926990841650492131721238),(1183,15705358510),(1184,851283146058317978),(1185,1544752266454679566),(1186,26599578134303431016497166),(1188,127008761110697),(1190,4021867630863151415302),(1191,10671571094),(1192,37782916796570231252451357),(1193,102816485294234),(1194,13557612703),(1195,128654538670108),(1196,1058448728514478119),(1197,118207567044691),(1198,128658296979510),(1199,3039579),(1200,127008090284242),(1201,73450729886136926427529384),(1202,2515308503280075497729613917339700),(1203,1094501165839081626),(1205,15772434640),(1206,6715425585332478287929),(1207,29319845722916825407553565),(1208,12765561280205473407007),(1209,29319845722928921377816598),(1210,133605831114962),(1211,13651153631026661310546),(1212,129758144364746),(1213,29319808829438023770046493),(1215,120410617757883),(1216,1666456664415027250),(1217,15704899648),(1218,127008023118022),(1219,8929206035155875692742),(1220,37783211944481459865616416),(1221,1094504467595583690),(1222,846853145309220565352855535686),(1223,133605831155925),(1224,13651613000388079149138),(1226,299610809352780439751368302624),(1227,127008761258150),(1228,1089973926376063130),(1229,29319845686869884500394006),(1231,1058449279075868826),(1232,111613048217754),(1233,1062975969454014511),(1234,1666456664482406482),(1235,1094477526137757862),(1236,8560329705972183711912),(1237,1089973376687325334),(1238,129206576586950),(1239,11806479192865622130720),(1240,11806479192865622065184),(1241,1094503917571219669),(1242,1445708812606111776),(1243,103366643802266),(1244,8412701700842472407194),(1245,1094478076094898330),(1246,9003105606939157643476),(1247,11812593834),(1248,1925318),(1249,87421711761553),(1250,127558852821207),(1251,29319845736440270149992480),(1252,129207314882773),(1253,15503909072),(1254,87971601817742),(1255,15772262598),(1256,12765561280206010458189),(1257,8412701696994047139994),(1258,129208120172752),(1259,96218878656654),(1260,515043205641529215043431448602),(1261,26599578125317124697358358),(1262,86871888756769),(1263,129208053055663),(1264,1026941126128058566),(1265,13557637318),(1266,571996609764109550677930729494),(1267,103915862720668),(1268,103915862761628),(1269,1094498968359354550),(1270,8966135553749580988598),(1271,1089973926376104090),(1272,1040432681274695830),(1273,118211460120751),(1274,1040455772025569454),(1275,11806208973588706598929),(1276,941305103041044527),(1277,127008761372838),(1278,1026941125120966798),(1279,1040455773166420142),(1280,129207784661167),(1281,11437499272096421175334),(1282,15369691238),(1283,15703998511),(1284,8929210537655118815386),(1285,133055739773139),(1286,11585118260682304167978),(1287,981851247072927834),(1288,129207784546474),(1289,12617969311018801094687),(1290,117657945710681),(1291,12987070831177165439005),(1293,1346612574749343750),(1294,1089970077414260850),(1295,11812593819),(1296,103366643761311),(1297,846779546095444138),(1298,810742502202261534),(1299,98967590600768),(1300,133605830893746),(1301,36574286124867380446691360),(1302,1094503917571063974),(1303,1094503917638443174),(1304,102816753819818),(1305,8375664084311025746090),(1306,96218408771726),(1307,121510666354899),(1308,119857237205085),(1309,702645111263797276),(1310,981868288160776281),(1311,981886983817895994),(1313,544750442739634438176733528204),(1314,103366643679391),(1315,126455515430942),(1316,1053942929327112222),(1317,129207784300717),(1318,8966144564796388343986),(1319,128653464494110),(1320,128653464035358),(1321,990912328639144093),(1322,981871586695684126),(1323,1058471271455735950),(1324,130307900326093),(1325,10201276503),(1326,133605830852786),(1327,103916131229846),(1328,14362542169),(1329,309519770017737215563647942678),(1330,1089954680358510679),(1331,11812593830),(1332,1058472916629209118),(1333,126458199892110),(1334,702614872478982169),(1335,129208053055630),(1336,824255500577480846),(1337,53332555817024),(1338,1058449279075877039),(1339,1058442681200779430),(1340,968375087236792473),(1341,1094498966815842487),(1342,13651113095330339184727),(1343,124806650757288),(1344,8412557571359201657000),(1345,1099011914909573335),(1346,129207314825403),(1347,1094478076094898346),(1349,7932924197298468274200),(1350,15705358400),(1351,1040432681274720431),(1352,69823878640316744065187990),(1353,11437499272096421175318),(1355,15705358383),(1356,981870484633411611),(1357,96768767647783),(1358,963870386016215063),(1359,711654509138894875),(1360,6862891406993494630427),(1361,98967590600800),(1362,1035926881885814886),(1363,11806208974138395328529),(1364,11437373169657520111647),(1365,819734301381173264),(1366,11806208974138932191257),(1367,106692167985821077882535953),(1368,777516413555760094553181634604),(1369,15435825199),(1370,2398328957001978265617),(1371,981863890114289680),(1372,788217356501598361),(1373,86742825899817444212711450),(1374,711631420401696798),(1375,37782289463144991374442527),(1377,968375087236587571),(1378,240186664156269352916145717279),(1379,123315045737123898500644930),(1380,45640528773177699329105946),(1381,1094492919233421465),(1382,126454440779806),(1383,702640713217089569),(1384,113643491624268673533354039),(1385,65289853400915678606860438),(1386,111829881506892948957519927),(1387,1053962166686457949),(1388,15435563055),(1389,86871888371745),(1390,1094503917571096749),(1391,1026919682966642856),(1392,711652310518341665),(1393,981883686357368922),(1394,837753100084912186),(1395,85769960824925),(1396,8966153572544257908890),(1398,981886981669904411),(1399,708167595791243854139286085654),(1400,990912328639266973),(1401,15772205201),(1402,127008090284182),(1403,129207784521915),(1404,8523422702080295075982),(1405,810742502202245148),(1406,10738720925),(1407,120407261962382),(1408,120407261962385),(1409,8043483056850581823504),(1410,1562782060006227994),(1411,188030850195478),(1412,15705358460),(1413,133056612319346),(1414,128658297012282),(1415,128658296766492),(1416,128658297274458),(1417,8633724803119682150415),(1418,1094495670428688586),(1419,11585118260681968443421),(1420,129207313866835),(1421,981850695974756381),(1422,111612242813070),(1423,100617126535337),(1424,86871619936289),(1425,129208053055633),(1426,1026941125121343645),(1427,102814739316764),(1428,945838393240854617),(1429,6752224488540732620824),(1430,1035914782559707169),(1432,118209782210714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a23dc2990505 0x7b431347a19072 0x5141dd8b231002 0x1d9414d830f119e) (w 0x128454b87010dd6 0x1e844b383ed00d2 0xfaa3e8c0170172 0xe32457c0170622)) (q (w 0x16bc40b839b05aa 0xf7c0a283bb0826 0x1f44457834f06ca 0x5c05c87a107da) (w 0x2e64548336802f 0xf7e00b87e3127d 0x1e8600b8425115a 0x1a123e8c2a10d51))) (q (q (w 0x7c3d848af949e 0x28c44b148b1804e 0x20f40e282ad029e 0x854013802501ae) (w 0x13de27b891491eb 0x5141dd8835098a 0x5c11d88f500d2 0x24be3d083df096e)) (q (w 0xc2227bc23b09ed 0x1dfc3b2809b07e6 0x131427b83b50942 0x7c4568431106a) (w 0x23d403484b7017e 0x5c3d083df125e 0x7c01287f08613 0xf7c00b8309004e)))) (q (q (q (w 0x121c253819e8613 0x9c00f8025098b 0x5e18483df002e 0xc26097812d0c1d) (w 0x42c29a80971126 0x2cb21efc10b0206 0x1a41ef84f78942 0x4b45954535802e)) (q (w 0x7c0908107024e 0x14d400b81218216 0x1e8606b8ada8a6b 0x5c29a84f700d1) (w 0xf41a6805889ef 0x7e456d810b005a 0x5c1ef84f70f86 0x1964092861a807b))) (q (q (w 0x541704059959e 0x1f0c0fc8a1e802b 0x13dc00b803d0242 0x1a0c08e86fe802f) (w 0x1d8c25086be807b 0xd342244121802e 0x12740158768824b 0x48600b87630242)) (q (w 0x15bc15a87a90501 0x37c4a743df8af6 0x13de0718a088893 0xfa229ac0df1071) (w 0x1732186c30d01c6 0x12447f45cd8622 0x1ea61b089608d7f 0x230a3f8c88509e1))))) (q (q (q (q (w 0xc4427b4835817e 0x1a66465869889ef 0x213a442c07d1239 0xb0c2fb48938342) (w 0x232e14d86aa8bef 0xf6231bc6370d89 0x47438148f58196 0x47437c492f8e86)) (q (w 0x252e0978628928f 0x19f21efc5a707bd 0x24bc3434947928e 0x259e13189e492c7) (w 0x25a655680830ef9 0x188a4a5c94b0e85 0xc2618486430252 0x1cb226fc50f09bd))) (q (q (w 0x57c1224947928e 0x15ac35d497d84c2 0x264e30088fa8d77 0x10c40a884331351) (w 0x1984088867e933b 0x3ea504cadb0df6 0x99c280480f901e 0xc2409586fa9433)) (q (w 0x28c60d982b88257 0xad40f382931445 0x4743394a238572 0x945434a418d9a) (w 0x22ac2b849bb9376 0x7f444848ab8502 0x5b44f8825504ae 0x2a7434c867284ab)))) (q (q (q (w 0x1aae06286aa8d33 0x2a82409c8130745 0x3fa448c0fb0f0a 0xc143ff4a4f806e) (w 0x2a1e01680f0860b 0x2a263df877b135d 0x1fde06087f713ed 0x3f24fbc03f0675)) (q (w 0x1b42c04a958182 0x17c2c0406d86e2 0x140bf437186fa 0x5fe4da8878800b) (w 0x1fc057805f01f5 0x19a41e9862a80bf 0x474093812f0d12 0x11c4eb407f8e0a))) (q (q (w 0x237e06e88de8b03 0x1d1202bc03f00ad 0x97c36b407f80fe 0x2a861398a1c953b) (w 0x23da556c49f0ecd 0xf5a17ac2fb05ea 0x14dc2d842fb87e6 0x2b062c786f88a6f)) (q (w 0x2a040ef825303c9 0x1c1a125c1a10496 0x23040ac4253802e 0xf5a0cbc1a1032e) (w 0x116a56dc599108e 0x66c4eb445b82da 0x12c535419b82b2 0x8453549d78352)))))) (q (q (q (q (q (w 0x18ec04386c494d7 0x6e40d7828295d7 0x6ce0d986369647 0x6e00d80290661) (w 0x5c2198c58500d1 0x12415941718196 0x1d0424e87428c6f 0x9bc44886e29657)) (q (w 0x224608a896884df 0x64a4b4c1a31445 0x6b418d83030b22 0xa1414088f507ba) (w 0x17a42f3850f0b4e 0x1a20d6c0cb0982 0xfaa181c87912d2 0xfcc209431b861e))) (q (q (w 0x1e1e3c380fc8b23 0x912511c34d00b5 0x27c2c84b2f83ae 0x8861108502813f) (w 0x238a599c3f507b5 0x101426348e382fa 0xe4e2048392898f 0xf6a204c0430675)) (q (w 0x293259ac4f508de 0x1e3e3c7842105e6 0xaae15582a902b1 0x267400f83491371) (w 0x121a4cec33d066e 0x2234141848b031a 0xee42c4488d8542 0x3145994a4d876e)))) (q (q (q (w 0x1fee26887fa9667 0xad40f781f11431 0xd0c4184a19856e 0x1df415a4b378682) (w 0x2ce602588588efb 0x2b6e2db835315b5 0x2cee378825f0db9 0x1b5c344807f05ad)) (q (w 0x1b2636486fa967b 0x271446884b11639 0x2c76023809d13e6 0x86646f81a70431) (w 0x15ac413847904fd 0x237e3fc8b1688f3 0x2a4a59fc1f702d1 0x229a5a0c3a1101a))) (q (q (w 0x200c3f38575082e 0x2ab403448a78ac2 0x2d163d587269687 0x52a5a3c81301f5) (w 0x24c5a24b49852a 0x1a25a2c75500fa 0x26d42f94b4b83ca 0x26d618787768be7)) (q (w 0x2d3612e808310cd 0x68c0f081830f71 0x97408a86b48307 0x28860d38a20969f) (w 0x2b8e13a827315c5 0x2442527c119149d 0x204c16b4b5185aa 0x10341f54b538126))))) (q (q (q (q (w 0x1ac40ef440d87d2 0x1b220b3c20f02ce 0x190c33f820f822a 0x1fbc47d46c99642) (w 0xef430747ef856e 0x2b0656086f68c1f 0x19fa0b3c1a102cd 0xf439f4b5594aa)) (q (w 0x38c06b8876807b 0x1a1449c862696af 0x68c2414b598e02 0x1e76019879c96b7) (w 0xef45aec0870741 0x277c0d2885896bf 0x22c25b0c04d013a 0x24825b1c02510b2))) (q (q (w 0x56202aca1f00aa 0xc9c19d4b1f963e 0x237c48d4327867a 0x23d425c88fa91bf) (w 0x23d6022833a8973 0x9d40ac847511cd 0x19345658a790136 0x85441d83d1002e)) (q (w 0x2d9e01489fc96cb 0xcfc39c85370829 0x3745ab80e30f42 0x14de3b880bf1242) (w 0x269c116827502b1 0x22a419e85d908a2 0xc40de80210052 0x26ec149853711d6)))) (q (q (q (w 0x51453083bb0242 0x85441d83b516ca 0x18ec18489108f43 0x8b403e815904ea) (w 0x11440a288e9134e 0xcf446885d905aa 0xa419f834d1152 0x20ec01881bd0042)) (q (w 0x25ca0dec9bb042a 0xb5422888e900fa 0x234419e85d9028a 0x9c00f833f1152) (w 0x6f4148892116ae 0x4843d082151076 0x71419a84b4837b 0x92445f81f5092e))) (q (q (w 0x239c21182f71546 0x29e404d8a5d04ea 0x23aa0e2c2151596 0x190c0e288b114d6) (w 0x248414841c5837a 0x24e403442498062 0xd34259862310da 0x19fc4dd82930492)) (q (w 0xbde10a807d012e 0x2084128842110e9 0x1bec32181c505ee 0x21ca0dec215037a) (w 0x1a425087410f1e 0xd1425984ad10da 0x71610a883b0492 0x22a41c583810ba5))))))) (q (q (q (q (q (q (w 0x85441d824907a2 0xa4c19f85f284a3 0x4b410a89bb0492 0x15f455342f78792) (w 0x18b443685b900d2 0xcfc1a684b3082e 0xbdc4dd82490526 0x260a17bc215025a)) (q (w 0x12cc256878f10da 0xbdc41d8249068a 0x29c10a825114c2 0x17620dec1c5037a) (w 0xa4c454853715d2 0x6f400b89bb0492 0x6f610a883b038a 0x6fa0e2c3bb0825))) (q (q (w 0x29c10741bf886a 0x8560cc8580841f 0x101a124c1151699 0x4443fb41418282) (w 0xbde21588e284a3 0x1b2203c01f16c5 0x3740cb406d8582 0xdce2178372832f)) (q (w 0x65a215c2af0a49 0x1e0c07e4197808e 0x2202256c03703da 0x20b4034452581aa) (w 0xeec515453783ce 0x174e45c86728b03 0x28aa2f9c1cd1551 0x150c19c478384c6)))) (q (q (q (w 0x31433045438eee 0xf5c05f80f48f1f 0x89c29c40f587ba 0x2cb43a047a183d6) (w 0x190404186ca8fef 0x18e413686f090db 0x87e10f806a9103 0x1b0a458c5d30d15)) (q (w 0x97c4d748b99676 0x238e0b981e2917f 0x217432b82a70de5 0x6400f80f691cf) (w 0x1ac60fb86b091d3 0x23ae1f48a0b07d5 0x163246ec29b11b9 0x6e427049838632))) (q (q (w 0x15060b68540934f 0x282e24081bf0911 0x1bea535c3111649 0x6cc35b4aa384a6) (w 0x56c1f984150b72 0xa418881e50df2 0x2643e288d10d8a 0x1a4420807d009a)) (q (w 0x4c405a83928d6f 0x56405184dd00f6 0xd4c46088590e0a 0xf5c10a8029069e) (w 0x1a402686ff0602 0x1c1a03dc3d50dee 0xb541d080b58776 0x205c3f9807b067a))))) (q (q (q (q (w 0x1341f984150b5e 0x1bdc03e810b00d2 0xb5418888e480f7 0x1ec37c80b51222) (w 0x2a3445486b70dee 0xcfc37f884100fa 0x1ee085846b00d2 0x37c05ac31113f9)) (q (w 0xe8a10ac04d0dfe 0x1dba1c9c247101a 0xa0c142829b040a 0x1b9405486e289bb) (w 0x1ade34986df0dde 0x198437d81230c45 0x239c36e405980b2 0x9fc0d581408247))) (q (q (w 0x18cc136868a901b 0x230604e8a8a8c67 0xb64454886f11b5 0x100e191840290df) (w 0x195a239c2a108e5 0x2a6437180c3153e 0x168e2d180fa8187 0x2a2e36281190c2d)) (q (w 0x2a663a3812f0c59 0x2a7e1b083cd075d 0x18c432181270c75 0x47e08f8660954f) (w 0x2ba6366881b0cfd 0x2c9618784a9090d 0xb4a59dc04d109d 0x1b7217ac9c905ea)))) (q (q (q (w 0x9144acc03312b2 0x1ecc2b187d50f0a 0x16e42c88708969b 0x6cc38383c9169a) (w 0x18ec3628083041e 0x2a4c00480ce969b 0x1f5407d805f048a 0x17ec3d985230ac6)) (q (w 0x1c242688a1709d2 0x83c1e486950dea 0x2a4c4ac405f8106 0x1ecc2b187d5048a) (w 0x16e402f40cf8106 0x1b143838b4d019e 0x1c2202fc63b0366 0x33e2fd889709a2))) (q (q (w 0x244acc2eb06e1 0x3ec05880af048a 0x1ecc29185630faa 0x105c209831f019e) (w 0xf2434a86f50dfa 0x1f52067c083041e 0x16e43d98563165e 0x20c02f8069019e)) (q (w 0x6cc36287070c76 0xf3418380b880bf 0x33e57a82df0f22 0x1c22143c2870505) (w 0x942f648d391a6 0x12c10645ed8082 0x2a2c3394b2f8e02 0x2d36189838c9517)))))) (q (q (q (q (q (w 0x134425f4b6385be 0x26cc17e82d2897f 0x16e4287827e85fb 0x2d963e680689367) (w 0x2b7a5b4c0cb07b9 0x8443584b6b84e6 0x12f41a98a0e96db 0x29f438f4a0f8982)) (q (w 0x10bc214872f0ea6 0x29f61dd839a8e3f 0x1c8c3b183290e81 0x2dbe25086468e47) (w 0x1dee4d7877b0f09 0x1cca5b8c0370c5d 0x2dce2508685157e 0xe425bac57d0f9d))) (q (q (w 0xc4c4384391942a 0x25e6189897890e3 0x28e2449c04b1125 0x1f6a50ac3ed07d2) (w 0x4b402c8aa70076 0x199a3edc10b1412 0x254c0cb4b7780e6 0x1ae25bcc1a101ba)) (q (w 0x1643188b7b8076 0x19840858a09025a 0xa4c4dd88e696fb 0x1cc42c895696ff) (w 0x5c0138025003e 0x20e45c0c66b0cc2 0x20e633083ed1472 0x16bc40b85870735)))) (q (q (q (w 0xd3c19683bb038a 0x233c1f5840d0cba 0x19845c0831107d2 0x299a2c3c8390cd6) (w 0x194c0b688f30966 0x19ac3308017093e 0x84456584cc91e7 0x108456e894915f6)) (q (w 0x240431888f30cce 0x2dfc3358661002e 0x161e2c388390cb2 0x20f423a822d0559) (w 0x18420b3c16d02ce 0x8b632c893911c2 0x27404b83910c61 0x297c03e822d0ca2))) (q (q (w 0x1c7432c8293055a 0x8b6034866b0b0e 0x122c3008b5709dd 0x69c243887d051e) (w 0x252420c8427097a 0x8b441e81fd1502 0x161c38e86690cda 0x19ac330801702ce)) (q (w 0x125c24341678cc6 0x8b44798666845b 0x18420b3c167033a 0x216403484ad024a) (w 0x37c05f801f0ca2 0x198400b8a39142a 0x19640b388e70cd6 0xec448189aa833b))))) (q (q (q (q (w 0x199c0a284890136 0x23cc1da83bb1476 0x1984335819d0d52 0x239c2c386690cda) (w 0x9fa0cec65902ce 0x95c28781451586 0x221c30583bb1476 0x9450a84f30d52)) (q (w 0x195c473819d031a 0x161c334871d02ce 0x196433686610cd6 0x127c189866682cf) (w 0xa4011885900d2 0x19ac330801702ce 0xa4c14788e682cf 0x19a458a8144833b))) (q (q (w 0x195c32888c301e6 0x285405f80e301be 0x15d43bc85690622 0x59c3948655056a) (w 0x198451c83ed0cb2 0x2d5c4d0840c845b 0x8b414988e7061a 0x196433083ed1472)) (q (w 0x6840d38956845b 0x268a156c65911ce 0x24844688069094e 0x2c9c40d81450fc6) (w 0xa3c05f8027003e 0x239c41e81fd055a 0x59c39486550526 0xf4433242ad8cb2)))) (q (q (q (w 0x194a186c6630942 0x15c4334830d13e6 0xcfc3368577104e 0x51420983b5082a) (w 0xad42bd87e7038a 0x19640b38729055a 0x59e330822d0cd6 0x128424f8b770cc9)) (q (w 0x1f432b88890cd2 0x1a405f8025164e 0x414083865f10ee 0x197432a87290bda) (w 0x2df4167803b1602 0x282408e80590fb6 0x198432c81670216 0xb540198b528077))) (q (q (w 0x61c00b817282cf 0xae42f982d6830f 0x17ec2be87b30ac6 0x205c2be84ec845b) (w 0x21f427d42ad8b3e 0xe242ba8397059f 0x41c0218058861b 0xeac4f543d18216)) (q (w 0x1fa44d7440d93ea 0x65c0d0894088eb 0x2fc3014197936e 0x27ec258852a892f) (w 0xb4a276c2df138a 0x1dcc3d444f3864e 0x2be2295c9cb1152 0x13ca2c3c4310092)))))))) (q (q (q (q (q (q (q (w 0x271a279c2df140a 0x84426645f3877a 0x180e03e8108899b 0x91a318c3c90f29) (w 0x42c03e82b7100e 0x7943f0884102b6 0x1b6442c87628ca7 0x1da40268653093a)) (q (w 0x1c1c416868b03ce 0x2fc450818d0d16 0x9ee378827b04fa 0x3fc07d80350c3d) (w 0x19761dd8a168ca7 0x1dba38ec0df1051 0x2754393479587e6 0x17403a47a994ca))) (q (q (w 0xbc426a80b10166 0x13a428c890d05ee 0x89c3d0826d0c62 0x1a8c0f4876f0eda) (w 0x10e439b86bd0ea6 0x209c2dc85230afa 0x104c2d987890b62 0x1db2178c705025a)) (q (w 0xbc415c84d584da 0x4b420985b90afa 0x1acc39b87950e0a 0xf243b642f18d7a) (w 0x49432582f10c63 0x135626a870485e3 0x13ac1bd85c9083d 0x1f9c209876d09d2)))) (q (q (q (w 0x21e42bc857b0f12 0xd041a187a909aa 0x4b43a98715067e 0xbc431587050c96) (w 0x12843b0849f0ece 0xf240bf441f8d7a 0x1db40bfc12d04da 0x192c35e841f09ab)) (q (w 0x107e178862b0e0a 0x17ac03a80ad08d1 0x13a42c485830a36 0x2cc3b6837d00ba) (w 0xd0c3d484130162 0x1d4c38a833f0682 0x147c3c480110292 0x2ab42bd87e70af2))) (q (q (w 0x18ac250876110f2 0xbc420f8269025a 0x135438286bd0c96 0x1c1435e82f10c56) (w 0x1c9a008c7450c96 0x12ec3b3405d95ea 0x12b2059c6bd093e 0x26e433480bf054e)) (q (w 0x1dbc1878349098e 0x1c1403f86bd0eaa 0x12b2134c0b30c56 0x1dbc4dc829b017e) (w 0x9a4377830f0692 0x18ac382807f0eaa 0x9a65a186bd0166 0xc3c3ff892111d5))))) (q (q (q (q (w 0x1af413484a10ec2 0x24dc40042699686 0x1dbc1f988630d6e 0x1ffc01087270776) (w 0x11ac0f687450672 0x1d845a1876d0e6e 0x2cc31582690942 0xbc635e870500fe)) (q (w 0x1f41dd80cf0e4d 0x1d143aa85ab1002 0x2d0c01b81ed0022 0x2cc31584a10ec2) (w 0x33e35e870500fe 0x35c5a1831305e1 0x1bbc06782a70cd2 0x1d143b783f3157e))) (q (q (w 0x1fc134876d0e6e 0x12067c6bd0e0a 0x14c11382a500ca 0x21e415b80ff01fa) (w 0x15f43d98515104e 0xfcc20a85b90b62 0x1dbc002c03703da 0x9a439b80cf067e)) (q (w 0x1c5435180b30c56 0x1fc3a286bd0ea6 0x4c452240b38e0a 0xa6c15386ef0cd2) (w 0x1a2400887050526 0x4c438e40cf8166 0xfcc20087370cd2 0xadc2bd87e7082a)))) (q (q (q (w 0xd3431581ed019e 0x1fc3a280110d7a 0xcfc05986890e0a 0x1afc34440118ede) (w 0x1af455680110166 0x2ce06887e08023 0x35e00880cf8262 0x65a134c7cd0279)) (q (w 0x65e00880dd0eaa 0x1c1401981e70b55 0xa4c1258183107e 0x1d544cf83791332) (w 0x60e00881a100fa 0x7c3dc89030719 0x440c188ad004e 0x60e0cb868900fe))) (q (q (w 0x2c2c42c84ed0149 0x26fc02584270022 0x65c0c180110342 0x92e15b87048307) (w 0x42178c2630489 0x7d450e43499402 0xde6008842708ce 0xdf658b87f91529)) (q (w 0x92a20fc4010829 0x10043a2424b83ce 0x1cda234c6690ede 0xf045ae44d594ae) (w 0x64c0338a1a8a2b 0x146e14182811646 0xcc02680fd0d11 0x2a743b645898022)))))) (q (q (q (q (q (w 0x17260088b0b02da 0x1d542e480d914ad 0x6d423784e08bd7 0x89c20a84f50632) (w 0xad40bd891f07e6 0x19a419f841e844f 0x1cdc2e485eb033e 0x162415a81e3044e)) (q (w 0x169c3f385750c02 0xa0c2b785690a1a 0x1c1444f829b03ce 0x89e00886a30e8a) (w 0x1dba20fc0870e4d 0x9d45504227844e 0x192c36b89f104eb 0x4403e80850126))) (q (q (w 0x162612f8ac4810b 0x20822e4c3bb0ed9 0xa6c3b7422b8456 0x1ace014833c8bd7) (w 0x444b489af0ddd 0x15fc00b46b780fe 0x1c1435b825f0dae 0x5b400b46b78022)) (q (w 0x78c227833a8d7b 0x23944818488889f 0x1c1443082b68e3b 0x1cdc59985a90afa) (w 0x79438e8301061e 0x79c03f8011009a 0x25ba3b0c0e504ee 0x1c9c43085c908d2)))) (q (q (q (w 0x13442c84ed0e0a 0x3943b084271616 0x11a613b81e70022 0x13b4382841f1011) (w 0x79442c815b0dae 0x442138b0b009a 0x247a20fc1e700fe 0x1fc3b789b10b42)) (q (w 0xc0418787370e0a 0x4402681e50e3a 0x35c325841f03ce 0x89c0c684690cd2) (w 0x218c3b7441f80fe 0x172438281e700fe 0x2fc4208b1d0e4e 0x440cb86ef083e))) (q (q (w 0x23922d0cb0b084e 0xacc188833f16a2 0x1c9c2e485a10e6e 0x134213807f163a) (w 0x2fc420807d1616 0x440cb86ef083e 0x69423486688567 0x65c37782b301ae)) (q (w 0x56c26d44698022 0x2d8436b87051012 0x42403e84690c96 0x107c05f82b3008e) (w 0x440f381970dde 0x694416410980fe 0xace0088109032f 0x1dba20fc86b0021))))) (q (q (q (q (w 0x9144018575135e 0x2fc301870504ba 0x1b5c20f86ef044e 0x56c1598b0b02da) (w 0x20b4026818d03c6 0x192c084807f0022 0x107e084841e8567 0x44416818d044d)) (q (w 0x107c377810900fe 0x1cda2d0c0bf08d3 0x20b402680c516ce 0x107c37785a108d2) (w 0x42415980d70cd2 0x29206bc0110eaa 0x12c014816d11a2 0x4458580d714ce))) (q (q (w 0x2d142e489108213 0xcf436b872705aa 0xa40b687ab067e 0x424533804b0062) (w 0x1a2403f80110eaa 0x42084cb0b01ae 0x1352084c109137e 0xcc45b86ef0196)) (q (w 0x443aa80f3167a 0x42406b868900fe 0x2d8c00842b38dae 0xace15987270212) (w 0x4243b786b70ed9 0x15fc15987790aea 0x5c3b642b38022 0xd2439b441f8566)))) (q (q (q (w 0x1a2403f825f1512 0x1bbc36b876f01ae 0x89a1a4c76d0066 0x295c0c687370196) (w 0x1fc008875503c2 0x78608480d70d12 0x1bbc0f083490e09 0x107c08482b3084a)) (q (w 0x7840d1899883c3 0x4260848011083e 0x4260848a1f0021 0xc940db82ef0f49) (w 0x144029841506ea 0x16bc29885131232 0x1bba028c0fd0ef2 0x26c4029c669083a))) (q (q (w 0x1c14207876f01da 0x1fc125829303ce 0x1db2076c1090022 0x1c1415c81b784d6) (w 0x78608481e700fe 0x1c541bb84e309dd 0x7844d3876f0ea6 0xd0c1a080ed0826)) (q (w 0x16bc12582b900a2 0x14b43bc88270aea 0x1d4c38a86a301fa 0x79c06b868900fe) (w 0x7e4315870508d6 0x7d40fb8a1d043a 0x14a028c1090022 0xa4c3b789b1054e))))))) (q (q (q (q (q (q (w 0x1c140f3807f0496 0x9c2029c1090022 0x1ee421c80bd030e 0x14fc03b85670a96) (w 0x19a429c85010dde 0xa9c152829b0bde 0x71c3a987150d46 0x11ac06b86890022)) (q (w 0x192c03e8257043a 0x44154841c817b 0x3ac03880ba81db 0x1fc33481390802) (w 0x42400881f901ae 0xdd427184d880e3 0x13d4278823d00ce 0x3b4377851b0502))) (q (q (w 0x1c5435180bd00e2 0x2874382846b038e 0xed401a81f503ee 0x209c293856904ae) (w 0x2ac325807d0aee 0x14c2ba877901f6 0x42400881f90c56 0x1a2403f80510066)) (q (w 0x1c140db876f01ae 0x19c2f5828080e3 0x89c0c9854709fe 0x440e387150d46) (w 0x1fc3bc80fb0ad2 0xa2a055c0d70d12 0x4e405d8237045e 0x35c00881a301da)))) (q (q (q (w 0x10e411d884e8177 0x141c2aa853f0416 0xa5c14080670002 0x1bbc11380ab031a) (w 0x71c38a86a30176 0x7dc50e821d08d6 0x14401a803303ea 0x15a41da81f90c56)) (q (w 0x15d43bc80fb00fa 0x4438280710572 0x1a2403f810903ce 0x18c4325400181ae) (w 0x2b1c20a40018002 0xf1c1e18b370a0e 0x1b5c3b6854b0112 0x1dbc318864b04ea))) (q (q (w 0x1de43f380fb0002 0x1c415c85750af6 0x1fc3a987150d46 0xd40fa870503ce) (w 0x440fc862b00a2 0x606b86890212 0x164419f819f0e6d 0x14a01ac07f082e)) (q (w 0x1dbc01a85b90afa 0x602880330002 0x32c39b830f0385 0x440e0899f0dde) (w 0x2fc08480d70d12 0x76c59240358002 0x1d54065873714ae 0x406b8689017e))))) (q (q (q (q (w 0x267a028c1090022 0x14437781a31282 0x42400881f7143a 0x601a8001017e) (w 0x27ba01ac2db13c5 0xde4008888f13e2 0x60c00081091616 0xed42e4805c80a3)) (q (w 0x27ea029c0011616 0x4202ec7ab03ba 0xd5420b40678096 0x1de440885af0742) (w 0x2fc02840718a5e 0x214033807101f6 0x60c029805d0e4e 0x1a2403f80110eaa))) (q (q (w 0xde40a9842701ae 0x14600081091616 0x1f9c1fe8b37082d 0x26c414d857b1002) (w 0x1c4329876f00a7 0x1fc3a987150d46 0x7e4315870503ce 0x172402886ef0022)) (q (w 0x4241bc8153010a 0x458580d70d12 0xcc2f585aa80bb 0x1a2403f808500ba) (w 0xde40a981e701ae 0x42400087051616 0x13b2028c0510dde 0x14439382df08b6)))) (q (q (q (w 0x42400084271616 0x124a000c7450022 0x23741ed81af063a 0x464d885750fe6) (w 0xce2028c5410d59 0x78c014805d8962 0x109c2c2816d0042 0x1ab459c86ad00a2)) (q (w 0x19e02586ac80a3 0x1c65478b6d0afd 0x42c19f82d513b5 0xf043f088d911ca) (w 0x18ec46886f70142 0x1c1c014802500fa 0x208437f807104e6 0x6ec0fb8a270422))) (q (q (w 0x5b403381e310b2 0x21ba033c6ad00a2 0xe0c265407f859a 0x7f45474085871e) (w 0x158c28785c28157 0x12ec32440bb840a 0x2f60598635093e 0x232a06bca2d0001)) (q (w 0x2f455340eb87e6 0x42c184864315c2 0xb4c16c8408817b 0x72413f40ed868e) (w 0x18ea084c2051406 0x1aec0004139817a 0x61e21b82308307 0x30408789091529)))))) (q (q (q (q (q (w 0x1f7c3b1410f806e 0x6be2ab87468327 0x6de42388271669 0xa020dac1b509c1) (w 0x20320ddc0cb0536 0x5ee0bd820504b2 0x2bc20e0c1f514ed 0x20e1c311080a)) (q (w 0xd9400041c9908a 0x776108800083b7 0x20f0c2130001 0x132c000420b8992) (w 0x84e21080008423 0x210ec4b7084d 0xd8c000422786c2 0x8c625b8368845f))) (q (q (w 0x15ca11bc4b706d9 0x233c000423d896e 0x9c625b84248497 0x261a13ac9750001) (w 0x175c000428b896e 0xace2ec80008553 0x2177c98b0001 0x263c0004325937a)) (q (w 0xd564f680008693 0x27ba1b0c4b71355 0x28a40004363896e 0xda653d800086cb) (w 0x21b6ca5d0001 0x12dc3ae43759506 0xde6495800086ef 0x21c7c9eb0001)))) (q (q (q (w 0x2b2c000407380e6 0xf6e56e80008783 0x86a20ec9070001 0x12dc0b5421b896e) (w 0x107e25b84f682d7 0x2210cb150001 0x12dc10c4425945e 0x6f60de80008433)) (q (w 0x2213c4b70895 0x12dc475444b9076 0x124e4dd800088d3 0x2264c4b709b9) (w 0x133400044cb8a56 0xbf617e8000899b 0x226ac4b70e3d 0x23c4000440d881a))) (q (q (w 0x137654f800089b3 0x142271c4b70e39 0x1c40004051896e 0x12de425800080e3) (w 0x1eaa000c0850001 0x2c6c3a34085809a 0x3141fd847289ef 0x9c03d86fa87f7)) (q (w 0x27cc16f88d11192 0x11c3818709038e 0x11ce109835a80f7 0x244a03dcb6300f5) (w 0x34442044ff808e 0x79c45185b88a27 0x20b228dc8010826 0x149e02688d10052))))) (q (q (q (q (w 0x2342295cb1d1081 0x14ae023852b004e 0x14c62ba88031525 0x14fe39683bb0e71) (w 0x16da2a3c59b04fd 0xfd41dd81c5104a 0x1d1c17f866a8aab 0x159e40e810085ff)) (q (w 0x13c205ec12d0179 0x100e26885710806 0x195436281270d99 0x15cc1e98a408ae7) (w 0x18c54545738d8a 0x122c46e45738ae6 0x113c24d84b48b37 0x113e022834d0672))) (q (q (w 0x40a24dca990e0d 0x49c37245a181a2 0x1a22e1c6dd0cae 0xbfc39c45c983ea) (w 0x17660cc89be8baf 0x1ce22f5c78f0e59 0x3bc27340c5818a 0x31433540ef84be)) (q (w 0x90c0b28240818b 0x47e096811e82cb 0x4e408f8a6d0df5 0x53c0cb816e823f) (w 0xaa40ed82748273 0x5bc07183e682df 0x10820b7c1db06aa 0x92a0cbc1db1252)))) (q (q (q (w 0x1b443b983111242 0x266c3394603832e 0x2fc49080df067e 0x258421186cd0636) (w 0xfb40b781db0ae6 0x180c26c807d032e 0x280c4458ad482df 0x13662f084be832f)) (q (w 0x188a1b1c0dd06c5 0xd4c2ed45e18c1e 0x1340d088588bb7 0x134444a436386c6) (w 0x183e47388d28c07 0x12843a88b5b00d1 0x18ae21a8431093a 0x200c5014631954a))) (q (q (w 0x10d4218847e8c6b 0xb54229874c88ff 0x15842ce839b0c56 0x1912325c4330862) (w 0x1f404386830a4a 0x198c32582430f02 0x289c4b68565015a 0xd3c22581fd0e7e)) (q (w 0x5541ba882f10d2 0xde4368815102ae 0x1d421bac431086e 0x11fc3a843799086) (w 0x1614318447f9086 0x10cc218847f0c63 0x192e0ab815502a2 0xf4512822d09d1))))))))) (q (q (q (q (q (q (q (q (w 0x27141b1882f0aca 0x10cc218862b0e9a 0xdd41bb87590da2 0x55c513896d1066) (w 0x11fc0aa864b02a2 0x28940ad8aa8807b 0xd8c4018455105e 0x18ac2ba874d138a)) (q (w 0x7e4312812f0572 0x544513843303ce 0x10c439f815502ae 0x18ac5028564845b) (w 0x289c312812f0f2e 0x1cfc0aa815702a2 0xddc1a68759067e 0x544219822d096a))) (q (q (w 0x25b421a815702aa 0x55c0a88a270476 0x18c4368422d82aa 0x5442198431045a) (w 0x2b6a116c15702aa 0x2814180882f0aca 0xb5442187511416 0x10c40ab874d08a6)) (q (w 0xfcc219815502a2 0xf439884a10e7e 0x55c0aa81511066 0x2812116c22d00d2) (w 0xf411683250c56 0xf616884370862 0x198c3228ab90d05 0x1aac48080bf0196)))) (q (q (q (w 0xc3c39883f301d6 0x120c505818d0602 0x10d4218849d0ea2 0x544513829b0e7e) (w 0xf4374815502ae 0x55c0aa81511066 0xde2075c20d0eb2 0x83621884350732)) (q (w 0x8b60ab82170895 0x15ac3a887b704fd 0x814501855d08f2 0x1b444b6822d06ee) (w 0x11540ad820d0b0a 0x10cc21880eb0e9a 0xf4374829b086a 0x5540a88833144e))) (q (q (w 0xfc3e1403d82ae 0x5460258a4681d7 0x210c0c48469046d 0x1a2a0aac023003e) (w 0xcfc30988c102fe 0x1a433b80230ffe 0x546025815102aa 0x5560de841f046d)) (q (w 0x1a2c1dd8b5512e5 0x216419f86b305aa 0x19fc33d807d10b6 0x55e3388367059a) (w 0x55a0c4c8430311 0x19c411b81890096 0x55c2038b6682af 0xf4338804b10b2))))) (q (q (q (q (w 0xe7c40c84ea8313 0xb5419f8910841b 0x1a2c19e83390776 0x1a1c25d81510f86) (w 0x19fc33d807d1086 0x55e0ab83110312 0xfd40c4c7f50829 0x9c19f80f10ca2)) (q (w 0xcf419d8301003a 0xeac1a781510276 0xe1c04d86c90cfe 0x55c1af867d0706) (w 0x8b61a689f682a3 0x5460ab83ab02a2 0xf403f87af0171 0x55c1d5815100ff))) (q (q (w 0x55e01e80b882a3 0x1cd433387ed10e9 0x6742d542d19086 0x3c443b84150df6) (w 0x3fc3bc85af0276 0x26c03e8337067e 0x1bec3f68658833b 0x153c0ce43638df2)) (q (w 0xe1c1af803302a2 0x8400f81570706 0x3c44ee419d8032 0x2c0c20a43758216) (w 0x3c41b189f903da 0x16bc19b813b067e 0xdd407f819d0ef2 0xe3400f801900d2)))) (q (q (q (w 0x5442a7809b00fa 0xe0c1c3835f0066 0x177200cc33d02ae 0x1864577819d8196) (w 0xc4c54b43638c42 0x641898a0686eb 0x4ec07a82d086ef 0xa4c42388430e6a)) (q (w 0x293c01b89390a5a 0x18a207ac1c7067e 0xddc07a813b9086 0x71c1888313003a) (w 0x6419d8301069e 0x26e03e81510136 0x2caa07ac19d0f09 0xa442c819d8242))) (q (q (w 0x6404d80690626 0x1b7200cc0190046 0x6204dc6f901ea 0xdd40344019845a) (w 0xc44075833c845b 0xb447780f085a3 0x282408580eb0f86 0x7401380f0805b)) (q (w 0xd9c1c3802c81e3 0x1b92016c2d1146e 0x2164090872d01ea 0x544016834f00fa) (w 0xa4180801902aa 0x64423d40238046 0x1be439a86e30cbe 0x14b42b5884707ba)))))) (q (q (q (q (q (w 0x26a168c26f0186 0x4dc14983631272 0x1a416880f101ee 0xc4c00e80270046) (w 0xb41a7807d0602 0xe1c51b81510142 0x8e00c815506ce 0x1bb204dc8430e69)) (q (w 0x23a419e42d19086 0x210c38189390526 0xe3409d838d00d2 0x12845ac43638a9e) (w 0x8447480730526 0x1a42a78363067a 0x217c5ac4363871a 0x8403984a10e02))) (q (q (w 0xe34034833d007e 0x1bb455d866686ef 0x30c1bb88430e06 0xe34034836304de) (w 0x8dc1c381550046 0xb403e8a3706ce 0x2e2011c1510032 0xf40118311045e)) (q (w 0x8c41c187c0805b 0x6600c8023005a 0x27f41d180331285 0x51418882d5069e) (w 0x1f0a011c03d07c2 0x29ac17982f900ae 0xf4011810b1412 0x3645048b468047)))) (q (q (q (w 0xd3c01183e9017e 0x8e0a2831105aa 0xb603488431625 0xeac0a8807d0045) (w 0x4dc54340238032 0x15c0de826e80af 0x24ba09bc0fb017e 0x9403988591086)) (q (w 0x42c50480f100ae 0xe8c2cf87b3026e 0xb541a78145007e 0xb8411b8387146e) (w 0x2bba02bc367059a 0x4de0a280691026 0x78c2558b6b00e1 0x4dc025885902da))) (q (q (w 0xf43e182d5069e 0xb341708057037a 0x1f40118367046e 0x641d580a102a2) (w 0x8e39587708033 0xe7a02bc60f0245 0x1d0c1dd8123921e 0xeec4e341378ed2)) (q (w 0x188c55b841482a3 0x29600c80a48463 0xeac179c22700fd 0x1e2c2ab42f9814a) (w 0xd8e299841514e6 0xdde37d8a730829 0x1b1c36680050db5 0x219c1b186cf0d22))))) (q (q (q (q (w 0x15d42d7837703da 0x214c07f833f0ef2 0x2d8c4494363806e 0x10543ce833c86ef) (w 0xcfc3118ab70626 0xddc034885306c6 0x16bc1b1823086ef 0x2bbc4298779067e)) (q (w 0xde65a6806886c7 0x1ce21b1c37706c6 0x178c39989f51322 0xcc07f852d0942) (w 0xc4c5a6833d00d2 0xd8e1a783630e76 0x21f44fa88991349 0x105425085af0d0a))) (q (q (w 0x2d3419b8069067e 0xd8c33f8a550626 0x6403e87c3069e 0xbe605283ab05f2) (w 0xbe202fc05f0ced 0xbe605283ab15e6 0xbe41af830f0171 0xbe601e80a50756)) (q (w 0x2941af83ab0171 0x22ba05cc311007a 0x89c454436385f2 0x2941b183ab130a) (w 0x13b44df4377807a 0x8744ff804b0d66 0x641b183770733 0xd8e17c80a50756)))) (q (q (q (w 0xdde58680f51621 0x224c1c683010f86 0x214c1a6839902ea 0xd8c00c834f00fa) (w 0x2e405283ab05f2 0x42c0788a0882eb 0x24fc1c6830106ee 0xe1c1b1834f00fa)) (q (w 0xe9c1d5828b0706 0x2940ba89fb0172 0x24fa05cc2f9043a 0x5d44fd80b91126) (w 0xbe40528019043a 0x6605283ab05e6 0x29600c809d0289 0x78c2ec816d13ad))) (q (q (w 0xd9a05cc04d105a 0xe7205ac03d016a 0x105a0bac417104a 0xa2e097833f14c2) (w 0xcec16a8a610739 0x15ec40b87e70516 0xbe6024834f0aea 0x41400e83871485)) (q (w 0x248419c8367146e 0xe7a1b1c0490c6e 0x16bc40b834f14b6 0xadc14983630516) (w 0x13c09781ed05f2 0x4ac2f081228517 0x48e1a7833f069a 0x104c43b89c3156d))))))) (q (q (q (q (q (q (w 0x296c1ce88170b5e 0xcec08282d50216 0x1f409186371242 0x1240528097069e) (w 0x215c09041238032 0xb54530817485f3 0x216c19f84b105f2 0x101c05c80b5059a)) (q (w 0x4bc145806916c2 0x29404b834f00fa 0x6404e81550092 0x29cc2f940b58246) (w 0xd3c18083110df2 0xcfc16a81748517 0xef41458339067a 0x13c05a812b0c76))) (q (q (w 0xd3c03e80490246 0x13e0528019012e 0x1a40f38b610171 0x167c2be88790572) (w 0x296c3a3839d04da 0x1f419c834d0c46 0x1bec02480a5069e 0x13c0aa80970c86)) (q (w 0x21d205ac019013a 0xc4c1b382cd10b6 0x13c04e83330622 0xd3409540b98032) (w 0xb5405c8339016a 0x2d600c8049012e 0x9b42cf857d135d 0x1d2452d8747073e)))) (q (q (q (w 0x1b9405a88c90216 0x13c37d864302aa 0x1f404b809d014a 0x1d22027c019069e) (w 0x14e428c8075121a 0x6c4114837f00c2 0x1c84057824302fa 0x15f429185631462)) (q (w 0xe7c2dd820d0b3e 0xd3c03e8a5b0e8e 0x1bec12e873d0d3a 0x29602786cd0c86) (w 0x874595852b13e9 0xeac189807f044e 0x13c00c80a5028a 0x6429589fe814b))) (q (q (w 0x13c05140b5809e 0xfd407b8a3a8173 0x105c20a8293147a 0x3de2ba85af056a) (w 0x9141ba815b1695 0x7401480f71006 0xe1c1c1835f004e 0xf419f88a9066a)) (q (w 0x74428822c803b 0xeac03e821d016a 0xeac17980190172 0x105a00ec0a50172) (w 0x14da05ac7e7044a 0x2d42bd82b910f2 0xcec19f834d0c2e 0x641d580490052))))) (q (q (q (q (w 0x13c00e80a3009e 0x7602781b3014a 0x1c1c1e489e51519 0x1fc113821d0366) (w 0x18ec052807d0756 0x28c027801d0d8a 0x1bc200ec313009e 0x213c11640a58bae)) (q (w 0x82a05ac0290092 0xb54228839303fa 0x12cc42940b982b6 0x79441680630172) (w 0xa40248385069e 0x1da41fa81508173 0x21d442187350cce 0x41409880b50172))) (q (q (w 0x514180834f00fa 0x1241b38237009e 0x6400e8099004e 0x27f400ec3110626) (w 0x2d600c8049007a 0xb541d583a30289 0x2d205cc34f00fa 0x1dd205ac01901be)) (q (w 0x3de42181370092 0x1b942f5887707b1 0xeec48841238e5a 0x33c5bc80a50246) (w 0x1f407b88d9067e 0xb5400e8019069e 0xeac05a80a3028a 0x13c05c8599108e)))) (q (q (q (w 0x12944d440a5807a 0x25ac57b8217029e 0x84c17781a50566 0xb8405280b980e6) (w 0xeac11b8367059a 0x255405a801d009e 0x3c200ec019003a 0xd2c0768081070e)) (q (w 0xcec193812b023e 0x13c05183ab067a 0x64024801d0216 0x42c4644081807a) (w 0x210c4a58702814b 0xd3408580590166 0x29417083330172 0x26411b8367059a))) (q (q (w 0x13c00e80190102 0x740858afe809f 0x39a040c0190092 0x640248081009e) (w 0x1eb200cc01d0216 0x7601e83a9079a 0x1e42027c03d05a5 0xf446b4081807a)) (q (w 0x2d601e8158814b 0x101205cc03d0ee5 0xf44f040e7807a 0x3c601e87aa81db) (w 0x27f207bc03d1371 0xf41d24123807a 0x54601e88a8826f 0x2a420aac03d11a9)))))) (q (q (q (q (q (w 0xf44e94159807a 0x66e01e819a82eb 0xaaa0d8c03d068d 0xf4263420d807a) (w 0x8a601e8ade844b 0x150a116c03d163d 0xf45354237807a 0xaae01e86b08517)) (q (w 0x132a166c03d14ad 0xf417e42d3807a 0xbce01e82f485c3 0x70a038c03d00e1) (w 0xf404241c3807a 0x21604382f0807b 0xc7c05789590161 0x210c2508abc85e3))) (q (q (w 0xb0c4bb42f580d2 0x6457a42f98582 0x6840b442fd92c2 0x5a60f088430556) (w 0x1c2a199c2ab0bb1 0xccc421433585fa 0x5a60f08169016a 0x5a60b4847d1085)) (q (w 0x13a41da83bb0669 0x134417c887d0be2 0x1c5c387871904be 0x5a60b481e18dea) (w 0x24c34783f30e1d 0xcce16082bf057a 0x4c446182990cb5 0x1344208107017e)))) (q (q (q (w 0x24c04386790c7a 0x143c2ce880b00fa 0x81426085e90bce 0x1c5a1a3c2c10586) (w 0x1c3c386897b0776 0x42c09880df0cb6 0x21c42081070c7a 0x13436f82c100fa)) (q (w 0x1c321a5c1691086 0xafc05f83dd01be 0x16b432d43638582 0x1bd438b813104be) (w 0x210c3f0810b0dbe 0x211c1b188410146 0x202c2cf85990afa 0x5a4421823b0696))) (q (q (w 0x9e415a434b872a 0x1e04387811d01e6 0x97c38b42798dea 0x15f43d9856304f2) (w 0x9e6049880b0b3e 0x1b7c37a834b0cf2 0x5c4386434b82d2 0xc9c08e83050066)) (q (w 0xafc040870f068a 0xc1617e82df0582 0xbdc3c484eb0e2d 0x18740ff81ef0a5e) (w 0x1145a782490faa 0x10e416286970066 0x97417e83b51086 0xd2c38583050c7a))))) (q (q (q (q (w 0x7fe37a81690dbe 0x1c3c0ff813701d9 0x3d438682fd05be 0x45416082bf0106) (w 0xd2c38583050c7a 0x45637a81690dbe 0x18f40b4c15b1011 0x1f404c830908b2)) (q (w 0x21440f381f90962 0x45433c8527007a 0x210c1a5870b05be 0x83453a41158dea) (w 0x292c233818683ff 0x76c109841d096e 0x25a44d786de830f 0x61c17d870c841b))) (q (q (w 0x15d43f9887d05f2 0x1c5c38c825f041a 0x1c4c16082bf0dea 0xb0c45d4187822a) (w 0x9e438542498582 0xb8213cc6f505fa 0x55a162c2130986 0xb7c18783099392)) (q (w 0xd1c0d6870b0e1a 0xb0c13c82c5040a 0x71c08a87130582 0x2cfc0ff41ad8dea) (w 0x1c4c0d686df0346 0x61c38741ff822a 0x22dc0198b530e16 0x45438982c1057a)))) (q (q (q (w 0x2054182870a830f 0xa6444883b50c7a 0x61c36f80c104f2 0x1bd40ff865b0222) (w 0x21fc1064111857a 0x1c640e4825f05f2 0x1c4c0d184a90e2e 0x7e430e8119022a)) (q (w 0x1b7a088c1110dea 0x2c1a088c111035a 0x32c04983dd1092 0x121417e870d0e16) (w 0x84c16082bf058a 0x2da20c3c1150e26 0xcd20d1c2c1057e 0x14a408082f30126))) (q (q (w 0x814142818d03aa 0x1abc2f4850f0f66 0x169c0d1870d0222 0x1c4c0c382490bce) (w 0xb6c0ab4101822a 0xfa432d838301ce 0x40405f80c10636 0x169c0d1870d061e)) (q (w 0x1c4c0c382490bce 0x44c3874101822a 0x1c2c0738b530cb6 0x5440ab87ff05b6) (w 0xc6c1f480330706 0xb0415e830f059a 0xc22088c1150e26 0x44e18782fd05be)))))))) (q (q (q (q (q (q (w 0x40436f80e30221 0x4461a6861c8203 0x40438683330e31 0x6b61f989c6830f) (w 0x20438c870f0d92 0x273c1da82c1057e 0x61c38582df05fa 0x1c3407c81150e26)) (q (w 0x4bc18141018202 0x196c2be846d0c3a 0xeec1cd80ad0b3e 0x1c6438b870f04be) (w 0x1c4c16082bd0dea 0x1c2c0808679022a 0x61c16282fc830f 0xa0a0c3c1150e26))) (q (q (w 0x143c0c688bf092e 0x16a40e480990afa 0x24041eb848b0c7a 0x1c6414d83f30a22) (w 0xafc37a87170e1e 0x1c3408086790582 0x454389821306aa 0x7260c386df0476)) (q (w 0x10941058139042d 0x13a40f3845d099e 0x15f42f887cb15a2 0xeec1cd859f102e) (w 0x1c5c387871904be 0x8ec16082bd0dea 0x1c4c10981010cf2 0x1c2c0c386df022a)))) (q (q (q (w 0x1aba080c1e10392 0xbea08ac4a10056 0x39a09cc2c1057e 0x76c18787a711b6) (w 0x45424e8712830f 0x40608081158e22 0x1222052cac90149 0x3de18780f70b8a)) (q (w 0x29f20e4c2130909 0x27fa0eac2c1057a 0x210c38941e18426 0xfb419f80a483ff) (w 0x37c4908679014b 0xa2c1258acf017e 0x17fc092831110aa 0x8360ed870f0dea))) (q (q (w 0x196c31e80970a49 0x1b1c37a8127025a 0x20940e242498202 0xbce38b827983aa) (w 0x1c3c29a83ed0492 0x1c62124c20d0e16 0x9e41dd86f5055a 0x5c36342fb83aa)) (q (w 0xcfc2e643038202 0xfb440b85af0f32 0x1c2c1dd827903aa 0x92433c811d041a) (w 0x83638b870f0dea 0x62616082bf0311 0x624124c3f30e31 0x6c4387861d025e))))) (q (q (q (q (w 0xcfc106870d0dea 0x834124870c8363 0x13741dd870a8493 0x16bc33c80970822) (w 0x6243f9811d017a 0xb0415f824907ae 0x1c3408086c70dea 0x75205ec70f041a)) (q (w 0x1c6438781391092 0x1c2c38b820d0e1a 0x926162818985fa 0x1194169801b009d) (w 0x102c0df84b5064a 0xd244a4820d0452 0x6e08086c70312 0xd9441081590351))) (q (q (w 0x24c400d815303ba 0x404363834904ea 0x6e1248189041a 0x6a4249823302b1) (w 0x5660ee81531042 0x8e403884930351 0x24c4108838b046a 0x54e0a981dd02b2)) (q (w 0x1c40c2819914fd 0x1b1c00d81531086 0x1c4c0c4820d0202 0x28cc1b4401b8492) (w 0x1fcc09c870e82a7 0x54c36f87cb0aea 0x77c12b81e703ea 0x1b1c37a816d00e2)))) (q (q (q (w 0x1c64106870d0202 0x924389801b1086 0x6c419f80bc8037 0x1c5a00dc7170036) (w 0x6e387801b0606 0x2f638c83b50359 0x1c4408982fd0e1a 0x1abc42184a10e26)) (q (w 0x54e16082bf009a 0x3443e281030216 0x40e08086c7013a 0x1c5c00d82f90e31) (w 0xef41cd85990bc6 0xaf457e81310c7a 0x1c3c081870b0582 0x2740a980f08207))) (q (q (w 0xbca0a9c1010d8e 0x1bd409387190802 0x196c09381530e16 0x56638786f50206) (w 0x616126827304d1 0x1c3c0c286bd0e2d 0x2d8402681070206 0x1284357849d0e26)) (q (w 0x29c20c2c1010d8e 0x1340c2819b03ee 0x127425087130d5e 0x1c420c2c1010d8e) (w 0x1c5a0acc18502b2 0x54c0c2c70b03aa 0x67c07b86de82a7 0xf7438680e1136a)))))) (q (q (q (q (q (w 0x2d840268841017e 0x127425087130d5e 0x169c0a9871104e2 0x17a42f3850f0b3a) (w 0x49c0ac81fd0982 0xb0c15f81030cb6 0x40436386f50582 0x612026c70f0036)) (q (w 0x1694019881101e2 0x3d40d1817100fa 0x19e408e82c1057e 0x45438786f5009a) (w 0xdc088819e81c3 0x3d602686790066 0x2fc07bc03502e9 0x3d454a80fd0cb6))) (q (q (w 0x44c0c2859f0f66 0x474070870d061e 0x1c3c37a804d0cf2 0x1ffa070c6df022a) (w 0x11a407ac2fd0172 0x38c187801b07d2 0xbf2070c0e1022a 0x47416082bf017a)) (q (w 0x1c3c37a804d0cf2 0x61205ec70d022a 0x2f438c81391092 0x7fc38780e10e1a) (w 0xb1c54740bd838e 0xbec2cc82570bc6 0x27ec38b870b030a 0xb04161846b043a)))) (q (q (q (w 0x13433c811d0036 0x1abc0b6870f0dea 0x4043638115017a 0x16745b1818481c3) (w 0xb0c0fe84c10bce 0x1abc387801b0582 0x3843898115017a 0x79c01988668037)) (q (w 0x95c0d28a6710b2 0x6c4108a8f00fa 0x1bd40268679023a 0x404363816d0e1e) (w 0x1c4c08a80bd0d5e 0xc1c027401b81c2 0x1c2205ec2db009b 0xd7c02740e1823a))) (q (q (w 0x40e187824a8203 0x2aa2080c10102a9 0x158c0798247043e 0x18e2088c01b0f66) (w 0x15f443182b9114a 0x27a08ac5910b72 0xfbc4b2409f87e6 0xdb209cc01b07e2)) (q (w 0x4a443c41538426 0x13c17082dc8253 0x56411383ae82b3 0x2964177415985c2) (w 0x84c0ac8a110052 0x1bec49186f882b3 0x62603e80f0830b 0x10043e84199828a))))) (q (q (q (q (w 0x6c3298b368337 0x209c30682108347 0x246c46f852d03fa 0x7120d4c2a10126) (w 0x172c23141ad8f36 0xb340b388f68363 0x6fe29885ac82cf 0x4a2020c1330081)) (q (w 0x1fac4d7412984ba 0x6dc296413387e6 0x1644111813883ab 0x1e242d784e90826) (w 0x206c297877905c6 0x24c0798815122e 0x88c174813883bb 0x13a427584130b22))) (q (q (w 0x14bc3bc87890b5e 0x77e07d8917127a 0x141a0fac01b0a09 0x6c2ef41ff8036) (w 0x87e00d8582841b 0xb22119c01b1061 0x6c27c42358036 0x92600d87dc8473)) (q (w 0x2a2126c01b1269 0x6c2da40a98036 0x9d600d85d084d3 0x152a13cc01b158d) (w 0x6c30f42a18036 0xafe00d842a857b 0x1aa160c01b1165 0x6c066406b8036)))) (q (q (w 0xb0e00d8370819b 0x2cda162c01b1499 0x6c00242c78036 0x14e00d8052800b) (w 0xbc2164c01b0805 0x3a4209401b8036 0x1de428f85af015e 0x20c448810d0a5e)) (w 0x74c11d04ba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121510330515570),(2,170157800778035604002375252347094693044241),(6,103375185313602399407587400),(8,170158797597620390137328398109107162447898),(10,8486466153638326837385),(11,126456119107681),(12,1728663),(13,3122240456195116118808366857746744139508269062),(14,977399326908276878),(17,14362312793),(21,1925295),(22,1053937979980242959),(23,7674624745370176069774),(24,1704107),(26,15503802569),(29,1277980),(30,1040449723167924374),(32,788217356501598353),(38,129206845006024),(39,14228750536),(40,1040432126954569774),(41,64470093344386203849759068954793607185),(42,96218073227409),(43,12483526717),(44,10470162465),(46,128106662076558),(47,71031107228854606017339456),(49,12215115830),(51,127005874454574),(52,1425454),(53,4206118886174890352646),(54,247616118444883924500303011846),(56,1040432681274695794),(57,1058472919582457970),(61,8523364136041000984640),(63,14430142662),(64,119311441690777),(66,11437526309087280939033),(77,128657491607642),(79,37783211994024354503131168),(82,547234484875516184432147161114),(84,19109802627395240610011181250072821792),(85,1040432681274695731),(86,4612122915974116999197),(89,96218006151325),(90,12081004712),(91,55616786528941771532173456),(92,14832836817),(93,1072109273214080734491128037431),(94,1058472920253817031),(97,8043618172539943247899),(98,981870488727281691),(102,14942272559708702466054),(103,96217939026073),(107,1058472919313989746),(112,68176230752287),(115,121510733349021),(116,240186966387719739778397323289),(117,10604372001),(118,120411087585478),(119,36574286156377732552253472),(120,127008022642830),(121,10551929453568162258970),(122,127008425828554),(123,1040451924003102874),(128,8154447287109207785622),(129,1058466323384975474),(132,6369444173129812637842476311650351),(135,18136064221712409658892305),(136,71946777681972486200700469567958466566),(137,129208120205527),(138,30908242676918713102727459530913218592),(141,309514329630174494103362068497),(143,10470228001),(144,15436537953),(145,120410080493710),(146,1794193),(148,11806208971389616201745),(149,10201727009),(153,309514329630138468605683499040),(155,119311441748110),(156,2515308503280075556285756197109812),(157,128654538571792),(160,32040223802814887383883816),(161,11806461178465904492561),(162,1753174),(165,14905419600110310195234),(168,1736913),(169,1058472918106128498),(170,995413729243398294),(171,14228734150),(172,1058472920454709362),(174,11437526291494759424041),(177,1035927976296177703),(178,767611684168065468537604784168),(179,4766908537465174155181680744464415),(180,50475051293364720217825302),(181,8523233532751855820915),(183,986406528108871734),(184,27506087995559712257204238),(186,986399382491603098),(189,427413762655321143917864083924467887513646),(191,36573585072016539659739153),(192,2129900615736198756450881027457048),(193,1032479775902164654429017956383),(194,65891069251377568889962522),(195,1058466323385000050),(196,127008022577175),(201,15705358456),(202,1342130966965354539),(203,284755831075917288663650066470),(204,127003123171351),(205,309521584070576445756839034909),(206,15705358519),(207,129207314808974),(209,389299645075102643614248539636182877913105),(212,34894770472832635583444979328982704157),(214,10588976087196683132960),(215,14630715485),(216,1837526379173314600),(217,12215058489),(218,32947139636544433706827810),(219,126035128862779262621941786),(221,94905288935630121780789279),(222,12550856818),(223,284745856257174233466464870422),(224,129204361732262),(225,120410617741469),(226,12987052816778924843040),(228,129208120205426),(230,3288653839),(234,86745039725303814443991066),(237,120410953375858),(238,1349350269887736214376939605601358411091664922),(239,1349350269887736214376938461898709597021224982),(240,8671010164367127068786),(249,247603725700719154157431570448),(250,222653386473478),(253,215421213946507966182341214239),(255,224852409729030),(260,27808651527870649867649038),(261,134155586650226),(262,123623216985037856403873806),(263,2214846489),(264,134154512908402),(265,129208120270962),(266,120408268595264),(268,8670811987840037240947),(269,6973707030560253460595),(270,15705333875),(271,1824012830304206920),(272,2312442301262406305528384630046738),(274,1058466322378612893),(275,118211795902578),(276,98967926169768),(277,8523229028602338467990),(278,824257699667894444),(279,120410819158130),(280,12987489691780497276944),(281,1747451636638908488),(282,1769969634775760968),(283,130306356625550),(284,213857293451270),(286,129757607059571),(292,36272091640008665385730100),(293,986406529451376754),(294,14942272545964605792262),(295,101167352037399),(296,19647221500728248306376718),(297,126456118911040),(298,4685689757393953241241532473016346),(306,11806208973589042167833),(308,299613227610234533879222730786),(311,86446239720617418101612566),(312,15436898419),(314,4021867635813772754988),(316,15053106169082507141192),(317,8633913962000344662043),(323,37783211921946417352228890),(324,309521584070576447408052830240),(325,14698479773),(336,1751930493898842135),(340,124259646742642),(341,12081045679),(342,849264650346164774728439889952),(344,93696068076206599713513494),(345,124259109585010),(349,14564114486),(350,14351832620417824284678),(351,34712057819312087065533747433459632737751801389090),(352,7707625169460216035147098670899272),(353,247616118186611472178669068294),(354,15052993577442018517068),(355,14315123814493300858897),(356,517249969361716922252418954640481151582236),(357,14564376781),(358,129207314366606),(359,15237573621365682618418),(360,128655344123962),(363,10551929453568162258958),(368,1058472920589369458),(378,95668115750942),(379,31738066224962816346259490),(382,15503917271),(383,12765849526525684760635),(389,129207784661197),(390,3579439765654531617179110517549393493321203744),(397,129207314825370),(404,12987052816778589241376),(408,1044962122311065646),(426,8338914727845095194738),(427,124829265238709666251997271),(429,15772434607),(430,12470512453668838203410),(432,837770147146154099),(437,126456319918127),(441,856689872176831002958577074202),(442,15436701743),(444,15772205102),(446,37781108803955435071840270),(452,309519768837001462063827255318),(455,1017928976990388338),(456,529884280459922632698105167897),(480,968374537346556018),(488,87421644619809),(489,10671595665),(493,1058472919582482546),(495,859185701154617269142688104474),(509,940939013525403961419945697309),(515,117660026527899),(516,114362498146449),(518,571996610391591634844800704626),(525,194620672491619),(527,120410886070387),(528,990912328974811250),(529,15705358563),(530,1058473471284396146),(531,119861331779699),(545,13651113095330674655303),(547,128108541313192),(548,14698143894),(550,124807925784691),(551,8633895978397020291217),(555,1040455769877454919),(556,127558852731046),(557,1040455772025577647),(564,986405979695562867),(569,129208119844978),(570,13023964301730452537376),(571,127008761110703),(572,126035128903319903525101618),(578,15772434651),(588,127557107581101),(589,9664659489),(593,15772434634),(597,12282355881),(598,19647258389713345988214801),(604,517286689366230118061172669833153459150879),(605,1925265),(607,916113412467674390415538610231),(609,15772434637),(610,1058466322512691342),(612,94904919883651758474739738),(614,8338910223695510675570),(617,13872496542212319518776),(618,1666451723256750181),(620,2535600816705977789725482202652727),(621,129204361674911),(622,968391028141899890),(623,71946777714159531832689697108019986472),(624,32947139636544433371283490),(625,71031845175188647159521395),(633,8523364152535352983654),(635,119854821253149),(637,13651153631026661179442),(638,102266796662953),(639,1058472368484507807),(640,14315123789751604543522),(641,2312442300355490579888528234397714),(644,15089887040847405711394),(645,3449143),(646,3514655),(647,3547451),(649,96217939026070),(650,12618117929805699014681),(653,29079742750146929419105613692732178458),(656,3514649),(657,3547417),(659,1040449723235164319),(661,1040455773166362783),(665,12214599737),(669,6863017558368784269427),(670,215511393419310),(671,119852807954519),(672,129208119910575),(675,37783211994004011390222378),(678,3383599),(680,3187043),(681,9530122315),(682,299616249703454172813558284317),(683,119854821285981),(684,309514329630138465305336471574),(685,3187015),(687,160949132097927575430135726094),(689,3547447),(691,16624574865262352122691598),(692,3383611),(693,3416379),(696,14020088512500852293692),(697,12214255649),(702,3547457),(703,127005875372207),(704,36574286124867380379582496),(706,1044962122311065775),(707,8523418198480667705503),(708,299610809168213914324107051039),(709,13288718411),(710,3911160149773751246920),(711,12618090910408166268950),(712,12987070831177367224352),(713,3187027),(714,11585118278274758623261),(715,708154901664426648692720926751),(717,71633466912552109795049504),(720,87971601817750),(721,27808651527870649867649046),(723,3514715),(725,19647258394216945615552526),(731,12618090910408166268998),(734,309521584070535900715876286496),(737,102265050841121),(739,1765468785135386664),(740,11879686190),(743,15385102504420222361626),(745,819742001720664094),(746,1950089428668399638),(748,11812593837),(749,103367400765086945107173401),(753,3416435),(754,3039519),(758,96218006151313),(759,123617277192009961460531234),(762,34760011924705551143452694),(763,3911169165216524156934),(766,129206576586894),(769,13873000950870357991480),(770,127000640020519),(778,103370832332375810365915223),(793,711652308370792478),(794,15237528551280588808230),(799,262474119626695491017844785186),(814,106390084357094681826557981),(839,27808651550416138681237526),(844,963870386419859479),(852,309521584070576447957808676896),(857,13288956046),(858,16926990841650492131713038),(860,824246703410585742),(863,15772287135),(864,3732416480631746550397719739105311),(868,10604445729),(880,117660227149882),(909,8043744286519219970071),(912,11806461178467179749408),(913,12987543773460409483296),(916,819740898450939932),(917,117656066662489),(955,13557637262),(956,3383583),(957,309512515282083774287235506198),(958,19647258430245742634549270),(959,126454038577241),(960,11437373169657520209951),(961,299616551934913580619228512281),(962,10551947470165694996502),(963,19647110820264355939172366),(964,3449209),(966,837722313356206107),(969,284755528881373903497283764246),(971,36574286124865180886564896),(975,4464580488031405129753),(977,2892091),(979,129207382008018),(984,126458200146062),(985,3547423),(986,15975290227836303171598),(989,86441553801713007995387935),(990,11745443985),(991,10551947470165694996494),(993,10604380193),(994,968374535870169230),(995,11437526296992653131814),(996,15704457263),(997,11806479192865622130736),(998,96218408689806),(999,96718677547955175890878481),(1001,15436021807),(1002,10551974489564368805902),(1003,2629947),(1004,309521584070535900715809177632),(1008,96218006151322),(1009,1433755),(1010,2535600816706162261670369016897568),(1011,3514721),(1015,309520072249192106574746091552),(1016,37783211994006760236449824),(1017,3383643),(1019,126454441230369),(1021,37783396492986989851140125),(1022,29319845686888028321480733),(1025,3383607),(1026,36574286084320138514333728),(1027,2629943),(1028,19647073926779507122053142),(1031,16926990787607296603275286),(1032,3449175),(1033,1292580927314640918),(1034,26599578080272879938953242),(1035,3383639),(1039,96768164479022),(1041,117659958714422),(1043,3416445),(1045,12550668447),(1050,11585253399457786454071),(1051,1860035030454681622),(1057,1425515),(1059,3416411),(1062,12765664863547799822362),(1063,1035927981598785678),(1064,114362498277535),(1065,1704134),(1066,14765744338),(1068,1040432130981970062),(1069,963884682889846959),(1070,85766269542459),(1073,309514329630174497402702397472),(1074,1053928081825734717),(1075,19647110820264355939139598),(1078,8043600154838469697559),(1080,15839617199),(1081,15704260655),(1082,15704899680),(1083,14631010397),(1085,544759813427198308464242081834),(1086,3383667),(1088,837753097937174585),(1089,968361341596418201),(1090,127008023134231),(1091,37783211921949166198521888),(1094,7708093146764150929878369727389722),(1099,13872496542762679066649),(1100,86869271273502),(1101,128649974456375),(1102,83567246254135),(1107,11474271174598773309472),(1109,309521584070553912365539541018),(1110,15772434587),(1111,128658296782878),(1112,100066161795102),(1114,96216797241383),(1116,102266795671609),(1118,13288743054),(1119,96718677800160054364004384),(1121,11585073225236054728730),(1122,1589819052812550214),(1123,1396207697464320022),(1126,118761685852310),(1128,127008023068814),(1132,114362766712991),(1133,14430060745),(1134,37782916774043986778521632),(1135,37781108803955435071840278),(1137,8486322025807343845518),(1140,990895282651824271),(1142,12550799406),(1146,114362498277521),(1148,284753715345052498618726211606),(1149,14020088509750865256508),(1150,3579078226246335963158),(1151,15772287118),(1152,4464548965583463874585),(1154,27808651491856696322809878),(1157,126456051449903),(1162,15436054575),(1163,29319698112917294823981078),(1164,29319698112917294823981070),(1166,127008023134358),(1167,12765709902292852490266),(1168,1704091),(1170,15772287121),(1171,128655074705455),(1174,11806479223652350337056),(1177,117269494144196338226946082),(1180,2398346971400487747601),(1181,1396214294534086678),(1182,16926990841650492131721238),(1183,15705358510),(1186,26599578134303431016497166),(1187,119857371365409),(1188,127008761110697),(1189,1053921484755968033),(1190,4021867630863151415302),(1191,10671571094),(1192,37782916796570231252451357),(1193,102816485294234),(1197,118207567044691),(1198,128658296979510),(1199,3039579),(1201,128653464518689),(1203,571996609764109550677863374870),(1205,15772434640),(1208,12765561280205473407007),(1212,15839617232),(1214,11437526317883373985814),(1215,120410617757883),(1216,1666456664415027250),(1217,3911160149774086791240),(1220,37783211944481459865616416),(1222,846853145309220565352855535686),(1225,15200680130468276559932),(1226,299610809352780439751368302624),(1227,127008761258150),(1229,29319845686869884500394006),(1230,8523382161436170436782),(1236,8560329705972183711912),(1238,129206576586950),(1239,11806479192865622130720),(1240,11806479192865622065184),(1241,1589803657770450986),(1248,1925318),(1249,87421711761553),(1250,127558852821207),(1251,29319845736440270149992480),(1253,15503909072),(1254,87971601817742),(1255,15772262598),(1256,12765561280206010458189),(1260,515043205641529215043431448602),(1262,86871888756769),(1263,129208053055663),(1265,13557637318),(1267,103915862720668),(1268,103915862761628),(1272,1040432681274695830),(1273,118211460120751),(1274,1040455772025569454),(1277,127008761372838),(1279,1040455773166420142),(1281,11437499272096421175334),(1283,15703998511),(1284,10604478497),(1285,1058470170803470504),(1286,11585118260682304167978),(1287,111833681639768119432634418),(1289,12617969311018801094687),(1292,7870367244415686452791706793541649),(1295,11812593819),(1296,129205234262175),(1297,792721505079378056),(1301,36574286124867380446691360),(1304,11806735945873540644896),(1306,96218408771726),(1310,981868288160776281),(1311,981886983817895994),(1316,1053942929327112222),(1320,128653464035358),(1321,990912328639144093),(1322,981871586695684126),(1328,14362542169),(1329,309519770017737215563647942678),(1331,11812593830),(1332,1058472916629209118),(1334,702614872478982169),(1335,129208053055630),(1340,968375087236792473),(1343,124806650757288),(1346,129207314825403),(1348,309512515282083774287235506190),(1350,15705358400),(1353,11437499272096421175318),(1355,15705358383),(1357,96768767647783),(1361,15436537920),(1365,819734301381173264),(1367,106692167985821077882535953),(1368,777516413555760094553181634604),(1369,15435825199),(1370,2398328957001978265617),(1371,981863890114289680),(1375,37782289463144991374442527),(1376,103371201321300479883870230),(1378,240186664156269352916145717279),(1382,126454440779806),(1384,113643491624268673533354039),(1385,65289853400915678606860438),(1386,111829881506892948957519927),(1387,1053962166686457949),(1388,15435563055),(1389,34760011924706101771714630),(1393,8043613682685285965914),(1394,837753100084912186),(1395,85769960824925),(1396,450657930411919904025178538010),(1397,819738700904136727),(1398,981886981669904411),(1406,10738720925),(1410,1562782060006227994),(1412,15705358460),(1414,128658297012282),(1415,128658296766492),(1416,128658297274458),(1420,129207313866835),(1424,86871619936289),(1425,1414190210337841178),(1428,945838393240854617),(1429,15705358432),(1430,1035914782559707169),(1431,15436210240),(1432,118209782210714),(1437,1035927981598785695),(1440,284752808613717738307371589654),(1444,1000285777286429109445917474850),(1445,93469629595694),(1449,26297162157928485549760526),(1450,119857371389982),(1455,12618009843414642122777),(1456,1058446529491361943),(1457,129208120172719),(1458,91269197053998),(1463,126454038126616),(1464,648586519216644111),(1465,569518310358178036727345963040),(1466,130870831952068450076327953),(1469,824246703410585745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea061c0f90185 0x109c48e407b8476 0x641f5410d85fa 0xb4e18880df0892) (w 0xc4400f81510671 0x942177c22f05bb 0x1bb4333862903da 0x94603482f51086)) (q (w 0x1b7432c8191021d 0x94430d87030cee 0x1cc16d828b00ae 0xc409282d3037a) (w 0xfac117815702a2 0x48c02580690066 0x5c316410f8622 0x121a0c8c1ed0c46))) (q (q (w 0x128454b87650b36 0xc40de819106d6 0x3ac551815100d2 0x494091804b021e) (w 0xfb41f5822f05a6 0x48a018c31107d2 0xc443bb410f8622 0x24820c8c031003e)) (q (w 0xc41778855065a 0xaa4262842284a3 0x7c0128251009e 0xbbc42a81910622) (w 0x12b438141918062 0x49424f86870c52 0x644039885900d2 0x36400f8a0900ae)))) (q (q (q (w 0xb4c01880bf004a 0x299a018c311037a 0x5b4025858500ba 0xc410e82d100bb) (w 0x17442141918622 0xeec3b442518622 0x1f3c2bd87e7082e 0x252c3a1833f028a)) (q (w 0xa2e381833911a2 0x14c13e83970981 0x106c0ad874303b2 0x83415e85c106c2) (w 0x1d3c35081450122 0x24e403e81ed095a 0x21f42a687790536 0x1c0c08c87cf0aea))) (q (q (w 0x24741af807e80a7 0x24e403e805305be 0xa2c01980490d0e 0x9443b587030536) (w 0x1740348439024a 0x6441888031043a 0x87402e81250276 0x3b2029c3110062)) (q (w 0xb7c17e807f0702 0x17420f805280bb 0x12c49f40538062 0xc441ca87b101db) (w 0x292406080a48233 0x287c53387c507ca 0x2cac20087fd03ce 0x2a5c5848b0f00d2))))) (q (q (q (q (w 0x70c02c8b0d151a 0xce419f815106be 0x4640a288db024a 0x14c076831100a6) (w 0x534223849881db 0xa3c14889e713d2 0x6407380210202 0x25fc1f488db0246)) (q (w 0x14c076841f01c6 0x19fa010c0310622 0x14e37d8623095a 0x1c2431784ad0d19) (w 0x18644a8861081cf 0x1b744a8865881db 0x19d44a886508203 0x39c0768101095a))) (q (q (w 0xcfc034848b00a6 0x101c11e805713ba 0x11a405f80d91242 0xb4c138805d083e) (w 0xc440928021090a 0x204c07940218062 0x100444340318126 0x12c3f1812280a7)) (q (w 0x22fc3b4405d8622 0x1dac36a87030dda 0x814016837c81cf 0x1b5437686870cce) (w 0x3aa076c8430ed6 0x2a5a079c10f0092 0xfa407a8271090a 0x17403483110496)))) (q (q (q (w 0x40602e893e81eb 0x267416a8b53124d 0xcc02e80690202 0x840a280f3021e) (w 0xc441f5834f01ea 0x43c024805d05ea 0x40618880f508d2 0x1b6441188c50389)) (q (w 0x5440ab816705aa 0xe0c08082f5028a 0xfac1a783e907da 0x12407980f508d2) (w 0xc44010805d021e 0x1b340a881668233 0xe0c08082f50232 0xfac1f48469069e))) (q (q (w 0x12407980f5028a 0x1740108311021e 0x58c01b856681e7 0x277417a80a50c46) (w 0x5540fe807d024a 0x5bc21081db0002 0x29bc1388237065e 0xc442428487033e)) (q (w 0x2fc02e80690042 0x37c00f80d9004a 0x1740348a9701e6 0x36409289dc8003) (w 0x19fa052c0f301be 0x121c245868d12a2 0x174034849f0d0e 0x29419c833f004a)))))) (q (q (q (q (q (w 0x364328801f0622 0x3cc07180df0cea 0x40616e80f281eb 0x1b543b581a90ccd) (w 0x127c376410f893e 0x8bc42a83ed021e 0x36402e80690202 0x7c468814501c6)) (q (w 0x1cc07a80a50042 0x407980250622 0x17409280ec80e7 0x29406f80e301b2) (w 0x17601080f300e6 0x1b943a4820511bd 0x1e9c1f6899b0cc2 0x2fc0498031069e))) (q (q (w 0xcf416a80e301b2 0x3d40528339067e 0x174468814500e6 0x4079801f0622) (w 0x1b344a886da8003 0x122c00086550d86 0xcfc052805d090e 0x36400f80e30672)) (q (w 0xc4401080f3004a 0x1d24070868c8003 0x860ed83e6803f 0x134c10382390465) (w 0x12544bc40318486 0xac4274405d868a 0x21dc3fe407384be 0x79c19f87090e92)))) (q (q (q (w 0x1bcc06f8a1f1242 0x296068866d01ba 0x3660b680450f99 0x13d2070c03303c9) (w 0xb0a071c29f1646 0x105c175800307e2 0x1f9c05880af0826 0x90c49e85610a42)) (q (w 0x3b604181170d6a 0x104c20b80030035 0x1f9c05880fb0faa 0x20c08b85210a1a) (w 0x1d411c85168007 0x2bc003806106fe 0x1e11181170162 0xfc4174803100d5))) (q (q (w 0x1f5420984170012 0x148c3bc85b901f6 0x91411180070a3a 0x17e42b0889709d6) (w 0x45c04180ed0006 0x4b453640038792 0x29c364810b15fa 0x1f0c0858afc800f)) (q (w 0x124083400980b2 0xc6109838e8037 0x19d2030c4bb0011 0x282a03ac6dd023a) (w 0x4c51140a794fe 0x7dc0858b210f86 0x4c02287c28027 0x13ac22e89c48027))))) (q (q (q (q (w 0x2be10e88030be2 0x24f2076c43d0979 0x27c2079c2630106 0x22d414240f58456) (w 0x81407941018f8e 0x230c3eb872081e7 0x1f1c54d8284821f 0x18e208bc5610ade)) (q (w 0x4663788ae50f06 0x48e37c80cb0db9 0x496122815b08b1 0x12f206bc3ab01ad) (w 0xbf209dc15d0c7e 0x13ea00ec0f1003a 0x1b92078c3d912be 0x62c114407580ea))) (q (q (w 0xf420a6c1e303ca 0xf4c0aac11f0132 0x4ac04c85a082bb 0x4ae085815502ba) (w 0x556095834d0f85 0x1a20aec0190759 0x29e429941638f7a 0x24944b1416784ae)) (q (w 0x1fdc0aa87c3093a 0x5be17e81558256 0x3aa0c5c1f900d1 0xf341e784f30256) (w 0x1b240aa843902de 0x4dc1d940eb8256 0xf4c333412b8762 0x1c0c4b1894b024e)))) (q (q (q (w 0xcec16a8b40824f 0x84209bc33f081e 0x13443b541559276 0x15e43c484e902df) (w 0x17c40fe82ce8323 0x294c274828d069e 0x219407384d101b6 0x1c84149876b15ae)) (q (w 0x49c1f6823b0322 0x179425f40db8e06 0x163c39c40e78f76 0x17e02f86fa8323) (w 0x16420cfc3f31455 0x110c2db41a988ea 0xfcc1a984d10152 0x16442d7887d102e))) (q (q (w 0x2044039839e8387 0x1bca039c7890a16 0x8ca0fbc6e314c6 0x1b92103c98d0b26) (w 0x1e3439641f783ee 0x5ee157817a841b 0x6420fbc6e103ed 0x2044560881100e6)) (q (w 0x262414d86948323 0x8461dd84d10386 0x1fea111c09311f1 0x5344f8422986a6) (w 0x1b8404f86f2829b 0x77a115c6e50dc6 0x1eea11bc09304be 0x8f61f981ad835a))))))) (q (q (q (q (q (q (w 0x105c171800f00d9 0x1f9c1d08a13048a 0x15ec15683ff1006 0x22fc4ca877d0aea) (w 0x3e1dd825f0536 0x3d60b680f50299 0x1b643b8829b1185 0x1f412a414d8e0e)) (q (w 0x30e061826f0497 0x1dec0dd82570155 0x2ae3c2852d0ad6 0x2aa128c29b021d) (w 0x2ae065829b0496 0x56c0ac80d7071d 0x84c0ef880f0e56 0x51206bc75b0e92))) (q (q (w 0x77e03e809302b2 0x32c0ef877b01ad 0x9b42de40d784be 0x77e39c8641147a) (w 0x1f40d280e10b55 0x2b8c2bf89f103ce 0x39406140e182da 0xf143bc88270592)) (q (w 0x20142ba85770796 0x19040ef826d135e 0x1cec268829b01c2 0x1b8c397816d0382) (w 0x3e44a340c38e72 0xcc45e802c81c3 0xcfc4088614805b 0x5c448c852f0602)))) (q (q (q (w 0x3961a980cb0f7e 0xeec102825f15d1 0x276419d41719046 0x50c14b8b488383) (w 0x15f411c81f51432 0xd3419486170b72 0x39401981c1067e 0x1b3c348808b0122)) (q (w 0x5c411188f90d9a 0x50e1a980cb01f2 0x9ac040831709c1 0x6e451582a31102) (w 0x1b9404f83f31312 0x1bc434982fd076a 0xfcc054409f88d6 0x51434986e50dc2))) (q (q (w 0x134421c846b013e 0x11bc56d409f8de2 0x8ac16a814507e6 0x116c4fd86e50dc2) (w 0x874376884302da 0x1bc437984d1013e 0x2ac034409f8dba 0x1c1c3b88171957e)) (q (w 0xd345b889188373 0x2afc4298223867e 0xb7c0658b6300d2 0x1d22115c2fd076a) (w 0x8ae115824b82e2 0x1c2408d84bb0c35 0xed411580510df6 0x88c034411b85fa))))) (q (q (q (q (w 0xcc03e81c101ea 0xeec072821111f2 0x1bea0e0c3530196 0x46c0a281c10496) (w 0x5c43b5411b88d6 0xcc07241718e06 0x1d24011814503c6 0x2ac2c289fb095e)) (q (w 0x127c421805102da 0x6e408d821d02e2 0x67c3724051813e 0x27e37882fd076a) (w 0x27c0a2809303ed 0x1b0c45c86f309a2 0x66204fc0510de2 0x1efc3c287bb0066))) (q (q (w 0x1b640a6856f0a1a 0x5444d640e58196 0x193c08dc3cd0102 0x94408d863a8333) (w 0xb7c15d80f30332 0x39c384419f85fa 0x39e0a281430d8a 0x2be12f80af0f8d)) (q (w 0x139401987b50bf5 0x1c2431d84d1003a 0x27140ad845d015e 0x87410280f313f6) (w 0xbf40cf83b50576 0x27c06580e501ce 0xeec40a405180a2 0x27e3b486d50e86)))) (q (q (q (w 0xc4c26683db014d 0x130c17082fd0426 0x2162053c2131292 0x210c057c04b0d66) (w 0x14405386ed05be 0xae40f38a6681cb 0x1642073c16d0afa 0x16e4079c6e50dc2)) (q (w 0x1bcc038825701ce 0x1b7437680e51086 0x21ca072c051014e 0x89c48e807d122e) (w 0x32c4e5833f02a2 0x2bc03482fd076a 0x39402880a705be 0x8d40a485c68287))) (q (q (w 0xfbc1f883430272 0x13a427584130652 0x1d6c3b880230e92 0x39c31785b90bf6) (w 0x1c403382570156 0x51421c81c701b2 0x2ac42181708157 0x14405380e50286)) (q (w 0x55c19584b48157 0x2040f3845d02a2 0x18e415c84eb079a 0x16cc001857d0f12) (w 0xed42c880ad0b72 0x22e437286930dce 0x1b7437886f30d86 0x245c3bd874881cb)))))) (q (q (q (q (q (w 0x89c0d9891d00fa 0xcfc1a281510102 0x32c17e83b51396 0xcfc442899a8273) (w 0x6144e583f3069e 0x32c17e83b50df6 0xb7c07281390e12 0x396055805105fa)) (q (w 0x1e04568817d0a05 0x158c3c482a50572 0x265406484d70afa 0x7742c085b90b66) (w 0x1b9437080f307e6 0x1bc434986e7028a 0x1bcc36188b90273 0x50e05580510dba))) (q (q (w 0x35e3b880d70db5 0x8c3a482370db5 0x247c29941498eb6 0x25c40d781491512) (w 0xc043df852d108e 0x32c19d83370066 0x5260a4877082af 0x1b640d781d50f75)) (q (w 0x6dc2d841718196 0x208c36683f30b22 0x24c3bd417d8196 0xa6c0b8817d04be) (w 0x55c16a809f0292 0x8f437d409f8196 0x55e36287090e0e 0x2ac0a2809f813e)))) (q (q (q (w 0x14407284730286 0x5f60be86d482e3 0x24c3bd85590a65 0x32c0a4829b02fa) (w 0x24c1dd89168293 0x52436287070df6 0x32c2398171067e 0x14407281450286)) (q (w 0x2afc06b41718156 0x52450340d782ae 0x50c06b809f067e 0x5c403480e5028a) (w 0x11da028c0ab00a2 0x77a04fc0c3043a 0xbf416f872d0236 0x1dc47488fe8157))) (q (q (w 0x25aa03bc21b0a76 0x77c4298077089a 0x1aa41f6819b0cbe 0x14fc2de82570e5a) (w 0xa6c39c80ab028a 0x2dd42dc40778dc6 0xcfc1a683290c42 0x1a439c872d00ee)) (q (w 0x1b8c14d80ab028a 0x1de39d809f0136 0x3204dc2df015d 0x156c2c9808b06ba) (w 0xd0c1fe82330346 0x14fc19481c50682 0x1ce4397869b0e5a 0x15d43bc809b028a))))) (q (q (q (q (w 0x39c15a859f0b72 0x364038862104ae 0x1b8c39d829b0872 0x29c39a884300ee) (w 0x3602886f900ee 0x1cb420b833f1395 0x1cb203bc2fd076a 0x1dc0a2871b001e)) (q (w 0x1cec45f857b0fce 0x1be439c800d0d96 0x14434d872f0dc6 0x36425d8874801b) (w 0x3407c87c3023a 0x13940718180801f 0x1804101850f09d2 0xd5c07885a90be2))) (q (q (w 0x1bec1f983bb109a 0x3ac0a28353041e 0x1c2426886fd0d2a 0x3c09186dd0e0e) (w 0x3e43e1834d01c2 0x281a028c00d0476 0x1a4028800f014e 0x3407c87c301b2)) (q (w 0x7e4017844e801f 0x12ec43a802f808a 0x474504834d0216 0x3407c87c3001e) (w 0xbe1a6802e80a3 0x1bec25d81271086 0x1f0c0078a0900a2 0x3607c800d0216)))) (q (q (q (w 0x3e1da82fd0dc1 0xed41dd82fd0289 0x1de1b780bc80a3 0xb12045c0f500d1) (w 0x7d42a4409f8a12 0x2be0ff82788157 0xc2006c0010019 0x1a8405740bd845e)) (q (w 0x123c04f40af8e9e 0x16e420a84f50642 0x133c0aa409f8c16 0xed448e84e900fa) (w 0x45a061c2fd03b6 0x1efc3c3850d03ce 0xa140af814081af 0x36640185690f8e))) (q (q (w 0x35e065825f01ad 0x38640185690201 0x13c2071c6b303c9 0x12e40dd40e5836a) (w 0x15dc2b487f3104e 0xdca073c29b0aea 0x105447d82e70632 0x1f9c30089710b22)) (q (w 0x5342b785690b4e 0x1ce42ab80cb0242 0x1bc43b8829b001a 0x70a07ac46b0002) (w 0x40634981450dc2 0x1104122807d1651 0x1e241eb84e7069e 0x16bc2d985630fe6)))))))) (q (q (q (q (q (q (q (w 0x9d420a831d0b72 0xf1c1e184ef0582 0x7ca08bc3f31456 0x139c23082690682) (w 0x181c3f38789082a 0xf0c25081170c12 0x105208bc3f31456 0x15ec41387e70582)) (q (w 0xf1c08b82b90aee 0x28ac15182a50786 0x5c36188b9110e 0x134434986e707e6) (w 0x437141178dd6 0x3437981170237 0x1f1a08bc0f508d6 0x15b428580d7039a))) (q (q (w 0x814244818d0992 0x13240bc814081af 0x8142b1850f0f8e 0x4760878297052a) (w 0x16a44b8830101ad 0x35e034846b023a 0x97c15c80d90ae9 0x18bc02288e281b3)) (q (w 0x87c0a5817703e2 0xfbc13484eb078e 0x47406b85fb07e2 0xa5414b80d903ce) (w 0x1b6c102825f021e 0x1a9c2508069002e 0x1cec3b28aed0eb6 0x3d4235800d04e2)))) (q (q (q (w 0x9ac0a040d7822e 0x221c36781ab125a 0x1fbc128828701ce 0xa6c26880cb07e6) (w 0x15d422086348197 0x1b2c12f88bf01de 0x36614d84d10e66 0x5c06c8abf0195)) (q (w 0x3d4235800d01ae 0x165a065c001022e 0x63400887b303ce 0x13442b882870c16) (w 0x392008c0690536 0x1b040dd85690c02 0xa6c34e816703fa 0x190c135826704ae))) (q (q (w 0x13444ef874704da 0x944366801107f2 0x1284396820d00d2 0x1d1c3a4800d0e82) (w 0x35e23580cb0dca 0x139c591845f04e9 0x15a4413878909e2 0x26bc2ba85770af2)) (q (w 0x441fc83f701ae 0x1344235872d041a 0x1b943a4829b0e8e 0x3406587410942) (w 0x3458480118002 0x3400881928197 0x23c23c80ae81af 0x221c2bb80c705da))))) (q (q (q (q (w 0x94407787d90712 0x2574102825f117e 0xa6c06b84d1002e 0x340088b0d0196) (w 0x4600680111656 0x2d4c0a240af8e12 0x278c46d86c505aa 0xd3c019817504a6)) (q (w 0xc6c166830f0cb2 0x1b7405f81230182 0x306008800d151a 0x247c277808f1299) (w 0x1ecc2d3860101f6 0xfcc2f485e710fa 0x32e1308140818f 0x15ac3c4828509ce))) (q (q (w 0x213a06bc52d0a5e 0x182c2878285031a 0xa1206cc3f309de 0x158c2878a030196) (w 0x22ac14f829d0b72 0x9d2065c3f3040a 0x1054209832105ce 0x3f401980d90196)) (q (w 0x12f4222843b01ae 0xa7c1ac8351018e 0x81445580f1053a 0x1a541f980170d8a) (w 0x127426886dd0dfa 0x31e38084a100d2 0xfb42b4860109dd 0x1b14102887b050a)))) (q (q (q (w 0x12040c6848b002e 0x31c37c830f0912 0x134436e82710182 0x445468707015e) (w 0x4600886fb001a 0xa057c15f0f8d 0x1b9c31c8ae501d2 0x90a060c6f10d26)) (q (w 0x1402063c97d0442 0x23c150806b015e 0x13c2035c0c9018e 0x1b92057c42f085a) (w 0xcfc47f40cb802e 0x1f9c07f84150066 0x1aa06bc3f30a1a 0x158415a892d054a))) (q (q (w 0x35c586406b8af6 0x8cc1a789d081af 0xf0c03e82a1075e 0x35c20a83b5078e) (w 0x1b9c37283f30b22 0x1bc406586c30d26 0x1f9c07987e70b4e 0x1a4c37386e300d6)) (q (w 0x1bc437580cb0d86 0x142c063406b8002 0x168c29782a500de 0x1be07d877d127a) (w 0x16bc1ec895b0b21 0xfcc2968779108e 0xce416c804c818f 0x31c07e80330256)))))) (q (q (q (q (q (w 0x1bc03e84dd02a2 0x1a4c37380c107e6 0x1b0c09c86e50de2 0x1bac06588b900d6) (w 0x4437986f1161a 0x2c22026c11b001a 0x1d9425080690056 0x17f4027406b801a)) (q (w 0x204466804e80df 0xae01580688183 0x1ba063c0f916e6 0x1be26e82d902a2) (w 0x3402680c700d5 0x22fc0c18576818f 0x2c44595801712ba 0x4400680c70326))) (q (q (w 0x4026806b0536 0x2412035c709009b 0x31e1f985590aa6 0x20c095806f0c75) (w 0x1be59780c700fa 0x1b1403781ad0289 0x1be436e83f3002e 0x34383806b0df6)) (q (w 0x1345468011009a 0x23d2008c001001a 0xd34022805b002a 0x1f0c250806903f2) (w 0x3407c87f70d92 0x4600880eb0216 0x564a28b190825 0x12f439d84d10e71)))) (q (q (q (w 0x13616582e0808b 0x21d200cc0190061 0x1d0a018c843024e 0xc2c027405b824e) (w 0x302035c213017a 0x13c16c808102ba 0x2542fb8ad480df 0x1b8c07986f2817b)) (q (w 0x1f840128b3a8183 0x31e1dd81c2804b 0x32e06f831508d1 0x11206bc3bb0335) (w 0x22b2022c20515aa 0xf8c1f4834f1302 0xbf43bf40d9862a 0x236403440df876a))) (q (q (w 0x193c2ed873a81cb 0x37e06f8a6081cf 0x134450180ed09cd 0x69403440e9840a) (w 0x3be0d0806881db 0x1a2078c16d00d1 0x216c034404b8096 0x3d626d806881e7)) (q (w 0x1a207cc1c71351 0x71c4fa40fb93e6 0x45e0e389fe81fb 0x1a208eca6700d1) (w 0x214403441218fc6 0x49e3f080688247 0x1a2095c4ab00d1 0x154034413986b6))))) (q (q (q (q (w 0x506116806880ab 0x1a20a1cb6100d1 0x15040344149842a 0x5561558068829b) (w 0x10320abc87100d1 0x17b4034415d838e 0x2ce059806882bf 0x1a20b3c4e300d1)) (q (w 0x1c403440bb8176 0x33e067806880e3 0x1a20b6c51b00d1 0x14ac034403d807a) (w 0x5d62ec806882e3 0x1a203dc07b00d1 0x144c034417789fe 0x11e023806882f3))) (q (q (w 0xbd20beca3500d1 0x149c0344181838e 0x6160e381e08307 0x1a2020c04100d1) (w 0x4c03440a5814a 0xc60e380308027 0xb2071c0e300d1 0x94034402d838e)) (q (w 0x26e04d8068804b 0x1a2017c02f00d1 0x3ac0a2406981c2 0x3ae0248a6e81c3) (w 0x67e20c8ad50425 0x68628a86050109 0x52a052c0a5024d 0x122c2a340cd819a)))) (q (q (q (w 0xc3c2448481031a 0x221c26c80e08297 0x1a3414d867d16aa 0x13d424581568347) (w 0x26bc5b98577104e 0x55e33b829b1162 0x4c01f817316c9 0x2d540ab87c30942)) (q (w 0x1a34342867f0002 0x4e11d80110cea 0x253a01fc13115f9 0x1a40abc07d017e) (w 0x137403740699526 0x5ce250817680df 0x1c040d2c0130476 0x6fc0ab810e8357))) (q (q (w 0x55e12f866d10ba 0x6b64ca800110ed 0x35416641b590ba 0x23ec39941b78092) (w 0x81426880e90296 0x8ec0bb40e984e2 0xfb4446414b8026 0x40c2108665017e)) (q (w 0x1ba081c30f030e 0x1ccc2c8877f0132 0x40e0a2805d0206 0xeec00081a90e65) (w 0x1f9c25080e90206 0x15a443e88270f12 0x15dc2bc857b1006 0xdac45f829b0aea))))))) (q (q (q (q (q (q (w 0x97c009814b122a 0x205c10340e98356 0x2654402857506f6 0x1d02081c25f0e42) (w 0x4c11d80e902e6 0x10c1ba833881d3 0x3a40bb8009069a 0x1d8a009c23b0026)) (q (w 0x12f2009c013034a 0x253a021c42f0852 0x15d403e8569106a 0x3a614d89af0712) (w 0x4bc30c80d10081 0x10637286dd0b86 0xcc097c2d50b15 0x1fcc07f83a307ae))) (q (q (w 0x16e42d787b3102e 0x97404385d48297 0x39e073864f0b3e 0x18ec57583bd0f25) (w 0x57a0b9c659007e 0x52433b415f826a 0x5de05181788293 0x61e34588990345)) (q (w 0x9c076816701e9 0x1443ec868c804f 0x19d411d868b0ba6 0x3b6009800d0cee) (w 0x221c43e83ed01b1 0x61c45f829b0aea 0x1a2c2e9868d1132 0x36610286770476)))) (q (q (q (w 0xa6c27480bb0bf5 0xeec0c5868d1132 0x19fc06c80e10f86 0x19dc11d868b0ba6) (w 0x5940a38ab08177 0x3660fa85450a92 0x4c00680bb0ce9 0x3d606888828177)) (q (w 0x46408dc3f30235 0x160207ac6e501ea 0x1b9407a81450236 0x3d611d88b90de2) (w 0x3d402b80530cad 0x1b7445c86f309a2 0x14e11d86e50de2 0x16041f980cb0df1))) (q (q (w 0x1ec384814509a2 0x32c06781b28197 0x512065c7070476 0x196403d870901ae) (w 0x4c38386fb0196 0xde2065c0bb00a6 0x6dc07340d785be 0x8141dd87d9019e)) (q (w 0xc343ec40e784be 0x5140738749117e 0x35e12f820501ae 0x4fc005806501b1) (w 0x200c2b48a031526 0x15c390810f0aea 0x10e4235825f01ae 0x2ec02982050026))))) (q (q (q (q (w 0x3a43b8400b8196 0x194067889c80cb 0x10543d1817a80cb 0x1dc11a40d78ffa) (w 0xd0c29e80e50246 0x18b406b833f0682 0x2b9c074889d02be 0x1d1c032866b0ee2)) (q (w 0x14c065800b0eae 0x2ec009843908d6 0x14e08580b28017 0x14c02c815f023d) (w 0x115a005c0bb0016 0xe6c0cf8ad102b6 0x205c43e87890f8e 0x14e2ba85791006))) (q (q (w 0x154420d81cf032d 0x1c8415c82951266 0x10e4235835300a6 0x1f2a029c25f040a) (w 0x15f42b1850f0212 0x21f409d40658536 0xa7c2dc85af0ac6 0x13444c48591053a)) (q (w 0x11ac08987090df2 0x81437e86950872 0xc3c06a80f680ef 0x66c37c86590167) (w 0x1dc0a287090422 0x2c23586fb00a2 0x3433b87070dba 0x46c51540778026)))) (q (q (q (w 0x1b9400786f309a2 0x19fa05dc6f11172 0x32e009800d01da 0x5fc06ac33f0d7d) (w 0x18bc1a6840881af 0x1f643a4819901ae 0x97c17e82df076a 0x14c059873a81af)) (q (w 0x1a9c3ad8023036a 0x13ea029c1450e92 0xe2403283970bd2 0x35c0a280530fb2) (w 0x32c102801304be 0x72c4d940538016 0xed439c88630b22 0x2ce14d82fd0226))) (q (q (w 0x19404685e90179 0x124446e40658712 0x154410f85091266 0x1052046c5bf0b82) (w 0x18044d880bd857e 0x179c43e857d0fce 0x23420d80450bd2 0xee4032825b04b2)) (q (w 0x1ce40d780a9076e 0x1dc405981450002 0x14c35287570e8e 0x11ac11d80bb040a) (w 0x2c03b80130872 0x2540b082468017 0x2e030800a808b 0x14e109815d02b1)))))) (q (q (q (q (q (w 0x1f41d082d501f9 0x196109813880c3 0x3e40a7821702a5 0x194109806b08ca) (w 0x1de27e80f880d7 0x13ac267845d0416 0x2361dd82130b02 0x165432c813115a5)) (q (w 0x3f2059c2b303fa 0x2cc027c04f05b6 0x23412b81b300c2 0x16cc28788170f12) (w 0xfcc2c885b90b5e 0x1c2437c83bb0986 0x51410986dd0df6 0x29a40328053009a))) (q (q (w 0x232026c06b001a 0x3041f985b30f12 0x51437286f30dc6 0x186035806500a6) (w 0x514568845d00ed 0x84c159823b00a6 0x90203bc00b0026 0x15f42b182b9039e)) (q (w 0xacc0fe80770bf6 0x4c00580650426 0x130c027407784be 0x1941098077009f) (w 0x1de009800b0476 0x15a413f81d30481 0xacc2ba81fd1006 0x1d24027829b117e)))) (q (q (q (w 0x13412f806100ee 0x4c00580650426 0x354099404d8476 0x180405e82b680c3) (w 0x33203bc5750b5e 0x11413f8281031e 0x1642022c8030ad2 0x1142d780770772)) (q (w 0x7f4030825b04b2 0xa6c027836f0566 0x1a943ab87470ee2 0x1ce40d786f10e0e) (w 0x514109806b009a 0x34534806500a6 0x11611d80130016 0x1360ad845d0849))) (q (q (w 0x29a408580190035 0x4c0058045001a 0x10403a400b8476 0x4e0088898801b) (w 0xbf200cc03f02ed 0x454371401b8b0e 0x1f4463817c8083 0x42c0238107020a)) (q (w 0x1240be894e808b 0x155409789c6809f 0x43718a3f06a6 0xfc00e8657028a) (w 0x14e024800d0dca 0x1a2030c29705ed 0x12412f82051006 0xa64582884c80cb))))) (q (q (q (q (w 0x19ac27b8739018a 0x3a2034c03f0002 0x440c988af04be 0x2c5868a8d1612) (w 0x2cb40af864680d7 0x2a3424e812d0012 0x1ac02d80311656 0x57c24d405b8016)) (q (w 0x116022825f113a 0xffc21f845f0205 0x5144ca8ad10776 0x16c21183d506aa) (w 0x2bc2bc87891656 0x42c45f8577104e 0x2a5c00888af004a 0x2c3414d81930476))) (q (q (w 0x1ae0058b09151a 0x71419f80fb0289 0x1ac5888ad70266 0x1f9c595825f0ebe) (w 0x9408588bf0af6 0x8ec54b8011115e 0x64c5868a8d1612 0xb54091406b8016)) (q (w 0xffc174810300eb 0x265456883bb067e 0xf541aa81450e46 0x1e24595805b0846) (w 0x2bc2bd87e70af2 0x42c45f8577104e 0x2a5c00888af004a 0x2c3414d81930476)))) (q (q (q (w 0x12740058b09151a 0x4c4587405b80d6 0x2c442c883fb01be 0x1f9c035849d00b6) (w 0x15ec2b487f3104e 0x2cac45f85750aee 0x64c45780250216 0x2a34584823b0022)) (q (w 0x960058b0d152e 0x5ca02dc5ef0361 0x66c37c814507e6 0x127c028814900f6) (w 0x1c2438386770df6 0x2c11d86dd0e06 0x1452035c011004a 0x18e4156833f00ea))) (q (q (w 0x13445158797028a 0x127c007817100a6 0x1bc445c86e50cea 0x9411d86ed0de6) (w 0x1ac005821d0022 0x193c043813680a7 0xfc2d78329038a 0x12412f8065028a)) (q (w 0x1dc4346817102ae 0x1152032c21d0e92 0x9fc0ad827b0c06 0x15a43c48a031186) (w 0x26bc2ba85791006 0x2c10e8011004a 0x22c203ac29b040a 0x9411d807502e2))))))))) (q (q (q (q (q (q (q (w 0x1d6005821d0022 0x1fc419183bf00d9 0x13442b887d909f6 0x9fc021813f04f6) (w 0x21f44138a031186 0x15dc04a88030ad2 0x2c4d783890aea 0x10e14d82050022)) (q (w 0x22c412f80691139 0x19403a81450086 0x44012800b0476 0x10e029820500d6) (w 0x1da444d80510fb1 0x10c24f88730ed6 0x94005806b00a6 0x240af863a8087))) (q (q (w 0x1e33b86fb000e 0xc408580a5003d 0xbc50440098016 0x7e018810b0f86) (w 0x4142ae80bf0b9d 0xa6c00f8045008e 0xc400680070012 0x2c11d80430216)) (q (w 0x6432c402f8022 0x143c3f9882707f6 0x16442dc85af0b62 0x1440a4807b0df2) (w 0x1c2438386770df6 0x2c11d86dd0e06 0x102021c011004a 0x2e406881e70042)))) (q (q (q (w 0xb7c17e81830246 0xfc37980250476 0x3c05686570032 0x1bcc45c86e50cea) (w 0xbc00880250476 0x5a45a5400f8086 0xa403e81e70c9e 0xf40c188d1003a)) (q (w 0x15c0d640198092 0x182010c749019e 0xca4390826505d6 0x14843f385750162) (w 0x1e7c40485611006 0xa6043825f010a 0xa40ad80a3009d 0x640a280210c9e))) (q (q (w 0x1d243b8868d00a2 0x9421c823b0d4e 0x6600780430022 0x40c16a804b0675) (w 0x51419f831f05d2 0x13ac06184170826 0x200c3c487e70cfa 0x15d42bc857b0352)) (q (w 0x1a0433f89af00a2 0x9411d88b10d16 0x6414d802f0022 0x492010c043001e) (w 0x6cc19f84b1114e 0x1f409183b503ce 0xb7c17e8183003a 0xa611d8049007a))))) (q (q (q (q (w 0xd0412484711419 0x2b9c20a888709ea 0xedc1dc87690c5a 0x15d42b4829b0776) (w 0x15ec3f38577104e 0x2b401d403d935e 0xd044a8403b807a 0x7bc4d8403d891a)) (q (w 0x27c162857d0a12 0x406240418536 0x2b9c01e804102da 0x1ca455587570d4a) (w 0x97c12c825b1136 0x8ec01f815f0076 0x190201dc0490536 0xe845af807d0892))) (q (q (w 0x105c19f812305aa 0x15d42bd88170fce 0x6cc53089af0352 0x6401481450076) (w 0x940178043001e 0xbe010823b0016 0x19841fd80010e59 0x13aa01dc743007e)) (q (w 0xec53086430342 0x205c3f988270f12 0x15dc2bc88030ad2 0x14cc3a389af0aea) (w 0x840148145005e 0x94021800f0032 0x1cd2007c23b0016 0x226c02881a90002)))) (q (q (q (w 0x1c0c376876b0ed2 0x2c007849f10e6 0x58c02c400f804a 0x2fc141818d139a) (w 0x11c2ae81050ad6 0x34003829b008a 0x42c0188009003e 0x44005823b001e)) (q (w 0x1a2c00b867e800f 0x2600880070ce6 0x49a005c1750281 0x19ca006c04902fa) (w 0x1c03180070022 0x1b8c08086f2801f 0x198200cc6f10dca 0x1d1c3a4872d0452))) (q (q (w 0x50c013894e803f 0x3c0ce800f0012 0x2d42e4800a8043 0x15409e400b8256) (w 0x1f141e0810702f2 0x2c2668049013a 0x2401584230002 0x534004c00f0042)) (q (w 0x12c40794021801e 0xcc44fd8997023a 0x240788021043a 0x9cc0504021801e) (w 0x1c4025800b0116 0x2400780210136 0xae441b85748017 0x25c0f382d514c2)))))) (q (q (q (q (q (w 0x13c40f80e300fa 0x26c0a2800b0092 0x1c412b80f100ce 0x8600780090042) (w 0x24078800d0015 0x1c01085730216 0x24003890a8013 0x1d8c00b87408017)) (q (w 0x2c00484a1001b 0x5e000867c8017 0xa6c354800114a9 0x29a433f80510d1a) (w 0x19dc33a868b0016 0x440048a510022 0xa6c1ab89928043 0x19f43468a550026))) (q (q (w 0x19fc1a6800100a2 0x19dc33a868b0f86 0x2c534802101c2 0x440048a510022) (w 0x4e04e810c8023 0x437c81c3028a 0x4423586950e12 0x2a010c00b00a2)) (q (w 0x4e00080110026 0x4c403c816b016d 0xae43278257012e 0x16e40f6817f0afa) (w 0xd340a88329156e 0x440058009067e 0x1cec05488770d7e 0x4423584390d4e)))) (q (q (q (w 0x14400981450002 0x9600780210016 0x8440ef803f0cbd 0x514012829b0336) (w 0x11ac00880130032 0x8400580510002 0x12435c4021801e 0xe4432140258262)) (q (w 0x1d2414d84d1004a 0x51401086fb003e 0x11ac00880130032 0xf7a00fc00f0002) (w 0x25c01282ff018a 0xd4c14d80a901be 0x1a943a387710aae 0x6400f87390e0e))) (q (q (w 0x10e40008013028a 0x2c007801108d6 0x2c0e480a68027 0x22007c00f0026) (w 0x1f943b54013940e 0x4c02886ed15ae 0x127c005800f0002 0x3c00487c90012)) (q (w 0x4e007800910e6 0x7a40f581cb09bd 0xa6c43181a90b72 0x1cd456b876b0826) (w 0x281c003874f0dda 0x2424f800900a2 0x4009800b001e 0x3c00488730f92))))) (q (q (q (q (w 0x1645bd811e8013 0x15cc0858afd0216 0x1e00380110012 0x1c1c37d865d0e11) (w 0x2e13b80068013 0x1a007c1a7000d 0x34c003401181ba 0x6614780068027)) (q (w 0x65200fc291000d 0x3bc00340218016 0x9e4768006804b 0x1a014ca85000d) (w 0x864003402b844a 0xee5108006805f 0x1a01ec1bd000d 0x20ac003403f92a6))) (q (q (w 0x1060058110800f 0x9a001c00b0005 0x484012803f02aa 0x80412c82408017) (w 0x9e176805a804b 0xc6c2df824d0e65 0x13ec25e834f0836 0x1e1c2ba823f10fa)) (q (w 0x5840e782b910ce 0x1344250869f08d6 0x9c274403f84be 0x15d42f8872109ce) (w 0xa94443402784be 0x1d0415083f30a02 0x439980ff004a 0x200c3bc825f007e)))) (q (q (q (w 0x1d2c3b284d1004e 0x9600584a10d3e 0x8c2013c4a10015 0x1fda021c33f069a) (w 0xfc0ec4045804e 0x97c15c85750a9a 0x11e25d8626807f 0x1260058685006e)) (q (w 0x22404780ab0041 0x9407f803f028e 0xae42ba87790092 0x1a1434f846b0016) (w 0x1d94380876304be 0x7ac0e880248043 0x1c04342800b0042 0x242c00584a10ec6))) (q (q (w 0x1140058a970016 0x8413888ac8043 0x28c2010c00b152e 0x75c0e88245100e) (w 0x260c20a4025913a 0xfe1f983b707ae 0x2c00e802500bd 0xa00ec0330042)) (q (w 0x1dc412e808311fa 0x664384873b0e92 0xe1da86a70eb6 0x21b432182890c99) (w 0x17c44e855f0106 0xed400189cf0102 0x2c08982df05fa 0x1cc3b840038042))))))) (q (q (q (q (q (q (w 0x1962011c7090046 0xedc03b40098012 0x5457382a70772 0x14cc39486a50eae) (w 0x8c004855f04be 0x2c18780350056 0x1de42d7852f0126 0x157a004c14505ae)) (q (w 0xb9401f86fb0a66 0x8c29f835316a6 0x13543bc85af108e 0x24c0c8852d0bc6) (w 0x240a282d70a5e 0x84235800b0006 0x840c4801c8007 0x16243b840098066))) (q (q (w 0x1c1a00ac7090e92 0x1a5437c86fb018e 0x1cb42c48738803b 0xc0416a868e8047) (w 0x52c02183390676 0x7ea012c0370066 0xd4c01281af04be 0x24c00a801d0046)) (q (w 0x74400481450002 0x11ac005800303ae 0x1c0c44d855e8007 0x226c5624009893e) (w 0x75c0e888730e06 0x5140498009093e 0x2c10e81170013 0x28aa001c0210006)))) (q (q (q (w 0xed444c868b1162 0x8417e867f16aa 0x1a2a00ac0010006 0x1a34337867f018e) (w 0x19f400a867b08d6 0xc52880030002 0x31c36c40038016 0x1a4436680010d96)) (q (w 0xaec17e81450db6 0x84001892708d6 0xc4c25140038016 0x121a010c271002b) (w 0xb7c4e04023894e 0x164443940218042 0xed427285f90fce 0xbf4268873508ba))) (q (q (w 0x1da43b58001138a 0x127c010821d152e 0x2442fa40218016 0xb1c064858d0472) (w 0xdc00282090682 0x12ec4e0862d05aa 0x2a41a983b70772 0x1dc43a381af0e72)) (q (w 0x128435287570e0e 0x40a2800b093e 0x7438440058042 0x3fc12b824e803b) (w 0x17a42be87b3056a 0xcc0fe8293141e 0x248447f801f0032 0x121c20c8451094e))))) (q (q (q (q (w 0xc4c00780151382 0x5140008005003a 0xc010800b093e 0xc00584a1001a) (w 0x1cd406388728007 0x1a84392876b0002 0x8400180058ed2 0x28aa001c00b093e)) (q (w 0xed45aa80810c66 0xb7c17e8113139e 0x5a006c67f0d16 0x19fc006867b018e) (w 0x19bc345868d1132 0x2b3423580030cee 0xc52880030016 0x12ec01840038016))) (q (q (w 0xe00187c30016 0xc4c011400d805e 0x3e001800f0d7e 0x3410e8117152d) (w 0x5bc2c040178016 0x226c3b483bb01b6 0x51400688730daa 0x36005849f002e)) (q (w 0x34598800f0009 0x44005849f0006 0x42c00340058006 0xe0018005001b) (w 0x17c4122804d09d5 0x2d7c2cf88170ac6 0xef4109896705aa 0x3e0ed8028800b)))) (q (q (q (w 0x2a00bca070015 0x75c404401995b2 0x5a00ec55f03a2 0xc01e800b030a) (w 0x1c0c00286fa803f 0x2c00f8145093e 0x1b1404187070366 0x19dc31d8003007a)) (q (w 0x157a002c00b15b2 0x192436a802d0106 0xc01e818505be 0x1b5200fc00b093e) (w 0x8624f8649003a 0x8400ac2130029 0x6cc005801f0d32 0x6040018005007a))) (q (q (w 0x7200fc0030016 0x128436986470106 0x7c00281b30016 0x2a002c003007a) (w 0x1400ec0030302 0xc00a40058d92 0x104c0008ad6802b 0x18a4094857b0fce)) (q (w 0x2b433380131386 0x19243b580df10e6 0x6cc00a849f0e06 0xf4005843900c6) (w 0x2b64009c0050006 0x1f4c005401f8016 0x2404149803a8043 0x12843b2873307e6)))))) (q (q (q (q (w 0x3e001800f0016 0x82011cab30015 0x7c0028023001e 0x4c0058b6f0026) (w 0x2a5c009800501d6 0x14006800b0026 0x97c55a8046800b 0x3600584a10ec6)) (q (w 0x3403e805d00dd 0x644858003000a 0x102006c0150016 0x157c2dc803903ae) (w 0x1d9412f83bb0b22 0x9c3b187410e66 0x242c001800b0126 0x5400681450032))) (q (q (w 0xf400e80010016 0x12ec3e1400d8006 0xf3403f400d801a 0x2400282fd05be) (w 0x2c493800d0016 0x340058a97001a 0xf4001800b0302 0x3400580310006)) (q (w 0x3600d81168013 0x32007c015002d 0xc005809909ba 0x4d4003400d800a) (w 0x2abc0e24007800a 0x21cc3b48ad70c52 0x5140038001093e 0x18c00a800f001a)))) (q (q (w 0xc2000c0090016 0x60058001002a 0x1404c8011129d 0x2a5c000800901d6) (w 0xc01e80010016 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h59 h61 h69 h73 h95 h96 h97 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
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
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1239,Z2345,Z3873⟩,⟨Z517,(R (R Z1470 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3973⟩,⟨(R (R Z750 u31 31) u47 47),Z1852,Z3323,(R Z4073 u96 96)⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3632,(R u18 Z985 18)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u18 Z1293 18),Z2525,Z3908⟩,⟨(R (R Z560 u67 67) u73 73),Z1510,(R u63 (R u55 Z2824 55) 63),Z4007⟩,⟨Z790,(R u34 Z1917 34),Z3437,Z4117⟩,⟨(R u69 Z1063 69),(R (R Z2195 u47 47) u59 59),Z3733,(R u69 Z1063 69)⟩⟩,⟨⟨Z334,(R (R Z1363 u31 31) u59 59),(R u55 Z2601 55),Z3930⟩,⟨Z621,(R u34 (R u1 Z1668 1) 34),(R (R Z2938 u59 59) u61 61),(R Z4033 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2026,Z3496,(R Z4135 u112 112)⟩,⟨(R u82 Z1113 82),Z2233,Z3774,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z414 1),Z1403,Z2656,(R Z3952 u112 112)⟩,⟨Z660,(R (R Z1796 u67 67) u97 97),Z3085,Z4054⟩,⟨Z934,Z2093,Z3578,Z4155⟩,⟨(R (R Z1179 u95 95) u119 119),Z2309,Z3833,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1256,(R (R Z2378 u112 112) u126 126),Z3878⟩,⟨Z524,(R Z1494 u95 95),(R (R Z2752 u119 119) u125 125),Z3978⟩,⟨(R (R Z776 u95 95) u111 111),(R u103 (R u69 Z1882 69) 103),Z3328,(R (R Z4078 u96 96) u126 126)⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z3641,(R u82 Z1000 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u18 Z1306 18),(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨Z571,Z1532,(R u128 (R u120 Z2900 120) 128),Z4017⟩,⟨Z794,(R u98 Z1936 98),Z3458,(R Z4122 u124 124)⟩,⟨(R Z1071 u81 81),Z2205,Z3741,(R Z1071 u81 81)⟩⟩,⟨⟨(R u103 (R u69 Z341 69) 103),Z1369,(R Z2618 u59 59),Z3935⟩,⟨Z631,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),Z4039⟩,⟨(R u18 Z891 18),(R u120 (R u103 Z2043 103) 120),Z3524,(R (R Z4140 u112 112) u126 126)⟩,⟨Z1130,Z2242,Z3799,Z1130⟩⟩,⟨⟨(R u1 Z421 1),Z1411,(R Z2697 u124 124),Z3958⟩,⟨Z690,(R u34 Z1811 34),(R (R Z3094 u59 59) u64 64),Z4058⟩,⟨Z950,(R (R Z2114 u73 73) u97 97),Z3589,(R Z4160 u124 124)⟩,⟨Z1184,(R (R Z2326 u111 111) u125 125),Z3841,Z1184⟩⟩⟩,⟨⟨⟨Z158,Z1265,(R (R Z2456 u47 47) u64 64),Z3896⟩,⟨Z530,(R (R Z1499 u95 95) u125 125),Z2773,Z3983⟩,⟨Z780,(R u103 (R u69 Z1893 69) 103),Z3341,Z4091⟩,⟨Z1038,(R u98 Z2163 98),Z3670,Z1038⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),Z3918⟩,⟨Z590,Z1618,(R u120 Z2904 120),Z4023⟩,⟨Z804,Z1955,Z3464,Z4126⟩,⟨(R u18 Z1087 18),(R (R Z2221 u111 111) u123 123),Z3759,(R u18 Z1087 18)⟩⟩,⟨⟨Z377,(R (R Z1390 u95 95) u123 123),Z2636,Z3940⟩,⟨(R u69 Z646 69),(R u98 Z1742 98),Z2966,Z4043⟩,⟨(R u82 Z909 82),Z2070,Z3553,Z4144⟩,⟨(R u55 Z1139 55),(R (R Z2270 u112 112) u124 124),Z3816,(R u55 Z1139 55)⟩⟩,⟨⟨Z459,Z1418,(R u55 Z2704 55),Z3963⟩,⟨Z719,(R u34 Z1815 34),(R (R Z3199 u61 61) u64 64),(R Z4063 u124 124)⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z2122 34),Z3596,(R (R Z4167 u124 124) u126 126)⟩,⟨Z1199,Z2331,Z3858,Z1199⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1285 u73 73) u81 81),Z2488,Z3902⟩,⟨Z545,Z1503,(R u120 Z2795 120),Z3995⟩,⟨Z785,(R u34 Z1906 34),Z3417,(R Z4101 u126 126)⟩,⟨(R u69 Z1052 69),Z2179,Z3718,(R u69 Z1052 69)⟩⟩,⟨⟨Z317,(R u82 Z1332 82),Z2594,Z3924⟩,⟨Z613,(R (R Z1631 u31 31) u64 64),Z2922,Z4028⟩,⟨(R (R Z827 u96 96) u112 112),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3489,(R Z4131 u124 124)⟩,⟨(R u18 Z1094 18),Z2228,Z3764,(R u18 Z1094 18)⟩⟩,⟨⟨Z403,Z1395,(R (R Z2645 u119 119) u123 123),(R Z3946 u96 96)⟩,⟨(R u69 Z653 69),(R u103 Z1777 103),Z2989,(R Z4048 u124 124)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2083,Z3561,(R Z4150 u124 124)⟩,⟨(R Z1150 u31 31),(R (R Z2299 u47 47) u61 61),Z3821,(R Z1150 u31 31)⟩⟩,⟨⟨Z498,Z1453,(R u55 Z2716 55),Z3967⟩,⟨Z724,(R u98 Z1829 98),Z3317,(R Z4069 u96 96)⟩,⟨(R u18 Z971 18),(R u34 Z2132 34),Z3616,(R u18 Z971 18)⟩,⟨(R u120 Z1218 120),Z2337,Z3863,(R u120 Z1218 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1242,Z2351,Z3874⟩,⟨Z518,(R (R Z1471 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3974⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1875 u5 5) u39 39),Z3324,(R Z4074 u96 96)⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3633,(R u82 Z997 82)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u18 Z1297 18),(R (R Z2537 u81 81) u97 97),(R Z3909 u112 112)⟩,⟨(R (R Z562 u67 67) u73 73),Z1513,(R (R u55 (R Z2829 u39 39) 55) u56 56),Z4011⟩,⟨Z791,(R u34 Z1922 34),Z3439,Z4118⟩,⟨Z1064,(R (R Z2196 u47 47) u59 59),Z3735,Z1064⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z1364 u31 31) u59 59),(R u55 Z2606 55),(R Z3931 u112 112)⟩,⟨Z622,(R u34 (R u1 Z1669 1) 34),Z2947,Z4034⟩,⟨(R u18 (R u1 Z838 1) 18),Z2029,Z3500,(R Z4136 u112 112)⟩,⟨(R u82 Z1115 82),Z2235,Z3784,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z415 1),Z1404,(R Z2670 u56 56),Z3954⟩,⟨(R u69 Z664 69),(R u34 Z1800 34),Z3087,Z4055⟩,⟨Z935,Z2096,Z3579,(R Z4156 u124 124)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3835,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1259,(R (R Z2379 u112 112) u126 126),Z3879⟩,⟨Z525,(R (R Z1495 u95 95) u125 125),Z2753,(R Z3979 u124 124)⟩,⟨Z777,Z1886,Z3333,Z4081⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),Z3642,(R u82 Z1007 82)⟩⟩,⟨⟨(R u69 Z244 69),(R u82 Z1316 82),(R u34 (R u18 Z2557 18) 34),Z3915⟩,⟨Z575,Z1534,(R u120 Z2901 120),Z4018⟩,⟨Z795,(R u98 Z1937 98),Z3460,(R Z4123 u126 126)⟩,⟨(R u18 Z1077 18),Z2211,Z3745,(R u18 Z1077 18)⟩⟩,⟨⟨(R u103 (R u69 Z342 69) 103),Z1381,Z2623,Z3937⟩,⟨Z634,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),Z4040⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z2044 103),Z3525,Z4141⟩,⟨(R u55 Z1133 55),Z2243,Z3800,(R u55 Z1133 55)⟩⟩,⟨⟨(R u1 Z423 1),Z1412,Z2700,(R Z3959 u124 124)⟩,⟨Z694,(R u34 Z1812 34),(R (R Z3096 u59 59) u64 64),Z4059⟩,⟨Z952,(R (R Z2115 u73 73) u97 97),Z3591,(R Z4161 u126 126)⟩,⟨Z1187,(R (R Z2328 u111 111) u125 125),Z3848,Z1187⟩⟩⟩,⟨⟨⟨Z184,Z1268,(R (R Z2458 u47 47) u64 64),Z3897⟩,⟨Z531,Z1500,(R Z2776 u56 56),Z3985⟩,⟨Z781,(R u103 (R u69 Z1894 69) 103),Z3395,Z4093⟩,⟨(R Z1046 u5 5),Z2166,Z3697,(R Z1046 u5 5)⟩⟩,⟨⟨Z300,(R u82 Z1325 82),(R u98 (R u82 Z2583 82) 98),Z3919⟩,⟨Z591,(R (R Z1628 u31 31) u64 64),(R u128 (R u120 Z2905 120) 128),Z4024⟩,⟨Z805,(R u103 Z1985 103),Z3465,Z4127⟩,⟨(R u18 Z1088 18),(R (R Z2222 u111 111) u123 123),Z3760,(R u18 Z1088 18)⟩⟩,⟨⟨Z378,(R (R Z1392 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3943⟩,⟨Z647,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2968,Z4044⟩,⟨(R u82 Z910 82),Z2076,Z3555,Z4147⟩,⟨(R u55 Z1142 55),(R (R Z2274 u112 112) u124 124),Z3817,(R u55 Z1142 55)⟩⟩,⟨⟨(R Z483 u2 2),Z1423,Z2710,Z3964⟩,⟨Z720,(R u98 Z1826 98),(R (R Z3200 u61 61) u64 64),(R Z4064 u126 126)⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z2125 34),Z3613,(R (R Z967 u67 67) u81 81)⟩,⟨(R Z1205 u56 56),Z2332,Z3859,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1286 u73 73) u81 81),Z2511,(R Z3903 u96 96)⟩,⟨Z548,Z1504,(R Z2804 u126 126),Z3997⟩,⟨Z786,(R u34 Z1910 34),Z3420,Z4114⟩,⟨Z1053,(R (R Z2191 u47 47) u59 59),Z3719,Z1053⟩⟩,⟨⟨(R u69 Z328 69),Z1341,(R u55 Z2595 55),(R Z3925 u96 96)⟩,⟨Z614,(R Z1632 u64 64),(R (R Z2933 u59 59) u61 61),Z4029⟩,⟨(R (R Z828 u96 96) u112 112),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3491,(R Z4132 u126 126)⟩,⟨(R u82 Z1103 82),Z2229,Z3765,(R u82 Z1103 82)⟩⟩,⟨⟨Z404,Z1399,(R (R Z2646 u119 119) u123 123),Z3947⟩,⟨Z654,(R u103 Z1778 103),Z2990,(R Z4049 u126 126)⟩,⟨Z917,Z2088,Z3572,(R Z4151 u126 126)⟩,⟨Z1158,(R (R Z2300 u47 47) u61 61),Z3823,Z1158⟩⟩,⟨⟨Z501,Z1455,Z2732,Z3970⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1836 98),Z3318,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u18 Z981 18),(R u34 Z2134 34),Z3618,(R u18 Z981 18)⟩,⟨(R u120 Z1224 120),Z2339,Z3864,(R u120 Z1224 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z1248,Z2362,Z3875⟩,⟨Z519,(R (R Z1473 u31 31) u61 61),(R Z2749 u119 119),Z3975⟩,⟨(R (R Z774 u95 95) u111 111),(R u103 Z1880 103),Z3325,(R Z4076 u96 96)⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3635,(R u82 Z998 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u18 Z1302 18),(R (R Z2538 u81 81) u97 97),Z3911⟩,⟨(R (R Z564 u67 67) u73 73),Z1515,(R u120 Z2897 120),(R Z4013 u124 124)⟩,⟨Z792,(R u34 Z1923 34),Z3445,Z4119⟩,⟨(R u69 Z1065 69),Z2198,Z3737,(R u69 Z1065 69)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z1366 u31 31) u59 59),(R u55 Z2607 55),Z3933⟩,⟨Z628,(R u34 Z1714 34),Z2958,(R Z4035 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u120 (R u103 Z2040 103) 120),Z3505,(R Z4138 u112 112)⟩,⟨(R u82 Z1120 82),Z2239,Z3793,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1406,(R u120 Z2679 120),Z3955⟩,⟨Z671,(R u34 Z1801 34),(R (R Z3092 u59 59) u64 64),(R Z4056 u112 112)⟩,⟨Z940,Z2102,Z3582,(R Z4157 u126 126)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2324 u111 111),Z3837,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1260,(R (R Z2381 u112 112) u126 126),Z3881⟩,⟨Z528,(R (R Z1496 u95 95) u125 125),Z2761,(R Z3980 u126 126)⟩,⟨Z778,(R u69 Z1887 69),Z3337,Z4083⟩,⟨Z1023,(R u98 Z2158 98),Z3651,Z1023⟩⟩,⟨⟨(R u69 Z275 69),(R u82 Z1319 82),(R u34 (R u18 Z2560 18) 34),(R Z3916 u124 124)⟩,⟨Z581,(R (R Z1552 u96 96) u126 126),(R u128 (R u120 Z2902 120) 128),(R Z4019 u96 96)⟩,⟨Z796,(R u98 Z1942 98),Z3462,(R Z4124 u112 112)⟩,⟨(R u18 Z1081 18),(R (R Z2217 u111 111) u123 123),Z3756,(R u18 Z1081 18)⟩⟩,⟨⟨(R u103 Z346 103),(R Z1388 u95 95),Z2624,(R Z3938 u124 124)⟩,⟨Z637,(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),(R Z4041 u112 112)⟩,⟨(R u82 Z906 82),(R u120 (R u103 Z2047 103) 120),Z3536,Z4142⟩,⟨Z1135,Z2253,Z3810,Z1135⟩⟩,⟨⟨(R u1 Z424 1),Z1413,(R u55 Z2701 55),(R Z3960 u126 126)⟩,⟨Z695,(R u34 Z1813 34),Z3196,Z4060⟩,⟨Z961,(R (R Z2116 u73 73) u97 97),Z3593,(R Z4165 u124 124)⟩,⟨Z1190,Z2329,Z3849,Z1190⟩⟩⟩,⟨⟨⟨Z185,Z1274,(R (R Z2459 u47 47) u64 64),Z3900⟩,⟨Z532,Z1501,(R u120 Z2782 120),(R Z3987 u96 96)⟩,⟨Z783,(R u69 Z1898 69),Z3399,Z4097⟩,⟨(R Z1048 u5 5),Z2170,Z3706,(R Z1048 u5 5)⟩⟩,⟨⟨Z305,(R u82 Z1329 82),(R u98 (R u82 Z2586 82) 98),Z3922⟩,⟨Z598,(R (R Z1629 u31 31) u64 64),(R u120 (R Z2908 u119 119) 120),(R Z4025 u112 112)⟩,⟨Z808,(R u103 Z1988 103),Z3467,Z4128⟩,⟨(R u18 Z1089 18),Z2223,Z3762,(R u18 Z1089 18)⟩⟩,⟨⟨Z399,(R (R Z1393 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3944⟩,⟨Z648,Z1746,Z2977,Z4045⟩,⟨(R u82 Z912 82),Z2077,Z3559,Z4148⟩,⟨(R u55 Z1145 55),Z2276,Z3818,(R u55 Z1145 55)⟩⟩,⟨⟨(R Z484 u2 2),Z1428,(R u55 Z2712 55),Z3965⟩,⟨Z721,(R u98 Z1827 98),(R (R Z3201 u61 61) u64 64),(R Z4065 u96 96)⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z2128 34),Z3614,(R (R Z969 u67 67) u81 81)⟩,⟨(R u120 Z1212 120),Z2333,Z3860,(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1288,Z2512,Z3904⟩,⟨Z557,Z1507,(R u63 (R u55 Z2817 55) 63),(R Z3999 u112 112)⟩,⟨Z787,(R u34 Z1911 34),Z3432,(R Z4115 u112 112)⟩,⟨(R u69 Z1057 69),(R Z2192 u47 47),Z3722,(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z329 69),Z1344,Z2598,Z3926⟩,⟨Z615,(R u34 (R u1 Z1663 1) 34),(R (R Z2934 u59 59) u61 61),Z4031⟩,⟨(R (R Z829 u96 96) u112 112),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3493,(R Z4133 u112 112)⟩,⟨(R u82 Z1107 82),Z2230,Z3769,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z408 1),Z1400,Z2647,Z3950⟩,⟨(R u69 Z658 69),Z1780,Z3001,(R Z4050 u96 96)⟩,⟨Z922,Z2089,Z3574,(R Z4152 u126 126)⟩,⟨Z1161,(R (R Z2302 u47 47) u61 61),Z3825,Z1161⟩⟩,⟨⟨Z512,Z1464,Z2736,Z3971⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1839 98),Z3319,(R Z4071 u96 96)⟩,⟨(R u18 Z983 18),(R u34 Z2135 34),Z3619,(R u18 Z983 18)⟩,⟨Z1235,Z2341,Z3866,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1251,Z2364,Z3876⟩,⟨Z522,Z1490,(R (R Z2750 u119 119) u125 125),Z3976⟩,⟨(R (R Z775 u95 95) u111 111),(R u103 Z1881 103),Z3327,(R (R Z4077 u96 96) u124 124)⟩,⟨(R u82 Z999 82),(R u98 Z2152 98),Z3639,(R u82 Z999 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u18 Z1303 18),(R (R Z2539 u81 81) u97 97),Z3912⟩,⟨Z565,Z1516,(R u128 (R u120 Z2899 120) 128),(R Z4015 u126 126)⟩,⟨Z793,(R u98 Z1932 98),Z3452,Z4121⟩,⟨(R u69 Z1069 69),Z2200,Z3739,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 Z340 69),(R (R Z1367 u31 31) u59 59),(R u55 Z2613 55),Z3934⟩,⟨Z630,(R u34 Z1719 34),(R (R Z2959 u123 123) u125 125),Z4036⟩,⟨(R u18 Z890 18),(R u103 Z2041 103),Z3521,(R (R Z4139 u112 112) u124 124)⟩,⟨Z1129,Z2240,Z3794,Z1129⟩⟩,⟨⟨(R u1 Z420 1),Z1407,(R u120 Z2680 120),Z3956⟩,⟨Z674,(R u34 Z1810 34),(R (R Z3093 u59 59) u64 64),Z4057⟩,⟨Z948,(R (R Z2112 u73 73) u97 97),Z3585,Z4159⟩,⟨Z1182,(R (R Z2325 u111 111) u125 125),Z3840,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1262,Z2446,Z3895⟩,⟨Z529,(R (R Z1497 u95 95) u125 125),Z2762,Z3981⟩,⟨Z779,(R u103 Z1892 103),Z3339,(R Z4085 u112 112)⟩,⟨Z1025,(R u98 Z2160 98),Z3661,Z1025⟩⟩,⟨⟨Z287,(R u82 Z1322 82),(R u34 (R u18 Z2561 18) 34),(R Z3917 u126 126)⟩,⟨Z588,Z1617,(R u128 (R u120 Z2903 120) 128),Z4020⟩,⟨Z797,(R u98 Z1943 98),Z3463,Z4125⟩,⟨(R u18 Z1083 18),(R (R Z2219 u111 111) u123 123),Z3758,(R u18 Z1083 18)⟩⟩,⟨⟨Z353,(R (R Z1389 u95 95) u123 123),Z2630,(R Z3939 u126 126)⟩,⟨(R Z643 u5 5),(R u98 Z1739 98),Z2965,Z4042⟩,⟨(R u82 Z907 82),Z2064,Z3546,Z4143⟩,⟨(R u55 Z1136 55),Z2258,Z3813,(R u55 Z1136 55)⟩⟩,⟨⟨(R u1 Z426 1),Z1415,(R u55 Z2703 55),Z3961⟩,⟨Z713,(R u34 Z1814 34),(R (R Z3198 u61 61) u64 64),Z4062⟩,⟨(R (R Z964 u67 67) u81 81),Z2117,Z3595,(R Z4166 u126 126)⟩,⟨Z1196,Z2330,Z3854,Z1196⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1282 u73 73) u81 81),(R (R Z2460 u47 47) u64 64),Z3901⟩,⟨Z544,Z1502,(R u120 Z2783 120),Z3989⟩,⟨Z784,Z1905,Z3412,(R Z4099 u124 124)⟩,⟨Z1051,Z2174,Z3716,Z1051⟩⟩,⟨⟨Z308,(R u82 Z1331 82),(R u98 (R u82 Z2587 82) 98),Z3923⟩,⟨Z612,(R (R Z1630 u31 31) u64 64),Z2912,Z4027⟩,⟨Z814,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3488,Z4130⟩,⟨(R u18 Z1093 18),Z2224,Z3763,(R u18 Z1093 18)⟩⟩,⟨⟨Z401,Z1394,(R Z2643 u119 119),Z3945⟩,⟨(R u69 Z652 69),(R Z1769 u39 39),Z2978,Z4047⟩,⟨(R u82 Z914 82),Z2080,Z3560,(R Z4149 u124 124)⟩,⟨(R u55 Z1148 55),(R (R Z2297 u47 47) u61 61),Z3820,(R u55 Z1148 55)⟩⟩,⟨⟨Z497,Z1447,(R u55 Z2713 55),(R Z3966 u96 96)⟩,⟨Z722,(R u98 Z1828 98),(R Z3202 u61 61),(R Z4068 u96 96)⟩,⟨Z970,(R u34 Z2131 34),Z3615,Z970⟩,⟨(R u120 Z1215 120),Z2335,Z3861,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u18 Z1290 18),Z2513,Z3907⟩,⟨(R (R Z559 u67 67) u73 73),Z1509,(R u63 (R u55 Z2821 55) 63),Z4005⟩,⟨Z789,(R u34 Z1916 34),Z3434,Z4116⟩,⟨(R u69 Z1059 69),(R (R Z2193 u47 47) u59 59),Z3724,(R u69 Z1059 69)⟩⟩,⟨⟨(R u103 (R u69 Z330 69) 103),Z1355,(R u55 Z2600 55),Z3929⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R (R Z2935 u59 59) u61 61),(R Z4032 u124 124)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,Z3495,(R Z4134 u112 112)⟩,⟨(R u82 Z1109 82),Z2231,Z3773,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1401,Z2655,Z3951⟩,⟨(R u69 Z659 69),(R u103 Z1789 103),(R (R Z3017 u124 124) u126 126),Z4051⟩,⟨Z926,Z2091,Z3575,Z4153⟩,⟨(R (R Z1177 u95 95) u119 119),Z2307,Z3830,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z513,(R (R Z1469 u31 31) u61 61),Z2745,(R Z3972 u112 112)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1840 98),Z3321,(R Z4072 u96 96)⟩,⟨(R u18 Z984 18),(R u34 Z2137 34),Z3620,(R u18 Z984 18)⟩,⟨Z1236,Z2343,Z3868,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
