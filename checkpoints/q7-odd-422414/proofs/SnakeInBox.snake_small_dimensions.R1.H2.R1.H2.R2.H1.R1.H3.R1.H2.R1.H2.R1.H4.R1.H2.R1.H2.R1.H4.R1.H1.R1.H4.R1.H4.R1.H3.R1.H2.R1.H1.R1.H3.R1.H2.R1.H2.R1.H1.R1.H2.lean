import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2563551 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 8389107757) (lf 1974385) (lf 133057014022256)) (node (lf 7969714099905612644488) (lf 8707854109071898132620) (lf 3309861) (lf 7969714099905612644488)) (node (lf 7046897705) (lf 119311441649815) (lf 136349911810076) (lf 7046897705)) (node (lf 132503030800529) (lf 15101304993) (lf 136351925076026) (lf 132503030800529))) (node (node (lf 95118293082253) (lf 11953940565911115726914) (lf 133605898215603) (lf 95118293082253)) (node (lf 8117414157133615890572) (lf 53331750412305) (lf 3244397) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 123709622509781) (lf 16241279006) (lf 102816082665643)) (node (lf 12685090997) (lf 1941733) (lf 126457662455886) (lf 12685090997))) (node (node (lf 114908697059465) (lf 7047094345) (lf 66527433523256) (lf 114908697059465)) (node (lf 2214797329) (lf 8855446076609906966728) (lf 131951059927056) (lf 2214797329)) (node (lf 12685025453) (lf 121510733439131) (lf 15369355310) (lf 12685025453)) (node (lf 100617260679318) (lf 1908841) (lf 126458467762266) (lf 100617260679318))) (node (node (lf 30238650327059) (lf 13893214411) (lf 745531) (lf 30238650327059)) (node (lf 1876137) (lf 14564368595) (lf 131951596797976) (lf 1876137)) (node (lf 96768768655502) (lf 121510733455517) (lf 128655075131446) (lf 96768768655502)) (node (lf 1116994424628740264) (lf 130307900334283) (lf 16107044965) (lf 1116994424628740264)))) (node (node (node (lf 109962438246537) (lf 103916399599773) (lf 62129655382064) (lf 16241361010)) (node (lf 12550643867) (lf 43985767284750) (lf 3277117) (lf 12550643867)) (node (lf 15637749927) (lf 118761685827734) (lf 12214255646) (lf 15637749927)) (node (lf 102816619602099) (lf 1859683) (lf 14630469699) (lf 102816619602099))) (node (node (lf 43432789811215) (lf 1745101) (lf 1099011914909499570) (lf 43432789811215)) (node (lf 2214846493) (lf 123709085573325) (lf 3219847) (lf 2214846493)) (node (lf 129205167038635) (lf 123709622509721) (lf 16107044899) (lf 129205167038635)) (node (lf 16443220149) (lf 57181517660198) (lf 136353267253326) (lf 16443220149))) (node (node (lf 7674566190327676371080) (lf 15638012103) (lf 16712016089) (lf 7674566190327676371080)) (node (lf 123705863938201) (lf 8855446076609772716176) (lf 85772107743256) (lf 123705863938201)) (node (lf 15906218125) (lf 990912328639266970) (lf 133052584837166) (lf 15906218125)) (node (lf 3825655833) (lf 108807751456828358694338600) (lf 136354072559706) (lf 3825655833))) (node (node (lf 118209782161559) (lf 14698537163) (lf 8389500989) (lf 118209782161559)) (node (lf 125356406571176) (lf 14832836821) (lf 10469228572) (lf 125356406571176)) (node (lf 3288719401) (lf 1008927827197329612) (lf 12214829110) (lf 3288719401)) (node (lf 103916399648923) (lf 129758144512170) (lf 16644874360) (lf 103916399648923)))) (node (node (node (lf 1269903) (lf 4026990640) (lf 16175177905) (lf 1269903)) (node (lf 1286173) (lf 114363102478478) (lf 3293509) (lf 1286173)) (node (lf 12416524425) (lf 53332287348809) (lf 14362001438) (lf 12416524425)) (node (lf 102266796671155) (lf 128658297356515) (lf 16107044931) (lf 102266796671155))) (node (node (lf 11745239183) (lf 56630687948871) (lf 136905641320629) (lf 11745239183)) (node (lf 53328528793625) (lf 132505178595529) (lf 95667175669776) (lf 53328528793625)) (node (lf 15772016811) (lf 123709622493337) (lf 100067235512366) (lf 15772016811)) (node (lf 30790016876566) (lf 128108608643239) (lf 15369683030) (lf 30790016876566))) (node (node (lf 5570453523) (lf 15638143177) (lf 1024107) (lf 5570453523)) (node (lf 123156108116112) (lf 133605092925651) (lf 102264782405656) (lf 123156108116112)) (node (lf 26391433527310) (lf 53332555816989) (lf 12214362166) (lf 26391433527310)) (node (lf 8120639541) (lf 136904835915945) (lf 128657893703776) (lf 8120639541))) (node (node (lf 1253401) (lf 7315628109) (lf 1974497) (lf 1253401)) (node (lf 127005338443943) (lf 9003002018649834406036) (lf 10469531676) (lf 127005338443943)) (node (lf 7583703081) (lf 1008927826794610844) (lf 119859250413626) (lf 7583703081)) (node (lf 103366643826842) (lf 68727060930667) (lf 131956831289446) (lf 103366643826842)))) (node (node (node (lf 1663131) (lf 581699) (lf 1990771) (lf 1663131)) (node (lf 121508719730837) (lf 53331750412365) (lf 3342691) (lf 121508719730837)) (node (lf 1400875) (lf 53332287332377) (lf 1875998) (lf 1400875)) (node (lf 7852236853) (lf 860261) (lf 117661569302606) (lf 7852236853))) (node (node (lf 113261375783055) (lf 127008023109831) (lf 2039929) (lf 113261375783055)) (node (lf 18143888220177) (lf 123709085556881) (lf 119856431841296) (lf 18143888220177)) (node (lf 11879686315) (lf 8265118743802991411352) (lf 117659421818926) (lf 11879686315)) (node (lf 100617327796375) (lf 127558852821158) (lf 136353804124246) (lf 100617327796375))) (node (node (lf 1237015) (lf 58829979639883) (lf 942171) (lf 1237015)) (node (lf 811043) (lf 133055269994707) (lf 119856968712216) (lf 811043)) (node (lf 97318524477583) (lf 68725987057693) (lf 123157516910646) (lf 97318524477583)) (node (lf 101717107875993) (lf 9150666052578913616040) (lf 15033401440) (lf 101717107875993))) (node (node (lf 88520954929289) (lf 14832771277) (lf 3350935) (lf 88520954929289)) (node (lf 126455515512999) (lf 48384350666774) (lf 15369207836) (lf 126455515512999)) (node (lf 97318524493969) (lf 53332488618016) (lf 126456320278586) (lf 97318524493969)) (node (lf 4094124061) (lf 132507057873069) (lf 131957099724906) (lf 4094124061))))) (node (node (node (node (lf 92919001391241) (lf 8389107741) (lf 62129454063665) (lf 136355548954736)) (node (lf 7969822190145161576596) (lf 1695823) (lf 3326245) (lf 7969822190145161576596)) (node (lf 11879653543) (lf 118211661586583) (lf 10469998620) (lf 11879653543)) (node (lf 1080961228892078224) (lf 15101272273) (lf 12483264570) (lf 1080961228892078224))) (node (node (lf 112710479126669) (lf 1679561) (lf 134156727894226) (lf 112710479126669)) (node (lf 1318945) (lf 62127843434513) (lf 3285391) (lf 1318945)) (node (lf 11745468587) (lf 136903762043093) (lf 16643981342) (lf 11745468587)) (node (lf 12416622741) (lf 2007269) (lf 128656685744206) (lf 12416622741))) (node (node (lf 114908697043081) (lf 7047159881) (lf 16712114409) (lf 114908697043081)) (node (lf 6509830169) (lf 8855378520966094717072) (lf 133050571571216) (lf 6509830169)) (node (lf 15906250925) (lf 120960977617098) (lf 126455514972206) (lf 15906250925)) (node (lf 1515577) (lf 66528037642343) (lf 128657491050586) (lf 1515577))) (node (node (lf 47832446984211) (lf 129207314784459) (lf 8389566557) (lf 47832446984211)) (node (lf 1482925) (lf 14832804051) (lf 133051108442136) (lf 1482925)) (node (lf 96218677297294) (lf 121510733389981) (lf 131953610063926) (lf 96218677297294)) (node (lf 1531963) (lf 130307900137643) (lf 16108003440) (lf 1531963)))) (node (node (node (lf 109962438312073) (lf 103916332548268) (lf 62129386946608) (lf 16644014200)) (node (lf 14698127515) (lf 43435675926542) (lf 3350935) (lf 14698127515)) (node (lf 12416589993) (lf 118211594469526) (lf 12482723870) (lf 12416589993)) (node (lf 133602945179827) (lf 63229100089443) (lf 15033172035) (lf 133602945179827))) (node (node (lf 43433863553039) (lf 1876173) (lf 133605831098546) (lf 43433863553039)) (node (lf 53328528793629) (lf 132505178595533) (lf 83572547584016) (lf 53328528793629)) (node (lf 15772000427) (lf 136903762043081) (lf 16241279011) (lf 15772000427)) (node (lf 1499191) (lf 57181517430822) (lf 13825441870) (lf 1499191))) (node (node (lf 7674638247921714299016) (lf 13490512009) (lf 16712016057) (lf 7674638247921714299016)) (node (lf 123705863938193) (lf 1728595) (lf 10200793112) (lf 123705863938193)) (node (lf 8707709976289488486540) (lf 120410617757850) (lf 136351119769646) (lf 8707709976289488486540)) (node (lf 8120639543) (lf 132506789404873) (lf 14630748250) (lf 8120639543))) (node (node (lf 12215058583) (lf 15772278987) (lf 8389369917) (lf 12215058583)) (node (lf 1368103) (lf 16443449557) (lf 95667980976156) (lf 1368103)) (node (lf 3288719377) (lf 1008927827197329564) (lf 12482797626) (lf 3288719377)) (node (lf 103916399583387) (lf 129758144315562) (lf 1015909) (lf 103916399583387)))) (node (node (node (lf 1400975) (lf 4026990624) (lf 16175145137) (lf 1400975)) (node (lf 103914386186389) (lf 114363102445710) (lf 3342661) (lf 103914386186389)) (node (lf 15637881001) (lf 66526963769431) (lf 14630469662) (lf 15637881001)) (node (lf 133053122248883) (lf 133056343867619) (lf 16241279043) (lf 133053122248883))) (node (node (lf 13892722831) (lf 118211393167559) (lf 134706483601589) (lf 13892722831)) (node (lf 2214846481) (lf 114912858284177) (lf 100065222246416) (lf 2214846481)) (node (lf 15772115115) (lf 136903762026649) (lf 102266258800686) (lf 15772115115)) (node (lf 30239925518358) (lf 128108608413863) (lf 128657222615126) (lf 30239925518358))) (node (node (lf 117108525703317) (lf 14564270217) (lf 1024091) (lf 117108525703317)) (node (lf 319523) (lf 133605361361107) (lf 10201096216) (lf 319523)) (node (lf 26391433494542) (lf 68725718605853) (lf 113261912113206) (lf 26391433494542)) (node (lf 8120639513) (lf 136904835670185) (lf 131956428636256) (lf 8120639513))) (node (node (lf 48930482233367) (lf 14027432139) (lf 16644964576) (lf 48930482233367)) (node (lf 127005875314855) (lf 1761367) (lf 113260167282716) (lf 127005875314855)) (node (lf 7583703057) (lf 1843297) (lf 123157785346106) (lf 7583703057)) (node (lf 103366643761306) (lf 68727060930637) (lf 133056342933606) (lf 103366643761306)))) (node (node (node (lf 1663147) (lf 614467) (lf 63228563054643) (lf 1663147)) (node (lf 8117288054694580748428) (lf 62127843434573) (lf 3211625) (lf 8117288054694580748428)) (node (lf 58827026571307) (lf 66526963769417) (lf 15435874334) (lf 58827026571307)) (node (lf 12416622771) (lf 893029) (lf 119860592590926) (lf 12416622771))) (node (node (lf 79724190736521) (lf 117661570236615) (lf 66528238960728) (lf 79724190736521)) (node (lf 2214830105) (lf 132505178579089) (lf 123154966773776) (lf 2214830105)) (node (lf 12684992683) (lf 6241869907) (lf 119858445107246) (lf 12684992683)) (node (lf 101167352135846) (lf 1044962122311188646) (lf 14362312790) (lf 101167352135846))) (node (node (lf 30238650343447) (lf 12175328519691929477186) (lf 942139) (lf 30238650343447)) (node (lf 10773348927599370633250) (lf 133055538430163) (lf 123155503644696) (lf 10773348927599370633250)) (node (lf 96218744414351) (lf 123709890978005) (lf 12214640694) (lf 96218744414351)) (node (lf 136901614297257) (lf 1925227) (lf 15435874405) (lf 136901614297257))) (node (node (lf 119307280490633) (lf 15906513101) (lf 3178789) (lf 119307280490633)) (node (lf 126456052383911) (lf 47834259308566) (lf 128653330300956) (lf 126456052383911)) (node (lf 132503030849705) (lf 53332220182560) (lf 128655343566906) (lf 132503030849705)) (node (lf 8389107771) (lf 1080994218402152620) (lf 133056611369066) (lf 8389107771))))) (node (node (node (node (lf 110511187435657) (lf 95509714816837451367415836) (lf 62129655578704) (lf 16107143280)) (node (lf 7969822190145161576584) (lf 43985767317574) (lf 3162411) (lf 7969822190145161576584)) (node (lf 12416524455) (lf 118761685926086) (lf 286750) (lf 12416524455)) (node (lf 1466419) (lf 15101206689) (lf 13825065027) (lf 1466419))) (node (node (lf 1171471) (lf 1745097) (lf 134156727894194) (lf 1171471)) (node (lf 18144022470681) (lf 62128917192777) (lf 3252619) (lf 18144022470681)) (node (lf 129204361732267) (lf 119311441764505) (lf 1015838) (lf 129204361732267)) (node (lf 16443187381) (lf 1892455) (lf 131955220676686) (lf 16443187381))) (node (node (lf 114910844559497) (lf 14027399367) (lf 16712114393) (lf 114910844559497)) (node (lf 6509830161) (lf 8855446076609906966672) (lf 136349106503696) (lf 6509830161)) (node (lf 12684992653) (lf 120960977617050) (lf 128654538260526) (lf 12684992653)) (node (lf 3825655861) (lf 62129454243913) (lf 131956025983066) (lf 3825655861))) (node (node (lf 30238650327047) (lf 14698520779) (lf 8389566525) (lf 30238650327047)) (node (lf 1876141) (lf 16443416787) (lf 136349643374616) (lf 1876141)) (node (lf 1450033) (lf 123709890928797) (lf 133053121708086) (lf 1450033)) (node (lf 4094124083) (lf 129207851638955) (lf 16242221170) (lf 4094124083)))) (node (node (node (lf 1171597) (lf 103915929829532) (lf 16175177961) (lf 1171597)) (node (lf 120409073885339) (lf 114912858267791) (lf 3178821) (lf 120409073885339)) (node (lf 11879653513) (lf 1777753) (lf 548894) (lf 11879653513)) (node (lf 133603213615283) (lf 106994141370980030466244642) (lf 15435874371) (lf 133603213615283))) (node (node (lf 43433863536647) (lf 125358554317000) (lf 2007157) (lf 43433863536647)) (node (lf 18144022437905) (lf 114912858316945) (lf 85771570872336) (lf 18144022437905)) (node (lf 12550791339) (lf 119311441666201) (lf 16643981347) (lf 12550791339)) (node (lf 30790016974886) (lf 56631426072614) (lf 119861129461846) (lf 30790016974886))) (node (node (lf 7674638256168252850316) (lf 14564335817) (lf 1121530463204868280) (lf 7674638256168252850316)) (node (lf 123705863905425) (lf 63228026216531) (lf 95667712540696) (lf 123705863905425)) (node (lf 1433647) (lf 1810525) (lf 11677958190) (lf 1433647)) (node (lf 66524279136281) (lf 132506789404841) (lf 15369764960) (lf 66524279136281))) (node (node (lf 14362542231) (lf 15772377291) (lf 2040049) (lf 14362542231)) (node (lf 56628540203047) (lf 16443482325) (lf 100066027552796) (lf 56628540203047)) (node (lf 7583703087) (lf 1008927827197264028) (lf 113262180548666) (lf 7583703087)) (node (lf 102816351084699) (lf 129207784521898) (lf 1876092) (lf 102816351084699)))) (node (node (node (lf 1663119) (lf 4026925088) (lf 16174948529) (lf 1663119)) (node (lf 121508719730843) (lf 113813011087502) (lf 3162443) (lf 121508719730843)) (node (lf 15637749897) (lf 53332287348761) (lf 15033171998) (lf 15637749897)) (node (lf 4094074931) (lf 133056612303075) (lf 16643981379) (lf 4094074931))) (node (node (lf 113811198713999) (lf 127007486189767) (lf 1103514964915290292) (lf 113811198713999)) (node (lf 53328528793617) (lf 123709085573265) (lf 102264245534736) (lf 53328528793617)) (node (lf 4094009387) (lf 123709622395033) (lf 11677491246) (lf 4094009387)) (node (lf 101717107957911) (lf 127008828350631) (lf 131955757547606) (lf 101717107957911))) (node (node (lf 116560313385109) (lf 15638012041) (lf 1024059) (lf 116560313385109)) (node (lf 352291) (lf 133605361377491) (lf 113259898847256) (lf 352291)) (node (lf 25841342136334) (lf 68725987057749) (lf 117659958689846) (lf 25841342136334)) (node (lf 101717107974297) (lf 8855486620552901755048) (lf 133055940280416) (lf 101717107974297))) (node (node (lf 101715094462613) (lf 14832738507) (lf 3285391) (lf 101715094462613)) (node (lf 127005875364007) (lf 48384350765126) (lf 119857237147676) (lf 127005875364007)) (node (lf 97318524526737) (lf 53332488683600) (lf 12483076154) (lf 97318524526737)) (node (lf 102816283967642) (lf 110016824868412175078228012) (lf 136354877866086) (lf 102816283967642)))) (node (node (node (lf 909820593553129612) (lf 680003) (lf 134706483716307) (lf 909820593553129612)) (node (lf 8117414157133615939732) (lf 53331750412361) (lf 3309929) (lf 8117414157133615939732)) (node (lf 58827831894059) (lf 53332287234073) (lf 15704342558) (lf 58827831894059)) (node (lf 12685058227) (lf 1876195) (lf 123159127523406) (lf 12685058227))) (node (node (lf 114908697059469) (lf 126457663258823) (lf 66528238960696) (lf 114908697059469)) (node (lf 2214830097) (lf 123709085524113) (lf 126453501706256) (lf 2214830097)) (node (lf 11611234445) (lf 6241869899) (lf 123156980039726) (lf 11611234445)) (node (lf 101167352135830) (lf 127558852591782) (lf 123159932829786) (lf 101167352135830))) (node (node (lf 47830836387863) (lf 120410416455883) (lf 876635) (lf 47830836387863)) (node (lf 1417385) (lf 6241853525) (lf 126454038577176) (lf 1417385)) (node (lf 96768768688294) (lf 123709890977997) (lf 15369420854) (lf 96768768688294)) (node (lf 136901614297241) (lf 7315742795) (lf 15436914790) (lf 136901614297241))) (node (node (lf 119309428007061) (lf 15906611405) (lf 3195173) (lf 119309428007061)) (node (lf 3825541159) (lf 119311441748167) (lf 131951865233436) (lf 3825541159)) (node (lf 132503030849681) (lf 15101305049) (lf 131953878499386) (lf 132503030849681)) (node (lf 8389107765) (lf 1067481769849749676) (lf 136355146301546) (lf 8389107765))))) (node (node (node (node (lf 110512261243017) (lf 103916399665309) (lf 62129655578672) (lf 136355683172466)) (node (lf 7969822190145161560200) (lf 43985767317518) (lf 3277107) (lf 7969822190145161560200)) (node (lf 11342766217) (lf 118761685926038) (lf 11677319198) (lf 11342766217)) (node (lf 92487031319405306755432466) (lf 1013430876934635680) (lf 14362001475) (lf 92487031319405306755432466))) (node (node (lf 25840603766799) (lf 1876169) (lf 134156727763122) (lf 25840603766799)) (node (lf 18144022470673) (lf 62128917192721) (lf 3187075) (lf 18144022470673)) (node (lf 12550774955) (lf 123709622509769) (lf 15704342563) (lf 12550774955)) (node (lf 12685058197) (lf 57181517660230) (lf 133054732320846) (lf 12685058197))) (node (node (lf 6493974569610265067656) (lf 14564270279) (lf 16712114361) (lf 6493974569610265067656)) (node (lf 88521223381137) (lf 8855446076609906933904) (lf 9664692240) (lf 88521223381137)) (node (lf 15906349229) (lf 120960977551514) (lf 131953073193006) (lf 15906349229)) (node (lf 3825655849) (lf 108807456308923179341512744) (lf 133055537627226) (lf 3825655849))) (node (node (lf 47832447049751) (lf 129207314800843) (lf 8389501021) (lf 47832447049751)) (node (lf 1876149) (lf 14295916693) (lf 10201563160) (lf 1876149)) (node (lf 3288719405) (lf 123709890863261) (lf 136351656640566) (lf 3288719405)) (node (lf 4094124075) (lf 129758144512202) (lf 16643981413) (lf 4094124075)))) (node (node (node (lf 1400973) (lf 3825606689) (lf 16175177937) (lf 1400973)) (node (lf 14698373275) (lf 114363102478534) (lf 3227973) (lf 14698373275)) (node (lf 15637815465) (lf 53332287348821) (lf 13825064990) (lf 15637815465)) (node (lf 133603213631667) (lf 133606435250403) (lf 15704342595) (lf 133603213631667))) (node (node (lf 43433863667727) (lf 1630279) (lf 136905641320661) (lf 43433863667727)) (node (lf 2214846489) (lf 123709085573321) (lf 9663922192) (lf 2214846489)) (node (lf 129205167055019) (lf 136903762043033) (lf 1015843) (lf 129205167055019)) (node (lf 30790016974870) (lf 128108608643271) (lf 123159664394326) (lf 30790016974870))) (node (node (lf 7674638256168252833928) (lf 15638077641) (lf 1024115) (lf 7674638256168252833928)) (node (lf 123156108116120) (lf 120410953392339) (lf 100065759117336) (lf 123156108116120)) (node (lf 26391433527334) (lf 68725987057755) (lf 102266795671606) (lf 26391433527334)) (node (lf 3825639449) (lf 136904835915977) (lf 126458870415456) (lf 3825639449))) (node (node (lf 14362787991) (lf 6241755211) (lf 2040033) (lf 14362787991)) (node (lf 100617059377319) (lf 14832803989) (lf 102265050841116) (lf 100617059377319)) (node (lf 62125695688721) (lf 995415378645057692) (lf 117660227125306) (lf 62125695688721)) (node (lf 103366643826858) (lf 1941613) (lf 128658296356966) (lf 103366643826858)))) (node (node (node (lf 1400987) (lf 3758489632) (lf 1085497268139327664) (lf 1400987)) (node (lf 121508719763613) (lf 1712209) (lf 3318163) (lf 121508719763613)) (node (lf 8560118009301034123400) (lf 66526426882073) (lf 827422) (lf 8560118009301034123400)) (node (lf 4094107701) (lf 827491) (lf 1015875) (lf 4094107701))) (node (node (lf 13892968591) (lf 127008023060679) (lf 1117027413064843444) (lf 13892968591)) (node (lf 6509830175) (lf 132505178595473) (lf 113259361976336) (lf 6509830175)) (node (lf 7315234859) (lf 136903761928345) (lf 113261375242286) (lf 7315234859)) (node (lf 101717107859607) (lf 127558852821190) (lf 133055269191766) (lf 101717107859607))) (node (node (lf 116560313417877) (lf 1663051) (lf 942187) (lf 116560313417877)) (node (lf 417827) (lf 119861130461395) (lf 117657945423896) (lf 417827)) (node (lf 97318524510375) (lf 68725987057741) (lf 119858981978166) (lf 97318524510375)) (node (lf 136901614297269) (lf 9150634525732254580904) (lf 136354475212896) (lf 136901614297269))) (node (node (lf 119307280507029) (lf 15906480331) (lf 3326211) (lf 119307280507029)) (node (lf 100067236446375) (lf 48384350765078) (lf 123155772080156) (lf 100067236446375)) (node (lf 132503030849709) (lf 53332488683552) (lf 15369453626) (lf 132503030849709)) (node (lf 1548349) (lf 132507057873101) (lf 15436054630) (lf 1548349)))) (node (node (node (lf 10537279629) (lf 811075) (lf 134706483716275) (lf 10537279629)) (node (lf 8117414157133615939724) (lf 62128917192783) (lf 3342697) (lf 8117414157133615939724)) (node (lf 10994736881380184383522) (lf 66526963769369) (lf 16107044894) (lf 10994736881380184383522)) (node (lf 16443154611) (lf 1908965) (lf 15369617486) (lf 16443154611))) (node (node (lf 97316511015049) (lf 126458200129735) (lf 66528238829624) (lf 97316511015049)) (node (lf 6509830173) (lf 132505178546321) (lf 128652524994576) (lf 6509830173)) (node (lf 15906218155) (lf 121510733439179) (lf 11677769774) (lf 15906218155)) (node (lf 101167352037526) (lf 127008761233574) (lf 15369715802) (lf 101167352037526))) (node (node (lf 47832447000599) (lf 129206509478091) (lf 876603) (lf 47832447000599)) (node (lf 1482921) (lf 7852499029) (lf 128653061865496) (lf 1482921)) (node (lf 96768768688270) (lf 123709890977949) (lf 126456051843126) (lf 96768768688270)) (node (lf 136901614182553) (lf 7315742763) (lf 15705350250) (lf 136901614182553))) (node (node (lf 6789122479188201341064) (lf 15906480269) (lf 3260709) (lf 6789122479188201341064)) (node (lf 7046832169) (lf 119311441748119) (lf 133051376877596) (lf 7046832169)) (node (lf 132503030833297) (lf 15101305041) (lf 133053390143546) (lf 132503030833297)) (node (lf 4094009373) (lf 1080994217999302828) (lf 15704490090) (lf 4094009373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14f2306c2d50609 0x12c2307c4bb02de 0xa12308c17302da 0x9341164613853e) (w 0xa5412282908c2b 0x186601381508c2f 0xeb230dc16b042d 0xe3c1db461d81da)) (q (w 0xcb6196822c8c3f 0x6b2310c1d3042d 0x99c1a141ad8396 0x189608483d88c47) (w 0x189e15682b30459 0x8fa130c2610459 0x1282314c2950c2e 0x8841fa848f094a))) (q (q (w 0x123e097816287eb 0xdea250c0ed029d 0x5b410b44a5852e 0x17141a884fc8c57) (w 0x141c097850a8c5b 0x117422f85708c5f 0xa5400883468c63 0x2cc25d463384d2)) (q (w 0x69421b4635816e 0x18de0b6814e834b 0x18e6122824d0611 0x110231dc3c30755) (w 0x66c0c8463d8786 0x19060fd82128c7f 0x21a321c0f50771 0x114c2c14645866e)))) (q (q (q (w 0x22c2b846478ae2 0xabc11646498112 0x193611c828e8c97 0xcb2325c35d0c95) (w 0xaa4116432d864a 0x155418985668553 0x72c2eb464f8ab2 0x11d424346518ab2)) (q (w 0x3a20c3c47f030e 0x123411044758b62 0x12362f680e8890f 0x11e606d84790905) (w 0x58a241c03702c5 0x9a41a345b18022 0x19561d184248ca7 0x5c0f74657873a))) (q (q (w 0xfaa32dc1f10cb3 0xe3c1f4465d825e 0xbbc04c80568cbf 0x5414742ef834e) (w 0x11842e146618526 0x58a318c6310af6 0x7e4281466381ea 0x80c2a641f983f6)) (q (w 0xe8c21141fb89d6 0x4b40af4665873a 0xfac1ca4667806e 0xc4c2a546698032) (w 0xd4c2de466b8a72 0xfaa1a9c4f70bb2 0xffa336c13b028e 0xb22337c3a104f6))))) (q (q (q (q (w 0x6c2164c2250452 0x80c109467180be 0x3c00980468ce7 0x37407181e08ceb) (w 0x155c07685c08cef 0x19ee0c281ee8cf3 0x19f60cd81a103e1 0xdc233fc2530011)) (q (w 0x59410a468185c6 0x1a160fb82128d07 0x72c272468783e2 0x72c29846898392) (w 0x1a36158822c8d17 0xfb21c9c39d0725 0xa52347c0170032 0x541f6469184ce))) (q (q (w 0x72c10b46938026 0x1a5e097815e8d2b 0x54234cc3ef0811 0x3b40a9469b82de) (w 0x1a7e02d81ae8d3b 0x1a8609d814102bd 0x1252351c10302bd 0xd6c3254495894e)) (q (w 0x1a96133834a8c97 0x1a9e2a3816b0981 0x1a9a354c14d02da 0x10b421e46a78c22) (w 0x1ab611983088d57 0xb541a546af864e 0xfc61f884088d63 0x1ace07c81050379)))) (q (q (q (w 0xd1a35ac2390529 0x4414846b786ba 0x1aee1ae822c8d73 0x10f235ec35d0685) (w 0xba411646bf8786 0x9e431c83070d83 0x1b0e119828e8c73 0x8b2362c247060d)) (q (w 0xd12363c321064e 0xb8c11646c984ea 0x1b361ad86ba8d97 0x1b3e1a180190689) (w 0xf0c20346d185aa 0x1b56136834a8da7 0x3e2154c2af0551 0x1acc0e042af820a))) (q (q (w 0x1b5e0d484368d67 0x70236cc3890849 0x5bc0a946db831e 0x1b7e0c781f48dbb) (w 0xe42370c1a90419 0x91c11d4391873a 0xdac114836c8dc7 0xdb6153837a86d7)) (q (w 0x108a372c2d5060d 0xb4c1a286e785da 0x1bae133828e8dd3 0x150c11885370552) (w 0x1bb61178541071e 0xc2a377c31506ed 0x61c06d46c58d8a 0x5940af86a6830f)))))) (q (q (q (q (q (w 0x1bc61a683768d4f 0x1b241a546f38686 0x1bd60c7842a8d93 0xef237bc3b50725) (w 0xff237cc24f048a 0xa7c14343fd84fa 0x1bf6125800a8df7 0xcc619a83310459)) (q (w 0x1bfe0cf81a903dd 0x1c0625580a70991 0x58a005c00b009d 0x6435c46a38d46) (w 0x1c0e18982f48d73 0x1012382c18f0849 0x14ea152c3c5054a 0x113c229854905aa))) (q (q (w 0x1c1e14f8404878b 0x1c2601482a1050d 0x141c385c06705f1 0x1c3e229854c8e1b) (w 0xee2388c1330dbd 0xdea389c0f3079a 0xd3c1bb4715853a 0x1c6608180f88e2f)) (q (w 0x88238dc35906ed 0x1c2c29844938926 0x1c761e183a68e17 0xe241d3471f8a8e) (w 0x1c7e38f85428e43 0x14ea391c29706f1 0x115429947258e1e 0x1534394c08f0e4f)))) (q (q (q (w 0x8f2395c7250696 0x1c92396c30504d6 0x642395c72b04da 0x8f418247138e26) (w 0x1cc611f828e8e5f 0x12c415380b506f1 0xa7c20440b58a0e 0x1cd607c81ba8e67)) (q (w 0x3e239bc05d05f1 0xbd239cc1bb01be 0x2ac1bc473b8462 0x23428384eb06b2) (w 0x14dc14f84550a66 0x151c13d82d50e62 0x9f413b834707ee 0x14ec169822d0a9a))) (q (q (w 0x14f42a0872b0e1e 0x133239ec46f0157 0xa8c202473f819a 0xe1c26680cd0962) (w 0x14dc39d830d062e 0x15341e285390e62 0xfbc13b827d04f6 0xf0c055872b0596)) (q (w 0x150c39e854b0a8e 0x8b41698724878b 0x1cac1e285410e7b 0x12c2055c0ab08e2) (w 0xa7c1ba43c5819a 0x10c40c5842486eb 0xfb400b83468e83 0x8b413b827d0e87))))) (q (q (q (q (w 0x114c29d838f05a6 0x1504395854d0156 0x1cae11d83b68157 0x18961db8625077d) (w 0xfb43a2c0130521 0x98c35e474784d6 0x1d2608483d48d7b 0x150411687290d91)) (q (w 0x1ca62a684530a76 0x10da110c4910441 0x1246211842b033e 0x84a38fc71f0a95) (w 0x141a3a5c1d30176 0x1d141f5474d816e 0xd2a3a7c2ab0e8b 0x5c1a54751811e))) (q (q (w 0x1cb6191872d07d6 0xfac1a581ed0e4d 0x1c9e118861283db 0x7b412b82670a6e) (w 0x14e421784270a9a 0x11b429e85470e5a 0x2ac387853b08de 0x1012396c7290a86)) (q (w 0x14c17843f387e6 0x1d4e190872e85e3 0xfa43aac01b07cd 0x14ec13681ec8eaf) (w 0x1d66213854d03db 0xe1a3adc70f0156 0xf1614b82a3078a 0x32c0e981fb0425)))) (q (q (q (w 0xe1c25884cd0146 0xa1414b82a3078a 0x150c11884710a8e 0xf5c2528416878b) (w 0x141c06e8141016e 0x14cc0f7808d041a 0x7b4215845507ca 0x153439680ab0a82)) (q (w 0x184c2a3870f0a76 0x8c41e2853d0cd6 0xd1431182570a6e 0x1d6c21982ed0686) (w 0x150c396854b0e52 0x7b629c870f0a76 0x2ac0f682eb0eb1 0x1cba0f6c70f0e52))) (q (q (w 0x1d6c17582ed0c46 0x1ca4387853b03da 0xf161ad862283db 0x1d52394c2390609) (w 0x7b4396c65f071e 0x74c10941ed8156 0x1d660e482168eab 0x69221ac3a30869)) (q (w 0xe8c21b41a58746 0xf561cf83d4886f 0xffa1ecc39f07b1 0xe841fd43ff8742) (w 0xf5e1cf83d687f7 0xf1a36bc2ed0dad 0x86c12d43c78732 0x47e06a811e84b7))))))) (q (q (q (q (q (q (w 0xe321e4c3990791 0x11dc000438d81b2 0x11de23d80da8003 0x36a23dc47d01b5) (w 0x120406d447d88fe 0x11fe253848481b7 0x11f223dc4a908f5 0x125c110447d8946)) (q (w 0x624580008443 0xe361cb821f0719 0x1b5a1cac39d0729 0x5c33443978746) (w 0x150439e81ec8903 0x11c4237871e890b 0x1bb413183e70712 0xb54131853907ce))) (q (q (w 0x8a40f680ab0e4a 0x2ac3964485890a 0x6d431f4485890a 0x1514228854c8917) (w 0x1b9a242c485092f 0xb9421544a385c6 0x19c0d744a7884a 0x18fe10084788953)) (q (w 0x19a630881fb0429 0x184626686110c41 0x15604f81a700a9 0x196a04fc1a90cb5) (w 0x61436c41a7831e 0xc5c02e82f68c43 0x184606486108daf 0xfb436cc13f07fd)))) (q (q (q (w 0x150a376c3e70dcf 0x126c1e3471f8e76 0xb2c17a473d88f6 0x1d76227854c8eb7) (w 0x1d86242875f8a92 0x19ca3b1c2690521 0x99c37647658386 0x32c05186108ddb)) (q (w 0xf1e08083c68c23 0xeda3b3c2db0609 0xdda3b4c2370796 0x8dc1db476b8e9a) (w 0x1da61c787688edb 0xf9a3b7c38f0921 0x1a41844771871e 0x8b416981ec8ee7))) (q (q (w 0xf1c21f47758a82 0x98c1f343c78876 0x22c1a3443b87ee 0x96e12d82848eef) (w 0x127a3bcc26d0eed 0x98c3ba449f88f2 0x1ac404583708ef7 0x7b41368223044a)) (q (w 0x22c358477d85aa 0x23c13683468eff 0x45e00181168f03 0xe3c3c1c13307d9) (w 0x153422a853304da 0x4fc11183fe8f0b 0xe3c3b883ed0156 0x1e163c2875e8f0f))))) (q (q (q (q (w 0xee23a1c26d0e85 0xdea3c4c3bf0492 0x1e1424b478b853e 0x14cc22a854c892f) (w 0x7b411284368f0b 0x109c1c883e50dfe 0x141c385818f0dea 0x1e142a182310686)) (q (w 0x14e4335875f092e 0x10dc0d2873887cb 0xe5c04681f08e17 0x88c112842706e2) (w 0x151429981ed031e 0xdcc2a6845108aa 0x14c4118870c8e73 0x19ac24b85430e72))) (q (q (w 0xf961f2875f0a72 0xf92298c1a9086d 0x125c2a182310eb6 0xf96392866b0a72) (w 0x7d40f9819d0325 0x14cc3c08544892f 0x1b442a4845b08ae 0x95c309470d87ca)) (q (w 0x11443be85448e73 0x1c343af83730a9a 0x7ca1f2c72507ca 0x1c96099870d8112) (w 0x1df611482d90d79 0x1e161f284710a79 0x7ee27581fb0e95 0x12c427580bd0cd1)))) (q (q (q (w 0x12c40fd873e8963 0x1cfe30f85428cd3 0x14ca308c6110cd1 0x11442a284550f02) (w 0x19a62a684530a76 0x21c0c782ef0cb5 0x141a345c1c30d16 0x1434586730152)) (q (w 0x15340fd84b1099a 0xd7c275837d090a 0x14ec2a5866903f7 0x152422a853308a6) (w 0xf9429e854d089e 0xfca242c7850a8e 0x18442a5429b8536 0x1e142a383e50a7a))) (q (q (w 0x8dc3b343e5890a 0x63c0dd43f3844a 0x12c602b8086890b 0x8b2308c35906f1) (w 0x1b62334c36306c2 0x1a2e1f383ed04fa 0x121a36cc29f06f1 0xee212dc25b092a)) (q (w 0x11b42a3448781ee 0x1d2e1fb83e6892b 0xc8e19583230459 0x1caa3b3c3cf0ed9) (w 0x8b23b6c3b7048e 0x18523c2c3370666 0x21a30ac2e904f2 0x8943b0478d8132)))))) (q (q (q (q (q (w 0x1db417e81ec8ec3 0xbf630f838f048e 0xb540f682490609 0xf3c3bd87868f1f) (w 0x1e4613c822c8ef7 0x15123c9c18f03e1 0xcac0f6879588a2 0x114c29d83e505aa)) (q (w 0x1dc438f432b8ebe 0x2ac3ba82cb04c6 0x9443ca853b03da 0x14e43af8453061a) (w 0x1cdc283471f8656 0xc340f68337099a 0x150c118830d0eb6 0x1d7c1f2871f05fa))) (q (q (w 0x1e5419585390506 0x8c439f42fd8a9a 0xa6c12d432b845e 0x8c41ba8311061e) (w 0x100414f877b0a86 0xf042a685350a7e 0x151429d878f0a72 0xa6c23384048537)) (q (w 0xf042368547053e 0xde214dc54d08a2 0x125429e829f0e9a 0x1e1c2a1437587ca) (w 0x184c12d8257054a 0x10042a285350a7e 0xd5c1aa8467053e 0xd3436885390656)))) (q (q (q (w 0x11442a2853b06ea 0xbf4387829b0a9a 0x12543af83e50a7a 0xb5c211429b87ca) (w 0xbf60c78734854b 0xa6e1f2846f0535 0x1cc2195c239076d 0x188a1bac28f048e)) (q (w 0xcc14843e585c2 0x125600a8292880b 0x7c2266c2390c9a 0x19a41a345398352) (w 0xf9617483e48a7f 0xd1a2a1c25f0e95 0x1c3e13386d18d72 0xa3a38fc2690c99))) (q (q (w 0x8cc0f6473184d2 0x1d2e13a86c08e7f 0xa423bdc08f0e21 0x108a3c3c03304d6) (w 0x1e5e168878f885e 0x1e1a39fc73f0609 0xab43ba42b38566 0x99c01982b30522)) (q (w 0x151c229853b016a 0x14dc29e875f0a9a 0x2d62a687950536 0xa3a156c3770a79) (w 0xaac34642b384be 0x2ac3a7822c8d1b 0x2ae39f82d10a82 0x152a39fc2b10d85))))) (q (q (q (q (w 0x7b23a7c0b508da 0x7b62a0822d05a2 0x14f2156c30d0559 0x1a32156c2ad0e9a) (w 0x133639484cd05a2 0x7b23a6c2330cc1 0x1d32055c0ab04be 0x14dc3ca80ab0562)) (q (w 0x1daa055c54d0536 0xab405584390cd6 0x1d3c05a875f0a7a 0x2d613a86ca8157) (w 0x13ac1a6808b0ca5 0x15341a7853b06b2 0xa6c29b853d0156 0xedc12886248157))) (q (q (w 0xab608180f683db 0x1832275c27b0459 0xe040fd453d8466 0x1514299853b0e1e) (w 0x152c228845508a6 0x1524238846f0a8e 0x2ac3b082a90eba 0x15342a0829b0a6e)) (q (w 0x7ee11983048157 0xa6e128810f07b1 0xffa299c38f0c49 0xdda29bc43701c6) (w 0x99c2b045418c9e 0x151622984510aae 0x151e23b847f023d 0x152e1f5841102bd)))) (q (q (q (w 0x7ca2a6c6f1068d 0x2dc284466b825a 0x1c3e08c81508d97 0x159a3a7c3290611) (w 0x4bc0fa475d83a6 0x1d861c783ec8ebf 0x153a3b5c1730429 0x81c074477588aa)) (q (w 0x5b410a47958412 0xd9c1b2822c8f33 0x59c0b480da8f37 0x1e76054821481b7) (w 0x1e7e0f9819d03e9 0xab23d0c55d01d1 0xb8421142ad82b2 0x11c42ac47a385d6))) (q (q (w 0x1e9e0be815e8f4b 0x1e8a3d4c12f03e5 0xdc14a47a3871e 0x1eb617082d68f57) (w 0x1ebe35180fb02c5 0x1bf235dc2e90d75 0x1bf6024804d021a 0x1b9a3d8c10901f5)) (q (w 0x8b2373c771071e 0xe3c3d1876d04a2 0x1ece078815c8edb 0x1d1a3dac2350459) (w 0x5cc205474784f6 0x1ee60ce820c8f6f 0x6c1a347bb8282 0xd1c17187908f7b)))))))) (q (q (q (q (q (q (q (w 0x1efe12287918696 0x10ac211819f0321 0x1f0e00b87ae8f83 0x8f21c5c38b0759) (w 0x8f61858307048e 0x10aa3e2c2d50855 0x1f1e16a8423033e 0xb543e381910855)) (q (w 0x1f2e09684968f93 0xedc1df810901ed 0x174c15b84ba8f9b 0xefa3e7c16d02d6) (w 0x8bc1d647d18472 0xa543df82908fa7 0x1f5611b822c8f7f 0x12d23ebc3890759))) (q (q (w 0xf0420347d982de 0x11de23f84768fb7 0x177223fc16d0eb1 0x1f761ce839f0656) (w 0xc221d5c0ed0755 0xffa3efc2510492 0x8dc18447e1828e 0x1f960b681508fc7)) (q (w 0xc223f3c70f07d5 0xb8c1a347e9861a 0xb623f5c75105b2 0x3b42e742d985c6) (w 0x1fbe0b582148fdb 0xfb23f8c247047d 0x1eda13bc3e904ee 0xbc25747b78546)))) (q (q (q (w 0x9c25b47f38056 0x102a3fac7f30a1e 0x1fb42ac47f78546 0x1fe603382f68fdb) (w 0x1ada3fdc20309ed 0xfe41f446b784c6 0xfa43f081f28ffb 0x1ce41f647e184ee)) (q (w 0x20062f280e88fff 0x57a401c57701d1 0x201e0f988058022 0x202628c80e90242) (w 0x3a2405c2e305b5 0x129c0d2480d8a32 0x3ec0ae41a5884a 0x20461c783be901f))) (q (q (w 0x7ba409c38f0771 0x4140ae48158342 0xb8c16b48178216 0x48435081f29033) (w 0x66e0cd88148d43 0x205615082a70b49 0xd461a783510a05 0x172a1ebc7df07ad)) (q (w 0xd461a884f506b2 0x1ac21acc2310aa5 0x4140b047df802a 0x207609783ec9037) (w 0x207e111822506dd 0x16aa1a8c35106a5 0x1ac183435388a2 0x208e1e183a89043))))) (q (q (q (q (w 0x2096096803102bd 0x209e15c82bd0459 0x50c06e80e31011 0x5044024809828e) (w 0xb1a414c1ef03ea 0x144a162c2c50446 0x146429284530d9a 0x20ae0b686d2858f)) (q (w 0xd1215fc2bf0459 0xaac159482d811a 0x944123861e8557 0x20be07981908567) (w 0x9ac3b8838f0e8d 0x11b413586e71063 0x20d61e883b89067 0x1b9c23887030a29))) (q (q (w 0x20de28882cb04d6 0x4fc09987131019 0xe3c3b883ed0dce 0x20e622985248e27) (w 0x1c4a41dc3d9090d 0x20dc211843304d6 0x148c418822d094e 0x146411c82351066)) (q (w 0x6fa418c22f071e 0x1ffc28a48338226 0x20de41c85128fff 0x10cc389483984da) (w 0x8a425382d10846 0x6940de4713871e 0xf64243818b107b 0x20cc1dc483f81be)))) (q (q (q (w 0x2034212819101e6 0x1244181883f086e 0x8ec389822d07ee 0x20c428c81310266) (w 0x20e41f68771027e 0x5940254713871e 0x141c0aa814f0fea 0x4643498131001e)) (q (w 0x92c122883907da 0x1c4c3c480eb1062 0x6fc0c84713871e 0x8bc23787fe9067) (w 0x4ac3fe851f0a1e 0x1ffe418838f0e26 0x9dc09984550a15 0x1ffc236875707fe))) (q (q (w 0x1c4e3898525071e 0xf2e1fb83cb0459 0xf2c1ec82230dcd 0x62c21284a70862) (w 0x4ac3b887cd101a 0x42428c801b0262 0x1c4c30f838f077e 0x10c60a687cc8257)) (q (w 0x38c07a88090321 0x12bc3fa86dc8fff 0x3ac349826b0096 0x4ac1f68713077e) (w 0x10943ff8507071e 0x8941278255086e 0x187c1df810907b2 0x50c071851f0e26)))))) (q (q (q (q (q (w 0xfa413b83ff0292 0x144a283c38f0256 0x108c16987ff88a6 0x187c1e7822d085e) (w 0xe3c09582770e26 0x103429285070a32 0x4ac1f487130c3e 0x99c148412b871e)) (q (w 0xad401a8290881b 0x142c22a85248a0f 0x202612783d88e27 0x20c6189831709b5) (w 0x20c427283150bad 0x16bc18f84d69063 0x89411482c28b5f 0x20c42d785b88587))) (q (q (w 0xc14124872e8b5f 0x584009815c9063 0x20fe09585209073 0x1452420c24b0011) (w 0x18d631a84af018a 0xff2193c3270d75 0xe7c3a443fd8742 0x12061ce84808d77)) (q (w 0x12421e5c3a10795 0x2fc38d44918cca 0x1c6e06187548ccb 0x10de25384370849) (w 0x1efa3a4c23b0c3d 0x4c40af475584ce 0xe741d087569087 0x16ac11885f68eaf)))) (q (q (q (w 0x211e00b8804908b 0x21261dc878907b1 0x182a425c01b0521 0xe4a426c5f70786) (w 0x127c1e4484f8842 0x12ec151859c8793 0xfa413b83fe893f 0x214e2f480e890a3)) (q (w 0xd2a42ac26b0c51 0x6f242bc3950842 0x63c0d2485980d2 0x10dc079839090b7) (w 0x1b1a42ec18f090a 0xe74074485f86ce 0x218e0c480e890c3 0x1222172c2e50869))) (q (q (w 0x4bc403447d88fa 0x219616a84228913 0x1d42433c08d068d 0x824431486984da) (w 0x7ba435c1f503e6 0xfc4292486d831e 0x21c6227852490df 0xc1c18582470d81)) (q (w 0x63c0c484348617 0x21ce349848e886b 0x50e428814307d1 0x6ea43ac10f1091) (w 0x4c425487781ea 0x21e6118850e9097 0x1484095c12b0a39 0x19c243dc44f08a2))))) (q (q (q (q (w 0x205c43041cd839a 0x76c43046718336 0x14e4382487d83ae 0x5c00d86b08a73) (w 0x22062ef80e890ff 0x154a441c59f01d1 0x8b22d0c5a101da 0x115c2bd48858576)) (q (w 0x16c26b488788b6 0x1742aa44d780ce 0x3a226bc4d7099e 0xc2c1a245558bba) (w 0x18322eec2d50d92 0x1832128c24904a2 0x20c2444c245049a 0x128c30683af04d2))) (q (q (w 0x1ac4128822d0e96 0x1d2e16a83450d92 0x1762418c0670361 0x213c0fa488b88aa) (w 0x1d44047813307da 0x174422885d8909f 0x15cc1d2884f111b 0x114c2ec488b9116)) (q (w 0x222e445888f8b7a 0x11442de826d0ba1 0x222e44585d908a6 0x6b41d4842d0c41) (w 0x111c38243a9887a 0x3b40e6462190b6 0x216e13183ea839b 0x22460e480af0425)))) (q (q (q (w 0x50e1f484110285 0x167213fc27f07fd 0xbc0a94411805e 0x1374057851a9127) (w 0x225e0c78426912b 0xfb244cc2310511 0xd54110489b84da 0x7f60fe863e913b)) (q (w 0x21440a18147100d 0xa4a31fc12f07d2 0x113c2db489f8066 0x228e22a856e9143) (w 0xd561ab83550925 0x1bfa08fc11f029d 0x1c140c784370266 0xc6e18d8714914b))) (q (q (w 0x20e238ac3571139 0x3d443a489d81ea 0x20a2321c89d0c86 0x228c2dd4829825a) (w 0x9c613883f490eb 0x57a1fac6931085 0x95c37d4843806e 0x213e136884e9147)) (q (w 0x9b40fa842107d9 0x114c2d6808f10d2 0x21d42dd85b30266 0x16ec45085bb08a2) (w 0x16ce01987628b5b 0xfaa2ddc0f11069 0x216a12fc3f704be 0x129c16b476387ee))))))) (q (q (q (q (q (q (w 0xbc0aa48358856 0x21d626b851090b7 0x1efa34dc0270d35 0x22861f68693002e) (w 0x102a15dc2bb057d 0x6840dd42bf8786 0xac0a848a7833a 0x22ae0e582129153)) (q (w 0x170e22884530b85 0x171a456c1cb09d9 0x4b438645c7889e 0x86410e82fa8e1b) (w 0x81623e8204915f 0xcee1bb833b05ed 0x1a8a23ec30d0ff1 0x114c2e348b1806e))) (q (q (w 0x114422785fa8b8f 0x22d610184f29167 0x130245bc2310c39 0x205640a84b7053e) (w 0x171c2e584590c11 0x22e61e883bc8b8f 0x22ee0f981470f71 0x10d245ec4510ad1)) (q (w 0x5d40af48bf85da 0x1d7426748c18242 0x17c26546898d12 0x18aa3aec2f309ae) (w 0x1c3c0f748c38396 0x1cce0b687328e1f 0x23162cd845d0b45 0x12ca454c16b1151)))) (q (q (q (w 0xfaa463c4c50396 0x80c30248c984da 0x22ac29148cb89fa 0x8c41d548cd8a12) (w 0x233e22a85ca8757 0x1212468c1c3037d 0x2dc10b48d381e6 0x235e235821291ab)) (q (w 0x52a0cfc19f01d1 0x11542be48d983ee 0x8c04d48db8c0a 0x237e029809a91bb) (w 0x118446748e186c2 0x7540c58858919f 0x239600f804891c7 0x239e33683ff07d5))) (q (q (w 0x8409483f90295 0x2fc06284ac8297 0x181422885f8818b 0x172c22e85fe91d3) (w 0x17122e1c5c311d7 0x2032476c60508a6 0x1402477c209040e 0x14c04348ad915a)) (q (w 0x23ce22d852091e3 0x3e247ac0bf09e5 0xf4c11640f9820e 0x4e609c80e887a7) (w 0x23de401845f1101 0x160222bc4570bfd 0x1afe2bc857d0d7e 0x23e6118831305f1))))) (q (q (q (q (w 0x23ee2c0845f0bf9 0x23f628e845f0a15 0x23fe2fe845d0b91 0x160a2bdc4550af5) (w 0x1582480c45f08a2 0x17e2481c54f08be 0x1492482c57d023a 0x142a483c51d08a2)) (q (w 0x15f2484c56d005e 0x233c32347d98fb2 0x142c23085128c8f 0x200c22a848c9217) (w 0x116c22a86089007 0x160c227857e921b 0x114c25c490f921a 0x244e22985c09223))) (q (q (w 0x13da488c911098d 0x30c26540a7814e 0xc5419d4915816e 0x178c074405d80ba) (w 0x245e38883908677 0x1cda2bdc9010af5 0xe3c45247378462 0x22cc22b8608914b)) (q (w 0x24042bd85fe88af 0x240615383f09167 0xa862d382a10985 0x1894404871f07e5) (w 0x8e43ee832b03da 0xe7c1db43f3874a 0x1c7e11c83088c4b 0x12ba180c3010dc5)))) (q (q (q (w 0x23cc28547dd9202 0x3cc08783b89013 0x1e0416c886891e7 0x1232480c5c708ae) (w 0x52413f4919889e 0x9fe1cf874a8293 0x14e23a5c1ab0eb9 0x5fc0a545398312)) (q (w 0xf261cc83c88297 0x1fba138c39b04e1 0x2cc30d475d8166 0x217606f885c9237) (w 0x52a48ec38f0845 0x2404487414b8412 0x4fe09f80e89203 0x146a2e7c88b0b9d))) (q (q (w 0x8c42b6487990f2 0x9c36e488b8af2 0x24140b784be923f 0x2b4256411d823a) (w 0x1c0638084ca815b 0x29638080a50159 0x2142056c2a31131 0x3d44244851828e)) (q (w 0x15bc1898572920b 0x12ec05385148adf 0xdc42a40a7818a 0x18042278604818b) (w 0x248e227860a9243 0xb5435e86c70e5d 0x1f4408483f2924b 0xb541a1432b8656)))))) (q (q (q (q (q (w 0x13a405c84ae87e7 0x1602052c0a50e02 0x48407440b98ade 0x57c40287de8adf) (w 0x14e421b470190fe 0x1f460c787110722 0x2dc27487df8112 0xcc42a4927817e)) (q (w 0x24ae1b984729253 0x24b629084590a25 0x226a379c2cb0de5 0x594402489b8262) (w 0x2fc05b84e8925f 0x24b605b892c9263 0x146a499c0b70a1d 0x19fc03f4935816e))) (q (q (w 0xbc0a8467f8106 0x24e6229860a926f 0x172249dc4550c15 0x114430549399272) (w 0xc43d3493d8bfa 0x24fe0bb80e88f4f 0x50e098814307e9 0xfd60bd80ef02b9)) (q (w 0x25062e387d10c8d 0x243a4a1c3130a99 0x115a4a2c4570f02 0x251e4a0890f10d2) (w 0x25144a3833f0f05 0xe4c4a08457121e 0x25143e888b2928b 0x1b564a086d5128f)))) (q (q (q (w 0x222a4a4c68d051d 0x250a445c84508aa 0x1b5416a85ad04da 0x1b564a389451282) (w 0x250622b83930d1e 0x250e00c80110c51 0x1c1400b86ff086d 0xe444a086d5031e)) (q (w 0x1bcc17a46ff8c62 0x251604788b28de7 0xbf237fc6ff0daa 0x19b410680df0336) (w 0x6400b80890cb6 0x1b54323819b831e 0x152a4a3c9410dfe 0x152e00c8011002e))) (q (q (w 0x1bfc49586d5128e 0x252e22a85aa928f 0x2154189888b0de5 0x103c20646f38b5a) (w 0xdc411282e90e5e 0xfdc37982d50686 0x4400b808b07d6 0x1b541b9819b0032)) (q (w 0x251c4a086ff1256 0x24ac36a86ff0a96 0x24c2207c92d0337 0x2dc48546d58112) (w 0x1bfe15b87868de7 0x66c49386f30335 0x21c4290440f881e 0xadc3984871816e))))) (q (q (q (q (w 0x1cc611782310a1e 0x1242438c8710335 0x242e1a5826d0722 0xc4c05b873105e9) (w 0x242c16582d50b5a 0x2454051801f11c2 0x24d449883730c6a 0x66c207892b10e2)) (q (w 0x66c20789310116 0xdce25183688337 0x238402680051109 0x1e9c00f80310cea) (w 0xadc2d9417d82fa 0x66c4918606881f 0x1f4449d85808b67 0x7d22d9c19b0b66))) (q (q (w 0x23c3f54731825a 0x1fae0fb82148fa3 0x996132808f068d 0x7b2368c2690da1) (w 0x5b420341ed8c4a 0x21c616782a88c4b 0x21d2442c2690fa1 0x2d4345474b8e96)) (q (w 0x183243ac4a30922 0x4b43d747d58faa 0x242e13683f291c3 0xfaa493c13307d5) (w 0xe841f3492b8292 0x68c02b492d873a 0x12b249ac081010a 0x1d62256c0b30152)))) (q (q (q (w 0x32c26884b502e6 0x1672064c0a30192 0x2dc2e849339266 0x251e05b85129283) (w 0x13d24a6c9410a39 0x13224a7c5130152 0x2dc36c4951815e 0x9f4251836e92a7)) (q (w 0xda24aac72d071e 0x16f24abc223044a 0x9f41b94959928e 0x10da1b9c72d071e) (w 0x2542396c0e7073a 0x2dc29249518152 0x143c05984b692b7 0x3841cf8486896f))) (q (q (w 0x2a428a495d873a 0x147a27bc93109ee 0x1f32498c50f053e 0x13a24afc38f046e) (w 0x2ee4a884cb0176 0x1d4a45ac8b50b55 0x249c323475385c6 0x1d4c1b7827d04ea)) (q (w 0x170c40f836b12aa 0x1d4e054850286df 0x207e27081c90ac5 0x142a2b7c18d0add) (w 0x15bc0f84951816e 0x25442b9456f83e6 0x255604a873092a3 0x142a45cc0f11171))))))))) (q (q (q (q (q (q (q (q (w 0x15f42b6834d12a6 0x25540d3450b8ae6 0x7dc4034953831e 0x21a4aac21302ca) (w 0x254c2108821000e 0x1f840fa88610ce2 0x25410380990412 0x1b1c11683810e1a)) (q (w 0xd941b384710eae 0x2562e1812f06de 0x208613e82750cb9 0xba617182e90e5d) (w 0xdcc410872f86d2 0x191c2e1809512ae 0x25744af887492a7 0x2cc28d4875871e))) (q (q (w 0x72c1d44961897a 0x182c42680ed0753 0x114c47685f70ad2 0x254c23888750156) (w 0x22943ef48758b86 0x191c2e1836f10ea 0x9f413a89268fbf 0x191c43ac2e906d2)) (q (w 0x170c3ef837312ae 0xdcc4ab88748fbf 0x229623787de90eb 0x249e2f880ed0ac5) (w 0x1f7c23688cf0a15 0x9d41f58133114a 0x255c174836904fa 0xba62e188a506e6)))) (q (q (q (w 0x170407683c30751 0x11c44af853b0b8a 0x170c1b7879b012a 0x155c46785710b7e) (w 0x170c43a82e90b92 0x25617488cf0ae2 0x11a410a436988de 0x142e0b689470e66)) (q (w 0x14ec285846d0b89 0x16f439785711042 0x170c1b4895706e6 0xba446785cb0b36) (w 0x19243884095812a 0x233c04a836f0ae2 0x85a04ac2e90b86 0x2f425742e982e6))) (q (q (w 0x255410b40bd89d2 0x175c05b852286d3 0xdce365855886df 0x2f2274c0bf0db1) (w 0x57c05540bd895a 0x135c3a585088a17 0x15c611882fa8a77 0x5722e0c257050d)) (q (w 0x8bc14445c58f62 0x172e30884fe8513 0xde22ebc46d0c01 0x7c04d4611869a) (w 0x5d40bc80e88c93 0x1cbe23785d48d97 0x124a399c1f70f31 0x2aa18cc319063a))))) (q (q (q (q (w 0x18ac2a4431d913a 0xb0613982c08927 0x21aa3a5c3f10bf5 0x11b430347b1811a) (w 0x45a410c1d30fbf 0x45e07983cd03b2 0x1482080c1010791 0x2cc29043c9816e)) (q (w 0xd7c2e348758986 0x175429080a909fe 0x1df42e348a58792 0xe1c194833108ae) (w 0x17542f288a50146 0x1a64300477d8792 0x13fc00f88de919f 0x237e05185210152))) (q (q (w 0x120400b83ed0e95 0x182446788df0032 0x18043be8827052e 0x17542f288a508e2) (w 0x51c05044818792 0x211a0a4c3ff0292 0x18040b680ab02ca 0x12041e485d508e2)) (q (w 0x26c03d804e8e97 0xe1c19880230efb 0x200401e881a919f 0x10c01080870342) (w 0x209c029809b013a 0x2a427f88cf0706 0x5b4055874b0a42 0x11c4300848102ca)))) (q (q (q (w 0xf242ea80a30bca 0x1482010c875114a 0x8601084e3015e 0x17ea01ec02f0515) (w 0xfbc12b83dd0fce 0x1e6204ec2870812 0xcfc345428b8406 0xf7623f85648793)) (q (w 0x91e12682470dd5 0xefa23fc12f0f5d 0x22ec1f543bf81ea 0x17ee3dd815e8903) (w 0x136a014c029050d 0x1d623a5c5591122 0x244c2fb47af815e 0xda609783688fcf))) (q (q (w 0x237240dc1cb1061 0x100c1bd487586ce 0xde2201c441042e 0xa241de4891854e) (w 0x1ebe0b687ae8513 0xa44149825d0f69 0x3fc39e425d8c4e 0x55408e87d881ff)) (q (w 0x1be407581f502a6 0x1e4442b80ab0562 0xcc00887cd0ec2 0x94147895d0026) (w 0x1a2410b411d852a 0xcec0d081bc8563 0xcee07785e310c6 0x147c05487650379)))))) (q (q (q (q (q (w 0x82427e860503d2 0x1b7c49041e98676 0x7a619d813b03d2 0x21b4490433b8cd6) (w 0x196239ec12103d2 0x3bc2f1873d10c6 0x6fc0f4c33b03d2 0x130405982168677)) (q (w 0x58c0ae803102ca 0x4b419d851f0386 0x42c41c41e983d2 0x58c01881828677) (w 0x1e720c1c12d1072 0x147c0fb880502ca 0x13f60fa808909fa 0x130428f80b30429))) (q (q (w 0x58c0ae803102ca 0x7a40fb84fd0372 0x7cc0dc85b089fb 0x4b40f484fd03de) (w 0x13f613585c283d3 0x16022d8c331070d 0x9a427e46598396 0x13f415a840489fb)) (q (w 0x1cf6054850089fb 0x1eca3b2c14707f9 0xc4c1bb479d82f6 0x1f6603382fa8f6b) (w 0xbc0a881e70429 0xbc14f809c90c7 0x1a6634c83e6813b 0x2282452c16d10c5)))) (q (q (q (w 0x5b420448a184ce 0x57c081848e9177 0x72434f48cf825e 0x20c12986c091bb) (w 0x1a3401c408380fe 0x1ccc38742538576 0x65c2a346c182da 0x85410b80fd026a)) (q (w 0x6f207ec15102a6 0xd2a2a3c1d50312 0x1daa340c3470d02 0x21cc22b470f8166) (w 0x1cce0dc818f0726 0xfac21a822907fd 0xf441ca8301089a 0xfd439985bb1172))) (q (q (w 0x4b40da818f01ba 0x60a21ac037002a 0x6e433588390282 0x60e008843508da) (w 0x6241fa893f02b9 0x136c057851487eb 0x113c2714435922a 0x4b41fa473389ce)) (q (w 0x21ce45a82149073 0x181245ac8cb0429 0x1e6428f48cb82da 0x1b3c0c785c691bf) (w 0x63c45f818905ca 0x4b40c1816285cb 0xd1c2e341838372 0xe7c1e9886a917f))))) (q (q (q (q (w 0x1f441b082ff089a 0x22fc2e383630ea2 0x2a17fc011002a 0x88c13c8069019e) (w 0x22fc1b586810fa2 0xbfc3dd87b901ba 0x11bc0da818f05ca 0x60c01c800d002a)) (q (w 0x115a005c01103e6 0x146a01cc3930fc2 0x23c2e342ff805e 0xc041de803906d7) (w 0x45408780468073 0x18d4044886b003e 0x11e1cf80a309ee 0x171c1e8884f08ad))) (q (q (w 0x174a180c39f10d6 0xa1c1e9c815093e 0x1f4635487f510e6 0x33a160c24f0581) (w 0xb04026804b00f2 0x51400e82570fa2 0x7cc18087bb0f72 0x60c055846d031e)) (q (w 0xdac237800b008e 0xe4226400b831e 0x6e40da818f0016 0x115a005c2e508da) (w 0x63c005801d8266 0x760c7801c8017 0xe6047808906a1 0x3a4008814703e5)))) (q (q (q (w 0xe4c1d783d1052a 0x115c13583eb0f06 0x6240c7839f003a 0x8e4480401d8016) (w 0x9ac3c18393077a 0x7400581b9031e 0xfa2005c18f08ae 0x11542fb401d825e)) (q (w 0x11842de40478af2 0x1e60ed88d28097 0x402067c209034d 0x20d20c1c4070482) (w 0x7640744189831e 0x41433e80e8836b 0x5c33189428483 0xa5413982928583))) (q (q (w 0x174c307815284e7 0xb961d986ba8527 0x14e2180c00b037d 0xdae0c78437011e) (w 0x81c47a801b0a99 0x11c42ce85990626 0x1e4c36f846d0b52 0x76442e43b3811e)) (q (w 0x1e4c09d83b310c2 0x66c047838f0dbe 0xdac2d484710b3a 0x33c279436b88da) (w 0x33e0ec866510c2 0x1664189893306ed 0x166c1a7859d0b52 0x11c42ce85ab06d6))))))) (q (q (q (q (q (q (w 0x7dc38d434f88da 0xd3c26a836b834e 0x11b42d484710b3a 0x33c1da87e8869f) (w 0x216403484370382 0x66c1b584d511c6 0x16742d585a9069e 0x33e2368471031e)) (q (w 0x76407488290d65 0x1394471885900d2 0x63c39684cd0336 0xdae4a185b2869f) (w 0x1ae401c86d50e45 0x121445381b48767 0x1a3414a84a7076a 0x212c09d80130036))) (q (q (w 0xdac0d383b30dbe 0x1cb4186834f0b5e 0xbe20dac46d031e 0xed42d686db00b2) (w 0xa5435a84a7045e 0x212c009801b0d1a 0x101e236818f0e5a 0x63c20383b303e9)) (q (w 0x4bc12f41b5836a 0xcb421b86b30722 0xdac1a788e300d2 0x1cb40da819b09ca) (w 0x7d20dac46d031e 0x2aa12fc84b0d72 0x105425d86670eba 0x69c0fb825f056e)))) (q (q (q (w 0x6d41a7c18f0a2a 0xbac1708896836b 0x1cb412f84cd0d1a 0x129412f42eb831e) (w 0xbac2d7818f0186 0xd3c0da807108da 0xecc48b84a680e3 0xd3c038825f0d1a)) (q (w 0x1c6236818f0e5a 0x33a0dac31306f5 0x2312038c47100e2 0x51c0fa865f011e) (w 0x33e0c781a7024e 0x63c067809f1105 0xd4c2d1409f81e6 0x27c382838f019f))) (q (q (w 0x85449780aa813f 0x13cc28780a90f32 0x49e0c781f50112 0xbae0518675096d) (w 0x3e438c816d042a 0x7dc093812d0156 0x196c038809f0b4a 0x1e64055409f831e)) (q (w 0x42c088833b05d6 0x684093813b1106 0x27c242865b03ee 0x27e038818f0b4a) (w 0x446223887d0e09 0x18841c886b500d9 0xee411f4127890a 0x764034886107b2))))) (q (q (q (q (w 0xa5430b8111024e 0x4ec09980130036 0x4460d388a7090a 0x4aa093c4ad0a3d) (w 0x49c256812b90de 0xad403486a9047e 0x84c14b84f70176 0xa5430b81630156)) (q (w 0x7d404480190022 0x7dc24281c30222 0x4460c7825f034e 0x1f3c3cc862d06f1) (w 0x1a9c42382b50156 0x5c14b821502ca 0x4ac11f42eb8022 0x216409384ad0d4e))) (q (q (w 0xa5c27b80bb056a 0x69c0fb818f05d6 0x185c0478089002e 0x4414a80110032) (w 0x6dc0c7825f0032 0xc0c37a41278222 0x4ae14a86290722 0x109429c83a301d1)) (q (w 0x4ac07983b5036f 0x4ec009801b052a 0x44409386df0e22 0x1952088c1a7031e) (w 0x4ec120812790c2 0x684082818f0dbe 0x218441482ae8257 0x4414a8621076a)))) (q (q (q (w 0x4140d0812b0032 0x69c08881c1037a 0x1c6038809f031e 0x6f40e0812b0f25) (w 0x2a428e409f831e 0x4ae18081ba8223 0x105a0ddc1a708ad 0x5940b685f90576)) (q (w 0xff44548215097e 0x170c2ef83470222 0x4c00d87bf0b46 0x23c05586df0232) (w 0xb4c1c880f50762 0x170c382889709f6 0x7dc0d488a7040e 0x177c22b80e30376))) (q (q (w 0x170c16a806c8223 0x12140ec806d88ae 0x27c09d888101e6 0x19120ddc45703d6) (w 0x25c03681db000e 0x1b841cb80990cd2 0xe4421285c3068e 0x115c04f85df0376)) (q (w 0x6c09d81111102 0xd242e1400783d6 0x1bd41c88079072e 0x6c22b8007112e) (w 0x44409d888103d6 0x1c04786de800f 0x170a003c5c308ae 0x1c0d34079811e)))))) (q (q (q (q (q (w 0x216c292400788ae 0xe742e187bf0b56 0x69c0f5811901d6 0x2ac00d801308ae) (w 0x114407981b7025a 0x4ec0f58485000e 0x1e32003c457034e 0xd1c04b8669066e)) (q (w 0x170c106870b00da 0x14e437a80f90276 0x109425382fd01c2 0x4b400d80070722) (w 0x6f40d381eb090a 0x1e436f400788ae 0x1e22b80070133 0x4fa04cc09908ad))) (q (q (w 0x49c07440f98742 0x6c03687508223 0x4ec08881d90b86 0x115c04c81a70342) (w 0x1e404f4007800e 0x1e4598457000e 0x219a036c0a90a49 0x176403cc35f0036)) (q (w 0x2340fa8907016e 0x170c459806d0a06 0x241c03c894080db 0x170c459808d03ea) (w 0x241a03cc06d08a2 0x114403c84fb0152 0x2dc2ec406d80da 0x1ff203cc94108a2)))) (q (q (q (w 0x60408b40998252 0x4460658874813f 0xb0207fc39901fd 0x2c402e41178022) (w 0x2c6063817c80bb 0xba2093c4390335 0x22c058413f8166 0x5f64a285c28163)) (q (w 0x1a1a0cdc8bd0ac1 0x22cc036860b0396 0x6de003819b02fa 0x1b0401787bf0b55) (w 0x6c055846d11d2 0x170c036812d0026 0x5f40fa81b70bda 0x5ac30c41b79166))) (q (q (w 0x1b43f581f08377 0x17f20e0c17d1166 0x7dc10981cb08da 0x5f4459806d03e2) (w 0x6dc22880070336 0x1b60e0816d11d2 0x2ac459817d0e61 0x1cc2036c90700da)) (q (w 0x72c28441b7811e 0x185c27582908383 0x1c0c7863083d7 0x146c43c863a800f) (w 0x7c628885230a3e 0xb92120c0eb0255 0x11542b9425f8492 0x543c842af8bb2))))) (q (q (q (q (w 0x1a4c46742c18022 0xba6229856885cb 0x16c2ab42eb8aae 0x74c2c0430189b2) (w 0x494407433789a2 0xcee02d81b0824b 0x153a0e0c1c10a45 0x72c30143498cb2)) (q (w 0x127c014434f8ac6 0x14542ce85d30976 0x16f42ce85d104b2 0x147c0b984ae8053) (w 0xd4e208851484b3 0x7e427782030b05 0x3b4174867883f3 0x5ec49f436b8fce))) (q (q (w 0xd1c16c834a82f7 0xf9c07c83ec85b3 0x4cc473872481f3 0x19c28d439784d6) (w 0x116c2b243b38abe 0x1dd42b443fd8a9e 0x104644582f4880f 0xbdc2af805f09b9)) (q (w 0xf24211405f8e76 0x139c22a84d08793 0x11b439083c8882b 0x1bac44580470782) (w 0x16b412488b3049e 0xf3c323890f04a2 0x17ac22a85748493 0x926221824884a3)))) (q (q (q (w 0xe241c783a7008d 0x30c20a40479166 0xf26136877e874f 0x1c4a221c94b0ad9) (w 0x127e36c8461816e 0x1812252c34d0afa 0xd342528455093e 0x110c236846f055e)) (q (w 0x107404586a4893f 0x127c12386ed089a 0x894124846f06e2 0x191c236890f0446) (w 0x5c1f542499166 0x11341ea80dd07fe 0xe3c116868105da 0x99c345839d0cd2))) (q (q (w 0x9f413c874487ab 0x1ac21eac26707aa 0xf5430a83750d72 0x99c345839d071e) (w 0x22cc323846d121e 0x13a428143758492 0xd3422a85ed0cd2 0x11b446d82490c8e)) (q (w 0xf561ba8443055e 0x110c15786d911b5 0x15dc33484ef017e 0xd34157837507aa) (w 0xdd6124864708da 0x140c05f81f90425 0xdd40e182af0cd2 0x11542f686470d9a)))))))) (q (q (q (q (q (q (q (w 0xdd623082ae817f 0x8bc445860d0b59 0xd426343d58c8e 0x18ac10b80ab02e6) (w 0x11bc1ba81c308aa 0x92424f82670c2e 0x236c4598647017e 0xa5c20640bf88da)) (q (w 0x92636c83790ada 0x9242b680330969 0x191c1a686d91122 0x2dc23688db1166) (w 0x11bc05f82af0e26 0x3840728802817f 0x1034208424981ce 0x243c00b80110ec2))) (q (q (w 0xd0c16583470b5a 0x191c05f88b304c6 0x5c1f588b28823 0x2fc1a3841104f6) (w 0x1e14131832f061a 0x104632388b30492 0x110a023c3c1008d 0x11b446d830d0f16)) (q (w 0x104423782af074e 0x91c1f28338874f 0x22cc323846f074e 0x131a123c2f30822) (w 0xc8a179c4b508aa 0x91c2d683f304c6 0x22cc32380bf121e 0x9b445942478492)))) (q (q (q (w 0x1d6c1a143398c8e 0x16b415783150672 0x2fc32388b31216 0x140a1d3c415121e) (w 0xe9a208c4ef08aa 0xe3c34743a788de 0x11844a183d488c3 0xe9c19c83d5868e)) (q (w 0x191c45982471216 0xf521d3c90f017e 0x191c45982471216 0xf5619c890f017e) (w 0x1132230c7d90e25 0x10741ea8247008e 0x191c05f83390686 0x86c12d4047921e))) (q (q (w 0x22ca123c28504de 0x2fc1a3801707da 0x101a12dc6470672 0x96c02381dd08c2) (w 0x243c459890b0b5a 0xd0c16583d5074e 0x11e19c8647017e 0xbd43fc83590765)) (q (w 0x2fe17a887905ee 0xddc1bd829d06a9 0x132c0e9852284b7 0x1a3424a873e84df) (w 0x5e440642858466 0x37c41282f582ea 0x63422785208673 0x1494483862f03de))))) (q (q (q (q (w 0xd5617a81e3029a 0x11bc45381c10421 0x55e0fb816502ae 0x1494229808f0a25) (w 0xbd40ce815703ea 0x55e27b882506aa 0x55c19c88ef0e19 0xce61e183aa85eb)) (q (w 0x68e04281a30101 0x12ca1aac3170e6d 0x2cc25c43598166 0x22b405481c0874f) (w 0x148c18b84ca8757 0x51409e886c862f 0x5163588094827b 0xc1a121c2430815))) (q (q (w 0x1c5a192c2d1064a 0x2cc28f43d5886a 0xd64284441d8982 0x118613587aa86b3) (w 0x11240f644958472 0xacc11641ed876e 0x7c02a42b38f46 0xede141807080ab)) (q (w 0x144a170c2e10101 0x1c2e343a7874e 0x13940578522800f 0x84c0b288d88893) (w 0x79c3f7449f842e 0xb8617382e083cf 0x1ed426281e70b01 0x12c2b944a582a2)))) (q (q (q (w 0x136422984e68097 0x94c1cb87b8895b 0x51c13e864d006e 0xe4c0f9875503ea) (w 0x1e0c04782cf07d6 0x22143a887810266 0x115c2e38267125a 0xe5e4878253876e)) (q (w 0x21521dbc2530c8d 0x5c00888b30ec2 0x9a412983f3068e 0x133612988b28973) (w 0xd7c268c1f90429 0x5ac05984a5055e 0x17742d6871305e6 0xcc01b80110156))) (q (q (w 0x12961a68047004a 0xa4442a83410c71 0x22841c784a50eaa 0x9a412984b9099a) (w 0xf9c47b4341872e 0xe7407080e50742 0x94c134834101ce 0x79c07e4341876e)) (q (w 0x1c4c05981bb01aa 0x2ac179802502d6 0xf6c062892910aa 0x99c49688a1071e) (w 0xde415740c584a2 0x2ec35c82970c96 0x31403486b10792 0xd0412984b9069a)))))) (q (q (q (q (q (w 0x243c1db8267125a 0x2382062c4cd04a6 0x9f420b40fd806e 0x2a427c41bb84f2) (w 0x116401041e78a32 0x8b41678325129e 0xc1c05e82bd0572 0x2ec27b832900d2)) (q (w 0x202c183425383ce 0x79c1c380690d9a 0x28c05d832904a6 0x101404a427989ee) (w 0x2f436680b504f2 0x1a4183838703ce 0x28c05d832904a6 0x92c49a40b589ee))) (q (q (w 0xe1c18382e3016a 0x94c034874f0652 0x2d605d84f70146 0x13dc237877b0755) (w 0x94e228850283cf 0x13d40998761109d 0x113c229841109fe 0x9e612984fb0a06)) (q (w 0x13ec229826d09e9 0x142a129c50304a6 0x9e213ec16502da 0x5b4108425384a6) (w 0x8bc3ec42798156 0xd0620983b8857b 0x44e1dc81131091 0x45612a811507b1)))) (q (q (q (w 0x20d212ac85107d1 0x56414443978316 0xf841dd4159804a 0xe5401986908513) (w 0xc4c2db832b0472 0x30c249432b8c0e 0x119430443ab83a6 0xc7c21f871b076f)) (q (w 0x169a18fc4e303a6 0x11b430086d90f0e 0x30c22b8379052e 0xeee18f860709c6) (w 0x30c10a846b0c11 0xeec2eb854902da 0xc7e271831f0c0e 0x7242b282410db9))) (q (q (w 0x11c30d85490386 0x30c01583ab0c0e 0xc7c261854909c6 0x30c06283dc8057) (w 0x138c01585a70a92 0x30c410861a8057 0x180418f84c309c6 0x2522015c5490056)) (q (w 0x30e11282350512 0x90601584710ba9 0x1524120862b0c01 0xac39742418042) (w 0x138c12081d30c0e 0xd7c14584fe8057 0x171c3c084568483 0x1804120890f0513))))) (q (q (q (q (w 0x171c01084710c12 0x2742ea42418a92 0x2762a4816d0482 0x90401087230ba9) (w 0x115c1448787069a 0x100a144c09d0b4e 0x181c1c981cb0656 0x17542f280471142)) (q (w 0x115c20082410042 0x169c06285650b8e 0x1df204ec289013a 0x1bfc22b4289818e) (w 0x55218fc09d0c02 0x1524093856501da 0x4642f982410baa 0xbc22b839307da))) (q (q (w 0x9b42a4831f0b4e 0x10f2195c5c708ae 0xedc0ca816701fe 0x72c0d78213042e) (w 0xcac1d2809d0a56 0x169c2ea85490636 0x6561208021063e 0x6542b280691201)) (q (w 0x19ca18fc02b00b2 0x105c27f83b111a2 0xfe40bf814b0132 0x182448785471002) (w 0x840ca8565013e 0x27430084570056 0x23220a5c31f0656 0x151c40083f90252)))) (q (q (q (w 0x171c015809f121e 0x235c1bb402b88ae 0x4cc3b1409f8396 0xc241678237045a) (w 0x243c04f830d060e 0x842ea85e50c12 0x16dc2e384570482 0xc7c015856500ce)) (q (w 0xcac0a5809d0c02 0xb3c0da85b68057 0x171c12080210baa 0xac2f282bb052e) (w 0xd2a04fc09d0c02 0x2342e5414b8b82 0x1824487809f0296 0xa5c15b85a7005e))) (q (q (w 0x842ea85490056 0x171c04e86010482 0x95c30883428057 0xac3ef409f850e) (w 0x852015c09d0c02 0x18240b5837908d6 0x90401085d50a92 0xa5c04ec02b0986)) (q (w 0x9c409b869a8297 0x22ec12182dd08ce 0x5ac153836d1122 0x30c29f8680826f) (w 0x1ae41c983af0dee 0x4c3b183ed07d6 0xa8420682670dd6 0x164c09b8601013a))))))) (q (q (q (q (q (q (w 0x842ea85490bca 0xf6c01584c30482 0x14842e3814b08ae 0x27604787a88057) (w 0x213a061c90d0afd 0x1d7c0ce819301ea 0x1224097880502ba 0xac22b85c70186)) (q (w 0x59401082148187 0xac04e81f70186 0x8648785c708ae 0xae08781030779) (w 0x21dc0f781410ce1 0x56204ec0f502ba 0x30e15187f70782 0x21dc44e818b02f5))) (q (q (w 0x52e1128284826f 0x56617682e3084d 0xb54228886909bd 0x1ccc27384ad082a) (w 0x5fe408802082d7 0xd8c1b083230fa9 0x6563e280208327 0x1fb425d80270525)) (q (w 0x14ec02d816a836b 0x17dc0b7869c8483 0x67a0b7c0270c0a 0x12a42d6419f8746) (w 0x9c621580208487 0xa1616583890836 0xa1e11c80190f55 0xb3402881ff030d)))) (q (q (q (w 0xbec10a81c7038a 0x8bc03381b10366 0x58c14a856701d6 0x16e439e85c90a02) (w 0x22401b8019022e 0x179c1438523011e 0x20140b281e30a5a 0xe2c40e85fc80a3)) (q (w 0x3ac11780210726 0x3f40b187ab00e2 0x17d414180370032 0x504421405180a2) (w 0x22c43cf81f310a6 0x30c301405180a2 0x59407a85e91072 0x180a061c031098a))) (q (q (w 0xc40bd84c50e1e 0x7cc0fb816302ba 0x45e2f4879f0a46 0x8f421082e511fd) (w 0x16e4358805100b2 0x7d40c281b300ce 0x5407585670a46 0x1b7c07d810302be)) (q (w 0x40e2e380fb822e 0xe4c081889b08ad 0x1a8442940fb81f6 0x40e097879f119e) (w 0x7cc42980150cd9 0x45e081812f0f3e 0x43c40980c30f95 0x40c08b87b301e2))))) (q (q (q (q (w 0x1442d480fb03ea 0x14649e8011025e 0x30e26280b30a45 0x9e2081c0a904a5) (w 0x241c389815703ce 0x1494101851f017a 0x40c41b82530206 0x139a081c4f708e2)) (q (w 0x17ba087c4df08a2 0x8c4422811788a2 0x2cc25e4157819e 0x12bc05784aa82bf) (w 0x30405984ca830f 0x34c0d940c1830e 0x1c742bc40d781ae 0x81c43041878afa))) (q (q (w 0x1dbc219891c83cf 0x1b44438834283ff 0x192c3a6420384d2 0x82101c2030d9a) (w 0x114c2d542798cbe 0xa4e16a8020850f 0x820c5c18b0041 0x1094010418d831a)) (q (w 0xa9e21180208543 0x8215bc4270041 0xe3c01042cd8852 0xb7620c839485ab) (w 0x82172c41f0041 0x106416d431f8842 0xb46168802085b7 0x82169c2d30041)))) (q (q (q (w 0x10bc010418f831e 0xdb635880208657 0x821c5c4190725 0x1244010438f8dd2) (w 0xe563b780208727 0x821d5c7690041 0x128c01043af8c3e 0xede25380208763)) (q (w 0x821ddc7970041 0x183401043dd8ee2 0xa96152802087c3 0x8217ec2fd0041) (w 0x14f401043e78a66 0xfb63e4802087d3 0x82201c7c70041 0x10643e544058dce))) (q (q (w 0x104e3b680208823 0x820d2c1a50041 0x1d240104415886e 0x107e43280208837) (w 0x82210c7050041 0x1214010442390da 0x109e42e8020884b 0x82214c7c10041)) (q (w 0x1b94010442b90fe 0x9fe13f8020885f 0x82219c8890041 0x188401044378bba) (w 0x119e3a0802088b3 0x82242c7610041 0x24740104489907a 0x124e20c890e8923)))))) (q (q (q (q (q (w 0x2402251c9250041 0x106440444a58832 0x12ae3808020894f 0x8204ac0950041) (w 0x69c01043f387e6 0x12e62b78020834f 0x821d4c3a90041 0x204c01044bb8dbe)) (q (w 0x47608e8020897b 0x125a038c0710041 0x10642e344978832 0x115e20c84568987) (w 0x82262c4190e65 0x1e3c01044cd8cae 0xb6620c82d889b3 0x8226fc90b0041))) (q (q (w 0x10641fe4145828a 0xf261e4802087fb 0x8209ec13d0041 0xacc0104397872e) (w 0x10663bd80208567 0x82192c3250041 0x4dc01041898312 0x5660ac8020826f)) (q (w 0x820c9c1930041 0x7fc01041038206 0x60e0c184088043 0x14220ffc44f0ad1) (w 0x2392271c4ed0152 0x138a272c4e30146 0xe0c47844e9803e 0x13941c1c373104e)))) (q (q (q (w 0x139627180a30aba 0x1574051838309c5 0x26c0ff81448707 0xcc00a801100de) (w 0x138c051807f003e 0x113c0a2407f89ca 0x441b9838709d7 0x28c03b806f002a)) (q (w 0x1fc01983830ad2 0x1b4c2af407789ca 0xa0411d83bd07de 0xdf42b385630536) (w 0x11c419883350652 0x594156837308de 0x157400f8015009e 0x139427180330706))) (q (q (w 0x1de0518077010a 0x28408581a10f41 0x209c1b38677009e 0x138c051855d08de) (w 0x1dc03e83730452 0x1fe198837280fb 0x1fa03ec55d00fa 0x138c2ae807d0046)) (q (w 0x1fe413838680fb 0x2840d080890415 0x11bc1b286770136 0x13a41b984e30146) (w 0x26a105c07700ea 0x54008806f09d6 0x138c2b480a30066 0x1d603b84e900ea))))) (q (q (q (q (w 0x1d4024882706e5 0x13a4051855d0416 0x784085804e80eb 0x15741b9846f104e) (w 0x14c0d184e900ee 0x1f405180750102 0x44144404f89c6 0xec1b9879b070e)) (q (w 0x28c2ae8041007e 0xee027800509c6 0x158201fc1a103c1 0x6413e83eb07e2) (w 0xa5c15c8149002e 0x138c2b480a3009a 0x22c3d640418ac6 0xca40d4819d056e))) (q (q (w 0x5041c387a103fe 0xc0498041008a 0x1e6c23880a30076 0x1574271804f000a) (w 0x14c03d807e8007 0x16c201dc0050f36 0x143cd80230086 0x284001809a8047)) (q (w 0x15743cd803b0046 0x13c00284e30146 0x1422001c35906e6 0xe00184cf015e) (w 0xbaa011c63f090d 0x219c2ab403b86be 0x1582020c4530a8a 0x8541f881f70e4a)))) (q (q (q (w 0x5cc2b484070006 0x10e23885630546 0x18fa022c26310cd 0x1042b4404d85aa) (w 0x101c01d80430aa6 0xcd4209805e8083 0x209c1168387061a 0xa4c16985530b5a)) (q (w 0x20b413185450596 0x114c0cd855710ce 0x10425980cb0076 0x15740ff84070ad2) (w 0x374090880e8077 0xa4c43484068083 0x12741e340438336 0x16fc22e85de809f))) (q (q (w 0xd7c416405f8eae 0x106c19c855480eb 0x11c42f186ed0b3e 0x11bc00e85e90156) (w 0x10842ef84750aba 0x24641248451083e 0x89c1ce805f091a 0xe841cf822b0746)) (q (w 0x1de07280e701c2 0x155444c802f0a31 0x106c23a80ab053e 0x1bb420f801d0b3e) (w 0x89c1ce89190492 0xe841cf822b0746 0x173407280e701c2 0x17a203bc5e300ee)))))))))) (q (q (q (q (w 0x17a03dc0ed035a 0x11442f6405f80ee 0x121a02fc05f0bbe 0x10842df85df1136) (w 0x1234124845308a2 0x3941d180e101ce 0x39c48c839d073e 0x246203bc0e501c2)) (q (w 0x1f607280e101ce 0x74055846d00f5 0x114421085df0aba 0x13340c2848d0492) (w 0x17c03b855500fa 0x3841d083a3073a 0x18d200ec0e501ce 0x11bc137405f8066))) (q (q (w 0x1ee313889e80ef 0x740a582611291 0x28c04d80bc80fb 0x2062d782f680ff) (w 0x1fa049c35f0c65 0xbea03fc011001a 0x1642d6822f0596 0x31c32440a18606)) (q (w 0xad40668386818f 0x11440b784c68197 0x3b448f40cd8336 0x17e42b084bf0bde) (w 0x396076883081c3 0x1ea073c0c500dd 0x7407382d10606 0x54c204892680f7)))) (w 0xa5c1f786a9004a 0x4c14783eb0156 0xb44135807d006e 0xfb)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098310),(1,12214255649),(3,15705260215),(5,1121499123834839191),(14,229),(16,74962071826278524663537778),(17,594282251809214597388112937128),(20,72544183262030423676551264),(21,127006882013353),(28,123157852938333),(29,123707273224246),(30,355825057190502431),(31,1116996623853338792),(32,8486344547104082747565),(33,986406528108871734),(34,8670960626971792859293),(35,2039994),(37,123159933567072),(38,8855495628299160641650),(39,122105972415622520628772936),(40,1116995523670302840),(42,544757696257672149703024877713),(46,436899197472727065),(47,123159195017249),(54,1917106),(56,102816619053134),(58,1013430326775996573),(59,123705259139102),(60,128657893105695),(61,950373330963275890),(62,39050737862768739018288889466316775538),(63,990873291546812449),(64,74961665921305919691046934),(65,564567458592767445992035500180),(73,1013430326574760093),(74,995415378846400626),(76,1085496717980688557),(78,69823841746828046554751146),(79,66196436693305054948753422),(80,14161600663),(82,85772108693537),(83,123155772473377),(85,1425454),(86,4169428079254035374094),(88,72846193333463555530498193),(90,118209782186017),(92,9150593984536695742522),(93,10470228001),(94,10470162465),(95,8486430115491096485970),(96,10201727009),(97,136349106503713),(98,1695927),(99,8117274542246364086417),(100,68008940267284170283630647),(101,8302025743848468324497),(102,594281949503751995968893345823),(103,15705161806),(107,3691274262),(109,14905419600110645796898),(112,594281949503751995968826236959),(114,3800421123141765816351),(115,14362992791),(124,1058470170803470504),(125,74961887160650264221007992),(126,1035941726299537583),(127,277330306866150144393750085666),(128,297137347494716231541116469282),(129,10469916705),(135,15704719384),(136,8301958157414907936913),(137,9150666051479267647654),(138,136355549880457),(139,128658296512614),(142,571994494476331470455060152434),(143,90068884532268669761585190),(146,71032878224385271357874344),(147,126456119107681),(149,1121499123901980838),(155,72846304054465343981478002),(156,1026919682966642856),(158,842273747243212914),(159,62126165319697),(161,15772434607),(162,8154429267762761384050),(171,1053968770467029063),(172,121510330515570),(175,1035907085977788447),(181,14429650968),(189,1085492866602901679),(190,1917083),(191,1058472919313989746),(193,2434168959531839468935591106019362),(195,72544035516887714597748794),(196,8338910223695779127410),(197,100617462112370),(198,102816485367922),(199,102816619585650),(201,616563963442912835274760495218),(202,1017933926738837618),(205,15704965174),(207,134702188298408),(209,7969808679346279465096),(210,1117016964818419826),(211,103366643867762),(214,66524144877606),(218,4868347825001033473641364408623135),(219,120409074057391),(221,1085495068377850032),(224,136351656124446),(230,4464575984431777832985),(243,8375673092609590755485),(244,1080966727188471920),(245,8744783628215493673102),(246,1080990919330308294),(248,74962256289207965280682014),(252,12483526717),(253,972895731106570441),(254,15089999657227509891106),(257,1026944424797200591),(258,2515266397298923014271456770277404),(272,14942313105852063088706),(286,1035946125889749142),(288,819738698756382743),(289,963801110274261023),(291,2150183034105780239313138958794822),(296,1523813),(297,1277980),(298,1080993118353334442),(300,131951059410974),(301,1010196854678518973768973959200),(302,69823878784447326914224270),(303,131957033328807),(306,120960977576123),(311,136349642858526),(312,124258908258418),(313,113813212414094),(315,129207784546474),(316,1062978720179241074),(319,1049459124130234482),(322,97863179329587),(323,13825171534),(325,563012078982660125),(329,120410953375858),(336,134155586650226),(338,9003029041347177382002),(339,134155586912370),(340,1026944424327389391),(341,1085496716705767622),(343,15033909344),(344,1116992773346951200),(345,8671010171516301705330),(349,1085492868750647441),(350,896264160105914399),(351,544997684231667760),(352,1026941125591105679),(353,1080981022584717456),(354,1080987069898670224),(355,123709890822174),(356,1080987070167130256),(358,1099002567986659442),(360,118211795902578),(361,120410819158130),(362,129208120270962),(364,986405979695562867),(365,119860996235379),(366,15705333875),(368,7859263322892843270280),(370,134705409581170),(372,12214558774),(373,14631223350),(375,14832607381),(376,73752592536779443454320793),(377,12483428368),(378,842269347316768798),(382,69520134538887693346340978),(383,1035883994690215951),(384,8043600154838469697559),(389,8412710711340798935190),(395,1116976276444995614),(396,123314123386405014953541657),(397,544988886527975456),(398,127005875372078),(399,124808731189362),(401,1121521666105204940),(402,968391028141899890),(403,8412728729038447386839),(405,136905641074802),(406,1026940026482163865),(408,1026944424662892697),(411,1116994972370288697),(413,252231818252902425),(416,1085494518957351078),(420,1116994974383554617),(423,1117024661197946937),(424,123159933321309),(425,1008919572671488015),(426,4464575984433388314649),(436,1058448728513773600),(437,1035947773276839975),(438,986406529451376754),(439,136354475212833),(442,15033909281),(453,15436898419),(454,194621209395299),(455,1017933926604423282),(456,15705358563),(457,1117016966630621298),(458,74962071826278524797993074),(459,8338910223695510675570),(467,119856431841313),(468,4464625533376749035558),(469,8892389116448459006066),(471,1058473471284658290),(472,124259646742642),(473,1035927976699158551),(475,124259109585010),(477,1121520566459342962),(479,1040455772025577647),(482,8670983144970466771151),(483,108807788399861599707005000),(484,1058466323385000050),(485,8892398125847945208020),(489,1080987069696835665),(490,8264825960891226480728),(491,9150634525731381903510),(492,1117024664621220008),(494,1062978720179503218),(496,986407080079966322),(498,1058466323519676623),(499,614090803705735665615608791154),(500,8080646800015688802418),(502,8338914727845095194738),(505,990912328974811250),(506,596756014607177867081553363110),(509,131957302050988),(510,102266796138550),(511,131957301805228),(513,1017933926738862194),(514,8855495628300301713522),(515,12483739702),(518,1058466322915647630),(519,132505849684113),(520,842273197621723251),(522,1117016964482875506),(524,1058466321506164850),(525,71032952232058840738758770),(526,131951059927073),(527,1099002568590942322),(528,1099002566443196530),(529,846779546565165170),(530,842274297670320242),(531,74962034734607802572284018),(532,1017928976990388338),(533,120410953048178),(535,986407080079573106),(536,1040455772025569327),(537,986406529921523826),(538,15033630753),(539,8412701704137785655410),(541,1085496717980950733),(545,13825949774),(548,136349643374625),(555,1917043),(556,1017916332539568242),(560,129206509420719),(563,1121520564311597170),(571,11031603344631304355874),(572,15089887040847405711394),(573,14499591230488700059682),(574,977328953398583327),(575,8671005645374336917646),(576,71031845229236790691594394),(577,113811198918822),(578,1058472919582457970),(579,8560329705972183711912),(580,9150602974692983881842),(581,102266997989527),(582,98967590600828),(583,1058448728514674830),(584,1099007517198532722),(585,1523827),(586,1058472920455176367),(587,842273197286178931),(591,8707642418994327519264),(592,463901001410535466),(593,4766935778193287563827619626025074),(594,1753203),(595,12483190814),(596,391843957598208031),(597,986406527706718322),(598,14630977560),(600,534854176828936409132123234440),(603,113259361976353),(604,68915708536074926610923634),(605,842273747041992818),(606,1058473471284396146),(609,1785971),(610,10201489432),(616,102265050759200),(619,963870386016215063),(620,1121520566325100658),(623,1058466873409724530),(635,15033663521),(638,15101190289),(643,1013423729169260689),(645,96768432914478),(664,136355885252797),(667,9150688574425945243852),(669,117659959230487),(672,614085967227473207596107087904),(673,1085496717980852429),(677,132506923163803),(696,463918595878543382),(701,15704998013),(720,8486430115490425069607),(726,1753174),(727,1117015867252736089),(733,1121523315976298665),(737,1917146),(738,8597218666330316988586),(743,15436873824),(765,6973675500414187045006),(777,508960089509019718),(778,125359158403281),(779,113813011112078),(782,463924642386993199),(785,1058466873409683663),(786,62129655578671),(789,62126165450784),(794,15033565217),(795,62125561430054),(798,544997684231733304),(799,1080993118353318063),(800,68723436617760),(801,9150666051479267631279),(803,1786042),(805,8412728729038447321295),(806,1040449725382910154),(807,9150593984536427307062),(808,1117015865104793657),(809,120960977592474),(814,1062978718233223343),(816,13960339654),(818,68725987016733),(820,1026942225773822109),(821,103366643802266),(823,131957301846188),(824,8375664084311025746090),(825,68723235094557),(827,136351858475181),(829,103366643761203),(831,55616786528941771532173456),(832,8265127745504016564378),(833,11878760480),(834,12684034080),(836,136351656902713),(837,1080993118353596618),(838,1085492868750647503),(839,15772434587),(840,1058466322848465038),(841,15772434575),(842,66524144861216),(843,1058448728581857422),(844,8670987639217533354032),(846,463901001410535438),(847,252231819058208793),(848,842269349196808334),(849,96218677321870),(851,1080957378722119729),(852,131951059410991),(853,134698295427128),(854,972895730905194646),(855,1013428127551529110),(858,1040449725315760270),(859,1058469622188712090),(860,13960339611),(862,1058469622188753101),(863,74962256289192566078259256),(864,6899883986426605600782),(865,968388282987135177),(866,118211594494102),(867,1026944424662982860),(868,120410617782426),(869,1026919682966675601),(870,1026944424931451080),(871,14765744338),(875,544983389170819097),(876,508960090381475872),(881,119311374598343),(885,1058466322915647686),(887,436899747228549145),(888,121502545149984),(889,119859250470945),(892,127007620407462),(893,508960089509019662),(894,62871485144761566481203340),(897,544988887064920134),(899,508966138500882511),(900,436892599530545169),(902,103366643802269),(905,1523742),(906,122408351372412926619615298),(910,544997684231815238),(911,1040450275608486038),(913,114905475416096),(914,129205234262173),(915,4169428084752130891850),(916,1040450275608510671),(917,8560329705974331457736),(922,8486331036855090659496),(923,3800425643785433899033),(924,914292853273387078),(929,129207784669403),(931,1067482319471370445),(933,8264961083723387207711),(936,120410617757883),(937,85770228736031),(938,8670996655768945770638),(940,30239791251481),(943,1058448728716075162),(946,130307833176253),(947,1121523315976626377),(949,62126433763345),(953,972895730301067417),(955,120960977551517),(956,129207382007965),(961,129207784521915),(962,1121521666105114777),(964,127008761258150),(965,508960090113040416),(970,1026924631440031901),(972,62126433886240),(973,1026944424931295389),(974,1085494515534741673),(975,102816485294234),(978,132503365746742),(979,132502896590993),(980,1058449279075868826),(981,113813011087535),(983,508936997617000473),(984,68916852234211894783967389),(985,1040428282691272873),(986,544988887400505376),(987,62129386938385),(988,103915862720668),(989,103915862761628),(990,120960977297562),(991,8412701699742960402574),(993,1035927981598662798),(998,1040455772025569454),(1001,109408319979558),(1003,124801482539046),(1004,391858252256043039),(1005,128100688822320),(1006,43525941701110665952231454),(1008,8855495625550381531290),(1009,1040450275608436886),(1010,62125561430030),(1011,15436824678),(1013,12683968544),(1014,8486511180284925698087),(1016,126458401571015),(1017,79170139185167),(1021,1008892086827352125),(1022,1085496717980573866),(1023,14630756382),(1026,96768768688283),(1027,846779546095444138),(1035,101716571013289),(1036,121510666354899),(1037,544983387358937119),(1039,1080963976328511545),(1041,544997684231815206),(1043,1026944424327389329),(1045,544997684567400495),(1047,8523233530552564129959),(1048,391843957598109727),(1049,6863017556719449718934),(1051,1785886),(1053,614090803558139179633424580776),(1055,129208119345182),(1056,109412682432649),(1059,11812593819),(1060,9150666051479267508390),(1062,1117019159747502185),(1063,129208053096635),(1066,1058472370632253582),(1067,8634098664021563957402),(1071,8412728729038313152669),(1072,124806650757288),(1073,2914851302415557459999),(1076,129207314825403),(1083,1040432681274720431),(1085,15503171614),(1091,15704998003),(1093,1035941176475836487),(1094,15705309280),(1095,15034171488),(1096,508960090381090833),(1097,355810761995763743),(1098,126454038577185),(1100,463918595744325646),(1101,129207784661167),(1104,1058471271926030543),(1105,914292853273387022),(1106,4169319977467668332575),(1109,66524480462880),(1111,5839020054),(1113,1917114),(1114,1080949679992471584),(1115,3800470679781707800623),(1116,1121523314097250473),(1120,842269349196734606),(1121,544997681010171936),(1123,1116992772810154000),(1124,129758144454826),(1125,131949717233711),(1126,1116992767172804638),(1127,1058448728514699406),(1130,53330072436767),(1133,16107651184),(1134,30239925461017),(1135,1080896899072131102),(1138,7674566196924947480712),(1140,16108044400),(1141,15705260156),(1142,16107913328),(1145,1040455771018895529),(1148,4464575989931483717654),(1149,136355146842232),(1150,15704997918),(1153,128655344189494),(1154,74962256293718160435437736),(1155,1916958),(1156,927843781712404495),(1160,14630912016),(1165,30789479948305),(1169,16643981427),(1171,8855473083357954695207),(1173,1080993116742566029),(1176,1080977166776803358),(1177,123159127375905),(1178,65289816399338940839149704),(1179,355810761995796511),(1180,16644784248),(1181,16643981371),(1182,16644915320),(1185,126458200187035),(1186,15705268379),(1188,8892357580805170086086),(1190,128657893703713),(1192,123157785034785),(1196,123159932780577),(1197,8322293793),(1200,126453501706273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563551,get4 s2563551 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563551 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48624a82d50f99 0x1f20a4c5370541 0x39c181812100f6 0x9ac14a407b818a) (w 0x130c073830300f6 0x3dc06e866e80f7 0xb041c583eb0df2 0x99c45084610026)) (q (w 0x252400e86eb0d22 0x1ec14982cf04ce 0x740738303018a 0x39c22b829280f7) (w 0x1ee03d85c300f6 0x1a2203ec33f1031 0x1ec0fd40e788da 0x48603d830481ef))) (q (q (w 0x2520a5c00f1255 0x74116416f85b6 0x67600e832c82e7 0x1b1a0d0c01d0551) (w 0x7419841e1803a 0x7fe00e839483f7 0xc8a074c01d01d1 0x7430a420b803a)) (q (w 0x8ae00e8668844f 0xf9a116c01d0f09 0x743df4249803a 0x9f600e882684c3) (w 0x1a32144c01d0c95 0x74185428f803a 0xa8e00e84368537 0x2522154c01d0945)))) (q (q (q (w 0x7405842ad803a 0xade00e84b88163 0x217a15cc01d0d99 0x743cd42c1803a) (w 0xaee00e82ba85ef 0x1e52185c01d0f61 0x7409c4323803a 0x20e00e80828273)) (q (w 0xfd2196c01d1141 0x740f54331803a 0x5ee00e817a83d7 0x1d5212ec01d04b9) (w 0x741594335803a 0x64e00e81928567 0x4da010c01d0041 0x741014137803a))) (q (q (w 0xce600e86ca8407 0x18d200ec01d064d 0x19c457432785ea 0x1ca403d871e867f) (w 0xd66228859680f7 0x15aa1b3c20b00f5 0x165c0e583690c82 0xd642c7846d0b2a)) (q (w 0xdce238858b016e 0x137a1c1c3e50559 0x10ec20f817305da 0xf2176c2d50756) (w 0xe0a1cac21b0432 0xe0e133807b0472 0x16141c187d90b0d 0x163c10e8219072a))))) (q (q (q (q (w 0xe0e1b9853506b2 0x7842cb83d50b15 0x1ec155830d033a 0x163c19f85870472) (w 0xcfe1c1858906b2 0x14d419f83950b09 0x165a19fc50d06e6 0x165a1b9c58908a6)) (q (w 0x11542b54383889e 0x16241498869072b 0x1b3a1cec59708a6 0xe7e14983930762) (w 0xe741c884530b12 0x161a1cec59708da 0x165c227839d0e06 0x11b423885950b16))) (q (q (w 0x87619f821d0432 0x187219fc3c10d55 0xe762c6821f0432 0x162a1d0c67b0359) (w 0x143405b83a388de 0x46449b85848757 0x13c21d8c7e1066a 0x5b41d8808d0516)) (q (w 0xb542cb821d0b22 0xb5428683ab0d26 0xe0c29a83590b1e 0xe742cb84530b12) (w 0x86438e428b8a6a 0xe7610e8591043e 0x164407587db0979 0x9e41f783a1043a)))) (q (q (q (w 0x8742c8816d0232 0x14d42c7839d0b1a 0x1cc26943a183ee 0x2840c28085035e) (w 0x10b418684910542 0x28c16a843d0882 0x12f408983c1022a 0xe840a780eb02fe)) (q (w 0x72c10e859102da 0x16541ce858d05aa 0x5b4108858f0a6a 0x16540e5821d0b22) (w 0x16540e582170a6a 0x8742c8816d0516 0x1ce1c1853506b2 0x2862b584550b2d))) (q (q (w 0x3f4050407380e6 0x165208ac0730356 0x86438e86130746 0x4542c2821f0436) (w 0x45610e85910b1a 0x1cc10e804d0141 0x2861ac858e80e7 0x1ce08a838300e6)) (q (w 0x45616a804d07d9 0x15442cb84190729 0x1c8a039c0a100e6 0x1cc1b940a1869a) (w 0x89c32640738706 0x50c3e6414f80f6 0x8940ff41ab85aa 0x67c3fe846f0492)))))) (q (q (q (q (q (w 0x42416a82a704e2 0x9220cfc17f075e 0xe5c074846f0ffa 0x42416a822505a2) (w 0x6ac0cf817f075e 0xf3c0dc81488423 0xb5c0b983cb0612 0x9dc159819f0422)) (q (w 0xebc0bf82d504f2 0x88c20241498356 0x119c1db83cb07b2 0x6c1ee80f90316) (w 0xebc08482d50292 0x7fa084c1ab02fe 0x5cc11b82d708de 0x52608482d504ee))) (q (q (w 0x3741ec826b0835 0xb44238817f87fe 0x89413b848504f2 0x67e23782d50292) (w 0xf640dc80230851 0x5fc06e83071092 0x121413c847107fe 0xedc11282770566)) (q (w 0x67c23782d50292 0x8c00d83dc8047 0x52623884048037 0x8c00d83e30452) (w 0x37c0c5848682ff 0x20bc07c418b85aa 0x3e616a84bd0316 0xf6408980df1065)))) (q (q (q (w 0x3e616a80f904be 0x105424480df1075 0xc0c0a1813301f2 0xfdc23781ff0476) (w 0xf8c08482d502e6 0x3e60bf80230036 0x6c1f182230291 0x1d1c0b940238046)) (q (w 0x6c01180f905aa 0xdc4367401b82fe 0x3e60f382b68047 0x125a084c35f070d) (w 0x23c2614113811e 0x2c49141498926 0x131409981d303ea 0x124c0a4845700d2))) (q (q (w 0x1ee40a388c88017 0x4cc0f981bd0986 0x52422b81c30016 0x3cc427417f8926) (w 0x6fc099817f0616 0x115c26181c30016 0x1a14392400b8926 0x2e005849308ae)) (q (w 0x7d4249848108ad 0x130c005813304da 0x2e0a4849308ae 0xb3c0bfc27d070d) (w 0x1764194807506be 0x2cc05b84e7098e 0x2c05180b5015e 0x149422784930986))))) (q (q (q (q (w 0x130c2498113089e 0x2e22b84930266 0x3a205ac2ff0b41 0x4bc46786a10f3e) (w 0x49606e81248227 0x1fea088c0550221 0x4be0fb85d90e1a 0x62e28f80ad095d)) (q (w 0x14920cfc3510db1 0xcfc15041ab815e 0x3ac03682d5097a 0x6f60d781b1030a) (w 0x6fe2e189450545 0x74e0b982b30fc5 0xacc0e982d1060d 0x10ac099864683a7))) (q (q (w 0x74e16a81d304ee 0x3fa0f3c1270b01 0x643f040ff8332 0x666099848505aa) (w 0x2108c2bd0dd5 0x1cc110400180e6 0x86e03987148433 0x96a10ec0730631)) (q (w 0x22425d407380e6 0x88634281a6843f 0x6ba113c08f0545 0xce42554229830a) (w 0x8bc01e80ab0f3e 0x1c240ce84c1060a 0x12ec2d2851f00d6 0x1b24215825704d2)))) (q (q (q (w 0x174c04782270696 0x17ec33542278526 0x10ac00a80ab036e 0xfa411785a5007a) (w 0x95c00e82b9060a 0x89c03a834b068a 0x23b428f808f0526 0x92605b851e844f)) (q (w 0x5bc40c425b8ba6 0x97e18a873682df 0x198213bc26904c1 0x1ad43e14235846a) (w 0x984062803704d2 0x1342145c03704d2 0x594045808f09ee 0x1a2410942a1908e))) (q (q (w 0xd0c0fc80bd05c2 0xae40d083850012 0x1a8c150850708de 0x9a401b82910c2e) (w 0x1bc047808b002e 0xdc130828b018a 0x1f640cd426184d2 0x156444884b28517)) (q (w 0x6d428a42a18ac6 0x17c13b41b58156 0x28c49a80a4857b 0x29408482bc814b) (w 0x8fc3f882250496 0x1bc0518033051a 0xaf40498277018a 0x24e13b8033017a))))))) (q (q (q (q (q (q (w 0xd1c15c82890469 0x9dc049805f04d2 0x24c10182bc8127 0x29606680e08127) (w 0x1aa412589350561 0x11bc1be83810cc2 0x2ac062806f08e2 0xd7c049803304c2)) (q (w 0x194c1ad82890572 0xae414486c304ee 0x115a066c2690ca6 0xd1c0a7838b065a) (w 0x12ba070c26906da 0x15020a7c51f1122 0xab4117846d0fb2 0x24c13b8033014a))) (q (q (w 0xb2c07085ad019a 0xd2c1a382e3069a 0x98405580c504d2 0xa82052c0cd111a) (w 0x15641bb864f08da 0x29408e822f0fb2 0x24c13b803304c2 0xb6406285ad019a)) (q (w 0xd1c1a682cb01c2 0x29648382690696 0x53c07687d30559 0x2ac28485150a36) (w 0x11b43da8566823b 0x4742d6828f0422 0x4c242832d0712 0xd1c1a682e3014a)))) (q (q (q (w 0x38416c834b0596 0x9dc0198093019a 0x53e13480c504c2 0x53c15087230421) (w 0xcb41c4811d0b5a 0xb8c0528013090a 0xd2c1658347069a 0x24c06680e105b2)) (q (w 0x31413082770066 0xa3c108414f84d2 0x4740a78559036a 0x29419684850712) (w 0xb64165834d05c6 0x3842d6834b068e 0xcc0098093019a 0x984062826904ee))) (q (q (w 0x2843f681b28067 0x38c337840f014e 0xa6c0c2819100b2 0xfcc14983c502b2) (w 0xe2c0f5827b0086 0xcb41f5840d10aa 0x98405580c504d2 0x23c008808b002e)) (q (w 0xfb44a140938066 0xcc04780c5110e 0x124a049c0930722 0x40a050c033011e) (w 0x22e05080330116 0x286019808f094d 0x5c050848511f9 0x9a40198093011e))))) (q (q (q (q (w 0x5c24288b28143 0xcc1348093011e 0x2940478886814b 0x116c2b940a78066) (w 0x188c1e2834d06f2 0x8bc04787d90596 0x22c1488297052a 0x1ad42d680a50142)) (q (w 0x29c00b83eb03d6 0x24c019801104d2 0xcc04780a507fa 0xa4c1a24017818a) (w 0x160c0e182208067 0x6424288ea8117 0x12ec3058127011e 0x554465811908da))) (q (q (w 0x22c21280eb02a6 0x22e2c18071005e 0x176423886c10c09 0x1c4017818f0116) (w 0x11bc213408b8b06 0x4cc1048207091a 0x69a049c21f034e 0x7540ec848d0276)) (q (w 0x139c2ec821f0126 0x24e05780b70206 0x22e0f1808b0155 0x8540b2869700d9) (w 0x4b40fb84bb0022 0x1494045818f034e 0x22c04985248117 0x24e0b281528117)))) (q (q (q (w 0x21a050c2d50851 0x6ca043c1df045a 0xa7c04f40a580ce 0x1bc042409f805e) (w 0x59406d831c814f 0x36e07681b0819b 0x6fa070c0eb0365 0x42c09c40e383a6)) (q (w 0x12a085c16102c6 0x256c2ec404b8de6 0x4e63a98524823b 0x1aba09dc2d10609) (w 0xd405540f781ee 0x15602a809a806b 0x137a0a7c7a70155 0x40c32388b306be))) (q (q (w 0x117c1e4894c82b3 0x40c0ac89510096 0x54472404b8926 0xdb411580050866) (w 0x10d4051808d0066 0x566025863509ee 0x5644ac84530239 0x2534228811c82b3)) (q (w 0x5660058158823b 0x7c19082c100a9 0x26c173827c80ab 0x3dc0b74161870e) (w 0x58417b835f06ca 0xe1c029827c82c3 0x4c24b40c7818e 0x1407b8049012a)))))) (q (q (q (q (q (w 0x1a4063837f05ee 0x7c0b08075060e 0xca402580a30112 0xafc4b0400582b2) (w 0x26c00786a70186 0x30420e805300fe 0xe1c14b82b50342 0x3e23780a305ee)) (q (w 0x94c06580a9058d 0x3dc00780bb017a 0x302007c15900f6 0xdf40f080bb0222) (w 0x28c00783290642 0xad405e400f82b2 0x12c00780890d72 0x14263400f82b2))) (q (q (w 0x14940d580b302d6 0x11c400740138272 0x1ef424b400f82b2 0x2cc0e0404985b6) (w 0x114c1d34053918e 0xc14024803300ff 0x4c02582450ee6 0xb0c1bf80c10652)) (q (w 0x126007815908e2 0x1240b9826500fd 0xdfc00784710586 0x224009804b02b2) (w 0x2c04a40498096 0xca40248109070e 0x56400780a30182 0x2bc03a8836801f)))) (q (q (q (w 0x15400f816b02c2 0x28c044800f000a 0x40a002c1590096 0x160098005089e) (w 0x2aa007c1770155 0x22e405540138d42 0x6cc0c28284803f 0x2aa024c0ed116e)) (q (w 0x44c055404b86d2 0x3e410482b680ab 0x13602680aa80eb 0x10203fc2d309b1) (w 0x34c0aa404182ee 0x5d4092409581aa 0x2ce068867e8137 0x126205dc067080d))) (q (q (w 0x166a000c38d0002 0x83c41840bd850e 0x74c24581a48187 0xefc3c4823b05aa) (w 0x31e16a80f5026e 0x190a065c4710bb1 0xd5c1bc40f785aa 0x87403940f98532)) (q (w 0x3e40e7847900e7 0x118c10d804e8223 0x15d41d2831b0f6a 0x2e42c184010b02) (w 0x124c32382ed0b5a 0x228c34c404f8ae6 0x44e14f890902da 0x3dc08a80b906f5))))) (q (q (q (q (w 0x15f414f81130156 0xb543238573009e 0xb7c3da404f8926 0xa7414c8219078e) (w 0x33423d849b06f6 0x5a418983a503a2 0x3fc10940cd82ce 0xdec14e843f0882)) (q (w 0x218c2978167019a 0x2ac189825108aa 0x13c1d2893b018e 0x191c17685ad0802) (w 0x72c0de40c78926 0x2ec49d8407019b 0x191c17685ad018e 0xabc239804f0926))) (q (q (w 0x12f4347827e809f 0xb540e981950372 0x5c0278442818f 0x3de238804f8c8e) (w 0xd6c345807d03fd 0x3dc3a1807d85aa 0xb54323804f018e 0xb4c05040c78926)) (q (w 0x32423e83868143 0x12d413e88ab03f2 0x15f42a78349027e 0x22ac20340c98b02) (w 0xea07bc93b03f2 0x32449d80f7019a 0x11c40ff82cb00fa 0xfb42d680bb0142)))) (q (q (q (w 0x191c24980c705aa 0x1f61ba804f809e 0x2a4129835f0ef1 0x13e03e8647009e) (w 0x1f61cc839b0e0d 0xfca027c04f1165 0x18dc29440a18de2 0x95c01e40a981a6)) (q (w 0x2ee09380ca807b 0x31e03385710b51 0x32610981e5035d 0xc40a586fd07c1) (w 0xe041bf806904da 0xa4c26f823d003a 0x32e1c4889a803b 0x742d682310e3a))) (q (q (w 0x31422187b705e6 0x229405584731166 0x110c05d8605109a 0x3142c185f70c16) (w 0x763238493009e 0x2ee36c834d09bd 0xfb40c281cb0485 0xe4447d806d1206)) (q (w 0x176413180a0819b 0x10bc1868329033a 0x19c02d85ad09ce 0x15a40e580c900b2) (w 0x7406685830c16 0x76249804f0c8e 0x28623880cb030d 0x1a40fc83370425)))))))) (q (q (q (q (q (q (q (w 0x137c35e829b06be 0x15ec14981e7055e 0x13c249801d0c8e 0x160409382ae80d3) (w 0x1e64234882a8193 0x284055847111b6 0x222c064857b0af2 0x160406280690b5a)) (q (w 0x1154323801d009e 0x11944554069803a 0x2862c080b9087e 0xd2410983c903f1) (w 0x1a424983ed0722 0x1afa05cc04f0c8e 0x284109846508e2 0x742a783490172))) (q (q (w 0x7422a804f00d2 0x6743568172803b 0xa4c36282a880d3 0x7405b85ce8143) (w 0x1de4459404f809e 0x13c249810306be 0x85a00ec01d0c8e 0x2aa027c1c702e2)) (q (w 0x226c05540b98956 0x606c8000818b 0x8cc0ce812100d1 0x1f4123406982e6) (w 0xc3c14f86d90462 0x50c055407d8622 0x32e07780aa8193 0x2aa066c1310155)))) (q (q (q (w 0x4b405540d982ba 0x3d607a80aa81df 0x2aa07bc15b0155 0xc40554037806e) (w 0x3c607880aa8063 0x2aa07fc1790155 0x48c055411382ea 0x48635180aa822b)) (q (w 0x2aa091c14d05f9 0x104405541258cba 0x4c63d980aa825b 0x2aa09bc8070155) (w 0x205c0554139900a 0x50e24780aa827f 0x2aa0a5c14d0e69 0x2304055414d8ce2))) (q (q (w 0x56e48280aa82b3 0x2aa0aec7ab0155 0x2c405541618a96 0x58e38680aa8163) (w 0x2aa0b5c5bb0155 0x1ea4055416f8b8a 0x5d642380aa82e3 0x2aa0bbc75f0155)) (q (w 0x1e74055417983d2 0x6460db80aa830f 0x2aa0cac8770155 0xbd405541a18662) (w 0x6ae24180aa834b 0x2aa0bdc17b0155 0x18fc05540fd81fa 0x27604e80aa835f))))) (q (q (q (q (w 0x2aa07dc0fb0155 0x104055405180a2 0x6d633580aa8083 0x2aa0dbc3270155) (w 0x11fc055407580ea 0x4be09780aa8373 0x2aa085c10b0155 0x142d6409b8136)) (q (w 0x7600e87128157 0x72034c32500d1 0x8bc218401d808e 0x414074404785f2) (w 0x41604281a30cee 0xd9a0d1c3ef0305 0x1ea0dfc23904e6 0xb4c178407b865e))) (q (q (w 0x97419583610666 0x9bc18b863c839f 0x11bc2e941d18a46 0x3e403941df8492) (w 0x3e60f1801c80e7 0x12a07ec0fd0039 0x720f0c01d069e 0x79622b81e3909e)) (q (w 0x72096c12d0039 0x4a400e418d831a 0x4ce099801c8253 0x72047c08f0039) (w 0x22400e408d811a 0x79e0f7801c8113 0x720f4c1f30039 0x63c00e41eb83ea)))) (q (q (q (w 0x3be077801c831f 0x720f7c2090039 0x49400e41238246 0x7ce3a8801c824b) (w 0x7209bc1370039 0x4c00e41438286 0x7d6434801c8027 0x720fcc4210039)) (q (w 0x109400e41ff8846 0x47e07c811e8407 0x72103c4590039 0x3e4102414d829a) (w 0x5660ac801c81f3 0x720b1c1630039 0x1e0c00e41a7834e 0x82625d801c840b))) (q (q (w 0x720b8c1710039 0xc8c00e417782ee 0x5e60bc801c841f 0x72025c04b0039) (w 0x64400e407180e2 0x4ae095801c8323 0x720d0c1a10039 0x26400e40398072)) (q (w 0x846360801c8133 0x720d2c1a50039 0x106400e413d827a 0x6be0d7801c8433) (w 0x720c4c1890039 0x3ec00e409d813a 0x86e3cf801c81f7 0x72028c0510039)))))) (q (q (q (q (q (w 0x6d400e40418082 0x116022801c836b 0x720dbc1b70039 0x1d400e404d809a) (w 0x87610f801c80eb 0x720dcc1b90039 0x4bc00e405580aa 0x6660cc801c825f)) (q (w 0x72045c08b0039 0xd343bb401d844e 0x484074421f84ae 0x21a009c0130243) (w 0x25c1f080e90496 0x8c105817303de 0xcc364806b05de 0x23c14981e90546))) (q (q (w 0xe44201839f00fe 0x8e07781e503c6 0xb2c1a687390685 0x55c14f87d906f2) (w 0x23a444680cf120e 0x5c01185ad0336 0x78c08e402383c6 0x63c03640238046)) (q (w 0x78c011808788ae 0x76c065812a8047 0x148c06385f48197 0x16b405f864f0626) (w 0x93408284da818f 0x105c04b86d7018e 0x1d940b98371119a 0xd1c16582d30376)))) (q (q (q (w 0x542d6806f03e6 0x3ec0fb80fd0172 0x4dc285816f020e 0x5ec07480d90272) (w 0x78c0f28191031a 0x106011804101de 0x10d427b80b10c69 0x8a020c0230082)) (q (w 0x312011c04108da 0x23c06682090716 0x12a011c023010e 0x440dc40418396) (w 0x1dac01889108097 0x7402a817103ee 0x25e01184c30096 0x1f62cd807d0f15))) (q (q (w 0x16ac36c833d0e4d 0x23b43f3807d08a6 0x3f401180970b5a 0x1f601185c307b6) (w 0x223c03e81b7016e 0x104305407d8046 0x1042e440978ad2 0x8c04b84530aae)) (q (w 0x18d2020c07d08da 0x1f40668041029e 0x322020c0230b86 0x584239407d8716) (w 0x104066807d0412 0x1e0208023000e 0x130a04bc03502b1 0x75c09540b18046))))) (q (q (q (q (w 0x32c08a80f701d2 0x33410e819e818b 0x170c236817900e2 0x10400380b10046) (w 0x16f4229808a818f 0x1040588023018e 0x6240448074818f 0x2c4063800509ee)) (q (w 0x8c02080070196 0xd6c1698344800f 0xe4c0fa83908047 0x10600380230526) (w 0xa2a009c21b0025 0x16b4165890702ae 0x4b40f180170082 0x8c0da8531054e))) (q (q (w 0x4b40f18391000e 0x33403ac5c30083 0x3ac41187e68163 0x7841c480fb01b2) (w 0x31e0588041035e 0x31c3dd88ab0075 0x7dc0f580fb000e 0x1042e180b103d2)) (q (w 0x362020c00708e2 0x3a2058c10d020e 0x10204dc09b01fe 0x12c02040c7811e) (w 0x10406385c28083 0x12dc05689108083 0x6cc07580d90136 0xc05587e711da)))) (q (q (q (w 0x62a025c185019a 0x19c1d9850f034a 0x3f401284710096 0x1c02a81770436) (w 0x33402080030156 0x224081404b83c6 0x12c03e80410137 0x1d203ec4570097)) (q (w 0x2342e140758096 0x12c03e80750206 0x1e003846f0082 0x154104838b0d25) (w 0x5d2020c0cd000e 0x7fc08181f70d06 0x1c347838b0112 0x1a020c041019a))) (q (q (w 0x7aa003c041010e 0x1a7c087404181de 0x20c34489070336 0xd7402b806f0702) (w 0x11cc011836d068e 0x63402681850b86 0x540f786770082 0x3bc0f480070026)) (q (w 0x1a5401d404b825a 0x4c40b284730f72 0x1040c6804b01d2 0x4b4009805103d2) (w 0x29a025c00701de 0x3fc01580c10dc6 0x4c409f80b10356 0x40c0f780e901e2))))))) (q (q (q (q (q (q (w 0x7a402580a3000a 0x104077812d031a 0x14ec040402b800e 0x1bc16582ef0166) (w 0x2e41a583470b5a 0x11742ab403f807e 0x5401f88ab0ac2 0x7bc13c8103029e)) (q (w 0x3a40bd8051028e 0x7a410d801303ee 0x4b423880ef030e 0x23c015c0070056) (w 0x4e4015403f8986 0x5f4015404181de 0x12e003803f009a 0x3a40c687eb03cd))) (q (q (w 0x61c0208165001e 0x3bc01f80070096 0xae015803f0136 0xfe0ad88f30639) (w 0x11cc1ff86b70985 0x7a40a08015024a 0xb740a180cd01b2 0x1c01580f5007e)) (q (w 0x3d416e81430022 0x106003802b007e 0x1040c780ef0139 0xfe003802b007e) (w 0x3c0ca814d0681 0x3d407780d90342 0x3e003802b007e 0x158c2ac86d90aa5)))) (q (q (q (w 0x14543ee851c8057 0xfe28f852504b2 0x482020c1490259 0xa0201ac097006a) (w 0x1134371820b028a 0x7c1e8813f05ca 0x7bc10783fb02d6 0xb14006801503d2)) (q (w 0x7ac01b846f0062 0x1d9a00fc0070026 0x4ec1828173063e 0x5ca025c20b000e) (w 0x12c1da82370776 0x12e00381450502 0x112c042853b0365 0x8ec395800903da))) (q (q (w 0x1a041a682230056 0x170c0c28857068e 0x364075804b00de 0x8343dd80dd028e) (w 0x34162801f01a2 0x11bc01b8031002a 0x7a40f5804d001e 0x10400380ef0026)) (q (w 0x3600881208013 0x6fa009c1ef02c5 0x4bc3a540118022 0x111422384b106f2) (w 0xb241da8841054a 0xe401f815d052e 0x6ac04780190d72 0x37400980d10022))))) (q (q (q (q (w 0x3c2378035001a 0x240038041009a 0xde4014401181de 0x44c1e9808f0072) (w 0x3c237800d0272 0x3bc0048007009a 0x22d2004c0410022 0x1e40db400d8816)) (q (w 0x134007846f0012 0x86a004c0070082 0x1340be800901de 0x3c23680070082) (w 0x85c23784348013 0x3640b281dd0386 0x4ac0eb810b018a 0x1c00480f5001e))) (q (q (w 0x54425080b4800f 0x47a004c16d0c6e 0xbea007c13508ee 0x3c3cc40118092) (w 0x3e0b6804f0c6e 0x3540544013838a 0x2e00584a4802b 0x5a408881fd0425)) (q (w 0x178200cc07302ce 0x7e1cc839b0c4a 0x42014c26b0409 0x1ac0e940118462) (w 0x1c16a80468057 0x1a018c5ad0016 0xd542f840358c56 0x84430184e10b6a)))) (q (q (q (w 0x2c038818f005e 0x6410b4037800e 0x13842f085290c0a 0xe631585d30b4a) (w 0x4d40cb81a304f1 0x54410a80d30232 0xe94005802f1126 0x154a01fc00702da)) (q (w 0x207a020c4d50392 0x1c01c8041007e 0x11b421a800b107e 0x16bc01840398872) (w 0x2c015853b0072 0x180c0de85628073 0x2c003821702da 0xe3c159817e807f))) (q (q (w 0x304046835f008a 0x6c16a80a30206 0x11c401f40478016 0xe42378689008e) (w 0xae005802b0a76 0x2c00e84350069 0xdac05d87ec8073 0x5b400580071126)) (q (w 0x104005801d000e 0x132c0e48508807f 0xac01c803f0093 0x642fb4039886a) (w 0x1fb407684dd0bb6 0x15a201fc2170362 0x156c2ac84cf0032 0xbc10b8095007e)))))) (q (q (q (q (q (w 0x23433284c8807f 0x12b421782a3061a 0x2c02d84db09ce 0x114c180404b80b2) (w 0x2c02585690086 0xcea025c007007e 0x12c26a85530b42 0x141400c404b800e)) (q (w 0x85c00385250a2e 0x12c265850f0a2a 0xac21a803901ce 0x84c23586ee8033) (w 0xfc2ce84d50b56 0x36c28d4039800e 0xe600380390a12 0x1c0e4801109b9))) (q (q (w 0x133c12f855e8023 0x10402480110ab2 0x642d6853b0072 0x13b2008c02b086a) (w 0x662b4803b0ce6 0x640d88471124d 0x114c2ab40198c56 0x90426b85690086)) (q (w 0x4400580070032 0x28441b40198056 0x3b40d880590a76 0x2c00c85090a36) (w 0x660158011000e 0x4400c846f0d11 0x1a2406d88948033 0x14001853b08de)))) (q (q (q (w 0x1c01580110032 0x9543fe80e8800b 0x69c09980f30352 0xb540fc82070406) (w 0x46410e40118016 0x374075820d02aa 0x48c10181a701be 0x69a00cc0070016)) (q (w 0x640e1821303ee 0x1c0058071005e 0x49c291402b8022 0x4401a851f08da) (w 0x7dc46f40398a2a 0xe413781a708da 0x1c00584350056 0x2c10c4039800a))) (q (q (w 0x7423780368077 0xbc00c81c30c56 0xde0058071000e 0x1dc23880350a3d) (w 0xe42388011006e 0x1f942704035800a 0x1c038802f015e 0xde005821d0232)) (q (w 0x225401b81d10a3d 0xd4055810308de 0x14008803908e2 0x61446e40058016) (w 0x140cd806d021e 0x140438005120e 0xd614981f4800b 0x81201bc00b0331))))) (q (q (q (q (w 0xe600582d504da 0x12b201fc0170009 0x10617580070f5e 0x1422024c05b0959) (w 0x5b402084cb0eb2 0x1c4020c00711da 0xfc00580050506 0x6f449e404b88da)) (q (w 0x1416a8028809b 0xa601f85c30016 0x1c4003836b0361 0xbac027c00b0506) (w 0x12c0148689007e 0x2c002828300e2 0x1c4120804280a3 0x12417440438506))) (q (q (w 0x1c402880430602 0x10e00580050506 0x133c2ab805d0f49 0xa401f8041009e) (w 0x1a24021853b0b5a 0x1414180710096 0x5c41b40298016 0x43a014c0050052)) (q (w 0xa40578435008e 0xfc0728894807f 0x1a2400180ab000e 0x1c4014843508de) (w 0xfe00580050506 0x149443d81cd1129 0x11bc224803f0996 0xa405584350006)))) (q (q (q (w 0x141418071000e 0x2c01a40058016 0xd608b85f68053 0x1e2c27986650b55) (w 0x1061b18044807f 0x402021c6511061 0xc4c0184045826a 0x11e01c81e28063)) (q (w 0x147c31580ed0025 0x141428b85090a36 0x71400a800e8027 0x23b40b688d5003e) (w 0xbac003888f06d6 0x4c01b804707b6 0x4e1ed8007006e 0x83201bc8c31271))) (q (q (w 0x4cc06f80dd043a 0x1c0ee81a70296 0x44005818f000a 0x11b4009c01308e6) (w 0xf3407084bc8093 0x8413880e9030a 0x74c02c84310606 0x2c16a8099000e)) (q (w 0x223c01889388043 0x19c2d68049008e 0x12400980210b5a 0xeb2010c04705d6) (w 0x674184822f0002 0xc6005800507b6 0xfdc20b83c10751 0x1f9c0c0800b0062))))))))) (q (q (q (q (q (q (w 0xc9415d806500c2 0x2c00281b100b2 0xdac0e5891b1222 0x24c20b404b800e) (w 0xf5c018800707ee 0x19419282bb0096 0x6c4488805900c2 0x1f9c05e891b005e)) (q (w 0x72c002800b06d6 0x2f2018c0071272 0x223c49c87e711f2 0xbac01885ad00ce) (w 0x1240108013008e 0xaac11787d68063 0x13c02c80690a86 0x24e400580050396))) (q (q (w 0x1c1b582eb0fce 0x1240108013008e 0x206c17540318062 0x16b4003836b1272) (w 0x12402380210062 0x127a010c047106e 0x218409e812907f2 0x70c0ec81d5040e)) (q (w 0x14003802f0032 0x4c005801100e2 0x8404587ff0042 0x11bc008c00b008e) (w 0x11c401b801c8027 0x24e200cc00b000e 0x642d6836b1036 0x2c023801b000e)))) (q (q (q (w 0x11c17580130022 0xa423881f08027 0x3b4008801708de 0x1424005883f0a36) (w 0x4c41b80070026 0xac01d88368023 0x11b412d40118022 0x2dc01c888e8027)) (q (w 0xd4c0a940198022 0x17c19a4021800e 0x440058103011a 0x5b4010888f0053) (w 0x4400c80b70fda 0x10c0088013000e 0x1c05b80190fda 0x4e00880ab0006))) (q (q (w 0x1c0f581190011 0x614005883f011a 0x1c28d80ed0366 0x22da004c00b107e) (w 0xb400480630002 0xf6c0ef89311132 0xc41f851b0156 0x2c0088103000e)) (q (w 0x44014893308da 0x4c41b80130a2a 0xb2c1c482cc8003 0x10fc05f88b7085a) (w 0x6b40c2800b000e 0x146c07680291266 0x1c001800b107e 0x41b783130382))))) (q (q (q (q (w 0x4c28a80110156 0x872000c013106e 0x2004c00b0266 0x44081800908de) (w 0x22640af40138016 0x9f41d784b70fe6 0x4241278245052e 0x8c0fd826702e6)) (q (w 0xd7c04680410eee 0x405580a3000e 0x4408180050012 0x6c3f340198016) (w 0x2400080190037 0x86008800b0206 0x2ac01780c30d39 0xf0c1d4402381da))) (q (q (w 0x8c2d485a50053 0x4c003802101da 0x24001800108e2 0x86008800b0206) (w 0x14a00dc00b0035 0x6c076883109fa 0xc00380190042 0x40c00480010156)) (q (w 0x66009800b0022 0x147c29180ed0051 0x4c00c883f0a36 0x24001800108e2) (w 0x2c00380110206 0x2c0c980328003 0x27c0034009811a 0x1ec149801d019e)))) (q (q (q (w 0x112008c0050016 0x8540a8800d038a 0xbc14f80d70952 0x19c01f80cf0622) (w 0x23a40b6806d030a 0x4d41ef8182801b 0x12a410a8151038a 0x5c006401382da)) (q (w 0x16b400383a50872 0x36236888d0022 0xbc36c821f0df5 0x9c0e784c68023) (w 0x17fc2978013004a 0xe9421c80050016 0x1b40c288e9000e 0x8042348182800b))) (q (q (w 0x1144293816d042a 0x71400880cf000a 0x10e4474816d042e 0x16b44468007074a) (w 0x16236800d0012 0x1b3c0f9827506e1 0x26005807f0526 0x3b400480a50b59)) (q (w 0xe440368035030a 0x3e2004c005000e 0x3c3cc811b08a2 0x71400f80150942) (w 0x3b40b6862b038e 0x244003803511d2 0x423680050012 0x14000819a800b)))))) (q (q (q (w 0x2600085c2800b 0x160008907000a 0x3649e88c311d1 0xee4117803d10ad) (w 0x6140d980eb077a 0x5c067808f04fe 0x2c00380e300b2 0x72c49e400f80da)) (q (w 0x3c2d684a90023 0x14000806d030a 0x42e180010336 0x1b40088228801f) (w 0xe7c2d6819b00ce 0x3c00083910016 0x241a002c009000a 0x21a002c0050002))) (q (q (w 0x1600280098002 0x241c002800100f1 0x11c400640058002 0x66c002800708de) (w 0x11bc002400d8002 0x2c008804c800b 0x14000800d0006 0x3400180ab00ce)) (q (w 0x61407681b2800b 0x4003806d006a 0x34055800300ce 0x240008907000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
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
  intro h32 h59 h61 h67 h69 h79 h95 h96 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2563551 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u32 Z1515 32),Z2859,Z4162⟩,⟨Z613,Z1955,Z3495,Z613⟩,⟨(R u18 Z985 18),Z2205,Z3959,(R u18 Z985 18)⟩,⟨Z1227,(R u128 Z2477 128),Z4063,Z1227⟩⟩,⟨⟨Z287,(R u34 (R Z1729 u2 2) 34),Z2958,Z287⟩,⟨Z723,Z2020,Z3813,Z723⟩,⟨Z1051,Z2250,(R Z3978 u79 79),Z1051⟩,⟨(R u82 Z1325 82),(R u98 (R u82 Z2586 82) 98),Z4108,(R u82 Z1325 82)⟩⟩,⟨⟨Z386,(R u34 Z1811 34),(R (R (R Z3096 u59 59) u64 64) u188 188),Z386⟩,⟨(R u32 Z794 32),Z2058,Z3914,(R u32 Z794 32)⟩,⟨(R u82 Z1113 82),Z2309,Z4027,(R u82 Z1113 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2647,Z4127,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z524,(R u69 Z1882 69),(R u63 (R u61 Z3140 61) 63),Z524⟩,⟨(R u82 Z909 82),(R u98 Z2145 98),Z3936,(R u82 Z909 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2362,Z4045,(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1442 u96 96),Z2732,Z4145,(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1534,(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4166 u126 126)⟩,⟨(R u69 Z652 69),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3602,(R u69 Z652 69)⟩,⟨(R u82 Z1000 82),(R (R Z2221 u111 111) u123 123),(R Z3964 u79 79),(R u82 Z1000 82)⟩,⟨Z1262,Z2488,Z4083,Z1262⟩⟩,⟨⟨Z309,(R u98 Z1739 98),(R Z2963 u125 125),Z309⟩,⟨(R u32 Z780 32),Z2039,Z3868,(R u32 Z780 32)⟩,⟨Z1058,Z2256,Z4009,Z1058⟩,⟨(R u82 Z1332 82),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4112,(R u82 Z1332 82)⟩⟩,⟨⟨Z401,(R u98 Z1828 98),(R u128 Z3114 128),Z401⟩,⟨Z816,Z2063,Z3918,Z816⟩,⟨(R u82 Z1121 82),(R Z2327 u125 125),Z4031,(R u82 Z1121 82)⟩,⟨(R u32 Z1400 32),Z2671,Z4131,(R u32 Z1400 32)⟩⟩,⟨⟨Z548,(R u69 Z1893 69),(R u61 Z3186 61),Z548⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z2154 98),(R Z3940 u79 79),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u32 Z1187 32),(R Z2376 u126 126),(R Z4049 u126 126),(R u32 Z1187 32)⟩,⟨Z1479,(R (R Z2748 u119 119) u125 125),Z4150,Z1479⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R u128 Z2900 128),(R u69 (R u65 Z231 65) 69)⟩,⟨Z671,(R (R Z2008 u111 111) u119 119),Z3639,Z671⟩,⟨(R u82 Z1010 82),Z2228,(R Z3970 u79 79),(R u82 Z1010 82)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2537 u81 81) u97 97),Z4095,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u69 Z329 69),Z1763,Z2995,(R u69 Z329 69)⟩,⟨Z784,Z2043,Z3900,Z784⟩,⟨(R u69 Z1065 69),Z2262,Z4017,(R u69 Z1065 69)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z2624,Z4117,(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1839 98),(R u63 (R u61 Z3126 61) 63),(R u1 Z426 1)⟩,⟨(R (R Z827 u79 79) u96 96),Z2093,Z3924,(R (R Z827 u79 79) u96 96)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2333,Z4036,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨(R u32 Z1407 32),Z2682,Z4136,(R u32 Z1407 32)⟩⟩,⟨⟨Z565,(R u34 Z1922 34),(R u128 (R u127 Z3298 127) 128),Z565⟩,⟨Z950,Z2166,Z3947,Z950⟩,⟨(R u32 Z1200 32),(R Z2381 u126 126),Z4055,(R u32 Z1200 32)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2755,Z4154,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u34 (R u1 Z1663 1) 34),Z2912,(R u69 (R u65 Z238 65) 69)⟩,⟨Z716,Z2013,Z3774,Z716⟩,⟨Z1023,Z2236,(R Z3974 u79 79),Z1023⟩,⟨(R u18 Z1306 18),(R u34 (R u18 Z2557 18) 34),Z4103,(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z1789,Z3071,(R (R Z351 u67 67) u79 79)⟩,⟨Z788,Z2052,Z3908,Z788⟩,⟨(R u82 Z1103 82),Z2271,Z4023,(R u82 Z1103 82)⟩,⟨Z1381,(R (R Z2642 u119 119) u123 123),Z4122,Z1381⟩⟩,⟨⟨Z512,Z1866,(R u63 (R u61 Z3136 61) 63),Z512⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2114 u73 73) u97 97),Z3930,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1161,Z2345,Z4041,Z1161⟩,⟨Z1428,Z2699,(R Z4140 u126 126),Z1428⟩⟩,⟨⟨Z596,(R u98 Z1942 98),Z3328,Z596⟩,⟨(R (R Z966 u67 67) u81 81),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3954,(R (R Z966 u67 67) u81 81)⟩,⟨Z1214,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4059,Z1214⟩,⟨(R u32 Z1503 32),Z2783,Z4158,(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R u32 Z1516 32),Z2878,Z4163⟩,⟨Z614,Z1958,Z3496,Z614⟩,⟨(R u82 Z997 82),Z2211,(R Z3960 u126 126),(R u82 Z997 82)⟩,⟨(R Z1234 u96 96),(R u128 Z2478 128),(R Z4064 u126 126),(R Z1234 u96 96)⟩⟩,⟨⟨Z288,(R u98 Z1735 98),(R (R Z2959 u123 123) u125 125),Z288⟩,⟨Z777,Z2021,Z3823,Z777⟩,⟨(R u69 Z1052 69),Z2252,(R Z3979 u79 79),(R u69 Z1052 69)⟩,⟨(R u82 Z1328 82),(R u98 (R u82 Z2587 82) 98),Z4109,(R u82 Z1328 82)⟩⟩,⟨⟨Z392,(R u34 Z1813 34),(R u128 Z3108 128),Z392⟩,⟨(R u32 Z796 32),Z2060,Z3915,(R u32 Z796 32)⟩,⟨(R u82 Z1115 82),(R (R Z2323 u111 111) u125 125),Z4028,(R u82 Z1115 82)⟩,⟨Z1394,Z2652,Z4128,Z1394⟩⟩,⟨⟨Z528,Z1886,(R u61 Z3183 61),Z528⟩,⟨(R u82 Z910 82),(R u98 Z2148 98),Z3937,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2364,Z4046,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1447,Z2736,Z4146,Z1447⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1548 u96 96) u126 126),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4167 u126 126)⟩,⟨(R u69 Z653 69),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3613,(R u69 Z653 69)⟩,⟨(R u82 Z1007 82),(R (R Z2222 u111 111) u123 123),(R Z3965 u79 79),(R u82 Z1007 82)⟩,⟨Z1265,Z2499,Z4085,Z1265⟩⟩,⟨⟨Z310,(R u98 Z1740 98),(R (R Z2964 u123 123) u125 125),Z310⟩,⟨Z781,Z2040,Z3895,Z781⟩,⟨(R u69 Z1059 69),Z2257,Z4011,(R u69 Z1059 69)⟩,⟨Z1341,(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z4113 u126 126),Z1341⟩⟩,⟨⟨Z402,(R u98 Z1829 98),(R u128 Z3115 128),Z402⟩,⟨Z818,Z2064,(R Z3919 u79 79),Z818⟩,⟨Z1126,(R (R Z2328 u111 111) u125 125),Z4032,Z1126⟩,⟨(R u32 Z1401 32),Z2679,(R Z4132 u126 126),(R u32 Z1401 32)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u69 Z1894 69),(R u61 Z3187 61),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨Z917,(R u98 Z2157 98),Z3943,Z917⟩,⟨(R u32 Z1190 32),(R Z2378 u126 126),Z4051,(R u32 Z1190 32)⟩,⟨Z1481,(R (R Z2750 u119 119) u125 125),(R Z4151 u126 126),Z1481⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R u128 Z2903 128),(R u69 (R u65 Z232 65) 69)⟩,⟨Z703,(R (R Z2009 u111 111) u119 119),Z3641,Z703⟩,⟨(R u82 Z1011 82),Z2229,(R Z3971 u79 79),(R u82 Z1011 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2538 u81 81) u97 97),Z4097,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u69 Z330 69),Z1777,Z3001,(R u69 Z330 69)⟩,⟨(R u32 Z785 32),Z2044,Z3901,(R u32 Z785 32)⟩,⟨(R u69 Z1069 69),Z2265,Z4018,(R u69 Z1069 69)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2630,Z4119,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z498,(R u98 Z1840 98),(R u63 (R u61 Z3127 61) 63),Z498⟩,⟨(R u18 (R u1 Z833 1) 18),Z2096,Z3926,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2339,Z4038,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨(R u32 Z1413 32),Z2693,Z4137,(R u32 Z1413 32)⟩⟩,⟨⟨Z572,(R u98 Z1932 98),(R u128 (R (R Z3316 u96 96) u126 126) 128),Z572⟩,⟨Z952,Z2170,Z3949,Z952⟩,⟨(R u32 Z1202 32),Z2435,Z4056,(R u32 Z1202 32)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2767,Z4155,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R u34 (R u1 Z1666 1) 34),Z2932,(R u69 (R u65 Z239 65) 69)⟩,⟨Z719,Z2014,Z3794,Z719⟩,⟨Z1027,Z2240,(R Z3975 u79 79),Z1027⟩,⟨(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),Z4104,(R u82 Z1316 82)⟩⟩,⟨⟨Z380,(R (R Z1794 u67 67) u97 97),(R (R (R Z3092 u59 59) u64 64) u188 188),Z380⟩,⟨(R u32 Z789 32),Z2053,Z3909,(R u32 Z789 32)⟩,⟨(R u82 Z1107 82),(R u61 Z2282 61),Z4024,(R u82 Z1107 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2643 u119 119),(R Z4123 u126 126),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z518,(R Z1877 u5 5),(R u63 (R u61 Z3137 61) 63),Z518⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2115 u73 73) u97 97),Z3931,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1167,Z2356,Z4042,Z1167⟩,⟨Z1429,Z2700,Z4141,Z1429⟩⟩,⟨⟨Z606,(R u98 Z1943 98),Z3488,Z606⟩,⟨(R (R Z967 u67 67) u81 81),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3956,(R (R Z967 u67 67) u81 81)⟩,⟨Z1215,(R (R (R Z2460 u47 47) u64 64) u176 176),Z4060,Z1215⟩,⟨(R u32 Z1504 32),(R Z2801 u126 126),Z4159,(R u32 Z1504 32)⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z1525,(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4164 u126 126)⟩,⟨Z616,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3517,Z616⟩,⟨(R u82 Z998 82),(R (R Z2217 u111 111) u123 123),(R Z3961 u79 79),(R u82 Z998 82)⟩,⟨Z1235,(R u128 Z2481 128),Z4079,Z1235⟩⟩,⟨⟨Z300,(R u98 Z1736 98),(R (R Z2960 u123 123) u125 125),Z300⟩,⟨Z778,Z2028,Z3854,Z778⟩,⟨Z1053,Z2253,(R (R Z3980 u79 79) u126 126),Z1053⟩,⟨(R u82 Z1329 82),Z2594,Z4110,(R u82 Z1329 82)⟩⟩,⟨⟨Z398,(R u98 Z1826 98),(R u128 Z3109 128),Z398⟩,⟨(R u32 Z797 32),Z2061,Z3916,(R u32 Z797 32)⟩,⟨(R u82 Z1119 82),(R (R Z2325 u111 111) u125 125),Z4029,(R u82 Z1119 82)⟩,⟨(R u32 Z1395 32),Z2653,Z4129,(R u32 Z1395 32)⟩⟩,⟨⟨Z529,(R u69 Z1887 69),(R u61 Z3184 61),Z529⟩,⟨(R u82 Z912 82),(R u98 Z2151 98),Z3938,(R u82 Z912 82)⟩,⟨Z1182,Z2368,Z4047,Z1182⟩,⟨(R u61 Z1454 61),Z2745,Z4148,(R u61 Z1454 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1552 u96 96) u126 126),(R u128 Z2896 128),(R u69 (R u65 Z221 65) 69)⟩,⟨Z654,Z1991,Z3632,Z654⟩,⟨(R u82 Z1008 82),Z2223,(R Z3967 u79 79),(R u82 Z1008 82)⟩,⟨Z1268,Z2513,Z4091,Z1268⟩⟩,⟨⟨Z319,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2965,Z319⟩,⟨Z782,Z2041,Z3896,Z782⟩,⟨(R u69 Z1063 69),Z2258,Z4013,(R u69 Z1063 69)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4114,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z403,(R u98 Z1836 98),(R Z3121 u123 123),Z403⟩,⟨Z821,Z2076,Z3922,Z821⟩,⟨Z1129,Z2329,(R Z4033 u126 126),Z1129⟩,⟨Z1404,Z2680,Z4134,Z1404⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u69 Z1898 69),(R u128 (R u127 Z3295 127) 128),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨Z935,(R u98 Z2160 98),Z3944,Z935⟩,⟨(R u32 Z1191 32),(R Z2379 u126 126),Z4053,(R u32 Z1191 32)⟩,⟨Z1490,(R (R Z2752 u119 119) u125 125),(R Z4152 u126 126),Z1490⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R u128 Z2905 128),(R u69 (R u65 Z233 65) 69)⟩,⟨Z707,(R (R Z2010 u111 111) u119 119),Z3661,Z707⟩,⟨(R u82 Z1012 82),Z2230,(R Z3972 u79 79),(R u82 Z1012 82)⟩,⟨(R u18 Z1293 18),(R (R Z2539 u81 81) u97 97),Z4099,(R u18 Z1293 18)⟩⟩,⟨⟨Z336,Z1778,(R Z3016 u126 126),Z336⟩,⟨Z786,Z2046,Z3902,Z786⟩,⟨(R u18 Z1081 18),Z2267,Z4020,(R u18 Z1081 18)⟩,⟨Z1370,Z2636,Z4120,Z1370⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1841 98),(R u63 (R u61 Z3128 61) 63),(R (R Z509 u66 66) u73 73)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2102,Z3928,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2341,Z4039,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z1423,Z2696,Z4138,Z1423⟩⟩,⟨⟨Z594,(R u98 Z1936 98),Z3324,Z594⟩,⟨Z961,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3951,Z961⟩,⟨Z1211,(R (R (R Z2456 u47 47) u64 64) u176 176),Z4057,Z1211⟩,⟨(R (R Z1499 u95 95) u125 125),Z2778,Z4156,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),(R u34 (R u1 Z1668 1) 34),Z2946,(R u69 Z244 69)⟩,⟨Z720,Z2016,Z3799,Z720⟩,⟨Z1038,Z2241,(R Z3976 u79 79),Z1038⟩,⟨(R u82 Z1319 82),(R u98 (R u82 Z2577 82) 98),Z4105,(R u82 Z1319 82)⟩⟩,⟨⟨Z383,(R (R Z1795 u67 67) u97 97),(R (R (R Z3093 u59 59) u64 64) u188 188),Z383⟩,⟨(R u32 Z791 32),Z2055,Z3912,(R u32 Z791 32)⟩,⟨(R u82 Z1108 82),(R u61 Z2284 61),Z4025,(R u82 Z1108 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z4124,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z519,Z1880,(R u63 (R u61 Z3138 61) 63),Z519⟩,⟨(R u82 Z906 82),(R u34 Z2128 34),Z3934,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2357,Z4043,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1430,(R u61 Z2708 61),Z4142,Z1430⟩⟩,⟨⟨Z607,(R u98 Z1948 98),Z3489,Z607⟩,⟨(R u18 Z972 18),Z2198,Z3957,(R u18 Z972 18)⟩,⟨Z1218,(R u128 Z2473 128),Z4061,Z1218⟩,⟨(R u32 Z1513 32),(R Z2804 u126 126),Z4160,(R u32 Z1513 32)⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z1532,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4165⟩,⟨Z617,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3559,Z617⟩,⟨(R u82 Z999 82),(R (R Z2219 u111 111) u123 123),(R Z3963 u79 79),(R u82 Z999 82)⟩,⟨Z1260,(R Z2483 u111 111),Z4081,Z1260⟩⟩,⟨⟨Z308,(R u98 Z1737 98),(R (R Z2961 u123 123) u125 125),Z308⟩,⟨Z779,Z2031,Z3866,Z779⟩,⟨(R u69 Z1057 69),Z2254,Z4007,(R u69 Z1057 69)⟩,⟨(R u82 Z1331 82),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4111,(R u82 Z1331 82)⟩⟩,⟨⟨Z400,(R u98 Z1827 98),(R u128 Z3110 128),Z400⟩,⟨Z814,Z2062,(R Z3917 u126 126),Z814⟩,⟨(R u82 Z1120 82),(R (R Z2326 u111 111) u125 125),Z4030,(R u82 Z1120 82)⟩,⟨(R u32 Z1399 32),Z2670,Z4130,(R u32 Z1399 32)⟩⟩,⟨⟨Z531,Z1892,(R u61 Z3185 61),Z531⟩,⟨(R u82 Z914 82),(R u98 Z2152 98),(R Z3939 u126 126),(R u82 Z914 82)⟩,⟨(R u32 Z1184 32),Z2370,Z4048,(R u32 Z1184 32)⟩,⟨(R u61 Z1456 61),(R (R Z2747 u119 119) u125 125),Z4149,(R u61 Z1456 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u32 Z1623 32),(R u128 Z2899 128),(R u69 (R u65 Z226 65) 69)⟩,⟨(R u69 Z664 69),(R (R Z2005 u111 111) u119 119),Z3635,(R u69 Z664 69)⟩,⟨(R u82 Z1009 82),Z2224,(R Z3969 u79 79),(R u82 Z1009 82)⟩,⟨Z1274,Z2525,Z4093,Z1274⟩⟩,⟨⟨Z320,Z1746,Z2994,Z320⟩,⟨(R u32 Z783 32),Z2042,(R Z3897 u79 79),(R u32 Z783 32)⟩,⟨Z1064,Z2259,(R Z4015 u126 126),Z1064⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z2623,Z4115,(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z405,(R u98 Z1837 98),(R u63 (R u61 Z3125 61) 63),Z405⟩,⟨(R (R Z826 u79 79) u96 96),Z2091,Z3923,(R (R Z826 u79 79) u96 96)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2332,Z4034,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R u32 Z1406 32),Z2681,Z4135,(R u32 Z1406 32)⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R u34 Z1910 34),(R u128 (R u127 Z3296 127) 128),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨Z948,(R u98 Z2161 98),Z3945,Z948⟩,⟨Z1192,(R Z2380 u126 126),Z4054,Z1192⟩,⟨(R (R Z1495 u95 95) u125 125),Z2753,Z4153,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R Z2908 u119 119),(R u69 (R u65 Z237 65) 69)⟩,⟨Z713,Z2011,Z3756,Z713⟩,⟨Z1021,Z2233,(R Z3973 u79 79),Z1021⟩,⟨(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),(R Z4101 u126 126),(R u18 Z1299 18)⟩⟩,⟨⟨(R u69 Z342 69),Z1780,(R Z3017 u126 126),(R u69 Z342 69)⟩,⟨(R u32 Z787 32),Z2047,Z3906,(R u32 Z787 32)⟩,⟨(R u18 Z1083 18),Z2269,Z4022,(R u18 Z1083 18)⟩,⟨Z1375,(R (R Z2641 u119 119) u123 123),Z4121,Z1375⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1852,(R u63 (R u61 Z3135 61) 63),(R (R Z510 u66 66) u73 73)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2112 u73 73) u97 97),Z3929,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1156,Z2343,Z4040,Z1156⟩,⟨Z1424,Z2697,Z4139,Z1424⟩⟩,⟨⟨Z595,(R u98 Z1937 98),Z3327,Z595⟩,⟨(R (R Z964 u67 67) u81 81),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3952,(R (R Z964 u67 67) u81 81)⟩,⟨Z1212,(R (R (R Z2458 u47 47) u64 64) u176 176),Z4058,Z1212⟩,⟨Z1500,Z2782,(R Z4157 u126 126),Z1500⟩⟩⟩,⟨⟨⟨(R u69 Z275 69),(R u34 (R u1 Z1669 1) 34),Z2947,(R u69 Z275 69)⟩,⟨Z721,Z2019,Z3800,Z721⟩,⟨(R Z1048 u5 5),Z2242,(R Z3977 u79 79),(R Z1048 u5 5)⟩,⟨(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),Z4107,(R u82 Z1323 82)⟩⟩,⟨⟨Z385,(R (R Z1796 u67 67) u97 97),(R (R (R Z3094 u59 59) u64 64) u188 188),Z385⟩,⟨(R u32 Z793 32),Z2056,Z3913,(R u32 Z793 32)⟩,⟨(R u82 Z1109 82),Z2307,Z4026,(R u82 Z1109 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z4126,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z522,Z1881,(R u63 (R u61 Z3139 61) 63),Z522⟩,⟨(R u82 Z907 82),(R u34 Z2134 34),Z3935,(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2359,Z4044,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1440,(R u61 Z2709 61),Z4144,Z1440⟩⟩,⟨⟨Z612,(R u98 Z1950 98),Z3493,Z612⟩,⟨(R u18 Z983 18),Z2200,Z3958,(R u18 Z983 18)⟩,⟨Z1224,(R u128 Z2475 128),Z4062,Z1224⟩,⟨(R u32 Z1514 32),(R Z2805 u126 126),(R Z4161 u126 126),(R u32 Z1514 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
