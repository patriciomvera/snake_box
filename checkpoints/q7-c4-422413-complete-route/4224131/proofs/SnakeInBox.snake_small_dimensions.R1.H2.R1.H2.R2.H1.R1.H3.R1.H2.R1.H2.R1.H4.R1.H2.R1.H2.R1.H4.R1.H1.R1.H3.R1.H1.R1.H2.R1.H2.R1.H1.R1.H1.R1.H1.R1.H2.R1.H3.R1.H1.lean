import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 32439284441139) (lf 139103322218701) (lf 3473791)) (node (lf 30238650343447) (lf 103366643826858) (lf 129758144315562) (lf 126456320278586)) (node (lf 8043618172539944263826) (lf 120410416455883) (lf 68727329235005) (lf 8043618172539944263826)) (node (lf 3825541159) (lf 1761367) (lf 3547567) (lf 3825541159))) (node (node (lf 1138699) (lf 1482805) (lf 1843297) (lf 133051108442136)) (node (lf 118208171532435) (lf 16980091061) (lf 1135037413930401964) (lf 123159664394326)) (node (lf 1302559) (lf 14832738445) (lf 8658067553) (lf 1302559)) (node (lf 58827026554891) (lf 53332287348761) (lf 3342675) (lf 58827026554891))) (node (node (lf 113810124955783) (lf 1396146674501828646) (lf 1612345848116297798) (lf 95668115193886)) (node (lf 972878685320454292) (lf 14228750536) (lf 1666395090623021106) (lf 131956428636256)) (node (lf 123705863954585) (lf 925793) (lf 3391773) (lf 123705863954585)) (node (lf 4094009387) (lf 12765570287955625000986) (lf 3514795) (lf 4094009387))) (node (node (lf 14161207443) (lf 12416639145) (lf 132506789404873) (lf 123156980039726)) (node (lf 87421711769747) (lf 1035941177416278150) (lf 138554908754132) (lf 138554706460786)) (node (lf 56628540153895) (lf 1089988771796639890) (lf 3457327) (lf 56628540153895)) (node (lf 97318524477583) (lf 53332555816989) (lf 3391859) (lf 97318524477583)))) (node (node (node (lf 9799024774) (lf 11289920815357093109778) (lf 9298154428528259072156) (lf 3309953)) (node (lf 47832446984211) (lf 1548349) (lf 68727060930637) (lf 1523770)) (node (lf 1279055281468424212) (lf 120410416439435) (lf 139104664527069) (lf 1279055281468424212)) (node (lf 12416524455) (lf 12617996332616565440534) (lf 3293509) (lf 12416524455))) (node (node (lf 9597722763) (lf 12148170901) (lf 123709823844512) (lf 100066027552796)) (node (lf 7895918115861830975622) (lf 9298010295745849426076) (lf 132507057856689) (lf 133055269191766)) (node (lf 157236471259158) (lf 113813078204559) (lf 3285391) (lf 157236471259158)) (node (lf 96218878664843) (lf 123709622509721) (lf 3473751) (lf 96218878664843))) (node (node (lf 927828394254614662) (lf 101717107957927) (lf 15638257891) (lf 117658348077086)) (node (lf 32437673631771) (lf 56630687883271) (lf 134706483716275) (lf 128658296356966)) (node (lf 15100813469) (lf 63228026216531) (lf 3473695) (lf 15100813469)) (node (lf 15906218155) (lf 121510733439131) (lf 3424615) (lf 15906218155))) (node (node (lf 7748434236364146507923) (lf 12416524441) (lf 131957033337000) (lf 117659958689846)) (node (lf 102814874558611) (lf 15638143177) (lf 1990887) (lf 102814874558611)) (node (lf 56628540137479) (lf 6241820755) (lf 3408183) (lf 56628540137479)) (node (lf 96768768688270) (lf 68725987057749) (lf 3309941) (lf 96768768688270)))) (node (node (node (lf 11208351879) (lf 133603213615283) (lf 6510338127) (lf 102264782405656)) (node (lf 47832446984199) (lf 12685107381) (lf 132507057873101) (lf 123159127523406)) (node (lf 103914386186389) (lf 1053955576194228362) (lf 139104597410012) (lf 103914386186389)) (node (lf 15637881001) (lf 14430134471) (lf 3293511) (lf 15637881001))) (node (node (lf 11476885643) (lf 16443187381) (lf 63229100089443) (lf 119857237147676)) (node (lf 7896026205551422750854) (lf 12617973936) (lf 16175136944) (lf 126458467762266)) (node (lf 88521357582479) (lf 13893157006) (lf 3416479) (lf 88521357582479)) (node (lf 129205167055019) (lf 1008925627905638600) (lf 3391835) (lf 129205167055019))) (node (node (lf 5570453523) (lf 12282388631) (lf 15504007367) (lf 128653464518686)) (node (lf 32437539397643) (lf 127007486189767) (lf 16309182643) (lf 138553901154406)) (node (lf 160532187676712) (lf 12470404365078758055954) (lf 3227941) (lf 160532187676712)) (node (lf 15906349229) (lf 120960977617050) (lf 3342697) (lf 15906349229))) (node (node (lf 86321931657363) (lf 1414163272303001626) (lf 1630362445917470762) (lf 128655075131446)) (node (lf 120407194820755) (lf 58829979623499) (lf 1892535) (lf 120407194820755)) (node (lf 127005338443943) (lf 14832804051) (lf 3522871) (lf 127005338443943)) (node (lf 132503030849709) (lf 123709890977997) (lf 3219847) (lf 132503030849709)))) (node (node (node (lf 13356032135) (lf 837769598330101906) (lf 6376087583) (lf 123155503644696)) (node (lf 100615985504407) (lf 139100906021045) (lf 139104396091597) (lf 133054732320846)) (node (lf 8117414157133615939732) (lf 893005) (lf 1139544861982818492) (lf 8117414157133615939732)) (node (lf 58827026571307) (lf 972895731106496662) (lf 3342667) (lf 58827026571307))) (node (node (lf 96217938911371) (lf 1499191) (lf 16242229475) (lf 131951865233436)) (node (lf 972865490711134356) (lf 21743960140) (lf 63228563054643) (lf 1785946)) (node (lf 87421510402190) (lf 794703) (lf 3547567) (lf 87421510402190)) (node (lf 1053944579064430763) (lf 1008925627771322520) (lf 3375457) (lf 1053944579064430763))) (node (node (lf 12013707411) (lf 31339772813337) (lf 1044962122311188646) (lf 138549069316126)) (node (lf 32437673615371) (lf 127008023109831) (lf 1675403390463148084) (lf 133057014022256)) (node (lf 12081004712) (lf 133605361377491) (lf 3309863) (lf 12081004712)) (node (lf 20267261990) (lf 1810525) (lf 3539307) (lf 20267261990))) (node (node (lf 954862087519273109) (lf 103916399648923) (lf 130307900334251) (lf 113262180548666)) (node (lf 120409073868947) (lf 58829979607051) (lf 70926889558109) (lf 120409073868947)) (node (lf 819750800968704134) (lf 14564368533) (lf 3473723) (lf 819750800968704134)) (node (lf 16174686381) (lf 139103053766861) (lf 3359103) (lf 16174686381))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 123709890863261) (lf 3506559)) (node (lf 47830836387863) (lf 103366643826842) (lf 129207784521898) (lf 128655343566906)) (node (lf 8043618172539944263818) (lf 129206509478091) (lf 14020102025498824900700) (lf 8043618172539944263818)) (node (lf 335911) (lf 12617996333166656897094) (lf 3178821) (lf 335911))) (node (node (lf 2885902347) (lf 7852236853) (lf 12987084341976450695256) (lf 1245208)) (node (lf 100615985488007) (lf 12684992669) (lf 1135039063399170220) (lf 126458199326806)) (node (lf 157232243359766) (lf 1695823) (lf 8657969249) (lf 157232243359766)) (node (lf 58827831861259) (lf 123709622509781) (lf 3359063) (lf 58827831861259))) (node (node (lf 113811198697607) (lf 1396146674501828630) (lf 1612345848116297766) (lf 100066161770526)) (node (lf 1269787) (lf 1630279) (lf 16443662563) (lf 133055940280416)) (node (lf 15100813471) (lf 1728595) (lf 3490077) (lf 15100813471)) (node (lf 7315365933) (lf 12765570287955624935450) (lf 3539297) (lf 7315365933))) (node (node (lf 12013756563) (lf 12416639129) (lf 132506789404841) (lf 1425454)) (node (lf 87421711769739) (lf 1035945575462789254) (lf 138554908754100) (lf 2064508)) (node (lf 30239724199943) (lf 1089990970819895442) (lf 3506479) (lf 30239724199943)) (node (lf 96218744414351) (lf 51133398294557) (lf 3424627) (lf 96218744414351)))) (node (node (node (lf 1105927) (lf 102816619602099) (lf 9298167940976408625308) (lf 85772107743256)) (node (lf 30238650327047) (lf 33539064504349) (lf 68727060930605) (lf 138550948364346)) (node (lf 1279072873654468628) (lf 129206509461643) (lf 139104664527037) (lf 1279072873654468628)) (node (lf 15637749927) (lf 119311441748167) (lf 3342661) (lf 15637749927))) (node (node (lf 10403045515) (lf 16443154611) (lf 15101296800) (lf 102265050841116)) (node (lf 7896026205551489900690) (lf 12685090977) (lf 16175169768) (lf 1753174)) (node (lf 1288081172555055126) (lf 13893189830) (lf 3293443) (lf 1288081172555055126)) (node (lf 129204361732267) (lf 119311441666201) (lf 3490135) (lf 129204361732267))) (node (node (lf 927837190347636870) (lf 101717107957911) (lf 15638257863) (lf 119857371365406)) (node (lf 50029859676187) (lf 1468220762757849094) (lf 134706483585203) (lf 131956831289446)) (node (lf 15100813465) (lf 50033618214931) (lf 3490079) (lf 15100813465)) (node (lf 12685025453) (lf 121510733373595) (lf 3457383) (lf 12685025453))) (node (node (lf 1220629) (lf 833265998702641304) (lf 1925227) (lf 119858981978166)) (node (lf 120407060603027) (lf 127557845983430) (lf 1990871) (lf 120407060603027)) (node (lf 10847144907794660253702) (lf 7852433491) (lf 3424567) (lf 10847144907794660253702)) (node (lf 96768768655502) (lf 68725987057741) (lf 3252619) (lf 96768768655502)))) (node (node (node (lf 13355835527) (lf 102816619585683) (lf 6510338079) (lf 113259898847256)) (node (lf 87421443301523) (lf 12685107373) (lf 132507057873069) (lf 126457662455886)) (node (lf 121506572230805) (lf 1053962173263995018) (lf 139104597409980) (lf 121506572230805)) (node (lf 1044936280432255142) (lf 118211661586583) (lf 3342663) (lf 1044936280432255142))) (node (node (lf 13624369291) (lf 12685058197) (lf 194620672491619) (lf 123155772080156)) (node (lf 1253401) (lf 12617973920) (lf 132506990739632) (lf 128657491050586)) (node (lf 87971601793174) (lf 113813011087502) (lf 3449251) (lf 87971601793174)) (node (lf 129204361715851) (lf 1008925627905638552) (lf 3490139) (lf 129204361715851))) (node (node (lf 82814444134824463330082835) (lf 12282290327) (lf 15504007335) (lf 131951999451166)) (node (lf 50029725442059) (lf 113812943986823) (lf 1099011914909499570) (lf 131957099724906)) (node (lf 1417385) (lf 120410953392339) (lf 3260709) (lf 1417385)) (node (lf 1433647) (lf 120960977551514) (lf 3359083) (lf 1433647))) (node (node (lf 99516339626131) (lf 1414163272302936090) (lf 1630362445917274154) (lf 131953610063926)) (node (lf 102815008776331) (lf 58829979639883) (lf 1761463) (lf 102815008776331)) (node (lf 100616656707719) (lf 16443416787) (lf 3359035) (lf 100616656707719)) (node (lf 11879702697) (lf 139103322218715) (lf 3375485) (lf 11879702697)))) (node (node (node (lf 891803995751956615) (lf 1089973376620331187) (lf 6376054863) (lf 126454038577176)) (node (lf 118208171548823) (lf 139100906021037) (lf 139104396091565) (lf 1687630)) (node (lf 8117414157133615939724) (lf 14832738507) (lf 1056863) (lf 8117414157133615939724)) (node (lf 58827831877675) (lf 1777753) (lf 3440975) (lf 58827831877675))) (node (node (lf 113810124955787) (lf 31339772796967) (lf 16242262243) (lf 133051376877596)) (node (lf 7969822190145161576596) (lf 1679561) (lf 1666395641519816786) (lf 138553095848026)) (node (lf 10805829789) (lf 925775) (lf 3383707) (lf 10805829789)) (node (lf 1053937981860438154) (lf 1794139) (lf 3408225) (lf 1053937981860438154))) (node (node (lf 14161191059) (lf 31339772715033) (lf 1908841) (lf 113261375242286)) (node (lf 50031738740763) (lf 118211393151111) (lf 139104664576213) (lf 1966192)) (node (lf 1368103) (lf 120410953375891) (lf 3244331) (lf 1368103)) (node (lf 166029410254886) (lf 53332555817045) (lf 3309933) (lf 166029410254886))) (node (node (lf 1237015) (lf 103916399583387) (lf 130307900137643) (lf 117660227125306)) (node (lf 120409073868939) (lf 12175256455500821782538) (lf 70926889558077) (lf 120409073868939)) (node (lf 1035923583082487942) (lf 16443482325) (lf 3506491) (lf 1035923583082487942)) (node (lf 16174686377) (lf 139103053766813) (lf 3383707) (lf 16174686377))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 139103322218653) (lf 3539327)) (node (lf 47832447000599) (lf 103366643761306) (lf 1941613) (lf 131953878499386)) (node (lf 8043618171440365453450) (lf 129207314784459) (lf 14020102025498824769596) (lf 8043618171440365453450)) (node (lf 7046766631) (lf 12617996333166656897046) (lf 3195205) (lf 7046766631))) (node (node (lf 5033385995) (lf 12416622771) (lf 123709890961569) (lf 138548666662936)) (node (lf 118208171532423) (lf 16980091053) (lf 1974385) (lf 128657222615126)) (node (lf 1288081172555055126) (lf 52232104534087) (lf 1729453183732678752) (lf 1288081172555055126)) (node (lf 10994736874783114616842) (lf 119311441764505) (lf 3408215) (lf 10994736874783114616842))) (node (node (lf 113811198828687) (lf 1396146674501730326) (lf 1612345848116068390) (lf 102265185058846)) (node (lf 17044376608787) (lf 56630687948871) (lf 16443662547) (lf 1835104)) (node (lf 10805813401) (lf 50033618231379) (lf 3408159) (lf 10805813401)) (node (lf 11879686315) (lf 12765570287405265141786) (lf 3309923) (lf 11879686315))) (node (node (lf 14161240211) (lf 101717107875993) (lf 132506789159081) (lf 102266795671606)) (node (lf 102815008792731) (lf 14564270279) (lf 134706416484532) (lf 102815008792731)) (node (lf 56628540203047) (lf 1089990970954113170) (lf 3522863) (lf 56628540203047)) (node (lf 792729753094504590) (lf 51133398229021) (lf 3506547) (lf 792729753094504590)))) (node (node (node (lf 4764917767) (lf 100617462112403) (lf 6510338139) (lf 86871619387416)) (node (lf 47830836371463) (lf 33539064438813) (lf 13429734148749316948012) (lf 117661569302606)) (node (lf 1279072875734867994) (lf 129207314768011) (lf 139104664395965) (lf 1279072875734867994)) (node (lf 12416589993) (lf 14564384979) (lf 3162439) (lf 12416589993))) (node (node (lf 11476787339) (lf 12685090997) (lf 15101264032) (lf 113260167282716)) (node (lf 7896026202252887867526) (lf 12685025441) (lf 132506990739632) (lf 138552827412566)) (node (lf 88521357615255) (lf 113813011087502) (lf 3326211) (lf 88521357615255)) (node (lf 129205167038635) (lf 123709622493337) (lf 3539287) (lf 129205167038635))) (node (node (lf 3422724115) (lf 12416639155) (lf 15638257831) (lf 123155906297886)) (node (lf 32437539397651) (lf 1468229558850871302) (lf 16309313747) (lf 133056342933606)) (node (lf 1008894837821505688) (lf 63227757748243) (lf 3522847) (lf 1008894837821505688)) (node (lf 11879686285) (lf 120410684874907) (lf 3539303) (lf 11879686285))) (node (node (lf 15944596496403) (lf 32439015923739) (lf 59930564976683) (lf 123157516910646)) (node (lf 120409073885339) (lf 1663051) (lf 1990839) (lf 120409073885339)) (node (lf 100617059377319) (lf 7852466261) (lf 3473719) (lf 100617059377319)) (node (lf 96218677297294) (lf 68725987057693) (lf 3449251) (lf 96218677297294)))) (node (node (node (lf 11208417415) (lf 133603213631667) (lf 6376087639) (lf 117657945423896)) (node (lf 100615582834835) (lf 12685107357) (lf 139104127639757) (lf 128656685744206)) (node (lf 121508719730837) (lf 630859) (lf 139104597278908) (lf 121508719730837)) (node (lf 1400875) (lf 14430134423) (lf 3162443) (lf 1400875))) (node (node (lf 13624500363) (lf 16443220149) (lf 133606435250403) (lf 126454307012636)) (node (lf 5973155865) (lf 12617908384) (lf 1990771) (lf 131956025983066)) (node (lf 87971601793166) (lf 647245) (lf 3482023) (lf 87971601793166)) (node (lf 129205167022219) (lf 977398781112287384) (lf 3539291) (lf 129205167022219))) (node (node (lf 10134659219) (lf 828762948696850582) (lf 127008828350631) (lf 133051511095326)) (node (lf 50031738724379) (lf 118210990497927) (lf 2007157) (lf 133056611369066)) (node (lf 1482921) (lf 133605361361107) (lf 3309861) (lf 1482921)) (node (lf 166029410254886) (lf 990912328639266970) (lf 3391851) (lf 166029410254886))) (node (node (lf 954862087250813074) (lf 1414162721943142426) (lf 1630361895557480490) (lf 133053121708086)) (node (lf 120407194820747) (lf 50033081278475) (lf 133056343752886) (lf 120407194820747)) (node (lf 100617059360903) (lf 14832836821) (lf 3391803) (lf 100617059360903)) (node (lf 132503030849705) (lf 123709890977949) (lf 3391869) (lf 132503030849705)))) (node (node (node (lf 204807) (lf 1089971177462849682) (lf 6376054815) (lf 128653061865496)) (node (lf 100615582834823) (lf 139100906021021) (lf 139104127393965) (lf 138552290541646)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 25636634718) (lf 8117414155484147122316)) (node (lf 32438747488267) (lf 53332287348821) (lf 3457359) (lf 32438747488267))) (node (node (lf 113811198697611) (lf 31339772698647) (lf 1892455) (lf 1277980)) (node (lf 972878684850667668) (lf 1745097) (lf 1666395641519816754) (lf 126458870415456)) (node (lf 123705863954589) (lf 794701) (lf 3424531) (lf 123705863954589)) (node (lf 1053944578930204810) (lf 50033349713947) (lf 3440993) (lf 1053944578930204810))) (node (node (lf 10403111059) (lf 12416639157) (lf 62129454243881) (lf 117659421818926)) (node (lf 50031738707987) (lf 127007486173319) (lf 139104664576181) (lf 138554572243056)) (node (lf 30239724216359) (lf 133605361344659) (lf 3408175) (lf 30239724216359)) (node (lf 97318524510375) (lf 53332555817037) (lf 3285391) (lf 97318524510375))) (node (node (lf 17044108140563) (lf 102816351084699) (lf 129758144512202) (lf 119859250413626)) (node (lf 6862900449933387776138) (lf 12175328513094859710474) (lf 70926889361469) (lf 6862900449933387776138)) (node (lf 1035927981128999046) (lf 14832803989) (lf 3522875) (lf 1035927981128999046)) (node (lf 1080961229026328744) (lf 139103322218709) (lf 3408255) (lf 1080961229026328744))))) (node (node (node (node (lf 1204363) (lf 63225878437907) (lf 8265136760400524181660) (lf 3277185)) (node (lf 47830836371475) (lf 102816283967642) (lf 68727060930667) (lf 133053390143546)) (node (lf 51131384569883) (lf 129207314800843) (lf 14020102025498287898684) (lf 51131384569883)) (node (lf 11879653543) (lf 12617996333166656798742) (lf 3227973) (lf 11879653543))) (node (node (lf 5033517067) (lf 12685058227) (lf 15101296856) (lf 86871887822876)) (node (lf 118209782210711) (lf 16980091037) (lf 8657969257) (lf 131955757547606)) (node (lf 157236471259162) (lf 1504253957890457670) (lf 3162371) (lf 157236471259162)) (node (lf 102816082665643) (lf 123709622509769) (lf 3424599) (lf 102816082665643))) (node (node (lf 783713206178758790) (lf 1396146124410372118) (lf 1612345298024710182) (lf 113260301500446)) (node (lf 17044376608779) (lf 56630151012359) (lf 16443662515) (lf 138553498501216)) (node (lf 123705863938201) (lf 63228026200147) (lf 3440927) (lf 123705863938201)) (node (lf 12684992683) (lf 121510733439179) (lf 3342691) (lf 12684992683))) (node (node (lf 14161436819) (lf 12416622745) (lf 128108541313192) (lf 113261912113206)) (node (lf 120407194837147) (lf 15638012103) (lf 138554908508340) (lf 120407194837147)) (node (lf 56628003266567) (lf 1744981) (lf 3277107) (lf 56628003266567)) (node (lf 96768768688294) (lf 68725718605853) (lf 3539315) (lf 96768768688294)))) (node (node (node (lf 10134610055) (lf 102816485367955) (lf 6510338135) (lf 100065759117336)) (node (lf 47832447049751) (lf 68723570860061) (lf 139104396091627) (lf 119860592590926)) (node (lf 121506840682651) (lf 981897982156300426) (lf 139104127525053) (lf 121506840682651)) (node (lf 15637815465) (lf 14564384967) (lf 3211591) (lf 15637815465))) (node (node (lf 13624270987) (lf 12416622741) (lf 1859683) (lf 117658213859356)) (node (lf 7896026205551489900678) (lf 12416589985) (lf 16175169712) (lf 123159932829786)) (node (lf 88521357615247) (lf 13893189774) (lf 3350935) (lf 88521357615247)) (node (lf 102816082649227) (lf 123709622395033) (lf 3359067) (lf 102816082649227))) (node (node (lf 1812127763) (lf 12416639143) (lf 128108608413863) (lf 126454441230366)) (node (lf 50029725442067) (lf 118211393167559) (lf 16309313715) (lf 1884262)) (node (lf 434221) (lf 63228026183699) (lf 3178789) (lf 434221)) (node (lf 15906250925) (lf 120960977617098) (lf 3309929) (lf 15906250925))) (node (node (lf 46731190542357) (lf 1414163272303001642) (lf 1630362445917470794) (lf 126456051843126)) (node (lf 102815008776339) (lf 50033081294923) (lf 1892567) (lf 102815008776339)) (node (lf 96218610196615) (lf 14564368595) (lf 3506487) (lf 96218610196615)) (node (lf 11879702701) (lf 123709890978005) (lf 3187075) (lf 11879702701)))) (node (node (node (lf 13355901063) (lf 133603213598867) (lf 6376087631) (lf 119856968712216)) (node (lf 87421443301511) (lf 16980091067) (lf 139104127639725) (lf 131955220676686)) (node (lf 6936696433977169445004) (lf 7315497035) (lf 139104060407996) (lf 6936696433977169445004)) (node (lf 32438747504683) (lf 14430036119) (lf 3244363) (lf 32438747504683))) (node (node (lf 112161729912970) (lf 9002857885867424759956) (lf 15705358563) (lf 128653330300956)) (node (lf 828750302635278484) (lf 12349472928) (lf 64329148424243) (lf 133055537627226)) (node (lf 87971601760398) (lf 7584096335) (lf 3514795) (lf 87971601760398)) (node (lf 837765199746654346) (lf 1008925627905540248) (lf 3318163) (lf 837765199746654346))) (node (node (lf 10403094675) (lf 1515577) (lf 15503777959) (lf 1294366)) (node (lf 32437673615379) (lf 127007083520135) (lf 68727329415253) (lf 1917034)) (node (lf 1482925) (lf 120410819158163) (lf 3326245) (lf 1482925)) (node (lf 20267261994) (lf 120410617757850) (lf 3457387) (lf 20267261994))) (node (node (lf 954862087519248530) (lf 103916399648939) (lf 130307900334283) (lf 1490998)) (node (lf 120409073901723) (lf 58829174300683) (lf 2072701) (lf 120409073901723)) (node (lf 127005338427527) (lf 16443449557) (lf 3440955) (lf 127005338427527)) (node (lf 16174686383) (lf 139103053766869) (lf 3416479) (lf 16174686383)))) (node (node (node (lf 335897) (lf 1089973376486105234) (lf 6375989279) (lf 131951596797976)) (node (lf 100615985488019) (lf 12685058205) (lf 1080994218401956012) (lf 119861129461846)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 8658067569) (lf 8117414157133615890572)) (node (lf 58827831894059) (lf 48934106603545) (lf 3490127) (lf 58827831894059))) (node (node (lf 96217938911367) (lf 30239992635415) (lf 56631493189671) (lf 138548935098396)) (node (lf 972878685320454294) (lf 1745101) (lf 1666395641519685682) (lf 128657893703776)) (node (lf 10805829785) (lf 925773) (lf 3375389) (lf 10805829785)) (node (lf 1053944579064422538) (lf 12765570287955625001034) (lf 3490145) (lf 1053944579064422538))) (node (node (lf 12013723795) (lf 101717107974297) (lf 197919610052648) (lf 119858445107246)) (node (lf 50031738707979) (lf 963883583378350214) (lf 139104664330421) (lf 1982578)) (node (lf 56628003282983) (lf 981902380739747986) (lf 3440943) (lf 56628003282983)) (node (lf 97318524510351) (lf 68725987057755) (lf 3482023) (lf 97318524510351))) (node (node (lf 17044108140551) (lf 846779546229620890) (lf 129758144512170) (lf 123157785346106)) (node (lf 8043492070650799079562) (lf 12175328519691929477130) (lf 68727329366109) (lf 8043492070650799079562)) (node (lf 1384489) (lf 16443416725) (lf 3350935) (lf 1384489)) (node (lf 1466419) (lf 123709890928797) (lf 3441023) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b6c36283370d35 0x1b9e2f6855e8dcb 0x11a374c02d065d 0x36c33f46eb805a) (w 0xeae1d582c08ddb 0x14ee29d85f90a39 0x14742dc85fb0bf1 0x15ce2fd85728bf3)) (q (w 0x194a365c3410d95 0x14d42e546ef8682 0xc1c1e745cb888e 0x1bce161832a8de3) (w 0xcaa37ac2d90655 0xac19746f785b6 0x1bee18483d30df3 0x7b237ec5390a99))) (q (q (w 0x5940ea46ff8362 0x1c0e1a086c48e03 0xd0435a47058db6 0x1c2600883308e0f) (w 0x18e2385c2150501 0xd04386c6b507c2 0x180e301851c8e1f 0x153428e85390c09)) (q (w 0x15842ef85488a9b 0x1c4e1a086848e23 0x1a7a38ac097026d 0x1aba38bc40d081e) (w 0x1c5e38b86a1082a 0x192a38cc0db024d 0x193238dc40d0826 0x1c6e38d86af0832)))) (q (q (q (w 0x191438ec19f03ad 0x85c00446418c82 0xb9c22784668e3f 0x1c8e11884e68e43) (w 0x144a392c2250431 0x4da393c1c70392 0x123c25547298286 0x1cb60a5842a8e57)) (q (w 0x562397c48f08f9 0xebc216473184ce 0x17d42fb85ba8e67 0x1cd604d81368b77) (w 0x16fa39bc0450269 0x177c2ce45bf8b82 0x1ce60fd82b68b3b 0x5622cfc5c10b3d))) (q (q (w 0x72c0fd873b8542 0x15aa39ec2b70566 0x1054325473f8a66 0x16be2fd85ae8e83) (w 0x14dc2bd47438b72 0x1d1e2fb85748e8b 0x1d142d947498a8a 0x1d2e0e582a88e8b)) (q (w 0x155c15c852f0b15 0x1d3e1ad80088e9b 0x10aa2ffc5ff0a39 0xebc1d682c10802) (w 0xb023a9c42d0ea3 0xad23aac40107fa 0x1d5e1528517039e 0xf4a3acc2690e61))))) (q (q (q (q (w 0xeaa3adc3f90602 0x11434743a5874a 0x106c34f43ab8cbe 0xec347465f882e) (w 0xfcc215475d8012 0x1d8629a85608ebf 0xec348476383b2 0xec00447658012)) (q (w 0x1d9e3b2840f0d1a 0x1da6208841b0d41 0x24c04d87678ece 0x1dae09f81350266) (w 0x1db634880450cc1 0x4023a7c74f07ad 0x1a32080c103000e 0x1922081c647083a))) (q (q (w 0x40e081841f0836 0x3c43b7c0f50011 0x1dce29b856e8ee3 0x169a3bac54b048a) (w 0x1de62a387778bda 0x17ec2d1477b870e 0x1df639f85468b47 0x18023bfc05d0161)) (q (w 0x158628e85610bbe 0x26405b478183b2 0x14e42b2478384c6 0xad23c2c1d90acb) (w 0xb023c3c2a503de 0x14dc2a5478987f2 0x152e02281388a6f 0x4d23c5c1f302b1)))) (q (q (q (w 0x5623c6c0f30076 0x1140f4478f83de 0x82429485668f23 0x160c15c42098aa6) (w 0x159e13481588a53 0x14be0a8852f0aad 0x4d22abc06107a1 0x24c09947938072)) (q (w 0x103c326479581de 0x7cc3c74797883a 0xac40e282808f1f 0xa5c14147998526) (w 0x1e7607b81388f37 0x1e7e33f840f0cf5 0x196a3d0c1af0011 0x223d1c03b0072))) (q (q (w 0x79a3d2c0f301de 0xe409c47a78362 0xac23d5c0f30f53 0x1d1c2b447ad83ee) (w 0x1ec612382710f5f 0x16c23d9c43508fd 0x1ede2d287b58bee 0x10aa091c6fd0245)) (q (w 0x16742a447b98eaa 0x1ef629086c48f77 0x12ba3dfc5230d89 0x1b9c2b547c18932) (w 0x10aa373c1d90ad7 0x1f0e022832f0636 0xa943e2c1f90569 0xdf408a80768f8f)))))) (q (q (q (q (q (w 0xbc02341158466 0xb023e4c3310656 0x1f2e215832b0636 0x4523bdc77b0251) (w 0x2fc214805580aa 0x44403b41158182 0x4cc1bc823300ae 0xacc04c8783022a)) (q (w 0x1922088c2630296 0x106434f41158e82 0x79a08ac115083a 0x1ae23a0c4af0392) (w 0x1a6a3c1c6570832 0x1aaa3e6c657083e 0x1da3e7c657083a 0x44e02b837d0226))) (q (q (w 0x1e5c35084130c91 0x1f4621886be8f2f 0x4a23e9c22900ed 0x7aa3eac1d90e22) (w 0x18d23ebc16d03e6 0x1f66340864f0192 0x1b6a3edc54d0251 0x82c14047bf8f7e)) (q (w 0xba425847dd8522 0x1b1c1f386ae8fbf 0x118417547e18c66 0x1f9600b80088fc7) (w 0x17ec2e947e78662 0x17ee16e83308ba7 0x9ca3f4c45b0961 0x9aa3f5c28f033e)))) (q (q (q (w 0x1b123f6c15302ae 0x18c10e47ef881e 0x178a3f8c281050a 0x15de2bb85e38bda) (w 0xcc23f9c1910961 0x10c19847f585b6 0xc6c18847f785b6 0x1143fcc3d107ae)) (q (w 0x223fdc1d30756 0x59435847fd8082 0x174c2f947ff8cd6 0xe441eb45d388de) (w 0xb6c19948018656 0x104c32b48038012 0xdd41cc48058d8a 0xf4418083290816))) (q (q (w 0x284078835b07ae 0x202611682a8900f 0x22405c3410d4d 0x203e052880d8142) (w 0x20461eb81390612 0x3c407a87f50011 0xb9c22584669027 0x13bc27586cc8897)) (q (w 0x12bc15d84a08d9b 0xcc240ac4b108ce 0x2943b74817802e 0x1dbe09b813500ba) (w 0x2066112822d0505 0x4ca39ac13f0e69 0x28407888070276 0x201e01d80410012))))) (q (q (q (q (w 0x204609c83951021 0x1aac35c88071026 0x103420888050d36 0x902403c7ef0d8a) (w 0x15ac0ed48138ad6 0x206e0e381ba8ad7 0x206a40ec283050e 0x206e1418287005a)) (q (w 0x207e34884170d5d 0x153c293c5ef0a4d 0x6842a7c1510002 0x103c35541a18332) (w 0x1b9e37382409043 0x1fe2411c5f70bc1 0x24078882586b6 0x1da401c803f0d5e))) (q (q (w 0x1db43308323082e 0x3c41ad87fa8edb 0xeac32d803f0012 0x11433143ab8f46) (w 0x1fee27786ce8f47 0x121425548278d56 0x20ae2ae81da9053 0x1aaa1d5c3ab0c8d)) (q (w 0x13ac355482d89de 0x1aa2418c6df105f 0x19d2419c66909da 0x19d641984f309d6) (w 0x22419c309065d 0x6ea41ac0a3013e 0x7141584837838a 0x6fe0df81bb0526)))) (q (q (q (w 0x20e612382051061 0x6f241dc18b02f9 0x20f60f581ed03de 0x20ae2ba85311055) (w 0x7dc258483f84e6 0x210e00c83309083 0x155e07885570271 0x20aa422c76103a9)) (q (w 0x1572415c26f02ca 0x21262ba88478bee 0x102a425c8331069 0xaa4158440b86e2) (w 0x54c0aa884d83f6 0x1a240cf8662909f 0x1b14208869a90a3 0x215607b83d090a7))) (q (q (w 0x207c20684110d1d 0x215e20686b8903f 0x81413a48598d8a 0x14e629c857c90b7) (w 0x1d3a2bec30710a5 0x10e23a7c3070082 0x217e195885d88a2 0x218638b84f30cd5)) (q (w 0x1ada431c045065d 0x111a432c71709d6 0x10409b486782ca 0x1d94185833290d3) (w 0xe5c05280a1101e 0xcc241486b8646 0xc1c199486d8062 0x21c6183832e90df))))))) (q (q (q (q (q (q (w 0x1b02400c3071001 0xbc24148738676 0x103c3464875805a 0xd0434b48778d22) (w 0x8143cd867e90f3 0x123c23f487b83fe 0x19840b286e690fb 0x1b9e24788728cc3)) (q (w 0x2162330c87b0cc1 0x104c323457d8afa 0x107c32648738822 0x1442439c8730d22) (w 0x6c40f4487b89aa 0x1354144851490ff 0x220e24785109103 0x1d3e408803b0e9d))) (q (q (w 0x200a442c3410c3d 0x1d3c43680f1025e 0x1b14208869b0872 0x200e2be84ef09d6) (w 0x200e40188210d89 0x10e423e848f0ddd 0x13ac2be88070826 0x2012410c79709de)) (q (w 0x13cc33b48039006 0x221e362840f0d56 0x6da444c18702f5 0x1e3c3b783d30056) (w 0x10e4241847d0a1e 0xa5c15284eb09de 0x222e15b82b30542 0x6dc446c03f0011)))) (q (q (q (w 0x203c09980f701e2 0x11f424b876f005a 0x13ac27784390906 0x222e12b888a8edf) (w 0x223e018802d0269 0x2084445873d1015 0x200c12b857d100e 0x13c421c440f881e)) (q (w 0x103c362480389da 0x1e940db440f90b2 0x4dc0188041008a 0x114330480b8266) (w 0x1b0c405832f025e 0x103c435866d0d7a 0x120c279881f0e36 0x13ac21c847d092e))) (q (q (w 0x201c2be871709de 0x217c241440f90ae 0x15f442f46618afa 0x143c14181b68e37) (w 0x198438d847d092e 0x1d3c3b3835d00ce 0x10402283d707a6 0x15f4403812f0076)) (q (w 0xfdc3c44661881e 0xcba3a7c3cf0e37 0xf5a330c57d0cc2 0xb561c882d50ee2) (w 0x1b9a3c4c8790d21 0x123c33087890822 0x13bc21c880708fa 0x21da373c57d09d6))))) (q (q (q (q (w 0x198437387698ed2 0x1b1420986ee8cc3 0x13ac21c847d091e 0x201c2be879709de) (w 0xfdc16044138cc2 0xe441678495079e 0x13ac21c833308fa 0x201c3cb887309de)) (q (w 0x1da2330c40f0afa 0x1f9419986e78ede 0x4d409b80f501e2 0x103c2be88070cc2) (w 0x1b9c40346618826 0x1b9e209840f0afa 0x3c41eb80610265 0x1b9c020876f0ece))) (q (q (w 0x104c207857d100e 0x1bdc43944138cc2 0x1b9e2be84130f2e 0xb0437bc2cf0655) (w 0x241ad83cf07ee 0x11f401684950dce 0x13bc27584390906 0x1984209879710e6)) (q (w 0x103e403857d081e 0x104e0ab84e50e4d 0xa122bec37709c9 0x8ac28a4661852e) (w 0x178642385e08dcf 0x12ee25d848510f5 0x206c14282990439 0x1dbe07c83d08ecf)))) (q (q (q (w 0x14422efc5df0bad 0x7a23c4c517046a 0x7a23cbc1c70396 0x540be47e5830e) (w 0x202e0f481ed030e 0x206e41e803103d9 0xfdc1fc82d50581 0x201c197881f079e)) (q (w 0x139216ac391100a 0x208628b8511046a 0xf2c15f8857863a 0x103c403881f0622) (w 0x215a42fc03309d6 0x201c18982bf0636 0x2242bc4eb081e 0x215c078885f05b6))) (q (q (w 0xe5c09c82d50066 0x81413842d5900a 0x215e0cf847285b7 0x217e16a833110bd) (w 0x207a430c40d10c1 0x214a435c2d50662 0x201442f886b1022 0x217e2fb85d49023)) (q (w 0xb54408833310a5 0xb54197876885ab 0x21ae11382189023 0xac2439c37306c1) (w 0x17c3f3487784c2 0x222e168833090f7 0x144a43dc87b0505 0x8ac10e4891852e)))))) (q (q (q (q (q (w 0x4e4184887a9127 0x1c5c402881101ee 0x2243dc2d50ed2 0x225e04b88958126) (w 0x21ee403829710f5 0x1c5c3b483090fcd 0x20c244cc2d51022 0x11d444dc8270862)) (q (w 0x15a429885d5113b 0x1974445880a913f 0x1c6c44f8195033e 0xbb440388990aae) (w 0x21ec3cf840f0d4a 0x204438b87691096 0x155e16a87ef100a 0x56c0b2883d0cb9))) (q (q (w 0x103c41385571072 0x19a403d887b0f3e 0x1c5c3b483091096 0xb543f788051022) (w 0x1974421881a8aaf 0x752405c6a5033e 0x175c44e483982b6 0xa2413985790a6a)) (q (w 0xc2407880091016 0x4e406187170ed2 0x21ec3cf88050aae 0x103c16a87ef0d4a) (w 0x20c2425c81105da 0x14d42bc888710b6 0x145c24284730bae 0xf2c004880b1096)))) (q (q (q (w 0x155c09c80c301e2 0x1fbc352887b0f3e 0x1da440882ed0612 0x103c40382d50e2e) (w 0x118425542d5900a 0x155e42385d48a6b 0x201a2ebc47503ae 0xec3fe47178cc2)) (q (w 0x13ac27987668ed3 0x19e4208867e8ecf 0x24015803b0ece 0xb54402840f100e) (w 0x1d94206875c8f3f 0x1d7640f83230082 0x1e7c20880410cf1 0x1e7e16a88050cfe))) (q (q (w 0x1d743cf80f70ecd 0xb54402840f100e 0x1c5e38b86888ebb 0x3bc33e840d0cfd) (w 0x1d7438bc71701e2 0x74c3558805033e 0x1d7620786d7032a 0x1b623b3c40f0dad)) (q (w 0x10c424284ab0682 0xba42ea847508e6 0x1dac2ae83b90a62 0x143ae84eb0e02) (w 0xe6440383f705da 0xf4418d83110652 0xf5c16a8007081e 0x1aac1ad88050142))))) (q (q (q (q (w 0x11cc41486ca8773 0x75c2ae85310baa 0x1dae403871b05d2 0xee433a84310bad) (w 0xbb43ae84ef0ed6 0xc6c18883290732 0xb54003840f07a2 0xd6c40280a107ae)) (q (w 0xee63b386c50d56 0x1d9e35e840d0d61 0x21623b5c8610cd9 0x103443243b98772) (w 0x14c42ba885b0d86 0x1d9c3b587010aba 0x20141dc80c301e2 0x1aac27584ef09e6))) (q (q (w 0xee640287170eba 0x104c38bc37b0a2d 0x71c209c7270392 0x201c00383b90376) (w 0x74c35584eb081e 0x2402088528773 0x204a3aec80505aa 0x214a3b3c70102ca)) (q (w 0x1d7416a88050076 0x1e8c1d543b98772 0xee43b6840d0822 0x2014090840f0d56) (w 0x75a16ac7ef05aa 0x16521d5c5310aba 0x50c09943b98bde 0x104618383d6881f)))) (q (q (q (w 0x14522cac0410e29 0xb9c0c94715852e 0x1dae24385068ebb 0x172423a8325088d) (w 0x157c29885330baa 0x10c40cf81db0aba 0xd661ac83d6864b 0xb02298c5ed0b91)) (q (w 0xdd4160453387e2 0x17561f883ce8b93 0x12ac257818f08cd 0xe8c1d382c08edb) (w 0x1fbe09e842a8f3f 0xf421d5c3ab0ae9 0xfbc29945758636 0x12ee25d846e900b))) (q (q (w 0x141a403c1b303d9 0x11ca28dc51b0ba6 0x1d840eb45d38bbe 0xadc11682b49017) (w 0x5540ab81fd1023 0x429385829027 0x89c15945278572 0x153a10cc7250432)) (q (w 0x139a100c2010406 0x1ae2101c50d046a 0x9aa273c69b082e 0x143615a82b3031a) (w 0x1ad22c1c1430855 0xed4216481f8676 0x1a32414c2bb057e 0x197e32f868f082a)))))))) (q (q (q (q (q (q (q (w 0x211e09a805d0e51 0xa12425c215050d 0x1d340a848538526 0xadc0e582b28e9b) (w 0x67c1d5827290b3 0x21861bb851090b7 0x219634a841b0d49 0x196e32d841b0cb9)) (q (w 0x5942b5c56b048d 0x1d763ae82e28cbb 0x1e5243dc2e505bd 0xc1c19548878282) (w 0x22661f985149117 0xf5a104c20902a1 0x20c09245758aea 0x17dc2a2489d883a))) (q (q (w 0x17e62fc8422913f 0xefc450c7b50bf9 0x14841ef88a38a3a 0x13bc21c48a5881a) (w 0xbd429348a789d6 0x1d2413942ef85de 0x22ae064889d1153 0xf441e780330621)) (q (w 0x90c3be8128915b 0x8ac26584e4915f 0x22c618f84a08997 0x12b2459c0f70505) (w 0x36c09248b583f6 0x22e60a282b2916f 0x22dc2d8c89f0b61 0x149a44fc0db0786)))) (q (q (q (w 0xb021a2c34b068a 0xf0a1a5c3af075a 0x22c245dc2f30196 0x22f625884ab039e) (w 0x22fe11582350501 0xf0a460c0c90249 0x1f940f648c387be 0x231601986f88fcb)) (q (w 0x1d0e1e087430845 0xbf4296857f0b31 0x125423e48c78002 0x90c3b985aa892b) (w 0x17b42cd83268ee7 0x1de4094459b8b4e 0x153409245a7870a 0x162e2c582b89193))) (q (q (w 0xaca465c3d90bf1 0x17f428e48cd854e 0x23461f685f8919f 0x17f2469c2951171) (w 0x4e22fac5f50bee 0x52c3a945fd8076 0x16ae2e085aa91ab 0x17d628e85f50a0d)) (q (w 0x9d446bc5390c09 0x4fc09948d98a3a 0x15c62c0857091b7 0x160628e82430c0a) (w 0xcaa46ec02f0269 0x9c246fc32f0026 0x1fcc15848e1851e 0xada472c1fb11c7))))) (q (q (q (q (w 0x239e0fd84b10322 0xaca474c1fb0569 0x25c05c48eb8296 0x23be0a588e691db) (w 0xb8a478c39b084d 0x492479c32b11be 0xc7c21348f5811e 0x16f43bb838491ef)) (q (w 0x161e2c382b88b7b 0x23ca47cc0db04e9 0x23f616088fb8606 0xf0a2eac3050ba9) (w 0x162415c48ff81b6 0x24060a1842c8b13 0x117a300c6010a39 0x6162208447030a))) (q (q (w 0x16ca220c1c5095d 0x3ec1eb45b38b82 0x235e46b851c9207 0xc3a220c4410901) (w 0x241623f847d006a 0xac246bc8d704e1 0xe6c21649078512 0x147445083c09213)) (q (w 0x10ac1ba842c9143 0x243614a82829217 0x644158490f81ca 0x9dc0e381b69223) (w 0x1f4e02c87d29227 0x1f8a101c37b0405 0x106445b47e385a2 0x245601c8806916f)))) (q (q (q (w 0x20ca461c40d1185 0x10343a149178076 0x14ae29580008e87 0x14a000c52d0001) (w 0x15440a840538a7a 0x14f62a981508a5b 0xae20a8c55502a1 0x181428e42b98b0a)) (q (w 0x154630385248a3b 0x1502292c6090a49 0x17b402945418bee 0x150e2e0854280a7) (w 0xae22a9c5ef0b19 0x17ac29642b98be2 0x15562f585868a5b 0x164229ec5dd0a79))) (q (q (w 0x16dc29545858b6e 0x161e2db85888a57 0x1c82000c57f0001 0xdcc265457f8316) (w 0x162620e88f48997 0x12c22c6c419113d 0x12840e7815308ce 0x23822dbc76d0b23)) (q (w 0x92c39245c181aa 0x17ae1ec842a8bbb 0x228a2f6c7b5119d 0xc7c25745ef85e6) (w 0x17de04088ae8be3 0x3fa302c0310375 0x2072303c2830062 0x23ca304c00700ca)))))) (q (q (q (q (q (w 0x12643b647218602 0x228e04788ae913f 0x1eee19387bb024d 0xcac470c02f0625) (w 0x73c25048f58662 0x248cc4ab0962 0x21e094808d010e 0x171a046c0830fb5)) (q (w 0xb40dd491b8002 0x247e0028104923b 0x241a490c2970a2d 0xc7428b490784ae) (w 0x249612b82b29247 0xbc00182e30661 0xf02494c313124f 0x12de28285c1096e))) (q (q (w 0x1452495c493095d 0x724251492d86e6 0x24c623e8483125f 0xb02499c0110011) (w 0x161c2ed49359216 0x246c2194937891a 0x24e62ef85a89237 0xb14218838308de)) (q (w 0x2249dc34905e6 0xf34462893d91be 0x24fe0648126879b 0x122624584890e99) (w 0xadc15981cb03f9 0x1d3614482b28917 0x25060fc82930569 0x164e00085930599)))) (q (q (q (w 0x12da498c3071261 0xf0225bc3e701aa 0x145a4a1c0cb07ce 0x98c45c4945846a) (w 0x2526218846e928f 0x2084430c37510c1 0x14140e1848c9297 0x13bc3b641c38a06)) (q (w 0x253617384aa891b 0xc4221ac43508f9 0xdcc410494f863a 0x171421949518a22) (w 0x1244182847c92a7 0x161c2ed81c292ab 0x176e11584e48387 0x4a24abc3cb0505))) (q (q (w 0x16f42114959811e 0x256e261847e8b7b 0x8724aec3ed0845 0x2586142895f844e) (w 0xba43954963850e 0xf4c032836092cb 0xfc418285d512cf 0x52421545d5857e)) (q (w 0x25ae174891892d3 0xb141c1496d885a 0x1826033860892df 0x3024b8c47909a5) (w 0x15615980bf00aa 0x25ce15d84611231 0x20824bac9650859 0xc441e949778932))))) (q (q (q (q (w 0xd8400380650623 0x118421c4979915a 0x25ee247872b120a 0x11f4241831f125d) (w 0x14b42ad81a4925f 0x14b62dd8506834b 0x12ea2adc4990a21 0xf441e9834305da)) (q (w 0x16ee248847c8977 0xf3a4bec4910955 0x1ec3ed496792ce 0x1256182849492ff) (w 0x260624b829b0a2d 0xbba4c1c3f3084d 0xd244b742ef8112 0x26160e8851492df))) (q (q (w 0xf3a4c3c0810249 0xa124c4c31f063a 0x126c289498b81ee 0x263e14982b0931b) (w 0x12da379c2ed0de5 0xafc4b344b7851e 0x23ca4c8c931125e 0x1bc24c9c32b05ca)) (q (w 0xc044b3499586de 0x940278592932f 0xe0c1df83c1001a 0x7240db404f870a) (w 0x266624b85128b27 0x21a4cdc2bf132d 0x26424cec127018e 0x341664991860e)))) (q (q (q (w 0x13a006c3850706 0xc640e1404f8692 0x1ba424141c38a06 0x26524cfc30b0dd3) (w 0xb44195499586ea 0x16ee18185ba9343 0x1bc41e980650799 0xae42c743cd860e)) (q (w 0x163e15e84068573 0x1caa378c2970501 0x17a426c49a38892 0xc6c2e444d98b0e) (w 0x88c1b684d88b93 0xdb6185832e8447 0x88e28382230a05 0x140e1ae80f907ad))) (q (q (w 0x23ea2f4c31d0955 0x218416048fb8576 0xcc24d2c48f12ca 0xb6616c86f511c2) (w 0x238619980330269 0x16424d3c08f116d 0x17a448c4591863a 0x16462c8876c8bd3)) (q (w 0x22d24d4c13b0569 0x85c14348b588c6 0x168c2d7804e9357 0xf42027c4230b72) (w 0x16ac2f245af86ae 0x25de15f89768bcb 0x127a4d6c18702f1 0xb4c19849af857e))))))) (q (q (q (q (q (q (w 0x26ce1a483849363 0x169a4dac3490705 0x4ca2d3c0830692 0x1d1413949b7813e) (w 0x265e1f889968e8b 0x23d24dcc2e511e9 0x26ee15d82e512ca 0x144a4dec4dd0a29)) (q (w 0x14e413949bf89ba 0x270e2b882449383 0x2716160831f0955 0xaca4e3c06706c1) (w 0x73c28949c98462 0x14b629684229397 0x27360aa815703f9 0x199a4e7c0d50781))) (q (q (w 0xd0433649d18672 0x27561a0867293a7 0x75a4ebc33b0ce5 0x274c33949d9832a) (w 0x276e0d8828693a7 0xa1a4eec28f0a0d 0x36400049df836a 0xffc16049e181ae)) (q (w 0x89c14349e38806 0xff428b49e5850a 0x27a6076828493cf 0x26b600881e11359) (w 0x1d0a4f5c1f703cd 0x6c4142474387c2 0x27be0f881e893db 0x7b24f8c03d0665)))) (q (q (q (w 0x7b24f9c7e502fa 0xdd429949f58032 0xf4c03283ce8a67 0x27e60de81e693ef) (w 0xf423bdc0830ef5 0xcc24fdc37506de 0x134c27a49fd808a 0x166c4b749ff886e)) (q (w 0x1edc1c1459b858a 0x8441404a01878a 0x281600c89fc9407 0x120c23f831d061d) (w 0x27cc50281ec940f 0xaf41db4a05808a 0x9a415b43b38766 0x282613382b2876f))) (q (q (w 0x85c1414a0b853e 0x283e14f82b2941b 0x28460e581cf0a2d 0xe5e00b83970159) (w 0xa02509c17103cd 0x75a50ac28500c6 0x49a50bc5ad0aca 0x139250cc0cb0832)) (q (w 0x12ba1b9c4c506e6 0xd043264a1b83ee 0x11c1974a1d8ca6 0x288638d83d0943f) (w 0x22511c96b0b21 0x7c42574a25801e 0x28a62ab81d4944f 0x1e142e64a2b88e2))))) (q (q (q (q (w 0x15940ed4785888e 0x28be02f8008945b 0x1a42518c8c50271 0x6bc4b14a338676) (w 0x28de02287f4946b 0x2112470c03b11c1 0x21241374845833e 0x28ee0c682b29473)) (q (w 0x164e241859308f9 0x75c51ec55708e5 0x29063b18578947f 0x4d2521c0a10265) (w 0xc1c2414a4581ea 0x59c0af854e948f 0x144c18f840682bf 0x81425f41678a2a))) (q (q (w 0xae615c82ca9493 0x902165c823097d 0x7e44c74a4b840a 0x293e0e884a2949b) (w 0x1e1251cca3903b5 0xdc41e947858586 0x2b2528c90306c2 0x127a529c003000e)) (q (w 0xdc41b04a55839e 0x29660b286bc94af 0x296e48c82e70661 0xaf41fb892d1441) (w 0x288602085fa925b 0x11c224ec49d0a2d 0x1acc52ec19f0862 0x29860a182d494bf)))) (q (q (q (w 0x1022531c4150d71 0x2996215890b1052 0x1d52533c8350229 0x26e43aa4a6985a2) (w 0x29b621582d494d7 0x87a537c2e705c5 0xb941714a71844e 0x29d6071813494e7)) (q (w 0x29de23f831d0905 0x1b0253cc33b0cf1 0x75253dc6970672 0x5943c045618ac2) (w 0x296652c866c8f03 0xa1253ec6cb0d79 0x293e53b847f149e 0x29fe04b803f026d))) (q (q (w 0x7a40f3802b1265 0x2a061428a151267 0xd8a541c33b0c8d 0x13921b1c3c906e2) (w 0x145c542c51306f6 0x2a0e5418652950f 0x2232544c0ef0271 0x724257488d8072)) (q (w 0x44022817a9517 0x2a3e03383d6951b 0x79a548c22d0501 0x2602549c18d0312) (w 0x260614d8497150a 0x724542c24d0501 0x2a5e14d87f0952b 0x139254cc37106bd)))))) (q (q (q (q (q (w 0x1c9c0e487178e2e 0x26164c285108e4f 0x1b6a54dc3390d39 0x126c5134a9d8676) (w 0x2a8601f8138953f 0x2a8e0d387970509 0x138a548c2251521 0xce443c44e38e2e)) (q (w 0x21e61a086388e2f 0x2a961ef83e10c7d 0x18aa53cca790d09 0x12b2553c67f07c2) (w 0x6240be4aa9891e 0x2aae0f481e7007e 0x1ee621683a70f71 0x290a556c0e11485))) (q (q (w 0x2945504a4381de 0x2ac618e879e955f 0x1a3a559c21d0505 0x20645594ab58672) (w 0x2ade19c869a9567 0x2a9431883ed0d75 0x2ae61a086da954b 0x3cc09a802d0509)) (q (w 0x2af6218866e9577 0x127a55fc2910565 0x144c0d88ac1863e 0x8c45488ac38a2a) (w 0xa44107827e958b 0x77c0f781f302b2 0x464190803684ff 0x6c45034119822e)))) (q (q (q (w 0x2b1e00a81368643 0x2b261488a910565 0x27fa565c1b10905 0xaf42044acd89d2) (w 0x77c15a4acf8576 0x1f8655287e095a3 0x24d4569cacf0855 0x2b5e243865095ab)) (q (w 0x2b062898ac10a29 0x2b141594ad98462 0xf2454c4ac58522 0x7aa54cc4d309d6) (w 0x56200ac00f002a 0x2b760fa8adb83e2 0x2a4c0f5802d0379 0x2b7e0c6818902a6))) (q (q (w 0xac24f4c29d13d1 0x25144414ae1852e 0xcc07e4883891e 0x2b8e0fd84b0928b) (w 0x2b82572c1f50961 0x123c2894ae783f6 0x2bae2b285ac95d3 0xf0a576c2f30c95)) (q (w 0x2b3c2134aef85e6 0x2bce07683d095e3 0x64457ac2e908d1 0x2be60cf847095ef) (w 0x18023dec7bd0dc5 0x18522e5c4310b96 0x273a57dc60f09e6 0x7442574afd8692))))) (q (q (q (q (w 0x188c1d086c495ff 0x7cc13082b69603 0x2c0658086aa9607 0x2c1630983a10d19) (w 0xcde582833714f5 0x29ee0f782a50561 0x2fa583c02d03cd 0x2c1c0f540bf8132)) (q (w 0x2c261a5842c960f 0x7ec585c1f902b1 0x26cc2f284c0961b 0x62c0f545e58692) (w 0xaec52d4b0f831e 0xaec189832e94b7 0x2a2654480089623 0x2a2654480f30271))) (q (q (w 0x2c4e1ec83d10fc1 0x10b258ac3f50855 0x237c50f4b178f3e 0x2c6626f82c0943f) (w 0xd8a58dc3a70a65 0x514505436380ca 0x2c763a982d49417 0x1daa47fc41911fd)) (q (w 0x10544d9476b8a3e 0x22ee20b88ba9367 0x49a4a1c4191285 0x106438c4b1f883e) (w 0x25be20b896e8e33 0x26024acc41d12b1 0x55c562498182ae 0x1c8615d8720958b)))) (q (q (q (w 0x169a500c4151401 0x10743bd44198832 0x21e20e80868b4f 0x2ba027c40d009d) (w 0x26d2055c0ab000a 0x1c51a40af882a 0x17be20b85ee8ef7 0x166a4bdc2bb12f5)) (q (w 0x106c49d459b8836 0x26d60e4849e9277 0x28d622984cf0871 0x176a4c7c7ed131d) (w 0xf2c18945db898e 0x1407e4b218066 0x38408c40fd8006 0x1ce003829f00e6))) (q (q (w 0x247a08cc3d907a1 0x2c8e09c891f8006 0x20ea592c7ed0561 0xac2227c019089e) (w 0x564593c25d0542 0x2cae19c862c9653 0x79c58381c90379 0x2cbe12e82b0965b)) (q (w 0x9740ac4b3182b2 0x2bc259ac2611667 0xb142224b379116 0x166e179859a9673) (w 0x29c259dcb2d095d 0x14007825509da 0x2cf607089b694e3 0xcba59fcb1105c5))))))))) (q (q (q (q (q (q (q (q (w 0xcec34d4b41806a 0x11f401a81b69687 0x7140db4b4588fe 0x10d63d98435006a) (w 0x144a3d9c13b1199 0x4ec50748cd89ca 0x2d2602089b0968f 0x22106c20d04a9)) (q (w 0x87c12a4b4b8146 0x2d3e01e8008969b 0x128a5a8c043102d 0x2cca53bc47f14ee) (w 0x1a825a9c18d03de 0x2d5636186af1366 0xb825abc2f308e9 0xf2c23e42e1857a))) (q (q (w 0xc1c46f4b59891e 0x2d6e13b825491bf 0x12ba5aec7f304d5 0x112c1954b5f8936) (w 0x2d86087814c8897 0x2d8e149829102b1 0x1d74257847b0655 0x2d9e02e828296cb)) (q (w 0x1f745b4c6050505 0x9525b5c29102ae 0x1402e8b6d82f6 0x2dc61f9892096df) (w 0x21da5b9c48f1241 0x123c257487783f6 0x2dde3ef842696eb 0x26325bcc4650961)))) (q (q (q (w 0x12ba4c6c49b09c6 0xfcc28b4b7b952a 0x100e201879e96fb 0x225bfc1c51509) (w 0x9241404b81942a 0xcec34c424983ca 0x2e0e0d8847e8d33 0x1ae25c2c20b02b1)) (q (w 0xac25c3c63d07ce 0x2e2614887dd03ba 0x2854142803301fd 0x2e2e04189b28067) (w 0x2a3e07c8a8f0505 0xcb25c6c1b11501 0x314000432d88aa 0x1fc00040c7818e))) (q (q (w 0x1fe012810c8003 0x240a22ac17304a9 0x7f41584903861a 0x2b660ab8ad8971f) (w 0x2e4626583630a29 0xa4c0d6870b1301 0x8c44da8512835b 0x644234826b0576)) (q (w 0x2a1c4d784e488d3 0xf2c01949819582 0x2e4e5b082b2935f 0x2e564c081cf150d) (w 0x2e5e53b81cf08fd 0x12ba08cc3430231 0x118c0c94b9983f6 0x2e6e0f98a128327))))) (q (q (q (q (w 0x23ca5cec2c50c8d 0x12142fa4b9f860e 0x148416a8289095e 0x189c14b865907da) (w 0xa440ac81fb052a 0x17d650e864d0526 0x1560a580550851 0xada5d0c1b11735)) (q (w 0x90a5d1c2690296 0xa641414ba5840a 0x2ea648082d4974f 0x237607a88dd07ad) (w 0x2eae0fd816f03cd 0x2eb634981650ccd 0x1c7215cc36b0571 0x1d8438e4baf8aca))) (q (q (w 0x2ece06486309763 0x2be25dac1270e32 0x1c722abc1d50aae 0x75251ec19f147a) (w 0x28e22f0c4bd0bc2 0x166c33d4a39833e 0x1a0c34386810cfa 0x2ece06d8bb28b37)) (q (w 0x2ede04780810c29 0xc00881bd03d1 0x35406d86269773 0x2ee65dc817c9777) (w 0x184432280830cf5 0x183c0418668977b 0x1c4438c4669976e 0xa841594bb783ae)))) (q (q (q (w 0x2ebe5d7851c977f 0x1b3a2b0c1650ac1 0x2eda5e0c67702ca 0x1b5432a8bc3833e) (w 0x1eee20f87ba8dab 0x9125e2c51f0c01 0x3244c34bc7811e 0x2f2e0ca81d49793)) (q (w 0x250a405c80b0a91 0xd245244bcd8b62 0x2f3e0b286c89493 0x2f460ec871d0ce2) (w 0xf0a1bbc3770769 0x5bc0f547458e8a 0x2f560a1813497a7 0xfa61f583e90b15))) (q (q (w 0x221f5c30d0905 0x177c2384bd782ee 0x2f6e462800897b3 0x2f162438bd91789) (w 0x12024e0c9c10a39 0x4525eec4910606 0x21c25efc103060e 0x11b41e14be1808a)) (q (w 0xa8c0ac446d8a0e 0xadc151856697c7 0x159e0a28a0b056a 0x2c225f2c3f512d1) (w 0x282c3c74b098296 0xafc4cb45678ace 0x2f9e14f8be2932f 0x4aa3b5c5eb0ed5)))))) (q (q (q (q (q (w 0x12c2095c2730e92 0x8940ac4be988c2 0x89c11287ac97d7 0x2fbe274817c97db) (w 0x12ba0e6c1cd022d 0x445f74bf18a1e 0x2da5f7c1e903ce 0x22ea5f9c22d0466)) (q (w 0x4441d48bb8b62 0x2fd65bc82c09077 0x9025fbc3e1139d 0x89c3734bf982b6) (w 0x47e1bc811e8dcf 0x23aa1bcc20511ad 0x8c428a48eb84ce 0x6445548ade97f7))) (q (q (w 0x2ff609f83b69553 0x5625ffc6fd163d 0x1ba42c94c01854a 0x117c22146e9860e) (w 0x1f7c18f82c088bf 0x1c743524c03895e 0x58c0ae8200980b 0x12a603c197033a)) (q (w 0xa846004c09801e 0x302e12b87b29803 0x19222abc4850aad 0xdd46014c0d8cd2) (w 0x134c0328a989807 0x7140e784809533 0x30460cf826e981f 0x144a5e2c4311789)))) (q (q (q (w 0x7d45544c13845a 0x304e1188c129553 0x5b44fccb0713f1 0x305e03d80bc982b) (w 0x215a60cc3e70219 0x10143f7485785e6 0x2c760a08b1c8fdf 0x226460dc57d084d)) (q (w 0x1b8c1ef86b8983b 0x4a438881da983f 0x30860e482848e23 0x172e16285cb0dad) (w 0x108a611c04303d5 0xf43f243e987d2 0x309e1628866984b 0x2a6a614c04303d9))) (q (q (w 0x250a615cb2b07da 0x147c3604c2d8692 0x19a4042860c985f 0x123c36b4c318702) (w 0x30d629b8a189867 0x28523bcc77912b1 0x30de10e80070376 0x30825b4cb690501)) (q (w 0x11ec0dd4c218536 0x132c61083d5006a 0x3b428a82830a2e 0xf564f483fb053a) (w 0x253a4cec99d0b15 0x1b3a4a7c03508f6 0x1f4a2e5c6df0b96 0x22ec50c437f86fe))))) (q (q (q (q (w 0x22ee19c86c48fa7 0x233c3da83150785 0x1407f49e987ba 0x8ac0ac4c218006) (w 0x214642886d69873 0x12c2012c02505f9 0x202c09342fd88c6 0x2ce60b28b389877)) (q (w 0x30f61ba837d0171 0x1a5a61fc2110505 0x1302620c695090e 0x1942621c2050692) (w 0x37c29546418c82 0x19414140dd81ba 0xa040ff824681bf 0x13042bb8274988b))) (q (q (w 0x23e60cf88f88aef 0xaca623c1d10959 0x7140ac4c49827e 0x172e2e5869a9897) (w 0x2604626c1fb02b1 0x25bc3644c4f852e 0xa944c6496f8d2a 0x314e49f863c98a3)) (q (w 0x18f432b80c90fd5 0x2caa3f5c6890dc6 0x1b72468ca9b11a2 0x1a52291c5230a42) (w 0x1b4a54dc6790e3a 0x282262ac685033e 0x1b543434a098542 0x315e0648b1e8dab)))) (q (q (q (w 0x18d262cc30d0011 0x13745604a5d94ba 0x7ec5ba4c5b82ae 0x317e0fc82b098bb) (w 0x22d2630c0c91191 0x7e45af4c63891e 0x1a1438c86b496bf 0x319e04188c098cb)) (q (w 0x18e2634c3ed0c79 0x1b8a1f6c6dd07da 0xe8435643df87be 0x31a437146398c4a) (w 0x18fe50c863e8dbb 0x186a634c2610e71 0x310434e4c6b8742 0x46c1be80749883))) (q (q (w 0xc1c2c94075822e 0x46e0ab8c50822f 0x10e4628c48f1689 0x220a636c4f10236) (w 0x56412e8b6b1726 0xa5c08d8b850506 0xa0c49689c69727 0x3b607683fb15e6)) (q (w 0x73615182af0399 0x31923f5c7eb0dad 0x1aaa4e3c54d0682 0x31960468af389e6) (w 0x1b5c4288bc50db5 0x2f1637186df0d9e 0x317a5b5c20b16d5 0x7e42594c5f854a))))))) (q (q (q (q (q (q (w 0x9845734c6f8936 0x272c5604ae79726 0x266615289989397 0x26625c9c6e7043d) (w 0x138e152849709c6 0xbf24cccaa70cf9 0x319432b4aa783f6 0x31c63c4815898cb)) (q (w 0x7f2639ca0b17c5 0x21c1f44c75839e 0x3642798afb1602 0x180c2dc8537024e) (w 0x8e430886250a76 0x5ea043cc650842 0xa8c62643e98032 0x282c45c8afb856e))) (q (q (w 0x314c3444c77828a 0x314e63b854d8a9a 0x51415b89d9172d 0x271c4c88ab698ef) (w 0x13cc276880318a6 0x31540eb4087810e 0x159463981fb0682 0x51445c82b70a3a)) (q (w 0x21c63286230a9a 0x98c31140878cae 0x24aa043c08718ca 0x2ebc30e499183f2) (w 0x74c30884ed18da 0x3194442808718ca 0x153404382a7128e 0x12ee21884ba810f)))) (q (q (q (w 0x188a043c0870cad 0xcf44ce454d98ca 0x180c29b8af3073a 0x234c36e863d0bf2) (w 0x15362a68263010e 0xa0c0ca80c31875 0x17e41a083ec8c3b 0x251e14882b087db)) (q (w 0x102e1e9840b07ad 0x2676183848304f6 0xafc182892f12cd 0x24840878660860b) (w 0x2b9c0fe8c75038a 0xacc0a68ae109da 0x7ec44249c7852e 0x319421081d3138e))) (q (q (w 0x271e043854d15c2 0x2dac4418b5901fd 0xa0c0ac8b6f0062 0xa5c5268b850de2) (w 0x23241cd8c1696b3 0x19841ec80c30bf2 0x714490889106fe 0x2d640fe8c750f32)) (q (w 0x74c27684f10872 0x15344e388d315c2 0xc1c38b437f810e 0xa5c241803316b3) (w 0x6d450f871696df 0x2a1c5ca8b6f08f6 0x7ec27684f10872 0x271c469837f02aa))))) (q (q (q (q (w 0x153414b8ae103a6 0x1874385437f810e 0x221210ac297042a 0x10840e9821515ce) (w 0xdfc131854d010e 0x2132043c65718ca 0x2bec159421582a6 0x17e21bfc13b168e)) (q (w 0x15362108b010dba 0xdfe04384f306fe 0xfb230ec3310e2d 0x6da1f6c4211602) (w 0xdfc55c41b7911e 0x954008888886ff 0x13c450582b7043e 0x4fc04c8137167a))) (q (q (w 0xadc5f9874a8e17 0x4fc276870b0566 0x21c0e9837f0132 0x7e462382b486ff) (w 0x1d2e07889b68e17 0x98c043813b0a99 0x1f12426c4f306fe 0x2f8c03a47c58546)) (q (w 0x2407181350052 0x1f140ac4029967a 0xdfc426826104ba 0x1d61bf82630a9a) (w 0xa405188690e2d 0x2134279807507da 0x984131825d010e 0x56c5e5402986fe)))) (q (q (q (w 0x38e18d8b2080eb 0x2b621bfc2391861 0x2c7416a43ed845a 0x10362068bf68a9b) (w 0x29c2271c15709c5 0x17c5b3484d8022 0x1ce0ab8072910b 0x263202ac26900a9)) (q (w 0x1074451488f82ae 0x107e20f87da883b 0xa12076c29d01d9 0x50c42348a3935e) (w 0x1ce09d8072908f 0x2e2220bc41715dd 0x10542f248d384ba 0xc164aa8304882b))) (q (q (w 0x2401a833311a1 0xab414881590eba 0x94c12882870506 0x1084580813b09e2) (w 0x28c0968131027e 0xa45268087013e 0x234615684ae8bcb 0x1794155824b0505)) (q (w 0x92e0438029025a 0xac414181fb1709 0x267455b45e5949a 0x13c421c83050bca) (w 0xa4276813b01ee 0x29424aac0870842 0x1284257498d805e 0x1043fc8361057e)))))) (q (q (q (q (q (w 0xab4109898d0012 0x255448e8285050e 0x74c27680f70272 0xa4526824b010e) (w 0x244c008825492ab 0xa1a489ca070096 0x24109825500ea 0x74c43a89130082)) (q (w 0x108c2e185650872 0x1d609c84210fc2 0xa1c1098769156d 0x4e42f28075123a) (w 0x2554526824b09e2 0xa42768b010276 0x21c09f842103a6 0x179641c825480eb))) (q (q (w 0x10e4503819504fa 0x1f8421185c30aca 0x1f740ac45c38842 0x954421817a8ed3) (w 0x7ec2e1876904fa 0x293412584f10562 0x13b4580813b12aa 0x4bc09f842103a6)) (q (w 0xa4043807501e6 0x9540b981588b87 0x9e414888398012 0x3cc526824b0b86) (w 0xa4043807501de 0x293462682b08b87 0x244c13c88389227 0x3cc07785c316d6)))) (q (q (q (w 0x74c0148a4d00ea 0xa0a03ac24b010e 0x1d41558029049a 0x3dc3f085f880eb) (w 0xa4580813b00ea 0x13cc043813f0842 0xadc1488c4c80eb 0x250459a89410566)) (q (w 0xa601480750497 0xc4203ac0410e2d 0x1fe41b08371057e 0xa60148ab8849b) (w 0x22188c0f30011 0x4cc4db800f131a 0x222e1c0f7026a 0x7ec128813900ea))) (q (q (w 0x84c6278b85036a 0x198414181c50416 0x1d60438029052e 0x2dac54381cf189d) (w 0x1c3c2fc4251852e 0xc6c26f84068e1f 0x2dcc0ac847d0a26 0x10e455c81fb091e)) (q (w 0x3dc12881ad09e2 0xa5c21081d300ea 0xa457080870276 0x20e60e4815880eb) (w 0x262c5c2849b0e1d 0x2a1c58088390502 0x4fc03a826104ba 0xa5c04384210276))))) (q (q (q (q (w 0x6b40ac40758052 0xad4128826104ba 0x74c14b80750566 0x27345ca40758052) (w 0x94606a8742835b 0xdec20382bb0ed9 0x18da3a1c5170a26 0x1ada489c63b14ba)) (q (w 0x244c1f086b114be 0x2664467885f1227 0x10843a184850bf2 0x1d0e0e981ad09e2) (w 0x247627288cb0a29 0x832465c8cb0a2d 0x27c5b64955813e 0x1b9c4bc83611692))) (q (q (w 0xb042fc83d907a2 0x24b448e88cb0932 0x6b427881fb0e86 0x4fc580813b03a6) (w 0xa41588421010e 0x139428a41ad80ea 0x1c3c2fc892d07b2 0x6b463689cd1197)) (q (w 0x1d401481d30562 0x21c09f8b010276 0x127c4a841ad8842 0xf641e887170eb6) (w 0x244a3adc70f0bf2 0x266442f84af090a 0x108458085f9119e 0x12ec351491389e2)))) (q (q (q (w 0x1ec1c286a90d4a 0xb041ab821f04aa 0xd0c258818b08ca 0x178c42f897707a2) (w 0x17fc46783d90eee 0xab427889130bf2 0x6b415082a50eb6 0x4ec210813f1602)) (q (w 0x5640148075010e 0xa40d682a50542 0xf645ac83d2835b 0x74c636870f0bf2) (w 0x223c0ac43578052 0x97415588cb0977 0xa41ab81ad04c2 0x4fc580813b00ea))) (q (q (w 0x220d6c421010e 0x3d4078821f08aa 0x1aa60aa870f08ab 0x9540bd80190c39) (w 0x3c41ec8b9309e2 0x74c354870f0bf2 0x2c0409d80750052 0x4bc0968421027e)) (q (w 0x120a30ec087035a 0x87c12a817318b2 0x1b7a465c1551006 0x1b5c57c891d8862) (w 0x145c38986cb090a 0x233c1ec885f09e2 0x2c0403a80290bf2 0xaac2108087027e)))))))) (q (q (q (q (q (q (q (w 0x138c0ac46cb8c3a 0x98412e86cb0e27 0x244a30ec0290c3a 0x4ec0aa81fb08aa) (w 0x21c0d6812d027e 0x1d4014861d18da 0x1d0c597445583a6 0x2c0409d81590542)) (q (w 0x31b40438421027e 0x187462f807503a6 0x2c62365c4550052 0x1d0e38d851512ee) (w 0x1d0c26f8b4912f1 0xf6428a89770012 0x3c40ac82a10bf2 0x4fc58086cb01ea))) (q (q (w 0x31b404381ad0842 0x187462f807503a6 0x12ea0d6c4550052 0x6b4130825d0556) (w 0x1c3a0d6c0290c3a 0x115601480870f66 0x2ec01580570209 0x2c0404c8133026e)) (q (w 0x1d421084550736 0xa404387b3035a 0x3c45a586a88177 0x1ecc03a875b01ea) (w 0x6b415982a5010e 0x74c24580290176 0x2fc58040bb835a 0x108405d80bf8736)))) (q (q (q (w 0x56205dc1ad010e 0x2c042fc83d90eae 0x98412e82630842 0x2ee0d680290176) (w 0x3c462c80a31195 0xd5c436870f0b26 0x21c3d981d31006 0x138c0db848b0052)) (q (w 0x21c05f80750176 0xa40d681d30842 0xa405d84e3166a 0x21e130815880eb) (w 0x6b403a8b350e79 0x6b403a87c70052 0x273459740298052 0x9745df40758542))) (q (q (w 0x13cc27680288177 0x2fe24386be8053 0x50c0d6c0290d89 0x11561308ae086af) (w 0x195c311808d0d55 0x6b430ec14b0977 0x2e74327435786ae 0x72462784548d53)) (q (w 0xa5c54386611072 0x1b2e1f98c1c88ab 0xfcc4cb8a551241 0x1d6e12e8abe8e7b) (w 0x20a449a48cb82b2 0xacc14a8ad49227 0xd5c0d688290b86 0x24d614981588b87))))) (q (q (q (q (w 0x24d415a8b7f03f9 0xd5c2e1825d04c2 0x170e0d6811103a6 0x72c2518b451789) (w 0x44441482b3056e 0x10e42e18357035a 0x170c5e244a383a6 0x444532493583a6)) (q (w 0x31d40e2847e92a3 0x25445f382b503fa 0x10e41ab81ad126a 0x24d6251826103a6) (w 0x28924c6c1d31789 0xc3409a840f136e 0x31d40e284810796 0x74423f499783fa))) (q (q (w 0x265c15a8809038e 0x24d44c6842b07ea 0x170c0e98357035a 0x13c425182610872) (w 0xd242f689ce8947 0x170e35c8b870d12 0xacc15a825d1615 0xd5c2518c690bdb)) (q (w 0x2636015804a926b 0xadc0e58c6902b1 0x170c371499786ae 0x213439445c38c7a) (w 0x2d1c53249998146 0x128c49a8111132e 0x299249ac1ad06ae 0x31a412e81590f8a)))) (q (q (q (w 0xd5c0d684a30222 0x23740044935926a 0x266448588dd86c2 0x244a4cbc74b0566) (w 0x74421684b305d2 0x9740ac81f9056a 0x4441258935132e 0xd5c0d684a318d2)) (q (w 0xffc08f84288947 0xffe25184ba823f 0x1aea49ac2630565 0x18ea31fc6590c7e) (w 0x18ee32a86b71432 0x18f435c8c2d0cad 0x1ed431f863b0d56 0xa543018537119e))) (q (q (w 0x128c1ab83ff126a 0x19ec38c869e8c7f 0x31dc5e246558c92 0x13c44e684390552) (w 0x72c300876103a6 0xd5c13182b3056e 0x10aa31fc63f07fe 0x122c02a83af0a66)) (q (w 0xa40e986c504c6 0xebe1ff863f06ae 0x122e0a988031689 0x195c0ac897f17e5) (w 0x98c15982b70396 0xd5c63484a307fe 0x29ac4a543af875e 0x143c21543ff893e)))))) (q (q (q (q (q (w 0x10b41ff848b0947 0x18fe15982a5052e 0x1d2c35bc9170011 0x1a1419d86790c7e) (w 0xa5c4cc882903a6 0x2bf431647198566 0x1ac2346c68f0d1a 0x1a3e1c389b3058a)) (q (w 0x24d6394898d081d 0x1ec60289090d1d 0x143c245868d126a 0x74c31f842b07b2) (w 0x266441484f1054e 0x1d843af82b3052e 0x233c30087770f6a 0xebc0d687190bfe))) (q (q (w 0x18fc34c468d86ae 0x74c346875f0db2 0xd5c1d781ad1052 0xffe1ff842c8d1b) (w 0x166c38e896f0d65 0x122c1ff8a9b1212 0x1d8429b86550946 0x17fc30086030eee)) (q (w 0xffe41481d309e2 0xffc30185370c75 0x6b4153868d0ebe 0xd5c1598297054a) (w 0x1d4402a43ff875e 0xd5c1d781ad07fe 0xd5c1d782b31802 0x20e45c286f0835b)))) (q (q (q (w 0xffe5438b95092e 0x138c3008bb10d7d 0x10b2245c67f02b2 0x128e1f987551372) (w 0xff42cdc4e51395 0x10ac0e981fd09c6 0xad41ff80290916 0xd5c05d81ad04c2)) (q (w 0x6b41308c01075e 0x1f1c0ac4029875e 0xffe05d81ad98d2 0xebc05d81ad0051) (w 0x26e4489402986ae 0xcfc2c341ad885a 0x6b641481ac86af 0x28ca1d7c1d114ed))) (q (q (w 0x354358448b860e 0x13b4014463b8c6a 0x19560f986628053 0x1e9a04ac0950011) (w 0x23430f468d82da 0x1da2046c6a70ca6 0x17412a468f8362 0x7740d780ff81fe)) (q (w 0x187234cc2810506 0x227230ec7050286 0x318434447198192 0x188c32b808316c6) (w 0x198a3a8c6ab0c7a 0x1e9e13187698f5a 0x56c54685cb0d55 0x124c0f381e90976))))) (q (q (q (q (w 0x97425781590392 0x21dc33187ad03ee 0x13c4014861d0f4e 0x79c0988b5a8977) (w 0xaac5b1816d0fae 0xa4331814d055a 0x2522e5c4bb052a 0x2c1c13b8255002a)) (q (w 0x198c5b1816d03ce 0xa42e582ad0556 0x4c412a45cb8976 0x1b8c36e852c8f4f) (w 0xa2425784850d8a 0x12ec58082ad0a5b 0x2d940de496f8c3a 0x79c583884d0092))) (q (q (w 0xa8c0ac816d0fae 0xab44b7813b053e 0xa42e5866309e2 0xa8e30e84bb0556) (w 0x2c1c12a884d0129 0x94c05e409583d6 0x8cc296839b012a 0x12bc0e882a917da)) (q (w 0x172c33182a3028a 0xa425d82ab055a 0x69c54240958c3a 0x21dc3d68b2f02b2) (w 0x1644195423383ee 0x95400a875d0092 0x79c583846504ee 0x1a340b687d70962)))) (q (q (q (w 0x8cc1558b6309e2 0x1d02119c1f70286 0x2cbc151c159049e 0x198c0fb88770f5a) (w 0x12c225dc61d0052 0x2134024832b14de 0x79c0f58b0708f6 0x222c3ef8af08a5b)) (q (w 0x15fe258857f08ce 0x188c32b88ab0d11 0x172e0ca86ab0c7a 0x172c0f488750091) (w 0x205429681750afe 0x213c21c84af03a2 0x12ec14482ab09e2 0x50c33181f70466))) (q (q (w 0x187404a81490296 0x2ccc15940958052 0x7cc5b181ef03e6 0xadc14980868977) (w 0x198a296c811056a 0x25425d857f8052 0x172e0f98b628977 0x12ee04a84bb0a59)) (q (w 0x2664004888d1489 0x1aac2e187510e96 0xacc0f987050dbe 0xa425d866316a6) (w 0x2d4c1598be7012a 0x254014866303e6 0x26463086568a5b 0xa7c5f9863d00f6))))))) (q (q (q (q (q (q (w 0x98c159868902b2 0x2540f981ef0a5a 0x26601484bb0cc6 0x1b5a25dcc670cad) (w 0x14ec2f9847f0ed6 0x7440e386e30db6 0x20443828439010e 0x26415b82b50512)) (q (w 0x562043c4f1012a 0x198c0fb80999022 0x2bfc15a452d98d2 0x21c29685c383f2) (w 0xa62768029012a 0x188c34484bb0c79 0x2bfc40a40878d56 0x2560fb87ad109e))) (q (q (w 0x195a25dc14914f9 0x324138461d927e 0x9745074741851e 0x55413082148ea3) (w 0x19f450c862a842b 0xa627980288ed7 0x9222bfc4f30afd 0x2a1c22a8839025e)) (q (w 0xa5c5708b2f04c2 0x234c09682548493 0x7cc5ca8b85174e 0xa5c12482af03de) (w 0x1a5c49d86b48493 0x2d0c36c86a70da6 0x145c2428b510976 0x2c040a680ed021e)))) (q (q (q (w 0x2a602e82970152 0x924054809d0011 0x95402e87dd035e 0x2e545d382af11a6) (w 0x15fc0f981ef170a 0x145a04ec029052e 0x1cf41f989791312 0x21cc04e81490d32)) (q (w 0x234c26f825500ba 0x2e544e58b85174e 0xa5c15781ef03e6 0x276014857f0492) (w 0x98454388391509 0xa5c04e8ae1165e 0x7cc346409d8052 0x2e52054c4e30d1e))) (q (q (w 0x13cc04e82b50eb6 0xa42bf80a9052e 0x7dc54f8b30813b 0x13b404e40a990ee) (w 0xa414b857f0152 0x3b6202842a813b 0x20d409c81750ee1 0x1c5c48b8045107a)) (q (w 0x2c04124c6c50e1e 0x1ecc2bf8143027e 0xada22ac09d0052 0x115425dc0bb0f1e) (w 0x1c5a22ac57f0052 0x11543d9870f17c2 0x50c09f8b010052 0x12ec0a186c50afe))))) (q (q (q (q (w 0x9ba22ac57f0052 0x92225dc289032a 0x11541318b010276 0x1c4c04e857f0286) (w 0x1154130825d0052 0x1e1c0ac424989da 0x115412e82610492 0x3052124c57f0052)) (q (w 0x1c0c046426383e6 0x187431e408d8492 0x92404681450d12 0x23604e86030a6e) (w 0x2340a4814b010d 0x27430185370492 0x2360f982b6810f 0x2ec3c38b0302b1))) (q (q (w 0x13cc2bf8029010e 0x5163b58644810f 0x2c9c0ac8b7504c5 0x21c2bf81f7153e) (w 0xa62788029013a 0xf4c1a183d90b79 0xd24206408787ae 0x9260d983ea813b)) (q (w 0x20ca1f5c3fb07a1 0x21445db440d807a 0x21f40e3888e88ab 0xc743b6457f98a2) (w 0x16f647a832b0576 0x18760fa816d03cd 0x1a3e43e81c718a1 0x191a34bc2e50179)))) (q (q (q (w 0x2d5a34cc651082e 0x2ffc2da46a78862 0xf2c21546d3882e 0x50c40180030b26) (w 0xb540518729007e 0xa3c3af869c8db3 0x19e4316885b05aa 0x57c10382748d3b)) (q (w 0x1574146828b0e8e 0x175c38e885b05ee 0x18bc192819f0862 0x106c33a86a30cf6) (w 0x196c36c88650d3a 0x39c0a18729007e 0x28c11c82d50186 0x28c16a840f09e2))) (q (q (w 0x39c07b840e81cf 0x1ca2073c0a305aa 0xb5405182398082 0x52407640e781ce) (w 0x39e07387ce81db 0xb52145c1f916f5 0x13cc07342f78f3e 0x197c533823881cf)) (q (w 0x39c00182d5022a 0x2eec42d40e789e6 0x8e632586510c8a 0x2942192c24f1659) (w 0xd822ebc00701f6 0xb541eb83d307de 0x196e27987ce86c3 0x55c0e8857d1131)))))) (q (q (q (q (q (w 0x16ba2bec3f31296 0xc744b345af81e2 0x3c42074675857e 0x106c34d469d813e) (w 0x1a7432d441b8d56 0x3d45ea469d85aa 0x1a7400482d50cb6 0xbc1b046d981ce)) (q (w 0x1a7400480f50db2 0x13cc32d84ed01ce 0xb544628bd481eb 0xb5234ec65b0076) (w 0x98431f46d9881e 0x29b425184e302b2 0x50c2a680bb1052 0xb5441a8729008a))) (q (q (w 0x1b64070814312a2 0x20d4073800905aa 0x3d432d84ed0d3a 0x13cc32f40e189e6) (w 0xd82070c0f501c2 0x2418488c509da 0x56207ac11501ce 0xa5c150826384c6)) (q (w 0x15f453987c90152 0xfcc21389a509da 0x38416a872101ce 0x2f7c51140a9822a) (w 0xd8608a87211326 0x25aa251c04714b5 0x10ac4c9853317be 0x45416a8721085a)))) (q (q (q (w 0xfbc25182c08a67 0xb543908361084e 0x11c43844a3822a 0x3d400380e70946) (w 0x3d608a80e10152 0x7dc04a8325095d 0xd8421383f50466 0x38408a80a90a66)) (q (w 0x12c2054c0f505aa 0x222c2418a6f03be 0x200c0548bdf10e2 0x45407080e701ea) (w 0xcac1c583ce8153 0x2a627980a881eb 0x2a408ac3f30b05 0xba42f4423385aa))) (q (q (w 0xc964c983070b22 0x38416a80a91202 0x26942de42338466 0x24044dd8a73113e) (w 0x2a407082d501ce 0xaec48c43618466 0xe2e2de8a6f05c6 0x1022251c58305a9)) (q (w 0x128c2128375167a 0x267c004890105aa 0xb54073838b11f6 0x13b421c80a901c2) (w 0x2a6279823306c2 0xb5405485830205 0x10943a588dc81c3 0x13b407380e107de))))) (q (q (q (q (w 0x2a408182d50cbe 0xb540a1810281c3 0x2a416a80e1085a 0xec1b640a989e6) (w 0x39e1ad876e81c3 0x2e92054c4f10151 0x1e7a081c07b04ae 0x3d616a80f50602)) (q (w 0x1f32119c30105ed 0x1f3c16a842701ea 0xc0c3cf40f58f06 0xd6e1bf8c0c85ef) (w 0x11c3d68b630129 0xfd41f988bd08ca 0xe3c119832a812b 0xabc40a42338f9a))) (q (q (w 0xfcc05480950fda 0xfc416080f505aa 0x2c2416a80f507de 0x17a423284ef085a) (w 0xcc400783f31116 0x8cc16783c70732 0xfc416086f70612 0x1f3416a80f507de)) (q (w 0xa3c1418688812b 0x10c4243851b0512 0x18f436786db0dae 0x3c51786df0dc6) (w 0xf1c1e583090732 0xb3c195833105da 0x13bc04a89310582 0xf643e68233114e)))) (q (q (q (w 0xfd41f783f107e6 0x1f3c27580f505aa 0x1bd418d82d8812b 0xce019848281eb) (w 0x160c04ac0950f05 0xb5216cc2d50467 0xb6616c84e71636 0xb641b0cba90129)) (q (w 0xafc1aa88ac85b3 0xb54402823286db 0xb6616c865f0467 0x2521bfc38f0b79) (w 0xe3c3e5438b94c2 0xb541c5842d1216 0x298c35542d985b2 0xd82119c23305b2))) (q (q (w 0xa6c0ac42d9874e 0x11941418ba7071f 0xb52251c72b0afe 0x1aac16cc23305b2) (w 0xb6420d44e794c6 0x80c39182b28837 0x1042078a2f13fe 0xfcc44583c70796)) (q (w 0xb944c98331122e 0xb5427483610856 0x8cc15e80950152 0xe2c16c841b09ce) (w 0x5e40c482b685ab 0x10ec27a8459135a 0xcc444589fd0082 0x2a41b082e905ca)))))))))) (q (q (q (q (q (q (w 0x106c2738233012a 0x25616a838b05b2 0x27ca054c1430851 0x2b43944233835e) (w 0x1fb440442d5908e 0xdb216cc2b7056a 0x21d409a4361900a 0x6c45cb887e86db)) (q (w 0xf1e24789048717 0x106e5d287af05b5 0x1f6a273c51f0db5 0x36c1e0451b812a) (w 0x22dc2d8851f812a 0x153604a85608a67 0x177218fc31f0ed9 0x71c0db456180be))) (q (q (w 0x14ee04a853a8afb 0x1b022d8cad70ca5 0x2542fc40bf817e 0x236134808c8bbb) (w 0x17a604a87750249 0x9d22c7c2bb0b1d 0x244425945f98e92 0x194e5dd82708c7f)) (q (w 0x108a32dc3a70ea9 0x139c3714423812a 0x19dc065898689cf 0x254311863d0cae) (w 0x19145e681448cbf 0x51633e868b0c56 0x10b2345c71f1039 0x2fc363469d8752)))) (q (q (q (w 0x100e201842c817f 0x148e2918c2f0d8d 0xa5c56089cb131d 0x1bde409850c8db3) (w 0x181e14b86070de1 0x1942381c0951141 0x123c50d470f95da 0x49604a81248e27)) (q (w 0xe0a094c0950251 0x2540934383812a 0xf0e04a83c2824f 0xefa1e0c0950781) (w 0x2541c343bf812a 0xe2604a8388870f 0xf121c2c0950709 0x25419343c5812a))) (q (q (w 0x1c5e04a87d4864f 0x2302391c095115d 0x2542c0473d812a 0x147604a851c8b03) (w 0x233a2ffc0950bfd 0x254301475b812a 0x180604a86008c07 0x23223b7c09511b1)) (q (w 0x25425b4771812a 0x3604a800c896f 0x261a3bac095139d 0x2545da4783812a) (w 0x1f2e04a88d68f5f 0x2f223a2c0950e89 0x25423647cd812a 0x4ae04a812a88db))))) (q (q (q (q (w 0x27a23c0c0950f01 0x2544e047cf812a 0x17de04a85f68fab 0x30ea1bcc09506f1) (w 0x25438847d7812a 0x1f6e04a895c8e23 0x21a014c0950051 0x30d43014087812a)) (q (w 0x1f761798326812b 0xc744944809858a 0x16d2409c4af11e6 0x16ac1c341238246) (w 0x19a41ad8642906b 0x1dce3b9838486b7 0x304241cc749024d 0x110241ec71d1092))) (q (q (w 0x1bf409444418926 0x3543a248498b5a 0x63445884b28e8b 0x4c175484d82a6) (w 0x183420e860e90cb 0x16b230ac6150c1b 0x190c1c481651386 0x18aa43ac64f0d52)) (q (w 0x19f433c86830fa6 0x4a419386468fa7 0x16b42d486fd0b3a 0x440be45a9870e) (w 0x223e02481ea911b 0x1a0432788ab0c69 0x20ec0f448a18c36 0x1d2450c483b83ce)))) (q (q (q (w 0x18bc324867b0b82 0x51233dc6ad0d3e 0x4a20a2c67d0692 0x43234fc56f0a6e) (w 0x47227cc4fb09f2 0x324093411d80b6 0x202e40581288d5b 0x2e2455c03913dd)) (q (w 0x277a05cc4290226 0x67c3b748ad81e6 0x22de0418128915f 0xf4a460c2e51115) (w 0x30a45a748c981ee 0x235e5bc8812919f 0x236607c80610ff1 0x56246ec3b511ed))) (q (q (w 0x24160d787e51546 0x24462d287b5077d 0x2a2248cc2c90a4d 0x4bc198493182ee) (w 0x11fc2498a4e9277 0x1c0e1a487028927 0xd1249fc1d70cc5 0xf12178c2f105f2)) (q (w 0x1de41c442f98692 0x16d437e81268ef3 0xc3e18d830e9297 0x1b3a4a8caeb0711) (w 0x252636b86df1292 0x6e40de803d1681 0x25ae53488f492bb 0xbe24b7ca910fe1)))))) (q (q (q (q (w 0xf9448c497f85da 0xefc1c480cf01a6 0x151c3da8777078a 0xf42067c3490a8a) (w 0x2802069c0eb023a 0x23d2075c34901aa 0xd42eb411d85ce 0x8142f040358376)) (q (w 0x200c56645d782ca 0xfcc4bc45e189a6 0x25de20089769233 0xc9a4c3c2050ee5) (w 0x14d43aa49898b3e 0x6e24c6c4270a12 0x1e043324035806a 0xf020dccbd10d02))) (q (q (w 0x1c6c2d7498f8692 0xcbc18985af8582 0x16ac1c449978012 0x127614d849c9333) (w 0x180c4cec537024d 0x1d6a4d7c0c3134b 0x5243a842cb8596 0x1e0e0658782936f)) (q (w 0x18021dbc3b716c5 0x278c21545d38ba6 0x7bc54049b98e66 0x18024e0c1a70526) (w 0x22340f349c38bbe 0x5043a9488d83d2 0x271e033821c8ea7 0x10a2393c72712dd)))) (q (q (w 0xf841e149cf880a 0x27a60bb8c2893bf 0x27be560822b1301 0x22fc2894a01834e) (w 0x304c54342998532 0x288e5f48754943f 0xcc20a3c1471371 0x22424d6c459135a)) (q (w 0x22c433a49b989be 0x123c30246758942 0x18166098a911032 0x174a512c1f9095d) (w 0x22c06345d385e6 0x63c1270252 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089576277628300705802),(6,103375185313602399407587406),(10,96768768532615),(18,12175328513094859710491),(20,1499264),(25,581900130816564151434016440476),(26,73148646149317538956542123),(39,2596433186307636934633017974644814),(41,127242468005662085500534803),(42,123709555024025),(57,99516473909395),(58,1139542659402473646),(63,10478165006268456214539),(67,542278793643060787966204633110),(70,96218610139289),(74,70374851338269),(76,96768567345312),(78,104576326584701574281912349),(84,123709823844511),(85,963870386419859607),(87,12618090910408166268998),(92,68010047157498637863559318),(93,139100503318688),(95,9298240005718076661856),(99,1842129481448546333),(103,5821336313590262603493556340629526),(105,8117553784115227156620),(110,1824007880823758854),(111,950362888019001491),(112,129206509101195),(113,128657693171867),(115,990912328974688403),(117,284753715345052506867613786141),(118,16980385949),(122,8634116679520659103951),(126,837756402579759239),(127,4422020910845445208305599033598090),(128,981886983952629915),(129,11437814574651831443511),(136,123707340349593),(137,121508115734677),(138,139103322202271),(139,71032730817082911062605962),(140,120406858768467),(141,139104463233197),(142,8634125685069908115657),(143,8301994203254759858316),(145,190767348006934),(146,157232243359766),(147,19193389082),(148,19193389078),(149,2213875024314985824278),(162,623987673119901105769883033658),(163,15100780697),(168,222104838832168),(175,31131758528153741401669642),(179,76473561110659443088392348),(194,13283268083317039972422),(201,8892371076208808763558),(208,32340684347767820887670790),(210,32038452888361113923944458),(214,70730462464191356422324376),(219,6862972516324592582815),(220,91282533493061179851931695),(223,1053943479552794762),(225,940873120095325174620853338196),(230,6826092539524871831700),(256,17833685210871661313736710),(257,16443482301),(260,34456525915544702910005266),(262,6789226077373867409555),(266,9298244482926673993884),(268,837769598262837394),(273,940873120095316165221635792972),(281,69520134529876093897367686),(284,579421831705627415869823246366),(292,1058470171944280203),(293,132503702003872),(294,599233709255209296722970951818),(296,38689205305894383349358621),(305,8633913996644156039340),(319,6899879516919020281999),(325,8892177423074703368365),(332,1139540460647653546),(337,72844606751346379978039464),(348,35364253437550236529123334),(357,576524531696025650),(362,68009973379528992322863238),(364,76169189644268957903061144),(365,11585073225236054728730),(368,1035945026109628550),(375,225331384385924658205334626310),(376,3948013107174261219334),(379,8670983143871089336523),(380,12765664862997775466522),(382,132506654736553),(386,76171255918323485374070989),(391,995415378242396298),(392,842260551895761030),(399,1085493968866222280),(400,71032730812578761746538634),(402,76171219002313491393200335),(403,183623744045126),(406,8523418192982236782734),(411,72543814282106352517783641),(418,3357699280217552535558),(421,123709622419609),(427,27180015700),(428,1094495120404332698),(429,963870386419859479),(432,73450877631245545411035336),(433,133055739748507),(438,8670987616130876784779),(441,16443400372),(443,1103501220080320664),(444,4722884429816101527578),(447,72846414743955679473230031),(449,1540279456911474758),(450,1540279456911474710),(451,1540279456911376406),(452,1540278906820018198),(453,76171182131347188388061326),(455,1139514622124392616),(459,896316391606640786),(466,119311441690777),(469,21139677226),(471,76171182140359338062487722),(473,123159866687640),(475,851283145722691737),(476,3187019),(479,1558296054712647754),(480,1558296054712647706),(481,1558296054712582170),(482,1558295504352788506),(483,76473450479738995181469900),(486,129207382008015),(490,1139531114798760093),(495,138544975421531),(500,1035937327380496551),(501,1139531116342124698),(502,1139542662825058485),(511,139104395649184),(513,1013431426622947485),(517,76170591763467142023053466),(518,120410416210059),(519,123705729695894),(520,1058466323049865370),(521,1139543759249580203),(522,34760233285634986286137366),(523,12765628834750780792858),(524,4243161012903637934105),(525,34758831188952601950634006),(526,391843957598208031),(527,70374046031894),(529,1585337444088905816),(538,73450951463264431780536494),(544,132506923385005),(549,128106997825704),(551,128106460790951),(554,70729023419927593574850591),(559,108816532138533191453835302),(564,5132043911673487076763208512790680),(566,63145347830456800377835441619514777626),(580,4612194985114302054440),(581,8670978641370167517280),(582,132506990600392),(585,76170997623352613229904026),(586,1139539913509396685),(590,1139531665762640045),(593,5132048865549338360731785667920026),(603,7708172398800220013494626989596701),(605,1414234198319259698),(613,16443400371),(620,526983834202898484),(625,139104463184045),(627,16913399937),(636,10478331666946284822554),(641,1094495119531794579),(646,846776797584687256),(653,8590188566),(654,3539072),(655,12765561280206010277919),(657,138554573062273),(658,1819525176280088672),(659,378344151349018630),(660,26038927436),(661,222652312666118),(662,1085468127054266414),(663,224853617901608),(664,3449191),(665,3394610782212584628246),(666,132506990731465),(667,3514655),(668,3547451),(669,3383424),(670,220455571390504),(672,3416349),(673,3514653),(677,932341340804694166),(678,576517380843626538),(679,1918659564040838266886),(680,1801510777770606688),(681,3187015),(682,26642907212),(683,71632802856783754675175462),(685,1139544862318362829),(688,102266997989527),(690,3547439),(691,11745337497),(693,2029367053930761338902),(696,3547447),(697,3383611),(698,120410617782426),(699,34760233245086644238106650),(702,6973707025061889966239),(703,76473487400253688703828142),(704,576491542320398358),(705,15101296799),(706,3318087),(707,27179778124),(708,1288077325875011610),(709,27381104716),(710,3394610777814538117142),(711,1008927827197239452),(712,9298244509318107455688),(713,8670987639222433071242),(714,932333094467477639),(717,626470808745980218418266538161),(718,3481935),(719,3514703),(721,3383639),(723,396364600662286361),(724,62265509277645295646720022),(725,3514711),(727,9335038901779036364947),(728,8855491084563197567006),(729,3514715),(731,9298244509318107463880),(733,1085496717980852429),(734,8892384612299277197510),(735,3514721),(736,11585118278274758623261),(737,16174653600),(740,121510599155912),(741,103916399632559),(745,4722852930459380867114),(746,8929282601297611768013),(747,287236849531992808752303956010),(749,16443408563),(750,70375254491224),(751,3481963),(752,9003105611336935686322),(753,3449203),(754,91280688606980226215698474),(756,2066283055127776673814),(757,15100805213),(758,1085470876571599008),(759,4722848418613416312911),(760,132505983885488),(762,1008910232930467870),(763,252231819058208793),(764,1292565532004139034),(765,127007485706375),(766,932332544376094859),(767,3440768),(768,3473536),(769,3506304),(770,76473450263543670596026540),(771,76472601713312430122303634),(772,1053958323832209555),(774,55011954648187895542071320),(778,64684246675877798890323992),(782,1085468127255675049),(796,9298122867041077305433),(797,8486484144393913065499),(799,1085497265186275497),(800,11142887365099633491998),(809,94906506713487256108621874),(810,11879653422),(813,1139534415615697111),(814,3800277004654618165270),(815,10552357352165933776987),(816,139100771664026),(820,963870386016215063),(826,76171255927335082675323052),(829,623987674153044875789447381042),(837,73450877460084016599351430),(838,8670811988390934077609),(839,76473450479738993235148974),(843,7416487435122425118868),(844,856725236946700783730016108570),(846,123709487841433),(847,20871110678),(851,109412029908202684592807978),(852,8486430102296889712670),(854,157234122448925),(859,986402128519118982),(869,9335142496116613284020),(870,14429339750),(873,3948017612972643049498),(874,73148646000667960900542511),(876,76473561182725831541571736),(878,138548934877277),(882,16107962574),(883,139102986346675),(884,8670987648569691291822),(885,783720354011013254),(886,8264979067335235330075),(887,131951999328286),(888,139100771729578),(889,13892149319),(890,127008023109834),(891,8855283932177766809752),(892,113813010735243),(893,120960977592459),(894,3547423),(895,1058448728514674830),(896,1360143716006092842),(897,4722884447410435317786),(898,1966304),(899,131956025860186),(900,113812742398087),(901,132506721820832),(902,8855419025868775497821),(903,8634058098081557733406),(904,211692274780987414),(905,139104396075183),(906,139104597278907),(907,25841073643542),(908,10551929455767118389273),(909,139103053766856),(910,166033436925999),(911,1094477525801844870),(912,1035948325181448397),(913,252231819058208790),(914,837771247731761298),(915,626470806827307150726177128621),(916,123705729663118),(917,139104396075240),(918,15101296793),(919,1139543212648317130),(920,101716369670297),(921,123708548317337),(922,118208171548814),(923,932341340871843994),(924,132503500562592),(925,139100905898152),(926,1288061931101593622),(927,3449143),(928,11585118260681968443421),(929,76473487400244890865991861),(930,27808651491857247890653213),(931,3416379),(932,2580767),(933,986388934446801043),(934,12349341757),(935,1139531116342493384),(936,100617461956765),(937,139103321710745),(938,139103322218696),(939,139102986281120),(940,12416549017),(941,3408000),(942,569517102945257209550647640198),(943,139103322202272),(944,3481903),(945,28521652262),(946,67705712620638843091812430),(947,3800281511003225972778),(948,132503769120814),(949,10552519497145681133599),(950,132506990723272),(951,576493191252230170),(952,70370824765462),(953,26599578134316626766872598),(954,12765561280206010277917),(955,3449175),(956,3210102802481504575510),(957,8929066404873044705419),(958,2547999),(959,7896026205551691227270),(960,70375656841263),(961,10551947467966604615705),(962,896272957272612902),(963,139099966382240),(964,139104060407989),(965,98967926202540),(966,932347937941610635),(967,12081045679),(968,932341891634380959),(969,788217906391629963),(970,842261101920067731),(971,103915594293390),(972,102816686686381),(973,139100771729562),(974,986391133402873998),(975,123709622509772),(976,842269349062525062),(977,113810124955694),(978,102815008776326),(979,55617340012335923675259023),(980,788217356300238987),(981,842269348257251467),(982,132503769120943),(983,1288149350664855583),(984,18136064257745605194104854),(985,139100570247325),(986,3416411),(987,2842967),(988,139103322169504),(989,355825057190371354),(990,16913268865),(991,16107962497),(992,139104395829424),(993,8301967191003851128991),(994,132502762291357),(995,139104395567264),(996,932353986195079302),(997,576493741612089370),(998,10551803352778528759833),(999,576514084724908058),(1000,8634085096041432768608),(1001,579421832443623279609919258655),(1002,576493741612023834),(1003,25841342079002),(1004,8486340030308973068315),(1005,12987084357369814777885),(1006,1504261105521385542),(1007,132505715417264),(1008,1135030266030686301),(1009,1085494518286508233),(1010,96218677321870),(1011,932328145792647306),(1012,16174678121),(1013,94909975052706117819007023),(1014,101717040799896),(1015,139103321710749),(1016,8929070911221921120426),(1017,132503567728809),(1018,118211392684167),(1019,118211392954503),(1020,8634062630277010899082),(1021,1761382),(1022,932332543839166602),(1023,8486484158686758821927),(1024,1058466323385409690),(1025,1859767),(1026,123709890977992),(1027,1058442130840731787),(1028,12322906983029065572431),(1029,25841342078998),(1030,968361341193633926),(1031,118208171532426),(1032,12148146336),(1033,596757829582484924594896044208),(1034,76171219020333934464827560),(1035,113809588076679),(1036,102816753819802),(1037,8633913992245169840270),(1038,8633918497494601515146),(1039,131956025802831),(1040,1139543762471190740),(1041,3416435),(1042,70730241089747271422206090),(1043,835670),(1044,1013427577661161624),(1045,31132053730108164335329322),(1046,1892438),(1047,1990742),(1048,933974),(1049,120410415939723),(1050,1932092624492609558),(1051,1053939631262097546),(1052,21139546138),(1053,8597218666330316988586),(1054,481918149437308975),(1055,2213875027064503189530),(1056,16175136943),(1057,113810661818503),(1058,1914088669464354854),(1059,123705729638542),(1060,23018594326),(1061,1094477526070542490),(1062,76171219020335036996460713),(1063,9298244482926741102748),(1064,128655344123947),(1065,102815948423322),(1066,990912328639144095),(1067,109411771653779054783848495),(1068,12349448352),(1069,481918149437284378),(1070,16242204871),(1071,3416427),(1072,139104060383445),(1073,113813010899103),(1074,1044953874295808135),(1075,13208332681418425950255),(1076,932333094467453063),(1077,851282596369686674),(1078,129207784136843),(1079,1058466322848465038),(1080,129207314800782),(1081,1103514963975757970),(1082,38219483505852613669947778816893239318),(1083,132503769112745),(1084,131951865110556),(1085,977398780709625990),(1086,1139543212648317098),(1087,1058448728581857422),(1088,139102985822269),(1089,1139543212648267957),(1090,103366643605651),(1091,1013412731167121555),(1092,1035925232752582790),(1093,129207314800838),(1094,8486322025807343861928),(1095,62266173752288553118810246),(1096,139104597409979),(1097,1103514961828012178),(1098,716156463526002822),(1099,87421443301514),(1100,1139544861244612796),(1101,7181459542),(1102,1288077324264357913),(1103,1139543212312600776),(1104,4665414770292824302502204343287850),(1105,66800641758581733673123996),(1106,563003285842837578),(1107,1859799),(1108,1292566082363932698),(1109,8892118868581959327883),(1110,1058448728715944075),(1111,4722848400468722704410),(1112,1135037413930541228),(1113,986391685037965471),(1114,132506990731433),(1115,157236001497113),(1116,103366442328217),(1117,1835087),(1118,1135039612953886941),(1119,134702725243050),(1120,1058466323519627465),(1121,12765709902292852490266),(1122,13892804747),(1123,32039412254177976394006534),(1124,990912328102273183),(1125,842273747176325280),(1126,9335142502163457474740),(1127,7637740269920173834383),(1128,132506990387361),(1129,842273747780362407),(1130,16980385945),(1131,596757829582484924594895847593),(1132,70730241049204429214081162),(1133,87421510426774),(1134,71637156810886830148354200),(1135,129207314800775),(1136,932353985255563403),(1137,132503769055401),(1138,16174776489),(1139,16174620832),(1140,132503768998048),(1141,123707676074137),(1142,7969714103204348854407),(1143,132506252026009),(1144,15101296729),(1145,1035945575932575944),(1146,1053962173465329862),(1147,130307229155533),(1148,94904624852840169098043423),(1149,1058472370632253645),(1150,8671005660219757420744),(1151,12765561280205473407007),(1152,15101264031),(1153,1058466323049701515),(1154,6899893027717902352523),(1155,11811659833),(1156,15100805209),(1157,15101239456),(1158,102816283861146),(1159,102816283877533),(1160,1544785255830536266),(1161,1013427577325617304),(1162,1058442130840871051),(1163,120410416078987),(1164,5132048863433349210006662137102540),(1165,3911169165215450349574),(1166,133048088453219),(1167,981886983818403975),(1168,139104060407995),(1169,1139531665762771132),(1170,12617777209),(1171,8486466158039729242251),(1172,579425459663930110101102878920),(1173,132506923172013),(1174,1139531116543705242),(1175,9298240006267967611082),(1176,69822365953250156893880462),(1177,792729753094414482),(1178,8301962670360719704198),(1179,4132561623150076985388),(1180,2974039),(1181,932353985322672283),(1182,113813010661514),(1183,20268302378),(1184,132503701921952),(1185,12765709898993713274909),(1186,7490215850328657715346),(1187,102816686710960),(1188,13356532709133835403338),(1189,23287029786),(1190,132506990485703),(1191,130305953980587),(1192,1364638521352568854),(1193,222108463186019),(1194,6789226077373867483283),(1195,8154447280511064170674),(1196,157236001693727),(1197,1103515515208163498),(1198,1053956124741828779),(1199,1089975025887764626),(1200,73146911988722182323912850),(1201,8929066404872709161106),(1202,1139543212648243401),(1203,8929215044004330766538),(1204,15101296797),(1205,626468390562259068386314674380),(1206,76171219020331187565043872),(1207,8929070911222122463402),(1208,73753441181594520896553131),(1209,1135039612953878729),(1210,9335137998014946812064),(1211,1139543762806776013),(1212,599233709292125307270466224332),(1213,76473487400253688167121097),(1214,132506923630797),(1215,12766061192959392145434),(1216,76473487395749536770457772),(1217,139103322202328),(1218,139104597278893),(1219,284752808613771781502900035606),(1220,235850546364486),(1221,986391685037899935),(1222,9335156015712394027224),(1223,12765664863547799822362),(1224,16175161517),(1225,1035947225669820618),(1226,1058466323519676623),(1227,5132029048231696512673786832699526),(1228,1932092074401251350),(1229,8929215044004330725581),(1230,28789956634),(1231,129207784562827),(1232,127007486197961),(1233,1139543212648358115),(1234,8590188570),(1235,10551947485560669921311),(1236,103365905473693),(1237,1094477525197996179),(1238,70126220951337874474057905),(1239,10402922527),(1240,113812943519879),(1241,12618090910408166268950),(1242,1080994218401956011),(1243,123707340529821),(1244,1139540462392533173),(1245,9335137988668561154249),(1246,1139544311153000629),(1247,1139544312226742453),(1248,12550791341),(1249,2973824),(1250,1085495068377907400),(1251,1089987120515678387),(1252,134702792351904),(1253,9335151511563211866289),(1254,131953543487662),(1255,1139534415279685789),(1256,113261912268854),(1257,131956429209654),(1258,131953609941046),(1259,131953609793590),(1260,20268277807),(1261,1058448728716075162),(1262,114852675792881974466011165),(1263,12765583798203610013722),(1264,1842004685268148230),(1265,123709890822301),(1266,102816485294234),(1267,1139540463198052540),(1268,1040445325121503367),(1269,132502896591014),(1270,1058449279075868826),(1271,76473487395749536770449580),(1272,932356186829086859),(1273,8486322025257252274310),(1274,896312544523829383),(1275,120960977551507),(1276,8633913992795529773222),(1277,120411087610010),(1278,113812742463647),(1279,73753109108664451860971698),(1280,5132048865247069841195498600784043),(1281,1094478076094881962),(1282,8486434619096563007647),(1283,8670987648019868237962),(1284,139100368928921),(1285,12147990681),(1286,1094478076094660755),(1287,101167217770653),(1288,139102986313901),(1289,1040428282691272873),(1290,103366643761299),(1291,23018725418),(1292,157236269932573),(1293,16175169711),(1294,131956429013022),(1295,1139543762470928569),(1296,127007485845639),(1297,9335137995815923720368),(1298,16175169709),(1299,132506990272685),(1300,199564514902054),(1301,3984978658960616013862),(1302,238047421874214),(1303,98416425255046),(1304,932332544107593867),(1306,15235178663),(1307,968387731083485319),(1308,3947873480190435123238),(1309,103365972664480),(1310,486447588594638895),(1311,486447588594540586),(1312,21139677222),(1313,968376734960574611),(1315,1058470171944542378),(1316,111829918476942290041921591),(1317,11437499272096421175334),(1318,132503702012077),(1321,963870386017198219),(1323,1089992620221554834),(1324,8486511180284925698087),(1325,9298244509316563935374),(1330,76170628652457184554352792),(1335,1049465171377447046),(1337,1035947225669755014),(1338,720663362090942603),(1340,131955221282874),(1341,139100570378413),(1343,788217906391621767),(1344,846779546095444138),(1345,131955221053470),(1347,1139543762470928564),(1349,132502963724459),(1350,8486434611399444652175),(1351,986399381686542483),(1352,102816753819818),(1353,101716571013289),(1354,8744603470485026955437),(1355,76473487157030168680571050),(1356,9003105606939358675099),(1358,1966159),(1360,788217356300238983),(1361,842269349196808334),(1362,1135026963334570077),(1363,16175128745),(1364,9335137971074227364009),(1365,69520060742900351029821599),(1366,968361891486474387),(1367,968370137823658119),(1368,1067476821309317323),(1369,73146948904731627220058258),(1370,119860592648282),(1371,1687649),(1372,1966177),(1373,846779545021571211),(1374,8486321992267675230262),(1376,9335151511563211866284),(1377,626471413208682846405227020459),(1378,9335133468024087371936),(1379,752189109372567687),(1380,102816485294240),(1381,1058470170803527855),(1383,1135028616763613340),(1384,846772948690010255),(1385,9298172442926029996188),(1389,1085466478122492072),(1390,132503232192687),(1391,1053944579802652841),(1392,139100771778736),(1393,16175136937),(1394,132506721837225),(1396,1139544862318485692),(1400,9298172442927036965020),(1401,1499222),(1402,131957033476264),(1403,131957033476281),(1407,132503836164269),(1408,123159664853081),(1409,100617059377312),(1410,7896134288640320413774),(1411,96768768655499),(1412,15101165721),(1413,132503232192680),(1414,16174710961),(1415,128104850071694),(1416,8634058125027780444298),(1417,9298167934925336166493),(1418,123709756276893),(1419,123709488201888),(1423,157235464626202),(1425,65893320073950822701056135),(1426,846776797316358296),(1427,139100503318704),(1428,1139511322851246248),(1429,113260167438364),(1430,8744810635517526139046),(1434,12416639148),(1435,623992812493741742514926829724),(1436,108202698242195238399959087),(1437,8892384588107202551974),(1439,4746653365566915461945481910894726),(1442,8707921672960638042284),(1443,101167217762461),(1444,113812943659143),(1446,599219200853962210131911557266),(1448,113811198763143),(1450,846824135148410040490903928854),(1451,13355924648408021327914),(1454,8892163909526706585752),(1455,16980517037),(1456,8265136729060818509976),(1457,12685107368),(1460,8633923006042299809964),(1461,1053945129424298158),(1464,1139540463198101691),(1465,1139543212648267963),(1466,139104396075184),(1467,1085491220020011184),(1469,72844717449827969993670829),(1470,1139540463198101692),(1472,846779545692487814),(1473,1062978719843836079),(1474,842273747646120104),(1477,103367400738063698075312153),(1478,1058449279075877039),(1479,8855283933277278535848),(1480,9335142488417951441051),(1482,76473487395749536770457777),(1483,9298240006267967250602),(1484,16175169705),(1485,127005338452137),(1487,8671005662968670707912),(1488,1058472918575866025),(1489,123706870669465),(1490,11437499272096421175318),(1491,1139513522210095258),(1493,1085463728873611399),(1494,8486430115490425069607),(1497,981870484633411611),(1500,4746653355894328173782950527434919),(1501,711654509138894875),(1502,7896044219949998620695),(1504,126456051392551),(1505,481935191867514911),(1507,11437373169657520111647),(1511,8634112112688173015079),(1513,792729753027199111),(1514,123705729695886),(1515,1040427732398391434),(1516,1914089222441812010),(1517,113809856544902),(1518,1085496716705767594),(1522,15101288605),(1524,132506654941360),(1525,101716839465128),(1526,132503299317935),(1527,8965937371723792203944),(1528,1139543211708489904),(1529,851279846114009238),(1530,1085484072120484009),(1532,1396207697464320050),(1533,1139531664621772981),(1534,96768365944985),(1536,16980091048),(1537,132505983983792),(1539,2176963526717933445159),(1540,927837190884548746),(1541,139098892509241),(1543,129206173704365),(1544,11585037196439035723823),(1545,139104060121269),(1548,10478313633852252463130),(1549,1103514964714029236),(1551,138553095626845),(1552,981871590655615111),(1553,932341891634348167),(1554,932341341543014539),(1555,108202661326189092844003375),(1556,932341341542989959),(1557,1135020366264803421),(1558,104576695600647841765384221),(1561,139104396091498),(1563,4908922536848503224489126426689708),(1564,134702188298408),(1566,995412626375909526),(1567,1094478076094881946),(1568,9298240005716868702286),(1569,111829881506892948957519927),(1570,93698687838172068329078806),(1572,103366442344601),(1573,98967926169768),(1574,132503232192684),(1576,76473450479738993033724076),(1579,1288072928096935965),(1581,9335147007963584495797),(1582,139104396075177),(1583,139104395657389),(1585,1139543212648358057),(1588,132503433453728),(1589,8486186877131357364311),(1590,76473487400253686019449006),(1591,139104396050605),(1592,1139540462862172328),(1594,1080994214576505000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc41e4806506bd 0xf260fb866280cb 0x1f5a519c2670f59 0x30842514a458192) (w 0x472251c7c90872 0x13bc1bf411d8576 0x190c62b862886ff 0x24a2527c1430292)) (q (w 0xcaa494c8f30636 0x11dc4794a518636 0x295645384370eda 0xad4159818d1895) (w 0xa24454812694bb 0x10ec22c4a5f8562 0x4ec0824a6189d2 0x7b2531c0050006))) (q (q (w 0x115e02289f308ae 0xbaa4efc0d513bd 0x10aa175c755084a 0x20d43014a679806) (w 0x28d40f34835858a 0x29ae1ae87f894d3 0x14a21a2c3450705 0xb942e44a6d867a)) (q (w 0x562538c32f0662 0xa240954a77831a 0xf44265828294fb 0x132e1f982970e2a) (w 0x25161e7894507a1 0x1be03783690215 0x24421b4c3ed1301 0x11d2057c0af0692)))) (q (q (q (w 0x23fc31549119386 0x1a1247fc6270c62 0x2582342c6b501b6 0xf420dac8ad036a) (w 0x131c26282830406 0x74428788b08407 0x1ef45af87be898b 0x22b60f886628d6b)) (q (w 0x11623b7c2050edd 0x1d243a042d785ae 0x258610287cd0e93 0x1bc24e1c1f51425) (w 0x133c21b889108f2 0x2dd2267c4e90986 0x2a1643e8c51038a 0x4ec3d9881914b9))) (q (q (w 0x2a26072829d050a 0x4a254dc0c30fad 0x61c37f4a9f8102 0xa1255fc1b103d2) (w 0x22e2566c29d01ca 0x89452e48b98eb2 0x6543eb4ad58566 0x1de256bc2810186)) (q (w 0x2b6c0f34779811e 0x1af2105c20b0c3a 0x4641c2461d8fa2 0x4662ff87770bba) (w 0x193a24ec4010939 0x115435c47d19016 0x115632b86630d12 0x5623ddc2c30f75))))) (q (q (q (q (w 0x2b6e0c48ad99032 0x11439b805d026d 0x113e22784b095cf 0xc0c195845114a9) (w 0x22181c2bb0b76 0x22140f681af16a2 0x43c4514a55852e 0xa5c37886610dce)) (q (w 0x248418e89b495d7 0x8ac141832f01c6 0x6c456081eb0f1e 0x1cf2071c2971382) (w 0x22dc317431d8e92 0x23d2313c6270c16 0x143c1728803168a 0x10ac3af84010eaa))) (q (q (w 0x54c58182b3085a 0x18be27387bf04c2 0x1d26331885103ad 0x45c2c9897f0d71) (w 0x29f208bc749133e 0x7cc0f382b1032a 0x1ed43b0811702da 0x20c44e85450a92)) (q (w 0x13b44018af30dbe 0x50c31e86570192 0x2354311862f0292 0x139c3df82610d12) (w 0x1ae208bc0290d36 0x129c22145938ebe 0x195c0418532894f 0x1ae40d683490286)))) (q (q (q (w 0x235431183d907e6 0x1d22317c4e70f7e 0x1c640f385490ec2 0x50c1588657049e) (w 0x145c3ab8a110392 0x1a2427984e30c5e 0x235431186df15e6 0x139c27680ed0c7a)) (q (w 0x222c4a4462f8f7e 0x26cc17682e50d72 0x109c1cd8993076a 0x145428b84df090a) (w 0x1d2636f84e70f7e 0xfcc35c83490a65 0x217c3bb874907b2 0x20c38c85450a8e))) (q (q (w 0x56405d81430cae 0x18f446a86230c5e 0x1a246008af30dbe 0x13b407684f109e6) (w 0xa434d87bf09ce 0x1ab43134117822e 0x5ec1f487088c4f 0x185c075862082f7)) (q (w 0x19ec2d386110c16 0x23fc14786ba81d7 0x1d1c3da82710786 0xf641f4c7af0a8a) (w 0xe6c34484271766 0xabc12a81ff01d6 0x23f4485814b0292 0x164432b84b1060e)))))) (q (q (q (q (q (w 0x5c169872908ce 0xcbc17683310586 0xc1c20440eb8f7a 0xaec15e8a5b0292) (w 0x29cc171842d084e 0x1ef4198832f01d6 0x29cc57882e281d7 0x2ecc1f442d38026)) (q (w 0x5160a2868687d3 0x9540ff867b07d2 0x2b3c23384b1055e 0x2e2c370460b87b2) (w 0x9c427e86250d76 0x15142a387470eee 0x5145d987af07d2 0x24ac0ac41458cf6))) (q (q (w 0x7fc12a825d055e 0x182c213839b028a 0x16f43e482ed001e 0x52c0bd82d30656) (w 0x1ef40a186570292 0x4a43138bbc828b 0x1d1c37487ea85a7 0x195c0a282d30a8a)) (q (w 0x198c0a581490286 0x1d440ac41458f7a 0x300c2e481f915a6 0x10b42158993064a) (w 0x1ef40bd80eb028a 0x13b427888030052 0xa2075c11709e6 0x31a40a481458f7a)))) (q (q (q (w 0x3ae08b80eb042a 0x5ee31185a70d55 0x34c4398a9b07a1 0x266c28a86fb006e) (w 0x15fc428845507f6 0x195c27988030236 0xa9c27686630276 0x1f1c59a82b281a7)) (q (w 0x562069c2a701a6 0x200c43e40bb8176 0x31b2192c19510a2 0x2a343d343e989da) (w 0x10c423a82ed065e 0x11561ff84f10d9e 0x34400e801f0a9d 0x304413a828d019a))) (q (q (w 0x1d1c42f845503fe 0x188c36b81d70aba 0xffc5228657027e 0x13b436f81590442) (w 0x62c2ab84ac803f 0x27222ac43102b6 0x16bc2bd86b90b66 0x1a240ff821f1822)) (q (w 0x1ae41f08744813b 0x265c197891705da 0x27412a81310146 0x11545718465113e) (w 0x13c436b86890dbe 0x21dc14481fb02aa 0x297a04ec4ed15e6 0x27432b821f8192))))) (q (q (q (q (w 0x7c27881fb0d9e 0x198c344863d064a 0x2cd41ff80d307d2 0x5cc0518b4c803f) (w 0x1ada04ec155000a 0x35409c86af013e 0x176429c82730186 0x27e19782ed08ea)) (q (w 0x16f424c84650b5d 0x5ce19484af0962 0x1792192cbf113ed 0x15dc2bc81ff0ec2) (w 0x1abc06a834904e6 0x1d940988173064a 0x87c32b809d013e 0xa2430e84f30d42))) (q (q (w 0xffc43b81fb09e2 0x45c27686c30cfe 0x8343b2409d8d7e 0x24e45aa409f8262) (w 0x2c04176830908ea 0x28c403d80a7065e 0x222404f89550012 0x28c3a18b22813f)) (q (w 0xa8427680411692 0x1b0c30e809e814f 0x4fc05384f10d7e 0x5645938a450cae) (w 0x7c33f8633013a 0x34c2768663166a 0x3ac1f4885107fe 0x45c0758b5f022e)))) (q (q (q (w 0x12bc24d8158803f 0xed204ec26104ba 0x1d7c485837f1376 0x235404e82af085a) (w 0x10ac4dd8754813b 0x145204fc42d0ebe 0x29e15684f306ee 0x62c07e875d0f91)) (q (w 0xb04233881313f6 0x12bc24c84f10f3e 0x1d5421380a70962 0xfa404e88d501da) (w 0x251204ec09f0286 0x1f2428a800510e6 0x1f7c1d382e5055a 0x29e0a184251376))) (q (q (w 0x34e3248bc30d49 0x159437e87af0c81 0x2eec2da83c081fb 0x1a24069834901fa) (w 0x198c35c86d50cc6 0x260c1ec88f5059e 0x27415d80a7084e 0x7c076809f0286)) (q (w 0x45c07584ed07d2 0x984151401f8d36 0x2ca204ec1f704ba 0x2740a280a794f6) (w 0x2dd43de40d383ee 0x5540a982630052 0x98a069c1f701a6 0x3ae0aa8215091e))))))) (q (q (q (q (q (q (w 0x119c3ef82e7166d 0x3ac05388150962 0x34c0a484af03a2 0x2743d682b709e2) (w 0x45c00f81f70d36 0x2763df8028803f 0x234c0ef8a5504a9 0x7cc5c281590de2)) (q (w 0xa427389c115c2 0x7c34d89c1166a 0x13b454a8a86814f 0x1d41308159052e) (w 0x24f2069c02909ce 0xcc23d899f0426 0x5240a184390d96 0x13b45438b950566))) (q (q (w 0x1a6c06984f115c2 0x139c14b80a700ea 0xce00f809d0052 0x61c01980ff0505) (w 0x10e4365899f18ea 0x50c2768b95150e 0x34c1598ae10292 0x139c14b807509e2)) (q (w 0x27400f80290d36 0xf2c2034033814e 0x123c23e810f06f6 0x6fc5b985bb15d2) (w 0x564018825d0f5a 0x10e45c286f10506 0xa5c278811b10ee 0xcc00f869b028a)))) (q (q (q (w 0x198c56b828280eb 0x1ae417680ce813b 0x2e7c479812906ce 0x1b3c04184650582) (w 0x16ec25886230c7a 0x13cc278869b0d56 0x52c1568b630066 0x50c32b801f0292)) (q (w 0x2765c2809c814f 0x195c36f80a710ee 0x7c52680750286 0x1d601984f10872) (w 0x13cc23286751025 0x13c434d84b1095e 0x29e0ac803303f6 0xa5c43b8b8516d1))) (q (q (w 0x293403a8b6b014e 0x29a03ac033003e 0x2b841488b630d1a 0x293403a81f70f5a) (w 0x2dea03ac033003e 0x9740ac82af0556 0xcc00f807504c2 0x13b4019801f0496)) (q (w 0xce1fc899a803f 0x2a5a03ac1f505f9 0x2ddc16040a782ae 0x34e0208138819f) (w 0x316a075c8850271 0x14843ed40fd8542 0x45e0d488aa81ff 0x22e2098c00711b1))))) (q (q (q (q (w 0x1c5354145852a 0x6a649388f282e7 0xc7a0dfc4950609 0x644426420d8576) (w 0x92e0ab8604843f 0x6d2130c0f31209 0xa6c39341b5800e 0xa6e0d88a0084c7)) (q (w 0x124a130c03904c1 0x55c13142a38362 0x80e10184d284c7 0x2f4a173c2c50ef1) (w 0x25c55043058086 0xfc0b781e4863f 0x1c542678a9883cb 0x1e62192c2970506))) (q (q (w 0x28a423943e98fda 0xffe23284b287f3 0x11563628339003d 0x195c35680c91151) (w 0xa244b684938286 0x125601484e708aa 0xffa27ec5ed09cd 0x14865b184c503f6)) (q (w 0x21dc0ac828b1499 0xfbc1608b6b0a42 0xa41f984e707e2 0x124c27e428b88aa) (w 0x854428828f092a 0x18f4160828b0d12 0xfc41fa83ef0dc6 0x115401483f309ce)))) (q (q (q (w 0x79c12787ac842b 0x12bc40a81c9098a 0xfbc4028bf512e6 0x139c10a81f707e2) (w 0x72622a802907e6 0xf2c00480a3081d 0x6dc3a58483061a 0x7e40fb817b0cae)) (q (w 0x13f41cd8c0316c6 0x10e42168c690e66 0xb1440284f309da 0x72427886cf15e6) (w 0x115401483f309ce 0x6c404e40a3803e 0x1d04144868910ee 0x12e4220848300fe))) (q (q (w 0xc9c0c282ed05fe 0x16742e785970712 0x15043a387770a62 0x151c2a485870aaa) (w 0x4a419a839f0a8a 0x188c32b80830b4e 0xb14051814b0286 0x1b8c31e86cf15e6)) (q (w 0x13b436f84f10872 0x139c25281c908d6 0x7c1ec83f307ea 0x1fe22a80290776) (w 0x2bcc16288f10b4d 0x188c0a186570d9e 0x1154278807f0296 0x115403f842b003e)))))) (q (q (q (q (q (w 0x18f4064868880ff 0x28e54e801e813b 0x11540bdc1430cad 0x72651e8644830b) (w 0x8561f283e30b0d 0x151436f87b51859 0x18f43558a1909da 0x13cc03f86b90292)) (q (w 0x1b7a127c18508aa 0x93c371428b89da 0x25dc40183c6849f 0x1154127801f0646) (w 0x85436942ff80fe 0x13b417f42158196 0x129429282150dae 0x7c31e86b90146))) (q (q (w 0x11540a4807f0842 0xa412784f7030a 0x61615089bc8147 0x8560f787970569) (w 0x93e35c80d50c79 0x2fca17fc0a30b85 0x57c351425384a6 0x194c4d981d9040e)) (q (w 0xe6c3a387770ec2 0x6742a285470a92 0x4ac092842d032e 0x1b7c129825500f6) (w 0x44432b84f109da 0x1ae4296845509e6 0xa24113825d0442 0x1a24127815909fa)))) (q (q (q (w 0xbfc0518c691196 0x2992014c07f0052 0x1fc22a802909e6 0xbfc63480bb0146) (w 0x26dc0ac40298146 0x28c63484550052 0x166c15a402985fe 0x1fe3ab82a507fa)) (q (w 0x7e00f80291539 0x1912014cc2b0bb9 0x1b9c0ac40a38fa6 0x4464a583c08177) (w 0x19aa0afcb9703d1 0x1eba103c6170102 0x2232129cbb31152 0x1ebc3b541ab8356))) (q (q (w 0x594040871084bb 0x14003804885ff 0x1afc05f85d2861b 0x2fe29186af0d22) (w 0x7b219ac2c50705 0x295c1eb4383919e 0xb0c057439f87a6 0x2be197833105da)) (q (w 0x1bfc07780190011 0xf1e1ba89c48777 0xe1433780850c35 0xd2441643e3866a) (w 0xfc615088ea87cb 0x55c220c4eb1199 0x28441fe81cb039e 0x1256017830e88ab))))) (q (q (q (q (w 0x19f40658bbb0c55 0x48c1e044b99766 0x14d227ec3d90247 0x241c16d45218936) (w 0x1cfc2a28747174a 0x220452445238a8e 0x1496411874705b6 0x14b600f82a70a19)) (q (w 0x15560028c2112c5 0x202a296c1490a59 0x2bd42164557811e 0x26cc3db87748aef) (w 0xf8455a45798692 0x29722bfc5dd1656 0x165e14182850422 0xc6618a831908dd))) (q (q (w 0xb022cdcabd0ce1 0x120a2d7c9951182 0x1c4b145bb914e 0x179604087168b9f) (w 0x1c7c4ed45ed82ca 0x8c16385268c0b 0xc641a7834716ae 0x17bc2188417064e)) (q (w 0x18042ef859d05e6 0x30fa163c6030b66 0xa4450143198522 0x1f2c60387d4868f) (w 0x149e18589f0869f 0x182e23382e90859 0x194230ec00f102d 0x17420841c98392)))) (q (q (q (w 0xf4119441180c2 0xebc23f42338006 0xa5c06f8606875f 0x181e1a4898681bf) (w 0x1e7c1d384990919 0x188609d8a74891b 0x4e2312cc6b0d79 0x189e052813714c6)) (q (w 0x1e3c0af83470871 0x57e0d8887f03ee 0x18ae5b18a3302b1 0x1b121dbc3b70569) (w 0x6440ac462f956e 0xadc40889410c83 0x194e545883a8c93 0x190615b88110c81))) (q (q (w 0x11622e7c01f0b9d 0xb4429a832b08ee 0x19d65ee82c108c2 0x6c41d78b971719) (w 0x1a1e040880a8cf7 0x1604346c2891249 0x75c0ec8c07069e 0x189a1a7c51d0aca)) (q (w 0x201421546278082 0x1a960a586a18e66 0x21c4375885d148d 0x1ade18388df0656) (w 0x230a35fca670859 0x21b43d446c385da 0x27cc277845314a6 0x6cc48a8003003e)))))))) (q (q (q (q (q (q (q (w 0x10c2fd44538072 0x1fc45758ac48da7 0x1b5600f81b11596 0x173a370c1f703d5) (w 0x113c19845cf835e 0x29c4216444f83d6 0x1c2626f85148df7 0x1c9e0a9818b13f1)) (q (w 0x1b523a0c3d90bb9 0x13823a2c143052e 0x1386213898d06f6 0x12c23a4c4e90dbd) (w 0x13ac36f474b8e4e 0x259443083b48ea3 0xf74294475d891e 0x1d44c043db87b6))) (q (q (w 0x1e6a03ac26304d6 0xf76097803f0e3e 0x7c192823116b9 0xa5c540827d0562) (w 0x127c15d88dc8a53 0xf0c0b482f08ecb 0x19dc2f486b90d9e 0xf6417582c30712)) (q (w 0x1b5c3b2892116e2 0x11a412b870509d2 0x14a456084db1502 0xac44e086ab171a) (w 0x151c3bb85450f6a 0x30c14b82b5024a 0x13ac32b801f06b6 0x11a62fb867685e3)))) (q (q (q (w 0x13ac35581ff0c1a 0x7c14b82b104ae 0xbc6178879b0cae 0x9f40ac84dd0649) (w 0xbc2294cadb0312 0x6bc29481eb07ba 0xad415889c11502 0x50c37242f1852e)) (q (w 0x27043ac82f087bb 0x2b0a294c2970562 0x7bc0ac834709ba 0xa5c29481f703e6) (w 0x4bc1dd83308a53 0x2b2c36a83cb061e 0x1c5414b89ed10da 0xe0c0f0832c8c1b))) (q (q (w 0x201a196c4390362 0xa044f6802b146a 0x1b9236ac2970362 0x1bfc097855507e6) (w 0xcb436a800902ee 0x2854306843908ee 0x2b044f681b1021e 0xa5c00f88910e2a)) (q (w 0x7cc0ac8ac50a52 0x2a7434d432d83ee 0x106620c86b88aab 0x77407181f70aa9) (w 0xcb436ac8bf03be 0xcb60fb81f302b2 0x7aa37fca230e29 0x53409780ef17ae))))) (q (q (q (q (w 0x8c438a810f0dfe 0x6bc15a80751032 0x25bc0d883690eb2 0x14a419682b1003e) (w 0x14a400f84f5052e 0x1d40d380a680eb 0x29a03ac01f0a52 0xcb614b801f0826)) (q (w 0x2c92209c80b0c95 0x71614b801f038a 0x1d840ec84e91781 0xd6c32b81250a92) (w 0x1d4061801f0cc6 0x71619681c510a6 0x55c14b801f0a19 0x248463a8b248a53))) (q (q (w 0x1bfe0a98297003e 0x7160e2849d1611 0x7140a18b090a51 0x23b438f41c5893a) (w 0x144c2c784db0762 0x73c08980f70502 0xad455d859714ba 0xa5c09f8a890eae)) (q (w 0x44e0e2832d02ae 0x7fc3b089d90501 0x23c09487230a92 0x1aac12b86770cae) (w 0x1d400f8663052e 0x131c28941138226 0x44c3cc8ae1039e 0x1b12089c32d052e)))) (q (q (q (w 0xf6458087bf0bba 0x71403a8c5f0dfe 0x7c08987ed0226 0x25bc4e68ae08227) (w 0x71614b801f0fe2 0x1c5a0e7c01f0ded 0xd6c00f86571782 0xa5c0e781430cc6)) (q (w 0x19da196c01f00ea 0x1cfc62243b1803e 0x4a43888547032a 0xec4367849d82ca) (w 0xd6c03a8663052e 0x50c32b801f0286 0xacc125850c8a53 0xa5c00f832d0a52))) (q (q (w 0xc9427a432d80ea 0xacc2868231044a 0xc92294c297003e 0x146a2cbc4dd0422) (w 0xd6c19686f78f7e 0x13d237fc01f0cae 0x24ec1414757898e 0x1d5c38a476b852e)) (q (w 0x2c043b58741003e 0x14a419686c50f7e 0x1c3421145298dfe 0x168c2dc870d8682) (w 0x2c0429482c3070e 0x1aac19686c50f7e 0x6ea294c6ff1512 0x262c04383070612)))))) (q (q (q (q (q (w 0x44c14b852901ee 0x1d436287bf1602 0x21e37f86ab065a 0xd0430f80850ce5) (w 0x1aac19686c5010e 0x21e19686e5003e 0x13d42cb88e502b1 0x21c0898297003e)) (q (w 0xcb64f78b68810f 0x14a607b8a8f073d 0x2baa2d1c24b039d 0x255c203461f88f6) (w 0x144c4dc831b0456 0x187e14b861f1242 0x106430b88491365 0x1aac0a683d50cae))) (q (q (w 0x106636f8b0100ea 0x1e6c01d820f0011 0xf0451080c3015e 0x169419c87b50d36) (w 0x1ae41f083491366 0x1aac3628a890c7a 0x106436f8b01010e 0x11ec44840af8b2e)) (q (w 0x262c294822b006a 0x165c20c80af1166 0x2be0898075052e 0x44c0578aa702b1) (w 0x21431140af810e 0xec435580af07c3 0x1d742708ae8815f 0x21c05784e9052e)))) (q (q (q (w 0x13861f9896a8833 0x169637e89590cad 0x1bfe1c483490d71 0x16b437f82c305d5) (w 0xfcc44884a90b4a 0x92c57080bb0456 0xd6c1d886ab02aa 0x13a436f801f0286)) (q (w 0x10645b480af010e 0x30dc14b80750226 0x7c274841916d2 0x21c0898075052e) (w 0x92e3918656815f 0x1d419684e9010d 0x106608980af052e 0x11641618a170dfd))) (q (q (w 0x61c0c78a8708f2 0x65436f89cd03fa 0xac412b824a830f 0x132c0e28297030e) (w 0x106427481c504fa 0x21c08986ab03fe 0x1d433183b1015e 0x92e00f814306b6)) (q (w 0x104c213834909f9 0x11e40ad845915ee 0xac412b8a1f048a 0x2bc37f82c3030e) (w 0x6540a1835b0cc6 0x2da427486df0502 0x1cfc04380750226 0x30c2c485470eee))))) (q (q (q (q (w 0x1aac14b824b0506 0x259a0c3c3b1003e 0x2dc436584df08f6 0x104e14b83f31132) (w 0x13a420981870cad 0x50c1258b690502 0x21c0898075052e 0x18640428b54830f)) (q (w 0x16ac2df870d0497 0x1aac50e8a890c06 0x61c3df8b010762 0x176c2894413815e) (w 0x22cc294892d08f6 0x104c1ea814d01ee 0x1d414b832d038a 0x13a40c380af0226))) (q (q (w 0x19a437b4087810e 0x61c043801f015e 0x143403a85a2810f 0xa5c04382b3003e) (w 0x2be0938656810f 0x61e0ec85630a6e 0xf56247861f08f9 0x4fc331815b030d)) (q (w 0xa5c08987590566 0x61e061808700ea 0x104e61082d70e85 0x1dfc34b83c70179) (w 0xa6425484590826 0x2da413e86e70452 0x5642cb84f507aa 0x2b840a2801f03f6)))) (q (q (q (w 0xacc0c3813f0296 0x1d414b81130eb2 0xcbc16f43d5810e 0x1fc422c847b0dd6) (w 0x1b9216fc4f5065a 0x104e43680470662 0x104c5b487571581 0xb7e16f84e905c6)) (q (w 0x11ec34b83330dc9 0x11c0048a1500ae 0xb7c15d849f10da 0x7f40c789cd0efe) (w 0x1d3c4398714808f 0x7c27a82d70e36 0x14241e74057800a 0x11ec02b832506e6))) (q (q (w 0x7f40c789cd04fa 0x4fc0c380471842 0x7c0a28ae10296 0x44c3ac82b307aa) (w 0x11e0438075052e 0x120c26388a30e29 0x7c02382810fe2 0xf544e6813f028a)) (q (w 0x1d641598ae100ea 0x11e04382970226 0x2da456084c70659 0x1d414b8113008e) (w 0x131c449404787aa 0x163c160405780c6 0x2da423e83cb0636 0x2484289837b00ae))))))) (q (q (q (q (q (q (w 0x52c0a2801f008e 0xa5c08987590566 0x2732023c08700ea 0x1d645708a870e56) (w 0x21c03a82970226 0x123c23c81c4830f 0x10ec21c8449030e 0x11e03a8047099e)) (q (w 0x7c1a085570ce5 0x61e33081950cc6 0x28740c385570cd9 0x19840ca8663003e) (w 0x2c41ba80bc830f 0x20dc01a8003080e 0x8a44488ae90932 0x2ec2cb822b041e))) (q (q (w 0x1e6c0c381fb161a 0x52c09f80470cc2 0x5143ac8ae10566 0xa5c03a8113010e) (w 0x291201ac01f0d56 0x18a43388665033e 0x214440540478cc6 0x11c04780878cc6)) (q (w 0x74c4284047803e 0xfcc20280a28227 0x294c60440a387b2 0x51600f840f17aa) (w 0x247c49a805d0159 0x56202ec01f028a 0x25bc108818d08aa 0xd437882b3056a)))) (q (q (q (w 0x65400f8113052e 0x7ec10f82b6830f 0x139c4a08ac902b2 0x1a242158187032a) (w 0x29da0c3c6d7033e 0xa5c15982b51522 0x44c3df89410f7a 0x188a0c3c195030e)) (q (w 0x15c33041c58102 0x52c27386d90de2 0x61c0ca801f0f7e 0x7f636b819f0d12) (w 0xa045b18aa71781 0x7c2fb824503fe 0x1cfc08981fd032a 0x42210fc1290a8e))) (q (q (w 0xa24104804d018a 0x7ec5e082b1048e 0x12d41a38159154e 0x15040cf8195003e) (w 0x4a42a3873f0a8a 0x6640fe8113149a 0x1ef40a4863d0dae 0x10c422f404d830e)) (q (w 0x42600f8bc10d9e 0x314029834d104d 0x58c11d81a100da 0x1b7c084843d0e2e) (w 0x1ef40a4863d009a 0x4a42a38531094a 0x17440fe8257030e 0x1b5c0cc82590a5e))))) (q (q (q (q (w 0x2ea026c21f04b6 0x15440fd842116c2 0x13dc378866115c2 0x12940c38195009a) (w 0x95c52680b30242 0x96429e81fd0226 0x87c12d86d70332 0x14e0a58622809b)) (q (w 0x12743fd406d8f7a 0x1340368297006a 0x2f2026c113030e 0x43c24c814d074a) (w 0x56405d82990452 0x1bc45268ae103f6 0x1df409340c58cc2 0x13a436781650482))) (q (q (w 0x30c062825712de 0xa5c378866103fe 0x1ec09080530f7a 0x13404786ab0102) (w 0x6540c381fd0762 0x25ba026c113003e 0x5ec0c340c589d6 0x1e141cc4109809a)) (q (w 0x1b3c1ba81650862 0x1b7c5c884ef02ce 0x56405d84eb0456 0x7f41d881fb03f2) (w 0x262c3788acd0dae 0x19840968035052e 0x61c08981950f7a 0x136084804d0cae)))) (q (q (q (w 0xd402680c515c1 0x65400f87bd052e 0x188a026c1090226 0x10c436740bb9892) (w 0x13ac27784710dbe 0x157442f8513090a 0x5943fd40c583aa 0x1b5c3de8677018a)) (q (w 0x426115801f009a 0x23c04280bb0cad 0x1aac05dc01f0cee 0x7e40ac82250212) (w 0x3342a7410983f6 0x304413a828d01a2 0x58c0eb855d0e8e 0x18f434481ff02ba))) (q (q (w 0x74c0438657168e 0x15ac11282210dae 0x1340ff801f0cee 0x7e43de8159006a) (w 0x1b3c277810903f6 0x19dc084856b02ca 0x21e0ff804d003e 0x7c40581c50ced)) (q (w 0x3360a186570296 0x1340668beb0565 0x21e0fd81f9010e 0x195c40580810ced) (w 0x33600f814300da 0x103a068c9590d55 0x7c2b0872500c6 0x43e04384e68213)))))) (q (q (q (q (q (w 0x524089ca450c79 0x5640e68112825b 0x8940c6806300b2 0x195c09682b30432) (w 0x44e026801f0d12 0xacc28684550eb1 0x202a0a6c035003e 0x5340aec14b038a)) (q (w 0x272c11586570762 0x43c043804d0226 0x8940a681088227 0x43c08981430566) (w 0x9d2043c0870f7e 0x30da084c09d1072 0x89400f821b04c6 0x116432e86ce821f))) (q (q (w 0x11c41c3842f0586 0x15bc24285df0b56 0x62412184ad0ada 0x9ac58080850322) (w 0x95c33b813f0c46 0x195a089c01f0d56 0x13ac3558113083a 0x74c00f8677021e)) (q (w 0x95c15a81ff009a 0x1b5c04382b1044a 0x13ac30a41138f7e 0x17dc3b3864e829b) (w 0x19ac06184ca82cf 0x293c50c8b1f0cca 0x50c32181490c52 0x59c33b4187803e)))) (q (q (q (w 0x50c08784e9029a 0xac412b81130296 0x1340e9801f056a 0x1b2087c08703fe) (w 0x50c00f865708d2 0xad415882570f7a 0x21e087808703fe 0x43e32b82530d11)) (q (w 0x1b3c04781650f61 0xec4344809d0d56 0x13ac274840f0cae 0x21ac10d805f00c6) (w 0x7fc00f8297054e 0x21c27382270512 0x5360a582d28227 0x89c0b3caff02b1))) (q (q (w 0x239a0c6c113010e 0x54c11382a90292 0x2045e087108333 0x68600f806d0762) (w 0xadc12b81c50e45 0x6865d183b10342 0x3c32e86cd0159 0x195c2078bd500f6)) (q (w 0x9e410b8ba30342 0x13400f84b50332 0x634553808703fe 0x195a0ccc3b10226) (w 0x9e402f81a1081e 0x2a9c0cc821b043a 0x7fc026801f031a 0x6360898087044e))))) (q (q (q (q (w 0x89c0c681cb1899 0xf42089c113010e 0x1343eb418d87e6 0x19c0c684b90333) (w 0x18c02f840f054e 0x21c089829710d6 0x103c1448239003e 0x19c0c682a700be)) (q (w 0x21c14b886b00c6 0x28e2089c113003e 0x1a2427486cf02ca 0x7c14b821b0cee) (w 0x1ef4113828903fe 0x21e04381130dae 0x1c02089c2051055 0x22a43e641a18aca))) (q (q (w 0x20440b341cd8192 0x59e3de814b1746 0x59c116801f16b9 0xec417f865682cf) (w 0xada0eac06d0286 0x1343de81d502ce 0x75655386ce82cf 0x2bfc32041fd96c6)) (q (w 0x73432b42098962 0x52403681430c7a 0xec4144804d0412 0x1ef40b381fd0d12) (w 0x59e2e1815880db 0x1ef402680cd0569 0x2d8c5b4406d80da 0x7e40fd808703a6)))) (q (q (q (w 0x22f421541cd80da 0x1ef406681fb0c16 0x105a0fec06d009a 0x20144f186b9049e) (w 0x15743da842b07b2 0x1b5c02680cd03ae 0x7f44b981cd0d12 0x1d3442d42098f7a)) (q (w 0x3d4414824f04ce 0x10ac160880513c6 0x25cc104869b1216 0x1b5c0e6868903fa) (w 0x7ec0fc80cd02b2 0x1b602687bd00da 0x27fc380834312a1 0x1aac28487d10cee))) (q (q (w 0xb0c167894d06b6 0x27c47a814309c2 0xfcc043804d003e 0x1b42008b090eaa) (w 0x736343864681eb 0x7c333842d0286 0x7f62008b090c26 0x19e402e8a450c8d)) (q (w 0x18b40fe865b006a 0x1340e98b0901ea 0x1b420283f30802 0xbb440581c881eb) (w 0xddc1ad82e50656 0x12645b485150f3e 0x12ac63782ad090a 0x235421384b10286))))))))) (q (q (q (q (q (q (q (q (w 0x1340e9801f013e 0x184a0e4c06d010e 0x10ac0a58143039a 0x1340e4801f0cce) (w 0x123421341c981ea 0x13d42318158839b 0x178428a89850542 0x7341da837706de)) (q (w 0x72446a842705d2 0x1b4043801f01ea 0xb04150870881eb 0x72624d849902b2) (w 0x12bc3c481cb02b1 0x10ec4d641cd8a2e 0x118416881850962 0x73424d81c902b2))) (q (q (w 0x11c20fec01f154e 0x5642428185123a 0x7360fd81f9039a 0x121422286f307f1) (w 0x73425884af08b6 0x15742af885f0a62 0x7f4367816503b6 0x1b433b86d7009a)) (q (w 0x31c20e6c69b003e 0x2da20e4c1c9116a 0x1f1c39841fd852e 0x1cea104c13f0566) (w 0x82609f82090f8e 0x10c42eb84d50189 0x13427786cf02ca 0x1b433b8c010dae)))) (q (q (q (w 0x12d427a40c5803e 0x86600f80c5042f 0x15e43038c0b0c79 0x188c35580851602) (w 0x116210dc01f0cee 0x288423082d102f2 0x1ae41fb80330582 0x10ec06282190436)) (q (w 0x1a6c0e9801f096a 0x3d410481cd07b2 0x6842d6403380da 0x13744ff8343070a) (w 0x1ad40428159018b 0x13ac36786ab1602 0x19dc043804d09d2 0x1b41048623003e))) (q (q (w 0xfa45b4417981ea 0x1b7c01986890343 0x74c00f820902f2 0xce0368c01010e) (w 0x7c33b82050cb9 0xd242d9851e82f3 0x13bc47c86ab0af6 0x26b425842098d72)) (q (w 0x7c38d846105a2 0x19dc10283d90412 0xc5c15c4209803e 0x11c423a84bd0982) (w 0x17342ec85e7088e 0x5e4516808f0116 0x82436781650862 0x1a6c00f8677040a))))) (q (q (q (q (w 0x82608d8b6882f3 0x12d421d81790d12 0x1b5c043804d03a6 0xcc32b8c01039a) (w 0x13ac01a417980da 0x56450580468433 0x86427586b50d56 0xd6c58080c4808f)) (q (w 0x11c0ac86cf0d56 0x74c35a84e909d6 0x7c33b8087009a 0x3d403680330cae) (w 0x238a019c1790dbe 0x7ec25781fb098a 0x5942188a2a808f 0x7340238032818b))) (q (q (w 0x11e0fd863e8067 0x157c2988b39105d 0x76c22d801f0cee 0x1b3c0b281fb0966) (w 0xcc00f8677116a 0x44c33b40f5809a 0x3d436f4113803e 0xa2445a86cf0226)) (q (w 0x13402382970d12 0x1fa459c404780da 0x157c29884eb0d56 0x7ec019804d03b6) (w 0x75400f867702ca 0x31417e86ce81eb 0x11c24280f50dbe 0x19dc36b804d03f6)))) (q (q (q (w 0x99c05d4047803e 0xd0c19a83891602 0x31bc0ac84dd09a6 0x1aac1628b3908b6) (w 0x157c3bb853109d6 0x59406281db0dbe 0x21c02684370d9e 0x7c33b86d70066)) (q (w 0x2ee03680471802 0x4e413382d30cad 0x16c030804b046e 0xf5c1cf8005000e) (w 0x14241fd82750186 0x1a244bc86df040a 0x13bc35c803509d2 0x14dc23982ed05e6))) (q (q (w 0x15742b1874710be 0x148429a815903ae 0x1340e982bb057a 0x1b5c0198323010e) (w 0x11c600801f0cee 0x28fa025c0bb00da 0x46c0e440f585e6 0x12d407a86b90e36)) (q (w 0x1b436b8033009a 0x1d2405d804b008e 0xf941df404b8176 0xbcc36f851707b2) (w 0x14d44df87430d72 0x30040fc81590dae 0x2da42eb86888177 0x1b3c218851309aa)))))) (q (q (q (q (q (w 0x1b5c04381d30176 0x15743da801f0cee 0x26fc36f804d03ae 0x12c24281f902b2) (w 0x1b40238c010066 0x11e0258485095e 0xad4158814b04d5 0x2c2c4df804b803e)) (q (w 0x13a443a40bb937e 0x8dc1ad82571016 0x194584805b028a 0x1aac2f0834306be) (w 0x61444c83fd09d6 0x74c00f815909ba 0x2ec24c849b010e 0x1340198323008e))) (q (q (w 0x50c15a405b80da 0x2ee619806c80cb 0x19ac30b8a9f0c95 0x14dc58480bb10ae) (w 0x75c2ae856310be 0x11c019804d003e 0x2ee0368499090a 0x1fbc47587b900b9)) (q (w 0x56419180bb0286 0x126c0e9808716d2 0x1760368033008e 0x109c3cf84df1231) (w 0x19f205dc3f31132 0x2ec02e868301ea 0x126c24c8b6902b2 0x21c02681d3090a)))) (q (q (q (w 0x11c019832300da 0x50c051405d80b6 0x56411882b30147 0x31bc5b485170a26) (w 0xc8c036808703a6 0x2ee02e80470066 0x1d5417480a30859 0x74c08d8b690a2e)) (q (w 0x11c0198323010e 0x17402d80bb00da 0x192c5dd86988147 0x158c3da853704ba) (w 0xacc0a181d70aba 0xf641f984e51826 0x145c4f3851301da 0x11c0198323009a))) (q (q (w 0x74c043806d0412 0x300402d805d0146 0xffc3aa405b80da 0x16c0fd8047098a) (w 0x2a9c340405d80da 0x19f417983f902ca 0x13400f86830cca 0x16a2051c05b0066)) (q (w 0x1aac1ad870f0d52 0x109c1cd83a304a6 0xc8c00f8aa71612 0x1342c180a3019e) (w 0x16c0fd80470066 0x156c15382970512 0x1b402e8511090a 0x1742858b9880bb))))) (q (q (q (q (w 0x1d7a02ec06d00b6 0x11c036805d02f6 0x188c54f81868147 0x52c0ed85630a6e) (w 0x33e54f86228177 0x1f6407ac2050e91 0x1a02089c12b04de 0x188c040811309de)) (q (w 0x1aac0c988a08227 0x33c2a287470226 0xec40ad81fb02ca 0x50c15580a30176) (w 0xa9c02e875f0296 0xcc0268289052e 0x17602d806d008e 0x1741d8815d11d1))) (q (q (w 0x28e026804700b6 0xaf432583610dbd 0x12145fa8857018a 0x2da425787c10c8a) (w 0x54c191808703a6 0x76c2ae885f0ca2 0xcc553864f02ca 0x194051864300da)) (q (w 0x11c02d81fb00ba 0xeaa019c04d003e 0x1342494047809a 0x164a02dc0330f7e) (w 0x2e3a02ec7bf01aa 0x1f32036c1590462 0x9d42bd86230a6e 0x17e435640a38192)))) (q (q (q (w 0x16c02e883e8177 0x18f410c8689009a 0x1b3c0b287bf01da 0x16e01983b109d2) (w 0x1340968925178d 0x31601983b10f7e 0x195c0a18a3b00c9 0x1c042af873f018a)) (q (w 0x1aac0b2805b0512 0x13427484eb0d9e 0x86434487bf0762 0x2743eb405b8066) (w 0x16e02d86de818b 0x864344805d0331 0x1d4c28641138066 0xa9400f81130cae))) (q (q (w 0xcc3df80fd02b2 0x44c076863c8227 0x195a089c0330f7e 0x44c0a48143018a) (w 0x1b7c10c87bf009a 0x2ea02dc05b0066 0xec4344809d040a 0x13408440bb8c7a)) (q (w 0xec402d8689040a 0x11c02e8274818b 0x18f406286570286 0x1a2410287bf009a) (w 0x74c043815303fa 0x3b401983b100b6 0x1fa023c0330f7e 0x1efc159806d0462))))))) (q (q (q (q (q (q (w 0x12d40e982b51396 0xcc0238c0100b6 0x195c0d080c4809b 0x1340a581490286) (w 0x7c3df80471802 0x139c019808703a6 0x4145ea40338066 0x8941584047908e)) (q (w 0x1b8c4a1863c809b 0x9ac42c405b8692 0xe1203fc01f02b2 0x222c53240879212) (w 0x309c223869b0586 0x21c1a184d3085e 0x13a427588310d9e 0x8d434482050dbe))) (q (q (w 0x95c1598b470522 0xcc123824503fe 0xec431185e50cae 0x21e29887770e7e) (w 0x316215820d162d 0x21435584ef09ce 0xec4311855f010e 0x179432b408783b2)) (q (w 0x188c04381058286 0x17941d840878762 0x44e03286568213 0xa8408981090c45) (w 0x25340a184a28213 0x1cac4bd897508c2 0xfcc20287551872 0x123c4418ae9137e)))) (q (q (q (w 0xa84019815703a6 0x74c4e680870227 0x1afa043c0870212 0xb9448941098952) (w 0x46e22c84ef085a 0x81434482910501 0x432096c3b103fe 0x12f431e80c309f6)) (q (w 0x150c41183f507ae 0xd0c2b785690d72 0x4b43b98243082a 0x2c5c1cd86ab010a) (w 0x1b8c1d8842b085a 0x14fa09cc42b07b2 0x30c08682710ae6 0x1a2418e8657028a))) (q (q (w 0xacc31e82890522 0xdd43cf8675141e 0xf64371803303a6 0x8f411d842b085a) (w 0x10bc23b813904ae 0x1b3c311815b0236 0x44c04383b102ca 0x1eea09cc0330922)) (q (w 0x10bc241845905da 0x1adc34d84f9097a 0x209c061805b0d72 0x1ed441189e5025a) (w 0x25842a286890a82 0x18f432b80810252 0x74c09c81490286 0x1b3c311803302b6))))) (q (q (q (q (w 0x1b8c04383b102ca 0x251a02dc4b50226 0x2584344829112de 0x5240a1863d0cae) (w 0x7c02d84a90212 0x44c37186230762 0x42408d405b896a 0x16c0ca8479019a)) (q (w 0x594367803302b6 0x1d2408980870762 0x21c1d881650d9e 0x654066891280b7) (w 0x1b3c230847f09de 0x112401983b102ca 0x12ac1d881650d9e 0x16e043811300b6))) (q (q (w 0x197a066c4ef0069 0x16d41cd86fd1202 0xd2431e87750af2 0x1ae41ec8405010a) (w 0x226428a86df0d56 0x7c03684e909de 0x188c600815703a6 0x59436780cd0d12)) (q (w 0x16c27380870762 0x11541ad871680b7 0x1b3c0a181650cae 0x138c27482b10a1a) (w 0x9ac1d88c0102b2 0x1b6019801f00b6 0x1b4273899102b1 0x1b3a02dc03300b6)))) (q (q (q (w 0x188c1d886570bda 0x16c27381fb05fa 0x21e0a186be80db 0x139c02d81fb00da) (w 0x4441ec852480db 0x1ae4084c0db0692 0x1c642a286df0d96 0x50c355863d0cae)) (q (w 0x13a40e784ef01da 0x334344815503a6 0x1b463183b10c46 0x432088c03300b6) (w 0xb6c2bd85430bd6 0xab4274805d0dbe 0xa241d880cd0d12 0x318c08882a70c7a))) (q (q (w 0x436019805b00da 0xadc02e82570835 0x27429141138762 0x44c0a18657029a) (w 0x13a435586df010a 0x188c066868909de 0xa9c31e82890762 0x1b4631810d0222)) (q (w 0x802086c03300b6 0xec40bf8111803a 0x1ec441f8197033a 0xec408686cf02ca) (w 0xa5c344805d0512 0x14b431e801f0a1a 0x44e036805b02aa 0x13ac36f8a4105b5)))))) (q (q (q (q (q (w 0x17408980850d56 0x143414482970d12 0x4343678165003e 0x1b4296863d0762) (w 0x594082805b02aa 0x188c08683b10d9e 0xcc02d806d18ba 0x16c46a84e680b7)) (q (w 0x1b6396805a80bb 0x25045b188eb02b1 0x1a7435541058296 0x16cc1e08349021b) (w 0x10d436f82db0af6 0x282c4088289049e 0x1a241d881d311d6 0x1a8435c88b5020a))) (q (q (w 0xf64019805d0296 0x22d40ac805b00da 0x1b602e8a2500ba 0xcc03684911611) (w 0x302036c05d00b6 0xdf40a5815904ce 0x23bc396834b0582 0x25f4385814b0e66)) (q (w 0xcc0a5873308ce 0x16c02e88ef00da 0x17634f824680b7 0x1b64d381090a89) (w 0xb0418d84490e5d 0x145c574837b0e56 0x1efc6318c01091e 0x14d402d87bd0066)))) (q (q (q (w 0x1efc01987bd091e 0xf0c35c40c180b6 0x1e6c3da80c30796 0x1c0461c8b450aba) (w 0x2ba41ec81f903f6 0x19dc0e9851716ea 0x304367848f003e 0x1cbc176887d032a)) (q (w 0xcc02d87bd0f7e 0x41414b868e820b 0x1ef43df803303a6 0x3174600410580b6) (w 0x1efc01987bd0213 0x26fc586411380b6 0x41421c811316ea 0x1efc3de848f0182))) (q (q (w 0x1efa019c03300b6 0x16e01986631436 0x21434486070dbd 0x1aac01a8b010bc2) (w 0x13bc311801f0cee 0xb0438d83710d72 0x12640fb825716ea 0x28cc3d6823117da)) (q (w 0xcc331849b02b2 0x7dc5f4805b0f7e 0x14543df80330cc6 0x126c0ac87ad0462) (w 0x1efc019866300b6 0x7c5dc8b2c8183 0xe62082c0330cc6 0x7c0be80150032))))) (q (q (q (q (w 0x44e019866303ee 0x44c370812f015d 0x10c423885d90dfa 0x1b7c06183631806) (w 0x1d410c879b0e2a 0x1b3c4468195020a 0x5645f682310182 0x1b5c15a87ad003e)) (q (w 0xcc33181f716ea 0x1efc02d849b090a 0x1efc0fb87ad0fe6 0x306a02dc0330cc6) (w 0x16c38a82310432 0x308c2aa40c18562 0x2ac03c80690012 0xf3c27584db0202))) (q (q (w 0x11ec1b986df03fe 0x145c28a80bb0146 0x195c31e8b07032a 0x62454983b10d12) (w 0x7c0258aa915be 0x5240a582b100ca 0x16c0198663056a 0x28e1588bfb0182)) (q (w 0xc4610811d111d 0x206454884670226 0x64403a84ef01be 0x2ee11280330cc6) (w 0x2ec59d844d0209 0x12c4257819102b2 0x1fb40a4806516ea 0x1094158801f0296)))) (q (q (q (w 0xfcc0198663056a 0x26fa05dc05b0146 0x22060c23112e2 0x1e40c8806910ca) (w 0x2ac3aa80c10096 0x2c1c0f384eb037a 0x109400f87ed03d6 0xf64091834307fa)) (q (w 0x7fc06585e902b6 0x1a2410286df0202 0x1e0c2a3873f0486 0x18f405183f30d72) (w 0x20415882570292 0x198c15a814b0c46 0x16c03286570066 0x127c22040798762))) (q (q (w 0x1d437881b107da 0x1cfc12181ff00f2 0x1ae404087830a8e 0xec431186570c7a) (w 0xff420083f30176 0x52c0a487ed0146 0xac415a806504ae 0x16c0198663003e)) (q (w 0x1d1436a89ca80cb 0x1d427784eb0872 0x7bc0f98159158a 0x198c03281f700b6) (w 0x2df435c40758066 0x226c1c0806d0eca 0x1cf42a28823097a 0x8140a186570102)))))))) (q (q (q (q (q (w 0x135426f86df0566 0x1b5c07e83ed0c7a 0x188c1d880ed1396 0x7bc0f9815907e2) (w 0x1940fb80750d12 0x1e602d80330cc6 0x6040a8806f06ad 0x12fc12382430382)) (q (w 0x208c39f827505b6 0x151c36d85410e8e 0x20404e873d0a8a 0x50c102863d0cae) (w 0x137415986df0292 0x8841d884d50462 0x7cc0ac83f10c46 0x1d4344805b03de))) (q (q (w 0xcc331806503ee 0x1aac0ca85ba80df 0x1b6102806d04ea 0x70401381610349) (w 0xcc13a8271048e 0x151c39f85450e8e 0x42a013c0810e7a 0x9c0ff823700d6)) (q (w 0x1b436f84e90d9e 0x151417685410e8e 0x195c040873d0b1a 0x8841d88143055e) (w 0x188c03c83d908d6 0x7bc0f9815907e2 0x1454202863d01aa 0x226435c80750d12)))) (q (q (q (w 0x198c032805b00de 0xcfc46340278066 0x1a6a035ca9d0db6 0x8417a80091852) (w 0x2ac0b4806900d6 0x13a427580c10d9e 0x1b412186df00a2 0xbb40ad87470e7e)) (q (w 0x17a42a285470686 0x1cf4299858d0202 0xec400f81210102 0x188c03c83d908d6) (w 0x101431e80d507e2 0x1ae403a86890a2a 0x95c02d806f1132 0x9c159822f044a))) (q (q (w 0x7bc0fb81f302b2 0x86019866300ca 0x11c013c0450aa9 0x1014010865708a6) (w 0x1e403788990a2a 0x7bc0f9815907e2 0x1940fb807500b6 0x1efa010c0330cc6)) (q (w 0x50c0874051895e 0xa5c153828900a2 0x1efa028c0210a1e 0x14402dcbf107e6) (w 0x16c01040518042 0x19618386e480b7 0xbaa028c19500a1 0x12b424a87bf0652))))) (q (w 0x12040ac818b00b6 0xa8415281e703d2 0x8401986630a1e 0x9c087405180a2) (w 0x62454981eb032a 0xa5c15382891802 0x8402d8051056e 0x13c0330cc6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089576277628300705802),(6,103375185313602399407587406),(10,96768768532615),(15,183),(16,16980082817),(18,12175328513094859710491),(19,9335133494415050801281),(20,9298086840443350032472),(25,1056815),(26,16980295867),(35,68010120971495980777193610),(37,1013413282332410024),(38,103366241181872),(39,2596433186307636934633017974644814),(41,15100813336),(42,123709555024025),(43,134702389682331),(46,247725469846462486),(50,1080993118219362507),(57,99516473909395),(63,98967322099864),(67,132506252083359),(70,96218610139289),(74,70374851338269),(76,96768567345312),(79,1139543211977072800),(83,9335142475223409205418),(84,123709823844511),(87,19194429466),(92,68010047157498637863559318),(95,623994323983093688972834766890),(98,1085493969134739616),(99,1842129481448546333),(102,16980435131),(103,157240363769887),(104,157244524519455),(105,932332544376094855),(110,1824007880823758854),(112,129206509101195),(113,626470203065373612714256285838),(115,990912328974688403),(117,6936818032266620067982),(118,16980385949),(122,126997552881715),(127,1585335794821431325),(129,11437814574651831443511),(132,139104396075197),(134,123705796796502),(136,17833685210871661313859594),(138,139103322202271),(139,1085463729074856075),(140,66194370797589734380724246),(143,8301994203254759858316),(146,157232243359766),(147,19193389082),(148,19193389078),(149,2213875024314985824278),(152,8634062628076712550547),(162,68009973487623630186823832),(163,15100780697),(175,9298217485518434066574),(179,132503232118944),(185,8966171582545995710611),(198,1139534415481421978),(212,1035945575932559499),(213,71032878224385271357874344),(214,70730462464191356422324376),(218,73148682898672905106964619),(219,6862972516324592582815),(220,91282533493061179851931695),(223,8929282601847367581901),(225,940873120095325174620853338196),(226,83566574952471),(231,1080967276340183192),(242,6494042137350383067271),(256,17833685210871661313736710),(257,73450582456313818746601626),(259,8043600154838469697559),(261,72844680538322124993282214),(262,132506587996365),(266,96218878574734),(267,126458199982195),(273,940873120095316165221635792972),(281,8486434621845811880075),(292,1058470171944280203),(293,56829405717592269223790770980137918519),(294,599233709255209296722970951818),(295,119857236893723),(296,38689205305894383349358621),(304,842272098110136459),(319,6899879516919020281999),(325,1499250),(333,626470808745773039090908127403),(337,76170997623352613364146330),(355,38689869460746877939703887),(357,576524531696025650),(362,68009973379528992322863238),(364,76169189644268957903061144),(365,11585073225236054728730),(368,1035945026109628550),(371,3800421137437027655711),(375,225331384385924658205334626310),(376,9335146978822633939096),(379,8670983143871089336523),(380,12765664862997775466522),(382,132506654736553),(385,132506923425997),(386,932341891634372743),(390,113260302065807),(391,995415378242396298),(392,842260551895761030),(396,133603213615258),(399,788217356300263559),(400,71032730812578761746538634),(403,183623744045126),(411,72543814282106352517783641),(418,846778493180615152771327410182),(423,48361755416810654372413462),(428,1094495120404332698),(429,963870386419859479),(433,133055739748507),(436,76473487395749536770498732),(438,8670987616130876784779),(441,16443400372),(444,4722884429816101527578),(447,8892384605702140387535),(449,932341341542989970),(450,1540279456911474710),(451,1540279456911376406),(453,76171182131347188388061326),(455,1139514622124392616),(459,896316391606640786),(463,8929210537655118545042),(466,119311441690777),(471,9298240006267967348906),(472,54),(473,123159866687640),(475,102816149667993),(476,3187019),(477,581891969423525057927769604234),(482,1558295504352788506),(483,1085495068377948360),(484,16174686254),(486,129207382008015),(493,213311766110299),(494,131955221078175),(495,138544975421531),(496,83568722632727),(497,846820506821127387566534443087),(501,1139531116342124698),(513,1013431426622947485),(517,76170591763467142023053466),(518,120410416210059),(519,123705729695894),(520,1058466322848080019),(523,12765628834750780792858),(527,70374046031894),(529,1585337444088905816),(549,128106997825704),(551,8892262988718240293006),(555,62569253788949747051257990),(566,63145347830456800377835441619514777626),(580,4612194985114302054440),(581,8670978641370167517280),(595,13208449783257289736230),(603,7708172398800220013494626989596701),(604,8043618172539943247899),(605,1414234198319259698),(620,526983834202898484),(625,139104463184045),(627,16913399937),(641,1094495119531794579),(653,8590188566),(654,3539072),(657,86746921329209985479163926),(659,1058459725174530187),(661,222652312666118),(664,3449191),(667,3514655),(668,3547451),(669,3383424),(673,3514653),(677,932341340804694166),(678,576517380843626538),(681,3187015),(682,1966286),(690,3547439),(691,11745337497),(696,3547447),(698,120410617782426),(699,1080992018774425760),(702,6973707025061889966239),(703,8043708243431100522584),(704,576491542320398358),(706,3318087),(707,27179778124),(709,27381104716),(712,9298244509318107455688),(714,932333094467477639),(717,8634112154473641828406),(718,3481935),(719,3514703),(723,396364600662286361),(725,3514711),(727,1058466323519627468),(728,8855491084563197567006),(729,3514715),(731,9298244509318107463880),(733,129207046324394),(734,8892384612299277197510),(735,3514721),(736,11585118278274758623261),(737,16174653600),(740,121510599155912),(741,103916399632559),(743,1089973925906169995),(745,4722852930459380867114),(746,8929282601297611768013),(750,70375254491224),(751,3481963),(753,3449203),(757,15100805213),(759,4722848418613416312911),(760,132505983885488),(762,1008910232930467870),(765,127007485706375),(766,932332544376094859),(767,3440768),(768,3473536),(769,3506304),(770,73450914353572713774268550),(772,1053958323832209555),(773,1049465172115390624),(774,5132053817611911465143420799279265),(782,13892771975),(784,87421711663243),(786,8486511163792654278743),(787,8043748803869186187399),(789,8892172912877133693081),(791,1835214),(796,9298122867041077305433),(797,8486484144393913065499),(804,1085495615851724960),(809,72846377850447738093035693),(810,11879653422),(816,139100771664026),(829,9298240006267967332527),(834,8855419042361449373723),(837,73450877460084016599351430),(838,10737918009),(848,123709756276889),(850,15101288601),(851,109412029908202684592807978),(852,8486430102296889712670),(854,157234122448925),(863,132506252083360),(865,12766061198457352970266),(873,127007485976711),(878,138548934877277),(880,132502896558222),(882,16107962574),(884,8670987648569691291822),(886,8264979067335235330075),(887,131951999328286),(888,139100771729578),(890,127008023109834),(892,113813010735243),(893,1013431426086076558),(894,3547423),(895,12618554794363857715222),(896,1360143716006092842),(897,4722884447410435317786),(898,1966304),(899,131956025860186),(905,139104396075183),(906,139104597278907),(910,166033436925999),(911,1094477525801844870),(912,1035948325181448397),(915,8634125667475641458857),(916,123705729663118),(918,15101296793),(922,118208171548814),(923,932341340871843994),(924,132503500562592),(927,3449143),(929,76473487400244890865991861),(931,3416379),(932,1892466),(933,8892384588107202551977),(936,1761394),(940,12416549017),(941,3408000),(943,139103322202272),(944,3481903),(945,28521652262),(948,132503769120814),(950,132506990723272),(951,4722884429266077171738),(952,70370824765462),(955,3449175),(956,391858252256043039),(957,8929066404873044705419),(960,70375656841263),(963,139099966382240),(965,98967926202540),(966,932347937941610635),(967,12081045679),(968,932341891634380959),(969,788217906391629963),(970,842261101920067731),(973,139100771729562),(974,986391133402873998),(975,123709622509772),(976,842269349062525062),(977,113810124955694),(978,102815008776326),(981,842269348257251467),(982,132503769120943),(983,1288149350664855583),(985,139100570247325),(986,3416411),(988,139103322169504),(990,16913268865),(991,16107962497),(993,8301967191003851128991),(994,132502762291357),(998,10551803352778528759833),(999,576514084724908058),(1002,576493741612023834),(1004,8486340030308973068315),(1006,1504261105521385542),(1007,132505715417264),(1008,1135030266030686301),(1009,1085494518286508233),(1010,96218677321870),(1011,932328145792647306),(1017,132503567728809),(1018,118211392684167),(1019,118211392954503),(1020,8634062630277010899082),(1021,1761382),(1022,932332543839166602),(1023,8486484158686758821927),(1024,1058466323385409690),(1026,123709890977992),(1028,12322906983029065572431),(1030,968361341193633926),(1031,118208171532426),(1032,12148146336),(1034,76171219020333934464827560),(1036,102816753819802),(1037,8633913992245169840270),(1038,8633918497494601515146),(1039,131956025802831),(1040,1139543762471190740),(1041,3416435),(1042,70730241089747271422206090),(1044,1013427577661161624),(1046,1892438),(1048,933974),(1049,120410415939723),(1050,4722830402015615115286),(1053,8597218666330316988586),(1054,481918149437308975),(1056,16175136943),(1057,113810661818503),(1058,1914088669464354854),(1061,1094477526070542490),(1063,9298244482926741102748),(1066,990912328639144095),(1071,3416427),(1073,113813010899103),(1075,13208332681418425950255),(1076,932333094467453063),(1078,129207784136843),(1079,1058466322848465038),(1080,129207314800782),(1084,131951865110556),(1085,977398780709625990),(1087,1058448728581857422),(1091,1013412731167121555),(1093,129207314800838),(1094,8486322025807343861928),(1097,1103514961828012178),(1098,716156463526002822),(1099,87421443301514),(1101,7181459542),(1106,563003285842837578),(1107,1859799),(1110,132503030833198),(1111,4722848400468722704410),(1112,1135037413930541228),(1113,986391685037965471),(1117,1835087),(1118,1135039612953886941),(1122,13892804747),(1124,990912328102273183),(1128,132506990387361),(1130,16980385945),(1131,596757829582484924594895847593),(1133,87421510426774),(1136,932353985255563403),(1139,16174620832),(1141,123707676074137),(1143,132506252026009),(1145,1035945575932575944),(1146,1053962173465329862),(1147,130307229155533),(1149,1058472370632253645),(1150,8671005660219757420744),(1153,1058466323049701515),(1157,15101239456),(1158,102816283861146),(1159,102816283877533),(1160,576519582752784426),(1161,1013427577325617304),(1165,3911169165215450349574),(1167,981886983818403975),(1169,1139531665762771132),(1172,70730646945145091893354696),(1175,9298240006267967611082),(1176,69822365953250156893880462),(1177,792729753094414482),(1179,4132561623150076985388),(1183,20268302378),(1187,102816686710960),(1191,130305953980587),(1193,222108463186019),(1196,157236001693727),(1197,1103515515208163498),(1198,1053956124741828779),(1199,1089975025887764626),(1200,37783174879836731571675161),(1201,8929066404872709161106),(1203,8929215044004330766538),(1204,15101296797),(1207,8929070911222122463402),(1210,9335137998014946812064),(1211,1139543762806776013),(1216,76473487395749536770457772),(1220,235850546364486),(1223,12765664863547799822362),(1225,1035947225669820618),(1228,1932092074401251350),(1230,28789956634),(1231,129207784562827),(1232,127007486197961),(1233,1139543212648358115),(1234,8590188570),(1236,103365905473693),(1237,1094477525197996179),(1239,10402922527),(1240,113812943519879),(1241,12618090910408166268950),(1248,12550791341),(1249,1085494515534741673),(1251,1089987120515678387),(1252,134702792351904),(1255,1139534415279685789),(1256,113261912268854),(1257,131956429209654),(1258,131953609941046),(1259,131953609793590),(1262,114852675792881974466011165),(1263,12765583798203610259485),(1264,1842004685268148230),(1266,102816485294234),(1268,1040445325121503367),(1269,132502896591014),(1270,1058449279075868826),(1273,8486322025257252274310),(1274,896312544523829383),(1275,120960977551507),(1278,113812742463647),(1282,8486434619096563007647),(1283,8670987648019868237962),(1284,139100368928921),(1285,12147990681),(1286,1094478076094660755),(1289,1040428282691272873),(1290,103366643761299),(1294,131956429013022),(1296,127007485845639),(1299,132506990272685),(1303,98416425255046),(1307,968387731083485319),(1313,968376734960574611),(1315,1058470171944542378),(1317,11437499272096421175334),(1320,121509928083654),(1321,963870386017198219),(1324,8486511180284925698087),(1325,9298244509316563935374),(1326,103366174007456),(1328,1053969871657287846),(1330,76170628652457184554352792),(1332,1022415533516382378),(1334,26039033940),(1335,1049465171377447046),(1336,121510599188622),(1340,131955221282874),(1343,788217906391621767),(1344,846779546095444138),(1345,131955221053470),(1346,9335137998015013798062),(1353,101716571013289),(1358,1966159),(1361,842269349196808334),(1362,1135026963334570077),(1363,16175128745),(1365,69520060742900351029821599),(1366,968361891486474387),(1367,968370137823658119),(1368,1067476821309317323),(1369,73146948904731627220058258),(1371,1687649),(1372,1966177),(1375,1058448728514699406),(1376,9335151511563211866284),(1379,752189109372567687),(1381,1058470170803527855),(1384,846772948690010255),(1385,9298172442926029996188),(1386,103366106898592),(1388,842274846687953050),(1390,132503232192687),(1391,1053944579802652841),(1392,139100771778736),(1394,132506721837225),(1395,932341340871843987),(1396,1139544862318485692),(1401,1499222),(1407,132503836164269),(1408,123159664853081),(1410,7896134288640320413774),(1411,96768768655499),(1412,15101165721),(1415,128104850071694),(1416,8634058125027780444298),(1417,9298167934925336166493),(1418,123709756276893),(1423,157235464626202),(1430,8744810635517526139046),(1439,4746653365566915461945481910894726),(1444,113812943659143),(1451,13355924648408021327914),(1455,16980517037),(1457,12685107368),(1466,139104396075184),(1472,846779545692487814),(1473,1062978719843836079),(1484,16175169705),(1485,127005338452137),(1488,1058472918575866025),(1489,123706870669465),(1490,11437499272096421175318),(1491,1139513522210095258),(1493,1085463728873611399),(1494,8486430115490425069607),(1504,126456051392551),(1511,8634112112688173015079),(1513,792729753027199111),(1514,123705729695886),(1516,1914089222441812010),(1517,113809856544902),(1522,15101288605),(1526,132503299317935),(1527,8965937371723792203944),(1528,1139543211708489904),(1530,1085484072120484009),(1532,1396207697464320050),(1534,96768365944985),(1536,16980091048),(1537,132505983983792),(1543,129206173704365),(1544,11585037196439035723823),(1548,10478313633852252463130),(1551,138553095626845),(1553,932341891634348167),(1554,932341341543014539),(1555,108202661326189092844003375),(1566,995412626375909526),(1568,9298240005716868702286),(1569,111829881506892948957519927),(1585,1139543212648358057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e0138bf10041 0x1efa028c4c30dbd 0x424010405b96ea 0x1b64ad851080d7) (w 0xbb41a183c50d71 0x10bc24184d3148e 0x1a6c036850b094e 0x79c0ad86db0676)) (q (w 0x13a40ff81950d9e 0x14c436f827104e6 0x151c29187470f6a 0x2043e680c90a8a) (w 0x19dc14481430cae 0x1a24153863d003e 0x2e8c0358623052e 0xa94013815900b6))) (q (q (w 0xcc33180210542 0x9e013805b0856 0x9c02dc1f31801 0x9e01080330cc6) (w 0x84019805b0cc5 0x1ae600802080b7 0x198c010829715bd 0x442036c0270066)) (q (w 0x9cc13881a30336 0x32409285450e8e 0x1b5c3118657038a 0x8415382890c7a) (w 0xadc0a1802702fe 0x16c0358ba300da 0x1efc3a58c0080d7 0x9c019866300b6)))) (q (q (q (w 0xec4010806b052e 0x8601082970d12 0x524013c7f3109d 0x198c27381f70f7a) (w 0x1ae202dc0210066 0x65413980db162a 0xad416c8a930512 0x1ef45d1801f056e)) (q (w 0xcc33184e703ee 0x1d1c02d80210d12 0x21c32b405b8a8a 0x139c0fb87bd00b6) (w 0x16e01986630042 0x139a035c6490961 0x8401986631082 0x1114162889a80db))) (q (q (w 0x116c2a385310886 0x20ec0d886d70d9e 0xcc331801f03ee 0x139c036846300b6) (w 0x20141e9406f8042 0x11d45ab82ed0d72 0xf4a03ac0210f7a 0xbcc25786b91162)) (q (w 0x1d421f832705da 0x151442f815300de 0x1b3c23285490b3a 0x6443d6827b032a) (w 0x118c41d81b10dae 0x1b400f84e703ee 0x8402d80330cc6 0x1d61bf88f680df))))) (q (q (q (q (w 0x16dc45889f711e6 0xc145cc80090b22 0x2c1c0d8806f0d36 0x1194231818b1076) (w 0x1ef400f805b00da 0x198c01084e703ee 0x195a02dc1530066 0xec415b8143019e)) (q (w 0x139c0fb87bd1746 0x8402d80330cc6 0x8427381f70fe6 0x1fa02dc0330cc6) (w 0x8427381f71022 0x1b602d80330cc6 0x169c3558ab10de9 0x5ac2ac8585059a))) (q (q (w 0x119c0c1801d087a 0x188c02d839b0fbe 0x7dc34d84af0962 0x914019866309ce) (w 0x71409485470e7e 0x7601083b10f7a 0x109c458847b0895 0x9140ad81e7003a)) (q (w 0x4a42a3873f00b6 0x12c425783b1038a 0x198c27381f70f7a 0x76010869b0066) (w 0x9cc36f819517dd 0x1b8c14480c912c2 0x1eb44a3863d0d12 0x7c0ab801d04ae)))) (q (q (q (w 0x15143a3862300b6 0x5241d881c50252 0x198c27381f700da 0x7601087bd0066) (w 0x12e0ac81d10095 0x139c0fb84af003a 0x1ef402d80330cc6 0x12c3de401d8042)) (q (w 0x198c01084e703ee 0x18f2025c05b0066 0x7140a4812b0192 0x1b401083b10f7a) (w 0x56c07a824680df 0x1bc0ca888d03ce 0x7c14482910d12 0xcc33184e703ee))) (q (q (w 0x4a42a3873f00b6 0x1be01083b1038a 0x13ac36782e70d55 0x1b7c26984e90686) (w 0x1a245968ba508f2 0x740f3823117da 0x1eb412b824502b6 0x151c39f804b00de)) (q (w 0x7dc1d881c50252 0xcc331802109ce 0x13bc4b386b880f3 0x11cc15f82f309d2) (w 0x205436b84a11162 0x6544a780790362 0x95c122815b03ce 0x12c0ab806f0f5a)))))) (q (q (q (q (q (w 0x198c27381f7090a 0x151442f805b0066 0x71409485470e7e 0x7419180210762) (w 0x198c27381f7095e 0x289a00ec0210066 0x52c40881590096 0x139c0fb87bd003a)) (q (w 0x16c01986630042 0x12e44a8c3c803b 0x1a842f88409022e 0x1cb40a38a7f02b2) (w 0x195c0a1881100da 0x139c0fb805b003a 0x8401986630f7a 0x8944598a64803b))) (q (q (w 0x7bc2e582b302b2 0x25432b402183e6 0x1ae4074863d0f4a 0x13bc119800901f2) (w 0x26bc32b4033803a 0x2f6a02dc01d01de 0x4a432b406d93d2 0x2d8c142406f808a)) (q (w 0x24cc0f0833080f3 0x27cc03c801900b6 0x24cc00f81e100da 0x16c1c1807900b6) (w 0x9fc0f3406d80f2 0x3094021800900b6 0xa7431e40798fca 0x1ae42ee8095183e)))) (q (q (q (w 0xe941d485750d8a 0x1aac31180bd0736 0x164033808f0102 0x14dc0374059803a) (w 0x28bc02c82470ade 0x2a4c50a828703fe 0x16c0ad80450cae 0x30943f280430012)) (q (w 0x1b403c816d0cee 0x16e4e18a9c80b3 0x1a6c0f38add1539 0x20c2036c9e500b2) (w 0x56c02e806f811e 0x12d4130865700da 0x7fc425867713ca 0x2345b1405d850e))) (q (q (w 0x1e600e851a80db 0x276311807f8102 0x1b92051c6770cae 0x1e3c5b18ba31756) (w 0xa144f280590146 0x7945b140ab9096 0x17438f80ab0f1e 0x17614389e5050a)) (q (w 0x257c0ba820b1539 0x1402e80590d36 0x2ee5c080ab850a 0x178c25e84ff058d) (w 0xbcc23781ff0bfe 0x7430085df0862 0x14441ec82c6817b 0x11bc24280bd0dc6))))) (q (q (q (q (w 0x18042ef869b05e6 0x1b3c21884bd09aa 0x17fc2f1805d0dbe 0x2f600e81ff00b2) (w 0x1b5c05e87f90d71 0x164055800900ce 0x143c28386e2817b 0xb1435580e707b2)) (q (w 0x2e0c1768485064e 0x17cc05e8acb0642 0x1a6c301853b0b3e 0x17421c80590d9e) (w 0x2ec14480ab0012 0xa1c02e85cf003a 0x27941c7828480bb 0x16402d869a8157))) (q (q (w 0x29a205dc1b100ba 0xa1c14281590396 0xa8c05d81b113ca 0x6c44f280ab02b2) (w 0x2ac02d805c8157 0x16e0d880590d36 0x30c055c01d1349 0xfc32b805b0177)) (q (w 0x16c01580630012 0xc342e589328057 0xac140805b00b2 0xfc3d2402b8362) (w 0xae02d802b00c7 0xce436d80870d89 0x1a6c004827f0676 0x11401f803900c6)))) (q (q (q (w 0xa144758a5c80b7 0x71458f806d0186 0x1a6c301851b0a6e 0x18e00e801f0cee) (w 0x146c029c08100a5 0x195c00f867700c6 0x1a6c45d801d00b6 0x1b64d586de80c7)) (q (w 0x21e00e851b0cad 0x19dc32b86ab011e 0x23c03c40bd89da 0x16c27580bc8183) (w 0x99412f8158817b 0x19dc311821304aa 0x32e03d808f0106 0x1c42c580c70c79))) (q (q (w 0x12f41a1836b00d2 0xb0c223823f0982 0x1ec01e80430012 0xcc19580810c46) (w 0x178c29884f30cee 0xbb430185370bfe 0x18042ef8471062e 0x1b3c36f84311222)) (q (w 0x2406586ab09de 0x195c0d3803d0086 0x1b5c05e81e300b6 0x18c02c81950056) (w 0xef40934069803a 0x19c26083d70d72 0x14dc176806903fe 0x17fc30189110bc6))))))) (q (q (q (q (q (q (w 0xcc27786cf0862 0x1b5c06586ab09e6 0x69c0ca805b0cae 0x10c004805903c6) (w 0x2f436f8063007a 0x195c28d801d0056 0x252015c01d00b6 0xb0c37f4033803a)) (q (w 0x1660fb806a807b 0x1b7a02dc2110dbd 0x12d421d40638e3e 0x1ae26486de80d3) (w 0x872038c4cd0dbd 0x742114095896a 0x31e1aa86de817b 0x1b7a065c4b506c9))) (q (q (w 0x134436f40df86ba 0x3d600e850481d3 0x10e207cc3590dbd 0x742ee40fd896a) (w 0x41600e85808203 0x14ea084c4b51041 0x7428e410b803a 0x44600e85fe821f)) (q (w 0x180a089c01d0eb5 0x743004117803a 0x47600e85ee8237 0x12da091c01d0ee1) (w 0x741114125803a 0x4b628186de8257 0x13a09cc4b50ba9 0x12d44b1404f803a)))) (q (q (q (w 0x54625a877a829b 0x1b7a0aac4b506c5 0x12d4559415d941a 0x5a625a898082c3) (w 0x1e020b5c01d08d9 0x740e1416d803a 0x5e600e841e82eb 0x1f520bdc01d0f9d)) (q (w 0x741bc417d803a 0x60625a84e282ff 0x9420c1c4b50e85 0x744ee4185803a) (w 0x62625a81be830f 0x257a0c5c01d0a99 0x1a2c36f4193896a 0x66e25a89768333))) (q (q (w 0x9320d0c01d0e05 0x12d44b741a3896a 0x6e600e81b8834b 0x1dba0dec4b51125) (w 0x5cc36f41bf803a 0x70600e883482e7 0x174a0e1c01d1221 0x12d414d41c9803a)) (q (w 0x6d625a81b48397 0xa208cc01d0231 0x741654029803a 0x74610186de839b) (w 0xe7a053c4b5014d 0x742bf41d5896a 0x76e00e88ae83af 0x1b7a0f0c3190dbd))))) (q (q (q (q (w 0x741a741e38c0a 0x79625a89c6803b 0x1b7a0f4c4b506d1 0x12d430641f385e2) (w 0x7f625a824a83f3 0x1c540aa8c030731 0x7cc0ac8ae10462 0x1cd455781f7102a)) (q (w 0x27040b78177007e 0x28dc37280a50032 0x6601f80a50e52 0x28dc00c86e10dc9) (w 0x6601f80a50e52 0x229c1c5805703f1 0xab40fb82810ea2 0x13cc00c81b110fe))) (q (q (w 0x2abc01f80a5026e 0x2e8407e81e28033 0x27944e0815904c2 0x18ba02bc1b10f4a) (w 0x2d8c2588b0f008a 0x5be02c814303ee 0x1eb43f9881904d5 0x7c02c813f02de)) (q (w 0x1e84142416f83ee 0x8cc406415d82ba 0x7c37280190a96 0x220b7c4ef02de) (w 0x2f540a180391486 0xc420b7c01902de 0x660b780ef0032 0xf9c147816b04e5)))) (q (q (q (w 0x6cc4f9416b81aa 0x2f6201cc0030072 0x1a540b7c11b0862 0x63c39341b38d26) (w 0x76e10281da831f 0xd6a06ac0d50341 0x7ce03d840f0296 0x44209ec13d1629)) (q (w 0x1e20fcc9b30eee 0x100c4b4420386b6 0x5fa105c1490413 0x69c44642118186) (w 0x6401a421382a6 0x86e36980088433 0x3210ec6ad0c51 0x7f4336400d8692))) (q (q (w 0x1aac08881d70eee 0x6161a4818483af 0x1ae210fc3370201 0x7b2110c08503f2) (w 0x1a420f6c03f02ee 0x87c05f4223960a 0x2f40fe40bf8fc2 0x1e4a0fec5ab0b7e)) (q (w 0x1eac0798a53027e 0x7ac0b88158843f 0x2b9c0758291055a 0x288400480ef008a) (w 0x1b92075c4f1043e 0x7dc3d28a7f0042 0x7dc1ee813501ca 0x1b92010c03501d6)))))) (q (q (q (q (q (w 0x7c0f5817705aa 0x4fc3d28134844b 0x3ac0f58177044a 0x2b409881d6844b) (w 0x18ac0a1813b1602 0x5dc498822500b2 0x840f5887f02e2 0x2b62010c01f01d6)) (q (w 0x1eb415a812f05fa 0x2a9c5b1417783ee 0xf4530417782ee 0x2b40c887770262) (w 0x4cc15b811100f6 0x284c13d8bfd07ba 0x7c3558ba102e2 0x5dc0758159007e))) (q (q (w 0x84148878b0522 0x69409782b2807b 0x1a2098c01f050a 0x1fe405f405780ae) (w 0x4bc141816100ce 0x26a415a8143027e 0x4c40ca81df0562 0x5dc01e80570cf6)) (q (w 0x7c10f8021007e 0x198c010c03501d6 0x15e1f3898e807b 0x5fc0d085010399) (w 0x5ba05fc2050692 0x266408b40eb890e 0x18430e80b082c3 0x198a058c395003e)))) (q (q (q (w 0x1d240d4417782da 0x32e065835f057a 0x5861a1807b02c1 0x7c030861d0159) (w 0xafc180835e834b 0x6961ca81a48353 0x2c40d2830b112d 0x6a4065831283af)) (q (w 0x6940eb80610136 0xc24004409b8162 0x69403080970136 0xb0c0b040618162) (w 0x62a04dc3930d56 0x26c19540b1833e 0x15940dc406180c2 0x32e01d86208137))) (q (q (w 0x5620b0c2690e71 0x62e40882b715be 0x1aaa03fc07f0c31 0x13bc06840c18182) (w 0x113a0cfc1170a6e 0x45a0d2c1f7008a 0x7d40f541a99312 0x603e800083af)) (q (w 0x56203ec17103ad 0x6c455f8aa313ca 0x71e0e3815883af 0xb620a9c1530355) (w 0x7dc00f8143162a 0x4264a781088357 0x89608d859d0fb9 0x24fa113c6250d45))))) (q (q (q (q (w 0x46a114c11b0ec2 0x74c49f422b908a 0x24e04988da845b 0x48a117c01d0cc5) (w 0x48425c4231811e 0x7ce00f81f2846b 0x75a10fc01f043d 0xa5c0e542378776)) (q (w 0x8600c80208397 0x7520fec38103f9 0xc240038381118a 0x43a0eacaf30516) (w 0x267c0a6809b8136 0x75400386f501fa 0x20cc016840d0cc6 0x198a003c30901f2))) (q (q (w 0x1de433b409b8136 0x1c355832b0586 0x75418483d70686 0x1be4419803b0cae) (w 0x50435040078612 0x3e63b1811a8077 0x8e137802304e1 0x243c14a8ad50509)) (q (w 0x2b1c00441d581ca 0x86e573821a8473 0x8a211dc0c3037d 0xb140d44229832a) (w 0x8f604883448353 0x9bc5ea828915a1 0x6540df82050186 0x95c5fc423f8286)))) (q (q (q (w 0xa240ca82b103ce 0x15bc2bd82db04ea 0x412120c99d040a 0x90e102817f0d1a) (w 0x32c40788690011 0x1bd430540cb955a 0xe9c1e385c903f6 0x92e216842b0d7e)) (q (w 0x5f40cb819d0401 0x5f6087853904e2 0x29720cbc7ff03b1 0xc50342018afa) (w 0x28245af8158849b 0x194c4ae416182c2 0x198a128c4b11076 0x69c33142539382))) (q (q (w 0x9565518662834f 0x21a12ecabf0cc5 0xfec319408786b6 0x75609d81d484bf) (w 0xf6a0ebc1d70cc5 0x4042d5800d0aa6 0x1f84080400d822e 0x7c0f7815284c3)) (q (w 0x98e565866282a7 0x5ea132c6ed0d5d 0x10cc2e2858701ba 0x44e08988231886) (w 0x1720bdc2890421 0x3ee00481af01f6 0x274a0f8c1f10425 0x294447a4211803e)))))))) (q (q (q (q (q (q (q (w 0xf344d088048427 0x9a6136824684cf 0x9be31a81470c35 0x18ca138c3410d09) (w 0x97a0c6c18d07d6 0x1fdc331425f87e6 0x296c2c8832e84e7 0x9e649783d284eb)) (q (w 0x1e213ec0530859 0x67c1d8406f80de 0xa362b3823484ff 0x9f613e83a90389) (w 0x27ca0e6c4d50399 0x1b3a14ac33313ea 0xdac1a8429984fe 0x10c414dc4c1097a))) (q (q (w 0x22c4f085a10532 0x36c08885e3011e 0x1bc03c820501ae 0x14dc09382110dae) (w 0x1d440684211822e 0x236046815881a3 0x73214cc31705f5 0x9e20e6c5150686)) (q (w 0x9fc07e80c300ca 0x1bc06d86b90422 0x1452032c01f0cee 0xfec1f58a0b06e6) (w 0x20431e8623054e 0x19403c80c90186 0x196138801f13aa 0x9e2138c06f0ced)))) (q (q (q (w 0x9e636080c30916 0x97c0c682a70399 0x30c07e820504f2 0x7c06486330cda) (w 0x99408b853701a2 0x9fc00f80650cda 0x91a032c0ab0422 0x10ca068c179175a)) (q (w 0x171c2d0829b02da 0x159c30d417993c2 0x168414d84310fb2 0x23c045808113c2) (w 0x36c102827f0242 0x4442f1807901ae 0x1940fb82410dae 0x5bc14c81c28103))) (q (q (w 0x16642d0829b04da 0x4442f180830002 0x1e406b80d901b6 0x159c30789d10646) (w 0x166c33780c90c52 0x14dc093827f003e 0x636b8081022e 0x1ba040c28d040d)) (q (w 0x7dc12840018002 0xce4333827f003e 0x6032801f0002 0x26a032c1b90cc5) (w 0x6000827f003e 0x1aac0408801156d 0x30c000801f011e 0xec4055807901b6))))) (q (q (q (q (w 0x81404581788103 0x4442f180d701b6 0x91c37487fe8107 0x20a045c66301a2) (w 0x44439f808b011e 0x3f4331846b01b6 0x404080ab040a 0x19dc037801f04fe)) (q (w 0x159c03f4001803e 0x18cc0bb801f0cda 0x19b413f86bd0192 0x1a240558001003e) (w 0x714029810c8003 0x7c3328001011e 0x1be5f2800080a7 0x304000827d00f1))) (q (q (w 0x10b439085ae80f3 0x7c03c866480ff 0x14dc03c821c8103 0x1bc040801f022e) (w 0x244c17488bc80df 0x92c216875f0856 0x1ebc02940798d4a 0x8d408b81230a6e)) (q (w 0x714047810c80a7 0x40a4801f0cee 0x14c08b85370252 0xca44c9400180de) (w 0x10b421582130df6 0x246c62140538496 0x1be21e882d0122 0x20b2040c19d037d)))) (q (q (q (w 0x195a037c06f0112 0x104409940838002 0xe5c437408b81e2 0x242ca88690082) (w 0x22e003801f0116 0x11457382391035 0x1c74344408f8e6e 0x198c36b810f0aca)) (q (w 0x1c041808b011e 0x4cc08182b28123 0x76c60880c30512 0x90c344409b840a) (w 0x114061813700f6 0x1ecc43c40c18e6e 0x3260b28a4b04ae 0x3240048aad0c69))) (q (q (w 0xbb4185870713be 0x85c0db86270b76 0x2a14331801f0302 0x15c408b85b301fa) (w 0x2a1438240c9821e 0x1aac35c8c43085e 0x178c34480c909de 0x32636280c10222)) (q (w 0x1ec159817b0265 0x814525824704ae 0x34400f8bc081a3 0x198c344810f0ae2) (w 0x1aac1ce811281af 0x1ae41ef810109de 0x1a240688163087a 0x198c087857101ae)))))) (q (q (q (q (q (w 0x20c064846b0182 0x3744a940d78122 0x32c35580bf1886 0x4940b281630c66) (w 0x19fc35786c701a2 0x16cc23580c901ae 0x43c29c8571022e 0x4442f1810b0be6)) (q (w 0x24404180c10cc6 0x1b5c04d8688817f 0x14e406086630193 0x20c05f810f0ae2) (w 0xe43f38136817f 0x1d2400f804515ce 0x14460085128183 0x2ae44738a85091e))) (q (q (w 0x2fc04180c10d8a 0x13640a789368183 0xe7419e81750256 0x17cc60f86e30202) (w 0x11ac55c84a50216 0x1d4435580c10d8a 0x23a048c0bf0122 0x3060328737118a)) (q (w 0x20c0878565003e 0x24605f87490122 0x2fe57380390011 0x1b4c01884570a4d) (w 0x22018c7370436 0x32e57386d301c2 0x7dc10a807d0131 0x24433b407d808a)))) (q (q (q (w 0x4c1cc4091803e 0x8040ab81b68027 0x35e436836c8133 0x2ba206cc1950475) (w 0x318c60081591392 0x12ec15a40db96be 0x2ada081c1f713d6 0x281a048c6c50122)) (q (w 0x1ae2086c0d70132 0x35c50341139886 0x10bc081810c8243 0x56c27786ab0226) (w 0x7dc0c5410381a2 0x7dc55582b6821b 0x71c15a4123803e 0x48e0fb81231022))) (q (q (w 0x482046ca090119 0x198c04c8c27085e 0x200406c85ba8243 0x170435c40d9860e) (w 0x13c31841278dc6 0x4ae4318662809f 0x2ba209bc7131509 0x4dc07e805111a2)) (q (w 0x1460488705091e 0x81431e80d9024d 0x1f8206cc10f0a72 0x16fc05e83d9079a) (w 0x36458040bd822e 0x3663448ab7017a 0x1d4458080bd0051 0x20c09d813f01b2))))) (q (q (q (q (w 0x88a028c0510122 0x4da014c0290672 0xb7400440d99346 0x102c078812f10de) (w 0x3c618380070606 0x2c0402781850d71 0x4fc34484ef0d56 0x2a941918749087a)) (q (w 0x4ec02880d901e2 0x2adc38280830122 0x1460fb8790809f 0x1b3a06cc01f0349) (w 0x2c633186890162 0x1b5c5af895d00a2 0x1460418705009e 0x21040138a5b08cd))) (q (q (w 0x1b5c05881f7008a 0x244041813b0e0a 0x9e55b804f00a2 0x18c2028c7fb1601) (w 0x343f181590306 0x1aac1d98289020e 0x198c27781db107a 0x1440808aa701b2)) (q (w 0x2d7c21e86d70646 0x4ec3448205009e 0x20c3a48091027e 0x3655b8705004e) (w 0x10f402886dd0201 0x4ec09f8027001a 0x3636280910106 0x9e04181430f71)))) (q (q (q (w 0x13e3a8801f042e 0x23840238045045d 0x93c04283870586 0x45c34485ab0c46) (w 0x1161cd86ab0286 0x11e05f891f0e6d 0x10b407688d50089 0x13c04181430116)) (q (w 0x2363c3808c808b 0x10b41cd823d0381 0x207c0d4831505ea 0x1aac34d82c50286) (w 0x45436781170b56 0x34041804f008a 0x26c5e780d0808b 0x13e08785390ae2))) (q (q (w 0x1d7c46a87b90359 0x29e2048c0830286 0x2440468663009e 0x1b22027c0830286) (w 0x47431b408d882e 0x10a44e783d901aa 0xd241f1839b0d12 0x9c355869b0d72)) (q (w 0x20c0a1875f009e 0x24400f81170b56 0x202435c40278ea2 0x18ec046404f8dae) (w 0xf64027808d8d62 0x1a6c34481430856 0x3b43af80270d56 0x45c2cf85b30122))))))) (q (q (q (q (q (q (w 0x340418143008a 0x50c0458554804f 0x1a22022c00d0106 0x47a027c16501a2) (w 0x1e3c01b82c1053e 0x11c5a48869002a 0x2fc0a980390f86 0x13a00ac143003e)) (q (w 0x1b3c0a1810f0ae2 0xde04180150cc6 0xb8c47e88e10095 0x16540a3872d15a6) (w 0x9a438040478286 0x188c22e808502fa 0x219c22182c90db6 0x15c42b281650d12))) (q (q (w 0x1b3c0888531021e 0x73c14483af085e 0xdc3a886ab008e 0x50c00a86630132) (w 0x9c022800d0106 0x1b8c09286b8802b 0x1552013c63d0d12 0x50c0604015802a)) (q (w 0x7c08785650106 0x8ac36b40378aaa 0x11e344804582ca 0x560068015006d) (w 0x198c04280c30039 0x5da00ec6ab028a 0x43278b7503ee 0x50c4ba876c806f)))) (q (q (q (w 0x184201bc48f006e 0x19e40e08161010a 0x2d7c0868663008a 0x3b42f5808c808b) (w 0x16cc02286810d26 0x27c1cd86ab022e 0x50c21687b90ebe 0x5400680370106)) (q (w 0x1160fb86be806f 0x1040ac80730011 0x23ec53881fb0812 0x170c070890b0856) (w 0x22c125842d0d7e 0x6ac0bb40418286 0x50c062404b8d4a 0x1160a18044809f))) (q (q (w 0x14c435581210d35 0x1040258111009e 0x20c36780450286 0x10601b8015001a) (w 0x192022c07900a5 0x43c2b286a50356 0x2102025c01f0106 0x11c3318123031e)) (q (w 0x72023c0830286 0x2cc3e28209021a 0x1ac40b5826f0c6a 0x11c34086c90da2) (w 0x16cc29c85f30096 0x11408b810f0216 0x3402080830286 0x26ca00ac037002a))))) (q (q (q (q (w 0x81435c802300de 0x16ac29c85e30d12 0xa2408b810f0222 0x10b41cd8031039e) (w 0x22c235801f11aa 0x13bc35587490286 0x8e0a38026803b 0x1ae414480dd02fd)) (q (w 0x10cc2e28023039e 0x1a24068811302c6 0x15c429c85f30bc6 0x43c08581110b66) (w 0x198c3558143022e 0x22c277801d0196 0x1d242358143087a 0x61c26b8488803b))) (q (q (w 0x96c12c83d901ea 0xa3c04281050856 0x81436d86e30c46 0x50c08585f30d12) (w 0x2c2409e863d0d56 0x1d2427781150272 0x50c11f80988047 0x10bc06b8a07004f)) (q (w 0x13bc35586890226 0x43c08885390bc6 0x1d24011801d0286 0x8e0d88662803b) (w 0x198a018c0430cc5 0x79c3314037807e 0x1060f58662807f 0x6ea021c1f50cc5)))) (q (q (q (w 0x6bc331404583a6 0x12e0ef8662808f 0x198a027c1710cc5 0x7bc331405383ba) (w 0x1be40d866280cb 0x1822039c7e50cc5 0x27f4331407983a6 0x2360a886628117)) (q (w 0x198a048c78f0cc5 0x2a04331409994fe 0x2ce49986628163 0x198a05fc3210cc5) (w 0x2c3c33140c18a96 0x32e5e98662818b 0x198a06acbed0cc5 0x1eac33140d78492))) (q (q (w 0x3760e9881c81b3 0x198a070c1d30331 0x27b433140ed9076 0x3d639b866281e3) (w 0x198a083cb830cc5 0x270c331410d8396 0x38e0718662822b 0x198a08ec31f0cc5)) (q (w 0x2b74331411f860a 0x48e11b86628243 0x198a092ca050cc5 0x8cc331412783c6) (w 0x4de33d8662825f 0x198a09cc15f0cc5 0x74c0e7413b9846 0x17602e8662827b)))))) (q (q (q (q (q (w 0x512015c02b0cc5 0x1e84331414583a6 0x53e0f88662828f 0x198a0a8c15d0cc5) (w 0x7b433140398072 0x6600c866282a7 0x198a0aec21f0cc5 0x86433140218042)) (q (w 0x16602c866282bf 0x198a0b0c1ab0cc5 0x2e6c331416595ca 0x5c60e9822882d7) (w 0x198a07dc0fb0cc5 0x23c331407d80fa 0x5d614a8662811f 0x4cc29580c30101))) (q (q (w 0xec2040c07b0112 0xc1c133400d801a 0x14e40644089801a 0x1d24047810f0ae2) (w 0x1c04480830286 0x20a044c015001a 0x23e0068015003a 0x204295834d0709)) (q (w 0x44c0ce84330b8a 0x76411681630d12 0x10b403e86ab0736 0x20c0a1808f09de) (w 0x4442d585650bc6 0x11ac3a48117021e 0x22400a843d001a 0x1e8c03780f480fb)))) (q (q (q (w 0x3440ad86d70136 0x1f408785710a72 0x1d2400680830286 0x90a037c0150d12) (w 0x1a2435580c307c2 0x1a942778161028a 0x1d2400e80db00de 0x20c00a800d0286)) (q (w 0x2061e4803e80fb 0x1f434482050205 0x4442b885390bc6 0x5400e8749021e) (w 0x34041814300de 0x1f60378a78803b 0x10b2044c09b0dad 0x15dc22c84ef10f6))) (q (q (w 0x2240a1816b02a6 0x1a401380d102b6 0x43c29c857100de 0x7400a80830286) (w 0x52034c07d001a 0x202034c0690e92 0x9c068809b02b6 0x3408785390ae2)) (q (w 0x195c0a187490dae 0x7400680690002 0x61d88689002a 0xd2006cb3f0661) (w 0x2200ac0010ea2 0xc1c0ba812d0062 0xa2c0008023025e 0x4183826301fa))))) (q (q (q (q (w 0x14c07186e4803b 0x69c0f48ae10096 0x2b02013c001052e 0x1bc450a8069837a) (w 0x414b8027014e 0x1b3c07586e2804f 0x1be36b86db032a 0xa1c04681e50ff1)) (q (w 0x196203ec00113ca 0x83c000408181d6 0x16e02d80008107 0x2044c2910001) (w 0x18c00040238046 0x23e07b800080c7 0x204dc0f30001 0x3bc00040a781ca))) (q (q (w 0x34614080008193 0x206dc2850001 0xa1c00040e38506 0x3be0d3800081cb) (w 0x2023c0470001 0xa4c00040f3852e 0x3de13b800081eb 0x2081c27b0001)) (q (w 0x1e9400041118f2a 0x56e44380008227 0x203cc0790001 0x1e74000412d825a) (w 0x1b6036800082c3 0x2046c08d0001 0x2c400041638cc2 0x2fe05f80008163)))) (q (q (q (w 0x20bac2550001 0x2d8c00041779206 0x5ee2fa800082f3 0x20becba70001) (w 0x75400040d981b2 0x37606e800082ff 0x2070c0e10001 0x215400040f181e2)) (q (w 0x60e46480008303 0x20c2c90d0001 0x9740004107820e 0x4360868000830f) (w 0x20c5c2530001 0x39c000418d836a 0x5360a6800081cf 0x20c7c1d10001))) (q (q (w 0x78400041238246 0x6761db80008333 0x20d2c79b0001 0x4bc0004127824e) (w 0x4de09b8000825f 0x209cc1390001 0x1740004035806a 0x69e4f2800080bb)) (q (w 0x2015c02b0001 0x53c0004147828e 0x5460a88000829f 0x200cc0190001) (w 0x84000415d82ba 0x6a63c680008043 0x201ec03d0001 0x57c00041318262))))))))) (q (q (q (q (q (q (q (w 0x16602c800082bf 0x2066c0cd0001 0x3ec00041ab83ae 0x5d403981588003) (w 0x18c06f818e80e7 0x195408f80df828e 0x11c077819902b2 0xc43fa821681f7)) (q (w 0x5d61e48814823f 0x30c08786fd015d 0x26c439082c0815f 0x8c0b1418f8062) (w 0xc4421813a82c7 0x9e0b180268277 0x9c07e813700dd 0x256433b402780ba))) (q (q (w 0x5ec3a8806f8d56 0x56432a813b02a2 0x1bf401380ef0332 0xc40394151821e) (w 0x58e03681a70012 0x1b94013812f02a2 0x5461398146804f 0x9c06180ab0ddd)) (q (w 0x5ee43680be8157 0x2ac32680bb004d 0x5ec04680be804f 0x2ee62081b28157) (w 0xf2405fc0ed0961 0x2aa076c0270046 0x5bc36740ab81fa 0x12bc0588485032a)))) (q (q (q (w 0xf2407980150dae 0x31200ac02701da 0xf240ba84b10056 0x3b400a8027029e) (w 0x6410b4015803e 0x22a058c015004f 0x6aa076c7a30246 0x48e01c8127006e)) (q (w 0x10dc00380fb02c5 0x54058808f0246 0x2c0408e800081f7 0x22000c08f0032) (w 0x1ec0b080d9006e 0x23c0b980010232 0x2c4047812301f6 0x1b1400a80190d56))) (q (q (w 0x5401c80ec8003 0x303c187851880f7 0x16c0358159092e 0x61c09c8c0101a2) (w 0x1ec0bd8009006e 0xe409180c90166 0x405880150046 0x24a449183128073)) (q (w 0x1e8c58880190256 0x1b8c361812a80d7 0x30c08b85b30d72 0x5c060810300d6) (w 0x22c00c87a3001a 0x401c812f024a 0x1b1455b86c5002a 0xac1984001803e))))) (q (q (q (q (w 0x40738805059e 0x47c02e8147042e 0x8c4128146802b 0x1f402481aa802f) (w 0x5410b808d002e 0xfcc08483d2802f 0x56404880ca8073 0x22447580ce80d7)) (q (w 0x27203dc1170a6e 0x2a0c03d815900aa 0xe3433b80ef0002 0x53401181a30ff2) (w 0x5c0028015011a 0x12c029801a80ab 0x15421388b1095e 0x3bc1ca838d0722))) (q (q (w 0x68c3fc83530072 0x140a6808d0046 0x560008015002e 0x2240ac8ba3019d) (w 0xfbc06383d0802f 0x1d440c780de8037 0x1c00e8163086e 0x35a003c0010036)) (q (w 0xfa00dc17700e2 0x6c09380110122 0x4601181ab034e 0x1ca00dc04701bd) (w 0x3a4072401d834e 0x4421b801b0073 0xbc00e403f802a 0x1b4004803f07ae)))) (q (q (q (w 0x5400884370036 0x3bc0cc806a8037 0x67200ec0150036 0x7402580870296) (w 0xe400080150ea2 0x4400d80030ff2 0x85a001c015000e 0x56287842705ee)) (q (w 0x4dc00dc121017d 0x120c08381a7002a 0x3f401180ab01e2 0x1da40c88164802b) (w 0x694041810d02b2 0x5a200ec0ef01e6 0x542017c08301ee 0x69200ec217003a))) (q (q (w 0xb845fa402f805e 0x28bc0ac81210732 0x1e7c0d2808300ce 0x51c017819b042e) (w 0x11c0778001002a 0x6940c98068805f 0x69406a80948073 0x7401780050072)) (q (w 0x3bc0008003002a 0x4a40198206803b 0x1942017c1170a6e 0x1aca01cc64f0102) (w 0xfe35886bb01d6 0x82c019c0330c79 0x45c29b806e80a7 0x1b6c029803e80ab)))))) (q (q (q (q (q (w 0xe402a81950002 0x5400e81950db6 0x23aa029c0030002 0x1d425040678112) (w 0x12c25884af14de 0x14c13a85bd0062 0x3bc0008003002a 0x6140194031803a)) (q (w 0x540ca803f0072 0x24403d89d68067 0xfe0e286288073 0x5d425880490189) (w 0x11c07780530792 0x400a8031003a 0x13404a40538006 0x5c339404d8326))) (q (q (w 0x3bc02680e30066 0xe400281170a6e 0x5454181950176 0x4a4017803e802f) (w 0x192a017c1170a6e 0x193c32886470d4e 0x52c0a4802e8067 0x14c00b803300b2)) (q (w 0x74018811b0bbe 0x40018015032a 0xac006401580ba 0x11c01187510276) (w 0x2a0c3a88202801b 0x56432a8ba3001a 0x5400180010332 0x16c0be400d81de)))) (q (q (q (w 0x192c2d881c8802f 0x7632886590c8e 0x191c32586a90449 0x235c138802f8ca2) (w 0xc00b81590086 0x1d4435580ef0046 0xba00bc015001a 0x1aac40a88d700aa)) (q (w 0x343a880170792 0x54001802301de 0x3609781628007 0xc00682711505) (w 0xc0d3801b002a 0x360138003815e 0x4cc09a80370159 0xec0b981430032))) (q (q (w 0x3400880070002 0x392003c003011e 0x244c031815b028e 0x2f540bf8ad3006e) (w 0x640af814302ba 0x1c00680030002 0x50404c8112801b 0x2992008c0030002)) (q (w 0x4400c815f0286 0x3405380070002 0x102000c01f0006 0x56402786550056) (w 0x407780e30112 0x1e3a480008007 0x2872001c00301c9 0x427786ab12b2))))) (q (q (q (q (w 0x51a006c1170a6e 0x12c04880830bf6 0x7cc08282570562 0x3dc0ff800d15aa) (w 0x19dc00084ef0006 0x68c02a801c801b 0x334023819509de 0x46011800d0002)) (q (w 0x13c32a80490081 0x44002808302b2 0xc02380ef001a 0xe00087490002) (w 0x5ac0d3818b02b1 0x38a001c0030002 0x2a9c0ac817901aa 0x1607780030002))) (q (q (w 0x69c0ac88ad15fd 0x4001811501b6 0x8c433b4003800a 0x427786ab0cae) (w 0x427880030186 0x1601087488007 0x36001800101de 0xac415a813f04d5)) (q (w 0x1c01e806501ea 0x64000800d02d6 0x840cc40078006 0xc000800702ae) (w 0x3bc0a98008800f 0xc064809b0002 0xc0008007000a 0x5c4000c00109e2)))) (q (q (q (w 0x19dc0b686ce8007 0x19dc32b819f0002 0x55c0224005803e 0x1e06e814d012a) (w 0x22006ca5901f1 0x34a008c005031a 0x17c06e40158c3a 0x66016814c802f)) (q (w 0x7c3fd816d0ced 0x114407e401b8002 0xc1c20581891116 0x7f4336401d806a) (w 0x863f08117017a 0x7c355843d00a2 0xd40bf862f003a 0x8e00280930036))) (q (q (w 0x263c1dc80251149 0xcf430b8a6d0692 0x16cc31c83a1073a 0x2d41224025822e) (w 0x19b452c8619010a 0x43c0108571004a 0x1f8423586ab0646 0x4400e80930046)) (q (w 0x7c00d80350002 0x54002817f0c5e 0x294a00ac62f000a 0x7c2fe81a9027e) (w 0x540038000803b 0x18bc00d801d003e 0x4043624021800a 0x183a011c43d00a2))))))) (q (q (q (q (q (w 0x4041d0822702da 0x8c006801f0d56 0xd40bf80791626 0x6c00f80150002) (w 0x3600280210126 0x165200ac0050226 0xe8407f4021827e 0x1abc35d86310c2e)) (q (w 0x8408581a10b72 0x23c05387e1002a 0xd4355800d0186 0x36002862f0036) (w 0x392003c019000d 0x7c008805f0006 0x142078bd5001e 0x2840034003801a))) (q (q (w 0x400f8bd5081e 0x56001800d000a 0x540568a53002d 0x3c00f80010006) (w 0x34002840f17aa 0x4400f80068007 0x2f54007800302b6 0x14000801f081e)) (q (w 0x1ee401a4003801a 0x1e00680050286 0xa008c0570dc5 0x93200ac0050226) (w 0x244c08184ef01fa 0x5e0a1808f027a 0x10241ba80130e51 0x10ac0528155041a)))) (q (q (q (w 0xc053808f09de 0x4e00680050286 0x8840fc82ef0c25 0xf64054839b0cee) (w 0x16cc35c82f90342 0xd9c00f86ab022e 0x4c00cc8290582 0x400a800b002e)) (q (w 0x50c0038ad30186 0xc053808f001a 0x30c00c4013800a 0x29c006814315a6) (w 0x23c00381130016 0x1b8a005c0050006 0x18f414481971832 0x150c0a1801f027a))) (q (q (w 0x5e0878565022e 0x170c21588b10ed9 0x4c00584ef002e 0x30c000800715a6) (w 0x340a1808f014e 0x4c2003c0050006 0x2dc3ac80f514ba 0x1ca405c83ad00ee)) (q (w 0x1c0338113012e 0x324053800d0286 0x4f2003c0050006 0x40a180f3013e) (w 0x2e003800d000a 0x29435580110d71 0x5408b88690b66 0x3400581430c7a))))) (q (q (q (q (w 0xc04780a70186 0x44a005c007000a 0x1c00581410b2a 0xe002800d0006) (w 0xc1c438812d0ff9 0x7c05140078006 0x1e00e80068017 0x4047807f0289)) (q (w 0x299400187490286 0xd40bf8028801b 0x23c00380118016 0x2c0436282610016) (w 0x2c0bf801b006a 0xc2406980e0800f 0x60c047801100c2 0x4041ec87e10302))) (q (q (w 0x6c01a8b010d8a 0x2c0bf8001000e 0x3c07040078006 0x42078bd514a6) (w 0x2992000c01f0006 0x32000c001011e 0x6c0a1803502fe 0x6c01a817f0002)) (q (w 0x600580070286 0x444001c1a90011 0x18bc002813f0042 0x23bc0b340078002) (w 0x1c0a580670aaa 0x8400140098002 0x52c002815b0012 0x1000e)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h55 h59 h60 h61 h95 h96 h123 h124 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1236,Z2369,Z3884⟩,⟨Z518,(R (R Z1495 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4059⟩,⟨Z667,Z1880,Z3196,Z667⟩,⟨(R u18 Z972 18),Z2170,Z3620,(R u18 Z972 18)⟩⟩,⟨⟨Z194,Z1288,Z2435,Z3937⟩,⟨Z551,(R u96 Z1539 96),(R Z2804 u114 114),Z4115⟩,⟨Z724,(R u98 Z1949 98),(R u63 Z3267 63),Z724⟩,⟨Z1039,Z2230,Z3706,Z1039⟩⟩,⟨⟨Z344,(R (R Z1363 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3963⟩,⟨(R Z617 u68 68),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2938 u59 59) u61 61),Z4137⟩,⟨Z810,(R u40 (R u8 Z2031 8) 40),Z3452,Z810⟩,⟨(R u18 Z1081 18),(R Z2299 u61 61),Z3763,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z447 65),(R u96 Z1425 96),Z2679,Z4025⟩,⟨Z645,(R Z1795 u97 97),(R (R Z3012 u114 114) u124 124),Z4166⟩,⟨Z926,(R Z2114 u97 97),Z3540,Z926⟩,⟨Z1161,Z2333,Z3835,Z1161⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1260 u17 17),Z2380,Z3891⟩,⟨Z528,Z1500,Z2767,(R (R Z4063 u60 60) u124 124)⟩,⟨(R (R Z692 u6 6) u16 16),Z1893,Z3220,(R (R Z692 u6 6) u16 16)⟩,⟨(R u82 Z998 82),(R Z2196 u59 59),Z3639,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1322 82),(R (R Z2484 u111 111) u128 128),Z3944⟩,⟨Z560,Z1551,Z2898,Z4121⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z1997,Z3324,(R (R (R Z749 u7 7) u16 16) u31 31)⟩,⟨Z1052,Z2256,Z3721,Z1052⟩⟩,⟨⟨(R Z348 u72 72),Z1369,(R u123 Z2622 123),Z3970⟩,⟨Z621,Z1766,Z2947,Z4153⟩,⟨(R u96 Z819 96),Z2076,Z3464,(R u96 Z819 96)⟩,⟨(R u82 Z1109 82),Z2309,Z3787,(R u82 Z1109 82)⟩⟩,⟨⟨Z455,(R u96 Z1437 96),(R (R Z2699 u114 114) u124 124),Z4039⟩,⟨Z650,(R u98 Z1839 98),(R u127 (R u123 Z3055 123) 127),Z650⟩,⟨Z937,(R u34 Z2122 34),Z3574,Z937⟩,⟨(R (R Z1179 u95 95) u119 119),Z2341,Z3848,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1268,(R u63 Z2390 63),Z3924⟩,⟨Z532,(R u96 Z1527 96),Z2782,Z4105⟩,⟨Z703,(R Z1901 u97 97),(R (R Z3224 u125 125) u128 128),Z703⟩,⟨(R u82 Z1011 82),(R u123 Z2210 123),Z3649,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),Z2499,Z3951⟩,⟨Z564,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4127⟩,⟨Z755,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3331,Z755⟩,⟨Z1064,(R Z2270 u124 124),Z3735,Z1064⟩⟩,⟨⟨(R u1 Z426 1),(R u123 Z1383 123),(R u123 Z2634 123),Z3976⟩,⟨Z626,Z1778,(R u123 Z2954 123),Z4157⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2086 u33 33),Z3491,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1120 82),(R (R Z2325 u111 111) u125 125),Z3800,(R u82 Z1120 82)⟩⟩,⟨⟨Z486,(R (R Z1470 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z4045⟩,⟨Z657,Z1860,(R u127 (R u123 Z3062 123) 127),Z657⟩,⟨Z950,(R u98 Z2148 98),Z3579,Z950⟩,⟨Z1212,Z2357,Z3868,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1282 u81 81),(R u63 Z2398 63),Z3931⟩,⟨Z544,Z1533,Z2793,Z4111⟩,⟨Z720,(R u40 (R u34 Z1917 34) 40),(R Z3228 u125 125),Z720⟩,⟨Z1027,(R Z2218 u111 111),Z3670,Z1027⟩⟩,⟨⟨Z340,Z1341,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3957⟩,⟨(R Z613 u68 68),(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),Z2932,(R (R Z4131 u60 60) u124 124)⟩,⟨(R (R Z776 u95 95) u111 111),(R u40 (R u8 Z2020 8) 40),Z3339,(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1071 u81 81),(R Z2275 u124 124),Z3758,(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z440 65),Z1397,(R Z2643 u119 119),Z3980⟩,⟨Z632,Z1789,(R (R Z2989 u50 50) u60 60),Z4162⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2102,Z3505,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2329,Z3809,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R Z511 u66 66),Z1479,Z2733,Z4053⟩,⟨Z663,Z1872,Z3189,Z663⟩,⟨(R Z964 u81 81),(R u98 Z2158 98),Z3594,(R Z964 u81 81)⟩,⟨(R u96 Z1223 96),Z2363,Z3880,(R u96 Z1223 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,Z2370,Z3885⟩,⟨Z519,(R (R Z1496 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4060⟩,⟨Z668,Z1881,(R Z3198 u61 61),Z668⟩,⟨(R u18 (R u4 Z973 4) 18),(R Z2191 u59 59),Z3632,(R u18 (R u4 Z973 4) 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1306 18),(R Z2458 u16 16),(R (R Z3938 u60 60) u124 124)⟩,⟨Z555,(R u96 Z1540 96),(R Z2805 u114 114),Z4118⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1958,(R u63 Z3272 63),(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨Z1043,Z2250,Z3716,Z1043⟩⟩,⟨⟨Z345,(R (R Z1364 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3964⟩,⟨Z618,Z1746,(R u123 Z2940 123),Z4138⟩,⟨(R u96 Z813 96),Z2064,Z3456,(R u96 Z813 96)⟩,⟨(R u18 Z1094 18),(R Z2300 u61 61),Z3764,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z449 65),(R u96 Z1426 96),Z2680,(R (R Z4032 u60 60) u124 124)⟩,⟨Z646,(R Z1796 u97 97),(R (R Z3013 u114 114) u124 124),(R (R Z4167 u60 60) u124 124)⟩,⟨Z934,(R Z2115 u97 97),Z3542,Z934⟩,⟨Z1167,Z2336,Z3837,Z1167⟩⟩⟩,⟨⟨⟨Z88,Z1262,Z2381,Z3918⟩,⟨Z529,Z1506,Z2768,Z4064⟩,⟨(R (R Z693 u6 6) u16 16),Z1894,Z3221,(R (R Z693 u6 6) u16 16)⟩,⟨(R u82 Z1000 82),Z2198,Z3641,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3945⟩,⟨Z561,(R u96 Z1644 96),(R (R (R Z2906 u104 104) u119 119) u128 128),(R (R Z4122 u60 60) u124 124)⟩,⟨(R (R Z750 u7 7) u31 31),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3325,(R (R Z750 u7 7) u31 31)⟩,⟨Z1053,Z2258,Z3722,Z1053⟩⟩,⟨⟨(R Z349 u72 72),Z1370,(R u123 Z2628 123),Z3971⟩,⟨Z622,(R (R Z1768 u33 33) u36 36),Z2948,Z4154⟩,⟨(R u96 Z822 96),Z2077,Z3465,(R u96 Z822 96)⟩,⟨(R u82 Z1113 82),Z2311,Z3789,(R u82 Z1113 82)⟩⟩,⟨⟨Z459,(R Z1444 u124 124),Z2700,Z4040⟩,⟨Z651,(R (R Z1850 u68 68) u104 104),(R u127 (R u123 Z3056 123) 127),Z651⟩,⟨(R Z940 u17 17),(R u34 Z2125 34),Z3575,(R Z940 u17 17)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2343,Z3854,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1273,(R u63 Z2392 63),Z3928⟩,⟨Z539,(R u96 Z1528 96),Z2783,Z4108⟩,⟨Z704,(R Z1903 u97 97),(R (R Z3225 u125 125) u128 128),Z704⟩,⟨(R Z1021 u68 68),Z2211,Z3651,(R Z1021 u68 68)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1331 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3952⟩,⟨Z565,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z2911 u104 104) u128 128),Z4128⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3333,(R (R Z773 u95 95) u111 111)⟩,⟨Z1065,(R Z2272 u124 124),Z3739,Z1065⟩⟩,⟨⟨Z429,(R u123 Z1387 123),(R u123 Z2635 123),Z3977⟩,⟨Z627,Z1779,(R Z2963 u125 125),Z4158⟩,⟨(R u82 Z906 82),Z2091,Z3493,(R u82 Z906 82)⟩,⟨Z1129,(R (R Z2326 u111 111) u125 125),Z3801,Z1129⟩⟩,⟨⟨Z491,(R (R Z1471 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z4046⟩,⟨Z658,Z1866,(R u127 (R u123 Z3063 123) 127),Z658⟩,⟨Z951,(R u98 Z2151 98),Z3589,Z951⟩,⟨(R u96 Z1213 96),Z2358,Z3873,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z1283 u81 81),(R u63 Z2399 63),Z3934⟩,⟨Z545,Z1535,Z2794,(R (R Z4112 u60 60) u124 124)⟩,⟨Z721,(R u98 Z1936 98),(R u63 Z3235 63),Z721⟩,⟨Z1032,Z2223,Z3683,Z1032⟩⟩,⟨⟨Z341,Z1343,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3958⟩,⟨Z614,(R u98 Z1735 98),(R (R Z2933 u59 59) u61 61),Z4132⟩,⟨(R u96 Z806 96),(R u40 (R u8 Z2021 8) 40),Z3341,(R u96 Z806 96)⟩,⟨(R Z1072 u81 81),Z2276,Z3759,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z441 65),Z1402,Z2647,Z4022⟩,⟨Z634,Z1790,Z2997,(R (R Z4163 u60 60) u124 124)⟩,⟨Z917,Z2103,Z3521,Z917⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2330,Z3816,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z512,Z1481,Z2736,Z4054⟩,⟨Z664,(R Z1874 u33 33),Z3190,Z664⟩,⟨(R Z966 u81 81),(R u98 Z2160 98),Z3595,(R Z966 u81 81)⟩,⟨(R u96 Z1226 96),Z2365,Z3881,(R u96 Z1226 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,Z2371,Z3886⟩,⟨Z522,(R (R Z1497 u95 95) u125 125),Z2753,Z4061⟩,⟨Z669,Z1886,(R Z3200 u61 61),Z669⟩,⟨(R u18 Z974 18),(R Z2193 u59 59),Z3633,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1316 82),Z2474,Z3939⟩,⟨Z556,(R u96 Z1541 96),Z2859,Z4119⟩,⟨(R (R Z747 u16 16) u31 31),Z1969,(R (R Z3290 u32 32) u60 60),(R (R Z747 u16 16) u31 31)⟩,⟨(R Z1046 u17 17),Z2253,Z3718,(R Z1046 u17 17)⟩⟩,⟨⟨Z346,(R (R Z1366 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3965⟩,⟨Z619,Z1763,(R u123 Z2941 123),(R (R Z4139 u60 60) u124 124)⟩,⟨(R u96 Z815 96),Z2065,Z3462,(R u96 Z815 96)⟩,⟨(R u82 Z1103 82),(R Z2302 u61 61),Z3773,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z450 65),Z1428,Z2692,Z4034⟩,⟨Z647,(R u98 Z1827 98),(R (R Z3015 u114 114) u124 124),Z647⟩,⟨Z935,(R Z2116 u97 97),Z3543,Z935⟩,⟨(R Z1176 u95 95),Z2338,Z3840,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1264,(R u63 Z2385 63),Z3919⟩,⟨Z530,Z1508,(R Z2776 u50 50),Z4103⟩,⟨(R (R Z695 u6 6) u16 16),Z1898,Z3222,(R (R Z695 u6 6) u16 16)⟩,⟨(R u82 Z1007 82),(R u123 Z2199 123),Z3642,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3949⟩,⟨Z562,(R u96 Z1646 96),(R (R Z2907 u119 119) u128 128),Z4123⟩,⟨Z751,(R (R Z2006 u104 104) u111 111),Z3327,Z751⟩,⟨Z1058,Z2262,Z3724,Z1058⟩⟩,⟨⟨(R u1 Z414 1),(R u123 Z1371 123),(R u123 Z2629 123),Z3972⟩,⟨Z624,(R (R Z1769 u33 33) u36 36),(R u123 Z2952 123),Z4155⟩,⟨(R Z825 u72 72),Z2080,Z3467,(R Z825 u72 72)⟩,⟨(R u82 Z1114 82),Z2320,Z3792,(R u82 Z1114 82)⟩⟩,⟨⟨Z460,Z1464,Z2710,Z4041⟩,⟨Z654,Z1852,(R u127 (R u123 Z3057 123) 127),Z654⟩,⟨Z948,(R u34 Z2131 34),Z3577,Z948⟩,⟨(R (R Z1181 u95 95) u119 119),Z2345,Z3861,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1274,(R u63 Z2394 63),Z3929⟩,⟨Z541,(R u96 Z1529 96),Z2787,Z4109⟩,⟨Z716,(R u40 (R u34 Z1906 34) 40),(R (R Z3226 u125 125) u128 128),Z716⟩,⟨Z1023,(R u123 Z2212 123),Z3661,Z1023⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),Z2525,Z3955⟩,⟨(R u4 Z585 4),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2912,Z4129⟩,⟨(R (R Z774 u95 95) u111 111),(R u40 (R u8 Z2015 8) 40),Z3335,(R (R Z774 u95 95) u111 111)⟩,⟨Z1069,(R Z2273 u124 124),Z3741,Z1069⟩⟩,⟨⟨(R u65 Z434 65),(R Z1388 u95 95),Z2636,Z3978⟩,⟨Z628,Z1781,Z2965,Z4159⟩,⟨(R u82 Z907 82),Z2096,Z3495,(R u82 Z907 82)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R Z2327 u125 125),Z3803,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z1473 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z4047⟩,⟨Z659,Z1867,(R (R u123 Z3068 123) u124 124),Z659⟩,⟨Z960,(R u98 Z2154 98),Z3591,Z960⟩,⟨Z1215,Z2359,Z3874,Z1215⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),(R Z1285 u81 81),(R u63 Z2401 63),Z3935⟩,⟨Z546,Z1536,Z2799,Z4113⟩,⟨Z722,(R u98 Z1937 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z722⟩,⟨Z1037,Z2224,Z3684,Z1037⟩⟩,⟨⟨Z342,Z1349,Z2594,(R (R Z3959 u60 60) u124 124)⟩,⟨(R Z615 u68 68),(R u98 Z1736 98),(R (R Z2934 u59 59) u61 61),Z4135⟩,⟨Z807,(R u40 (R u8 Z2026 8) 40),Z3405,Z807⟩,⟨(R Z1074 u81 81),Z2294,Z3760,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z443 65),(R u96 Z1421 96),Z2654,Z4023⟩,⟨Z637,Z1791,Z2998,Z4164⟩,⟨Z922,Z2109,Z3538,Z922⟩,⟨Z1156,Z2331,Z3823,Z1156⟩⟩,⟨⟨Z513,Z1490,(R (R Z2747 u119 119) u125 125),Z4055⟩,⟨Z665,(R Z1875 u33 33),Z3193,Z665⟩,⟨(R Z967 u81 81),(R u98 Z2161 98),Z3596,(R Z967 u81 81)⟩,⟨(R Z1231 u72 72),Z2367,Z3882,(R Z1231 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1254,Z2377,Z3890⟩,⟨Z525,(R (R Z1499 u95 95) u125 125),Z2755,Z4062⟩,⟨Z681,Z1892,(R Z3201 u61 61),Z681⟩,⟨(R u82 Z997 82),(R Z2195 u59 59),Z3635,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1319 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3940⟩,⟨Z557,(R u96 Z1542 96),(R u40 Z2876 40),Z4120⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R (R Z1984 u7 7) u55 55),Z3317,(R (R (R Z748 u7 7) u16 16) u31 31)⟩,⟨Z1051,Z2254,Z3719,Z1051⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z1367 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3969⟩,⟨Z620,Z1765,(R u123 Z2942 123),Z4140⟩,⟨Z816,Z2070,Z3463,Z816⟩,⟨(R u82 Z1107 82),Z2307,Z3774,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z452 65),(R u96 Z1432 96),(R (R Z2697 u114 114) u124 124),Z4038⟩,⟨Z648,(R u98 Z1828 98),(R (R Z3017 u114 114) u124 124),Z648⟩,⟨Z936,Z2117,Z3559,Z936⟩,⟨(R (R Z1177 u95 95) u119 119),Z2339,Z3841,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1267,(R u63 Z2388 63),Z3923⟩,⟨Z531,Z1510,Z2781,Z4104⟩,⟨Z701,(R Z1900 u97 97),Z3223,Z701⟩,⟨(R u82 Z1009 82),(R u123 Z2204 123),Z3644,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1328 82),Z2488,Z3950⟩,⟨Z563,(R u96 Z1649 96),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4124⟩,⟨Z752,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3328,Z752⟩,⟨Z1063,Z2267,Z3733,Z1063⟩⟩,⟨⟨(R u1 Z417 1),(R u123 Z1376 123),Z2630,Z3975⟩,⟨Z625,Z1777,(R u123 Z2953 123),(R (R Z4156 u60 60) u124 124)⟩,⟨(R u18 Z894 18),Z2083,Z3488,(R u18 Z894 18)⟩,⟨(R u82 Z1115 82),(R (R Z2323 u111 111) u125 125),Z3799,(R u82 Z1115 82)⟩⟩,⟨⟨Z472,(R (R Z1469 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z4044⟩,⟨Z656,Z1854,(R u127 (R u123 Z3061 123) 127),Z656⟩,⟨Z949,(R u98 Z2145 98),Z3578,Z949⟩,⟨(R u96 Z1210 96),Z2356,Z3866,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1280,(R u63 Z2396 63),Z3930⟩,⟨Z543,(R u96 Z1530 96),Z2788,Z4110⟩,⟨Z718,(R u34 Z1911 34),(R (R Z3227 u125 125) u128 128),Z718⟩,⟨Z1025,(R u123 Z2216 123),Z3665,Z1025⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1337,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3956⟩,⟨(R Z612 u68 68),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2922,Z4130⟩,⟨(R (R Z775 u95 95) u111 111),(R u40 Z2019 40),Z3337,(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1070 u81 81),(R Z2274 u124 124),Z3756,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z437 65),Z1394,(R u123 Z2640 123),(R (R Z3979 u60 60) u124 124)⟩,⟨Z630,Z1782,Z2971,(R (R Z4160 u60 60) u124 124)⟩,⟨(R u82 Z910 82),Z2097,Z3496,(R u82 Z910 82)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3806,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R Z510 u66 66),Z1478,Z2732,(R (R Z4048 u60 60) u124 124)⟩,⟨Z660,Z1868,Z3177,Z660⟩,⟨Z962,(R u98 Z2157 98),Z3593,Z962⟩,⟨(R u96 Z1217 96),Z2361,Z3875,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R Z1286 u81 81),(R u63 Z2402 63),Z3936⟩,⟨Z550,(R u96 Z1538 96),(R Z2802 u114 114),Z4114⟩,⟨Z723,(R u98 Z1948 98),(R u63 Z3266 63),Z723⟩,⟨Z1038,Z2227,Z3686,Z1038⟩⟩,⟨⟨Z343,Z1355,Z2610,Z3960⟩,⟨(R Z616 u68 68),(R u98 Z1739 98),(R (R Z2935 u59 59) u61 61),Z4136⟩,⟨(R u96 Z809 96),(R u40 (R u8 Z2027 8) 40),Z3451,(R u96 Z809 96)⟩,⟨(R Z1075 u81 81),(R Z2297 u61 61),Z3762,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z446 65),Z1423,(R (R (R Z2673 u36 36) u50 50) u60 60),Z4024⟩,⟨Z638,(R Z1794 u97 97),Z3010,(R (R Z4165 u60 60) u124 124)⟩,⟨Z924,(R Z2112 u97 97),Z3539,Z924⟩,⟨Z1158,Z2332,Z3830,Z1158⟩⟩,⟨⟨Z517,(R Z1494 u95 95),(R (R Z2748 u119 119) u125 125),Z4056⟩,⟨Z666,(R Z1877 u33 33),Z3194,Z666⟩,⟨Z970,(R u98 Z2163 98),Z3613,Z970⟩,⟨Z1235,Z2368,Z3883,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
