import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2566992 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 113260167282716) (lf 141838208024582) (lf 141838208024582)) (lf 1400875) (lf 114912858300615) (lf 16309182643)) (node (node (lf 97316510998665) (lf 138553901154406) (lf 97316510998665) (lf 97316510998665)) (lf 132503030800529) (lf 9003002018649834406036) (lf 1139544861982818492)) (node (lf 84628054252200188107210760) (lf 31339772715033) (lf 794719) (lf 3359035)) (node (lf 53328528793617) (lf 1745101) (lf 1117020816129196200) (lf 3482023))) (node (node (node (lf 13356032135) (lf 138549069316126) (lf 13356032135) (lf 13356032135)) (lf 129205167055019) (lf 62128917192777) (lf 139104933028053)) (node (lf 12013707411) (lf 11289920815357093109778) (lf 66526963769417) (lf 3293443)) (node (lf 87421711769739) (lf 33539064487979) (lf 123709823844560) (lf 3457359)) (node (lf 123705863905425) (lf 5973286983) (lf 62129722712141) (lf 3449251))) (node (node (node (lf 2885902347) (lf 113262180548666) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 123709085524113) (lf 70926621122649)) (node (lf 954862087519248530) (lf 4094107701) (lf 14832787611) (lf 3522847)) (node (lf 1286173) (lf 103366643761306) (lf 57731273482279) (lf 3440993)) (node (lf 56628540203047) (lf 1663051) (lf 132507057627309) (lf 83572547584016))) (node (node (node (lf 3154370577) (lf 126457662455886) (lf 3154370577) (lf 3154370577)) (lf 96768768688294) (lf 5973385299) (lf 68727329366077)) (node (lf 100615582834835) (lf 11437260579666835947558) (lf 15101305045) (lf 3408175)) (node (lf 34636831121431) (lf 139100905971869) (lf 62129454243881) (lf 3342697)) (node (lf 1384489) (lf 6241787981) (lf 132506990739664) (lf 100065759117336)))) (node (node (node (node (lf 9799024774) (lf 131951865233436) (lf 9799024774) (lf 9799024774)) (lf 32438747488267) (lf 13960339654) (lf 66528306159701)) (node (node (lf 792721505079361672) (lf 133057014022256) (lf 792721505079361672) (lf 792721505079361672)) (lf 1080961229026295952) (lf 1540282755513466902) (lf 210015311609918)) (node (lf 7969714099905612644488) (lf 66524279021593) (lf 6375989279) (lf 3522875)) (node (lf 10625473221738958618640) (lf 6912811079) (lf 1630362445917470794) (lf 3424627))) (node (node (node (lf 92919001325703) (lf 133052584837166) (lf 92919001325703) (lf 92919001325703)) (lf 1053937981860438154) (lf 132505178595533) (lf 1135043461982863540)) (node (lf 14161207443) (lf 133603213615283) (lf 136904298930389) (lf 3449251)) (node (lf 10537361555) (lf 11584834534455804051498) (lf 123709555343520) (lf 3342675)) (node (lf 1008894837821472912) (lf 7047159881) (lf 68727060930637) (lf 3375485))) (node (node (node (lf 13624254603) (lf 131953878499386) (lf 13624254603) (lf 13624254603)) (lf 15906218125) (lf 8855378520966094717072) (lf 13872528070710125199448)) (node (lf 30238650343447) (lf 12148170901) (lf 120960373571738) (lf 3195173)) (node (lf 51131384602653) (lf 33539064504349) (lf 1612345848116068390) (lf 3539297)) (node (lf 100617059377319) (lf 13893214411) (lf 1135039063399170220) (lf 100065222246416))) (node (node (node (lf 5301854219) (lf 136353267253326) (lf 5301854219) (lf 5301854219)) (lf 1450033) (lf 7852466261) (lf 14020102025498824769596)) (node (lf 100615985488019) (lf 101717107957927) (lf 16980353237) (lf 3244337)) (node (lf 87971601793174) (lf 1135011022027194524) (lf 66528037642281) (lf 3457387)) (node (lf 7046832169) (lf 14832738507) (lf 1085497268139327664) (lf 123155503644696)))) (node (node (node (node (lf 581639) (lf 102265185058846) (lf 581639) (lf 581639)) (lf 10994520702001000833034) (lf 62127843434573) (lf 68727597867093)) (node (node (lf 936845490254913672) (lf 138555109113976) (lf 936845490254913672) (lf 936845490254913672)) (lf 63225610018867) (lf 6510288981) (lf 8658034801)) (node (lf 7969822190145161560200) (lf 136901614297269) (lf 106390194929471084095537232) (lf 3195205)) (node (lf 88521357631633) (lf 127007486189767) (lf 130307900137643) (lf 3195253))) (node (node (node (lf 110512261177481) (lf 113261912113206) (lf 110512261177481) (lf 110512261177481)) (lf 7315234859) (lf 114912858284177) (lf 2040051)) (node (lf 7748434236364146507923) (lf 133603213598867) (lf 123709622395033) (lf 3383707)) (node (lf 102815008776339) (lf 11584834533905444192282) (lf 194620672491619) (lf 3473751)) (node (lf 1417385) (lf 13490512009) (lf 13429788193594314162220) (lf 3506557))) (node (node (node (lf 909820593553113227) (lf 1835104) (lf 909820593553113227) (lf 909820593553113227)) (lf 3288719399) (lf 63227623530515) (lf 16712114409)) (node (lf 30238650327059) (lf 16443187381) (lf 14094516378) (lf 3326245)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 15638257831) (lf 3359079)) (node (lf 127004935774343) (lf 15772278987) (lf 13577380161132188991568) (lf 123154966773776))) (node (node (node (lf 5301985287) (lf 131956428636256) (lf 5301985287) (lf 5301985287)) (lf 62125695639569) (lf 16443416787) (lf 139104664527037)) (node (lf 819738705199775878) (lf 100617327796375) (lf 16980353181) (lf 3359031)) (node (lf 10738720918) (lf 4228309039) (lf 132506789404873) (lf 3244397)) (node (lf 11342766217) (lf 15906513101) (lf 63228563054643) (lf 133051108442136)))) (node (node (node (node (lf 11208302727) (lf 126454441230366) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 53331750412305) (lf 139104933028083)) (node (lf 5570256915) (lf 63225878470707) (lf 8120901657) (lf 3187075)) (node (lf 32437539397643) (lf 136901614182553) (lf 123709890961617) (lf 3342661)) (node (lf 123705863954577) (lf 126457663258823) (lf 129758144315562) (lf 3252619))) (node (node (node (lf 1138699) (lf 131953610063926) (lf 1138699) (lf 1138699)) (lf 90673421238059478307651596) (lf 132506252353741) (lf 1990839)) (node (lf 99516339658901) (lf 1482805) (lf 1117015867454554264) (lf 3408159)) (node (lf 12550660251) (lf 102816351084699) (lf 16242229475) (lf 3293533)) (node (lf 1368103) (lf 15638143177) (lf 139104127639757) (lf 3441023))) (node (node (node (lf 918828892453707914) (lf 1982578) (lf 918828892453707914) (lf 918828892453707914)) (lf 11142112670088899674150) (lf 14295916691) (lf 136905641238745)) (node (lf 2080563207) (lf 1499191) (lf 68725987057741) (lf 3244331)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 1044962122311188646) (lf 3506535)) (node (lf 127005875298439) (lf 1053955576194228362) (lf 132507057856721) (lf 136349106503696))) (node (node (node (lf 5435957261) (lf 128658296356966) (lf 5435957261) (lf 5435957261)) (lf 97318524493969) (lf 14564368533) (lf 139104597409980)) (node (lf 31338296188951) (lf 828762948696850582) (lf 123709890863261) (lf 3506487)) (node (lf 18144022470673) (lf 696393) (lf 136905372803241) (lf 3375473)) (node (lf 15637815465) (lf 1695823) (lf 1666395090623021106) (lf 95667980976156))))) (node (node (node (node (node (lf 1138823) (lf 123155772080156) (lf 1138823) (lf 1138823)) (lf 32438747504683) (lf 114363102478534) (lf 1099011914909499570)) (node (node (lf 114908697043081) (lf 131957099724906) (lf 114908697043081) (lf 114908697043081)) (lf 797232803100295312) (lf 5973368855) (lf 1056863)) (node (lf 119307280507029) (lf 66524279136297) (lf 6510338127) (lf 3391803)) (node (lf 53328528777241) (lf 14228750536) (lf 1117024664621220008) (lf 3506545))) (node (node (node (lf 891803995751907463) (lf 102266258800686) (lf 891803995751907463) (lf 891803995751907463)) (lf 129204361715851) (lf 53331750363153) (lf 139104933028021)) (node (lf 14161191059) (lf 102816619602099) (lf 53332287234073) (lf 3326211)) (node (lf 102815008792731) (lf 33539064487963) (lf 1013430876934635680) (lf 3490127)) (node (lf 725166411895472272) (lf 7047028807) (lf 62129722712109) (lf 3539321))) (node (node (node (lf 5033517067) (lf 123157785346106) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 132505178546321) (lf 66528306077785)) (node (lf 1237015) (lf 7852204085) (lf 14832722075) (lf 3178785)) (node (lf 33537319477275) (lf 846779546229620890) (lf 57731273252903) (lf 3473761)) (node (lf 56628540137479) (lf 58829174317131) (lf 1135039063399416012) (lf 85771570872336))) (node (node (node (lf 5301854225) (lf 128656685744206) (lf 5301854225) (lf 5301854225)) (lf 11812593834) (lf 6241820755) (lf 68727329235005)) (node (lf 87421443301511) (lf 11437260579666835947542) (lf 15101305037) (lf 3440943)) (node (lf 2080595991) (lf 139100905906333) (lf 66527500755017) (lf 3359083)) (node (lf 3825541159) (lf 7315529805) (lf 132506990739632) (lf 102264782405656)))) (node (node (node (node (lf 1105927) (lf 133051376877596) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 13893189830) (lf 66528306159669)) (node (node (lf 936836693155217544) (lf 136355548954736) (lf 936836693155217544) (lf 936836693155217544)) (lf 1080961228892078224) (lf 1540282755513368598) (lf 8658067577)) (node (lf 7969822190145161576596) (lf 11511025036863824265240) (lf 1843297) (lf 3350935)) (node (lf 10625756950164884619280) (lf 6912860231) (lf 1630362445917470762) (lf 3473779))) (node (node (node (lf 110511187370119) (lf 138550143057966) (lf 110511187370119) (lf 110511187370119)) (lf 1053944578930204810) (lf 114912858316945) (lf 1117027414004367540)) (node (lf 12013756563) (lf 102816619585683) (lf 123709622493337) (lf 3482023)) (node (lf 102814874558603) (lf 11584834534455804051482) (lf 1013430876934635680) (lf 3359063)) (node (lf 1008894837687255184) (lf 14027399367) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 11476885643) (lf 136351925076026) (lf 11476885643) (lf 11476885643)) (lf 8707709976289488486540) (lf 8855446076609772716176) (lf 13872528070710125199416)) (node (lf 2080579607) (lf 16443154611) (lf 14765670554) (lf 3227941)) (node (lf 103914654638235) (lf 68723570860085) (lf 1612345298024710182) (lf 3162467)) (node (lf 96218610196615) (lf 129206509478091) (lf 1974385) (lf 102264245534736))) (node (node (node (lf 5301985291) (lf 138552290541646) (lf 5301985291) (lf 5301985291)) (lf 62125695688749) (lf 7852499029) (lf 14020102025498287898684)) (node (lf 100615985488007) (lf 12416639155) (lf 14832803997) (lf 3162419)) (node (lf 87971601793174) (lf 4228341815) (lf 13282160193960348811304) (lf 3506539)) (node (lf 7046897705) (lf 15906480331) (lf 1990771) (lf 126454038577176)))) (node (node (node (node (lf 2617434119) (lf 1294366) (lf 2617434119) (lf 2617434119)) (lf 10994736874783114616842) (lf 53331750412361) (lf 68727597867061)) (node (lf 3422740499) (lf 63225878454323) (lf 6510288969) (lf 8658034785)) (node (lf 1269787) (lf 101717107875993) (lf 106390194929471084095537184) (lf 3227973)) (node (lf 123705863954589) (lf 113812943986823) (lf 129207851638955) (lf 3277173))) (node (node (node (lf 110512261243017) (lf 123157516910646) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 132506252353743) (lf 2040039)) (node (lf 15944596496403) (lf 1089973376620331187) (lf 136904298930329) (lf 3211535)) (node (lf 10671579283) (lf 103916399648939) (lf 194621209362531) (lf 3490135)) (node (lf 1482921) (lf 14564335817) (lf 139104396091627) (lf 3359103))) (node (node (node (lf 86321394720907) (lf 1884262) (lf 86321394720907) (lf 86321394720907)) (lf 34637770743847) (lf 7718199315) (lf 16712114393)) (node (lf 2080563219) (lf 12685058197) (lf 1810525) (lf 3162407)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 128108608413863) (lf 3408231)) (node (lf 100617059360903) (lf 13893197963) (lf 13577380161132188991536) (lf 126453501706256))) (node (node (node (lf 5301985311) (lf 133055940280416) (lf 5301985311) (lf 5301985311)) (lf 11215841098488869093392) (lf 14295916693) (lf 139104664395965)) (node (lf 819742003801809030) (lf 12282388647) (lf 139103322218709) (lf 3408183)) (node (lf 10671571094) (lf 4228309023) (lf 132506789404841) (lf 3309933)) (node (lf 15637749927) (lf 14027432077) (lf 1666395641519816786) (lf 136349643374616)))) (node (node (node (node (lf 13355786375) (lf 128653464518686) (lf 13355786375) (lf 13355786375)) (lf 102815948431499) (lf 62127843434513) (lf 139104664576213)) (node (lf 5570453523) (lf 63225610002451) (lf 66526963769429) (lf 3195139)) (node (lf 32437673615379) (lf 1116994424628740264) (lf 123709890961569) (lf 3162443)) (node (lf 88521223381137) (lf 126457260597382) (lf 129207784521898) (lf 3375481))) (node (node (node (lf 221195) (lf 136351656640566) (lf 221195) (lf 221195)) (lf 11879686315) (lf 123709085556881) (lf 1892535)) (node (lf 117108525703317) (lf 3825639475) (lf 1117012018828214424) (lf 3440927)) (node (lf 12550627475) (lf 846779546229620890) (lf 16242262243) (lf 3318163)) (node (lf 30239724216359) (lf 14564270217) (lf 139104127639725) (lf 3473791))) (node (node (node (lf 918828892453732493) (lf 2031736) (lf 918828892453732493) (lf 918828892453732493)) (lf 97318524510375) (lf 16309182611) (lf 1121530463204868280)) (node (lf 3691241495) (lf 34638441930803) (lf 68725987057693) (lf 3309867)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 1908841) (lf 3178857)) (node (lf 1035923583082487942) (lf 5436448843) (lf 132507057856689) (lf 138548129792016))) (node (node (node (lf 3288604689) (lf 131956831289446) (lf 3288604689) (lf 3288604689)) (lf 132503030849705) (lf 16443482325) (lf 139104597278908)) (node (lf 48932092846103) (lf 1515577) (lf 139103322218653) (lf 3522871)) (node (lf 53328528793629) (lf 178126521466952) (lf 132506789159081) (lf 3408241)) (node (lf 15637881001) (lf 5436465223) (lf 16443662547) (lf 100066027552796))))) (node (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 114363102478534) (lf 2007157)) (node (node (lf 114910844559501) (lf 136355146301546) (lf 114910844559501) (lf 114910844559501)) (lf 1080961229026328744) (lf 5973270551) (lf 1056831)) (node (lf 101715631349911) (lf 66524279136281) (lf 778319) (lf 3440955)) (node (lf 53328528777233) (lf 1630279) (lf 1925227) (lf 3359091))) (node (node (node (lf 40133852274697) (lf 1425454) (lf 40133852274697) (lf 40133852274697)) (lf 129205167022219) (lf 62128917192721) (lf 136905641074869)) (node (lf 10403111059) (lf 100617462112403) (lf 66526963769369) (lf 3350935)) (node (lf 10671595675) (lf 33539064422427) (lf 123709823844512) (lf 3539279)) (node (lf 1008894837821505688) (lf 5973352521) (lf 68726792478797) (lf 3187075))) (node (node (node (lf 10403029131) (lf 126456320278586) (lf 10403029131) (lf 10403029131)) (lf 12684992653) (lf 132506252353681) (lf 66528305946681)) (node (lf 17044108140563) (lf 12416622771) (lf 14161633435) (lf 3211553)) (node (lf 51129505521691) (lf 102816283967642) (lf 1612345848116297798) (lf 3490145)) (node (lf 10846928735012546469894) (lf 58829174300683) (lf 1080994218401956012) (lf 86871082516496))) (node (node (node (lf 5301985297) (lf 131955220676686) (lf 5301985297) (lf 5301985297)) (lf 11812593830) (lf 7852433491) (lf 14020102025498824900700)) (node (lf 100615985504407) (lf 11437260579666835849238) (lf 16980386013) (lf 3457327)) (node (lf 86441664369572614550798358) (lf 851282596235411612) (lf 66527500754985) (lf 3391851)) (node (lf 7046766631) (lf 7315628109) (lf 132506990543024) (lf 1245208)))) (node (node (node (node (lf 188423) (lf 136349911810076) (lf 188423) (lf 188423)) (lf 58827026554891) (lf 1712209) (lf 68727329415253)) (node (node (lf 936845489248239752) (lf 138554572243056) (lf 936845489248239752) (lf 936845489248239752)) (lf 1466419) (lf 1540282755110715414) (lf 8658067569)) (node (lf 7969822186296669536392) (lf 11511308765289616048152) (lf 53332555800609) (lf 3547567)) (node (lf 10625756950164750401552) (lf 5302181895) (lf 1630362445917274154) (lf 3506547))) (node (node (node (lf 92919001391241) (lf 102266795671606) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 123709085573321) (lf 1135041812513849524)) (node (lf 14161240211) (lf 133603213631667) (lf 136903762026649) (lf 3514795)) (node (lf 10537361547) (lf 11584834534455803985946) (lf 1859683) (lf 3408215)) (node (lf 434217) (lf 14564270279) (lf 68726792233005) (lf 3416479))) (node (node (node (lf 13624369291) (lf 138550948364346) (lf 13624369291) (lf 13624369291)) (lf 1433647) (lf 1728595) (lf 13872528070710125068344)) (node (lf 1677910023) (lf 12685090997) (lf 14765605018) (lf 3260709)) (node (lf 103914654638221) (lf 33539064438813) (lf 15638257891) (lf 3309923)) (node (lf 127005338443943) (lf 15772262603) (lf 62129722695729) (lf 1179664))) (node (node (node (lf 3154370567) (lf 126458870415456) (lf 3154370567) (lf 3154370567)) (lf 62125695688745) (lf 14564368595) (lf 14020088509751603462204)) (node (lf 711652314142883974) (lf 12416639143) (lf 16980353229) (lf 3277107)) (node (lf 87971601793174) (lf 4228341807) (lf 13282196226605859799080) (lf 3539307)) (node (lf 11879653543) (lf 13758980237) (lf 64329148555347) (lf 128653061865496)))) (node (node (node (node (lf 4764917767) (lf 113260301500446) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 62127843434569) (lf 13724936101522781667380)) (node (lf 5570224147) (lf 63225475784723) (lf 8120967257) (lf 8657969249)) (node (lf 32437673631771) (lf 136901614297241) (lf 106390194929471084095471648) (lf 3260741)) (node (lf 88521357598865) (lf 127007083520135) (lf 129758144512202) (lf 3309941))) (node (node (node (lf 900812294652502150) (lf 126456051843126) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315267629) (lf 123709085573265) (lf 2039991)) (node (lf 86321931657363) (lf 1089971177462849682) (lf 136903761928345) (lf 3244303)) (node (lf 102815008776331) (lf 103916399648923) (lf 194621209395299) (lf 3539287)) (node (lf 1482925) (lf 15638077641) (lf 132507057873101) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 1917034) (lf 95118293082253) (lf 95118293082253)) (lf 3154468903) (lf 1522279351851835410) (lf 16712114361)) (node (lf 3691175955) (lf 16443220149) (lf 68725987057749) (lf 3211559)) (node (lf 8117414157133615939732) (lf 68723570745373) (lf 15504007367) (lf 3424615)) (node (lf 127005875364007) (lf 129206509461643) (lf 13577380161132188794928) (lf 128652524994576))) (node (node (node (lf 9961593097067841011718) (lf 136354475212896) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 97318524526737) (lf 14832836821) (lf 139104127525053)) (node (lf 819742003734659206) (lf 12282388631) (lf 123709890928797) (lf 3424567)) (node (lf 1318945) (lf 4228243487) (lf 128108608430249) (lf 3342701)) (node (lf 12416589993) (lf 15906611405) (lf 1666395641519816754) (lf 138548666662936)))) (node (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 62128917192781) (lf 139104664576181)) (node (lf 10134659219) (lf 63225878437907) (lf 53332287332377) (lf 3227907)) (node (lf 32437673615371) (lf 1116994424494424216) (lf 123709890896033) (lf 3342667)) (node (lf 123705863938201) (lf 1646665) (lf 1941613) (lf 3408249))) (node (node (node (lf 352267) (lf 138550679928886) (lf 352267) (lf 352267)) (lf 12684992683) (lf 132505178579089) (lf 136355684073654)) (node (lf 810733705035423890) (lf 4094074931) (lf 1117015867454455960) (lf 3473695)) (node (lf 12550627467) (lf 103366643826858) (lf 1892455) (lf 3375457)) (node (lf 56628540153895) (lf 15638012041) (lf 139104396091597) (lf 3506559))) (node (node (node (lf 2080514059) (lf 2064508) (lf 2080514059) (lf 2080514059)) (lf 96768768688294) (lf 133055135768722) (lf 2072701)) (node (lf 3691175943) (lf 31339772796951) (lf 68725718491165) (lf 3457325)) (node (lf 1302559) (lf 139100906021037) (lf 66528037642343) (lf 3211625)) (node (lf 1035927981128999046) (lf 6241755211) (lf 132507057660081) (lf 85772107743256))) (node (node (node (lf 5436088337) (lf 133056342933606) (lf 5436088337) (lf 5436088337)) (lf 132503030849681) (lf 14832803989) (lf 139104060407996)) (node (lf 48932092911641) (lf 31339772813337) (lf 139103053717661) (lf 3211577)) (node (lf 18144022437905) (lf 1679561) (lf 136904835670185) (lf 3441009)) (node (lf 15637749897) (lf 5302214727) (lf 16443662515) (lf 102265050841116))))) (node (node (node (node (node (lf 1204363) (lf 128653330300956) (lf 1204363) (lf 1204363)) (lf 58827831877675) (lf 13960339658) (lf 68727597867123)) (node (node (lf 114910844690577) (lf 138554169589866) (lf 114910844690577) (lf 114910844690577)) (lf 1080961229026328720) (lf 1540282755513466950) (lf 778303)) (node (lf 6789122479188201341064) (lf 66524279119897) (lf 778271) (lf 3473723)) (node (lf 53328528744465) (lf 56630151028807) (lf 59930565173323) (lf 3391859))) (node (node (node (lf 84122371432583) (lf 131953073193006) (lf 84122371432583) (lf 84122371432583)) (lf 837765199746654346) (lf 123709085573325) (lf 139104664330421)) (node (lf 12013723795) (lf 102816485367955) (lf 66526426767385) (lf 3416479)) (node (lf 102814874558611) (lf 32439015923739) (lf 123709823778976) (lf 3162451)) (node (lf 1008894837821505680) (lf 7047094345) (lf 68726792478765) (lf 3219847))) (node (node (node (lf 11476770955) (lf 128655343566906) (lf 11476770955) (lf 11476770955)) (lf 15906349229) (lf 8265082710607389065360) (lf 70926621024345)) (node (lf 17044108140551) (lf 12685058227) (lf 14765670602) (lf 3178789)) (node (lf 51131384569883) (lf 1548349) (lf 1612345848116297766) (lf 3514795)) (node (lf 10847144907794660253702) (lf 1486246156249423882) (lf 1135037413930401964) (lf 95667175669776))) (node (node (node (lf 3154370571) (lf 133054732320846) (lf 3154370571) (lf 3154370571)) (lf 11745444006) (lf 6241853525) (lf 14020102025498824900668)) (node (lf 100615582834823) (lf 11437260579116744491030) (lf 15101304989) (lf 3522863)) (node (lf 88521357615255) (lf 1135011022429913260) (lf 66528037642313) (lf 3441003)) (node (lf 3825606697) (lf 14027432139) (lf 132506722107568) (lf 113259898847256)))) (node (node (node (node (lf 319495) (lf 100066161770526) (lf 319495) (lf 319495)) (lf 58827831861259) (lf 53331750412365) (lf 68727329415221)) (node (node (lf 936845490254913676) (lf 136355683172466) (lf 936845490254913676) (lf 936845490254913676)) (lf 32439284441139) (lf 1777753) (lf 8658067553)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 53332555735073) (lf 3178821)) (node (lf 88521357631641) (lf 6912794631) (lf 1630361895557480490) (lf 3178869))) (node (node (node (lf 110511187435657) (lf 1490998) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 132505178595529) (lf 1135043461982617780)) (node (lf 14161436819) (lf 133602945163411) (lf 136904298930377) (lf 3547567)) (node (lf 12550643867) (lf 11584825526706189451290) (lf 63229100089443) (lf 3424599)) (node (lf 160532187676712) (lf 15638012103) (lf 13429788191944845393964) (lf 3441021))) (node (node (node (lf 13624500363) (lf 1687630) (lf 13624500363) (lf 13624500363)) (lf 3288719403) (lf 7718215763) (lf 13872528070709319761976)) (node (lf 3691192343) (lf 12416622741) (lf 120960373571738) (lf 3309861)) (node (lf 121508719763613) (lf 68723570860077) (lf 15638257863) (lf 3342691)) (node (lf 100616656707719) (lf 13758980235) (lf 62129454063665) (lf 113259361976336))) (node (node (node (lf 5301854215) (lf 128657893703776) (lf 5301854215) (lf 5301854215)) (lf 62125695688721) (lf 14832804051) (lf 139104664527069)) (node (lf 819742003801809042) (lf 12416639127) (lf 14832738461) (lf 3309875)) (node (lf 10738720922) (lf 4228341791) (lf 136905372803303) (lf 3178861)) (node (lf 12416524455) (lf 14832771277) (lf 64329148424243) (lf 131951596797976)))) (node (node (node (node (lf 10134560903) (lf 123155906297886) (lf 10134560903) (lf 10134560903)) (lf 96218878664843) (lf 62128917192783) (lf 13724936103172250435636)) (node (lf 3422773267) (lf 32439284424723) (lf 6510288921) (lf 3162371)) (node (lf 32437539397651) (lf 136901614280857) (lf 106390194929471083827036192) (lf 3293509)) (node (lf 123705863954585) (lf 127007486173319) (lf 129758144512170) (lf 3342709))) (node (node (node (lf 900812294652559497) (lf 128655075131446) (lf 900812294652559497) (lf 900812294652559497)) (lf 7315365933) (lf 132505178595473) (lf 1990887)) (node (lf 117110136283283) (lf 1089973376486105234) (lf 1117015867454554312) (lf 3522841)) (node (lf 10671579275) (lf 103916399583387) (lf 15705358563) (lf 3244381)) (node (lf 12081004712) (lf 14027399305) (lf 132507057873069) (lf 3408255))) (node (node (node (lf 918828891648401546) (lf 1966192) (lf 918828891648401546) (lf 918828891648401546)) (lf 4228243495) (lf 16309199059) (lf 16712016089)) (node (lf 30238650327047) (lf 16443154581) (lf 53332555767837) (lf 3309863)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 15503777959) (lf 3457383)) (node (lf 127005338427527) (lf 15772246155) (lf 13577380161131920359472) (lf 131951059927056))) (node (node (node (lf 9961593105863934033926) (lf 138553498501216) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 132503030849709) (lf 16443449557) (lf 139104597410012)) (node (lf 1253401) (lf 12282290327) (lf 139103322218701) (lf 3473719)) (node (lf 18144022470681) (lf 630857) (lf 136905372803273) (lf 3285391)) (node (lf 11879653513) (lf 15906480269) (lf 1666395641519685682) (lf 86871887822876)))) (node (node (node (node (lf 13355901063) (lf 136350046027806) (lf 13355901063) (lf 13355901063)) (lf 102816082649227) (lf 53331750395921) (lf 134706483601589)) (node (lf 10403094675) (lf 11289668611578937106450) (lf 66526426865689) (lf 3260675)) (node (lf 87421711769747) (lf 1531963) (lf 123709622460577) (lf 3440975)) (node (lf 123705863938193) (lf 5436416071) (lf 68727060930667) (lf 3424633))) (node (node (node (lf 614411) (lf 1523770) (lf 614411) (lf 614411)) (lf 15906218155) (lf 132506252353737) (lf 2039929)) (node (lf 954862087250813074) (lf 7852171315) (lf 14832787659) (lf 3490079)) (node (lf 6862900449933387776138) (lf 103366643826842) (lf 57731273482311) (lf 3408225)) (node (lf 30239724199943) (lf 8560262142083443769480) (lf 139104396091565) (lf 3539327))) (node (node (node (lf 5301739527) (lf 123159127523406) (lf 5301739527) (lf 5301739527)) (lf 96768768688294) (lf 1744981) (lf 68727329366109)) (node (lf 87421443301523) (lf 30239992635415) (lf 12839492372788570325020) (lf 3359023)) (node (lf 2214846487) (lf 139100906021021) (lf 62129454243913) (lf 3309929)) (node (lf 1035927981531652230) (lf 7315497035) (lf 132506789224625) (lf 86871619387416))) (node (node (node (lf 5436219409) (lf 136354877866086) (lf 5436219409) (lf 5436219409)) (lf 132503030833297) (lf 16443416725) (lf 1139544861982818492)) (node (lf 84628054252200188107210772) (lf 66524279136309) (lf 139103053652125) (lf 3277113)) (node (lf 53328528793625) (lf 1745097) (lf 1080992019110232232) (lf 3457393)) (node (lf 8560118009301034123400) (lf 12322848423588720623686) (lf 134706483585203) (lf 1277980))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x224e3e6826f1049 0x225620b850307fd 0x101a44bc3b30705 0xeac2034899881a) (w 0x224c2eb489b8816 0x1d463da8750913b 0x21d2371c7a10dc5 0x1faa44fc86d0aba)) (q (w 0x12943f748a1894a 0x101a451c88b10e2 0x228443648a58856 0x1e843cf48a190fe) (w 0x1e7c3d0877c914f 0x1d02455c5d71153 0x1922456c79f0f42 0x1ecc34448af8aba))) (q (q (w 0x1ed43cd48b18d62 0x22d63da873c9167 0x1cf445bc7b50f65 0x22ee28b88b98d12) (w 0x22bc2a287510f35 0x1ed438048bd8aba 0x1b3a460c73d117f 0xdec0d787170e76)) (q (w 0x1d5e35587569187 0x22dc3cd48c58a96 0x22bc463c689116f 0x22ce45986f09193) (w 0x225a465c3d1098d 0x233e20488cd87ce 0x1de2468c3e70811 0x23563d988d38f6a)))) (q (q (q (w 0xe0a46bc6890bae 0x1b0246cc42b0862 0x1e643b848db8d5e 0x16be1bd85af0e26) (w 0x96246ec22104cd 0x22ac45748df8382 0x23863de86889157 0x238e34486af0f7d)) (q (w 0xe1420446c18d82 0x5c4052816e91cb 0x23a6071817091cf 0x204a475c36d1049) (w 0x102a476c82f06e6 0xf4c20548cf919e 0x22762ae889c91df 0x210c42584951175))) (q (q (w 0x23ce24a851691e3 0x1022158c2b10011 0x6640b848f5886a 0x1bae3d286ea91ef) (w 0x1a2c309834b0ccd 0x9b42b485d291f3 0x193c45485d291f7 0x22a6345859f0aba)) (q (w 0x214247ec27704c5 0x139442e48ff833a 0x16cc2f0490190a2 0x149c23688cc9207) (w 0x241626684cb0a4a 0x14a2483c5b30b29 0xd7c41f49098962 0x1eb439f490b90ba))))) (q (q (q (q (w 0xd7c19f490d8f56 0x24461898106921f 0x1c82489c7470e89 0x10fc29447218f02) (w 0x1c8e3a38722922b 0x2248bc6a90de9 0x1c0a48cc129025a 0x1a3c42e491b8f5a)) (q (w 0x49c0958008923b 0x24860908008923f 0x10b41c14923823e 0x14a427b84f3124b) (w 0x138c49249278a4a 0x1ee63dc8688924b 0xe0c27b84270a4d 0x24a649384b10956))) (q (q (w 0xe0a471c8e30df5 0x213a495c4f709e6 0xf24266492d87a6 0x1aac372492f89da) (w 0x24c628088508dcb 0x213c499c4270705 0x24de2838812926b 0x4cc49cc1370011)) (q (w 0x1bc63da86f09277 0x1aec397c7a10e5d 0x1caa49fc48b127b 0x245c35d472b8f6a) (w 0x250e1b788129283 0x1c7a373c6af0dcd 0x13b41c149458e5e 0x20cc24a883a928f)))) (q (q (q (w 0x252e395873c9293 0x1afa4a6c7ad0f55 0x1e9c36446ad8d5a 0x5ba35fc1af0dfa) (w 0x1c3c1bd494f826a 0x254e17b826692a3 0x1a960d786a50da1 0x1b4619e82e904cd)) (q (w 0x132a4aac3d30999 0x253c00449578152 0x37c0b6494f907e 0x253c4adc13112b3) (w 0x4e40b9494f907e 0x257e280884292bb 0x224b0c21f0011 0x5ca4b1c1350262))) (q (q (w 0xdc44124965826a 0x25a6110859892cf 0xb9c195891b0de5 0x25b6280851492d7) (w 0x15224b7c68b10b5 0x1a4442d49718eaa 0x24ac21c852692e7 0x25d642e88570706)) (q (w 0x25c235ec7210d79 0x1a5443a49718d52 0x1a4c42d49778d22 0x1d5c398497990a2) (w 0x1bd24bdc48b0a92 0x75413346e38dc6 0x204c1ba88248deb 0x25f62ae854886eb)))))) (q (q (q (q (q (w 0x21ba4bfc52f1035 0x87c13149818a5e 0x178c1da85809307 0x45440249858bca) (w 0x1ef24c3c8451032 0x1a4c44547bd8e8e 0x179a4bbc97710e2 0x1dfa4c4c3b30772)) (q (w 0xfc42e4477f8d56 0xdfc1c0844a9317 0x263e3da8762931b 0x37c49c49918f36) (w 0x264e0b8816f01c6 0x17824cac3970811 0x2ac15a49978802 0x1e224ccc33d0682))) (q (q (w 0x11c044499b8f42 0x1d8e4698762933b 0x171a3c2c7b50f09 0x1ed62f385e307e2) (w 0x63c0b648d383f6 0x26861328228933f 0x16244d1c98f0f51 0x17543b1858c934b)) (q (w 0x19a435487ae934f 0xb3419f46a98f3e 0x25343ce479f858a 0x26a609c816e8f5f) (w 0xcfc1a2823d0451 0x26b63d286969357 0x26be0d780010d8e 0x19324d8c205041a)))) (q (q (q (w 0x181c40f46098c12 0x26d63d687869367 0x26de3c387ad0ea5 0x24d9c9b31041) (w 0xe6a34bc6990d2e 0x101c31d86998756 0x1c1e980f10816 0x3a400449b98006)) (q (w 0x26e40b949bb81d6 0x26fe00f8408937b 0x255e099895702e5 0x17da4dec1371379) (w 0x1a6420349c18c0e 0x8ec11546998816 0x27163d686e09387 0x26ea4cbc9970ab1))) (q (q (w 0x9924e3c0e5137a 0x132a4e4c2671386 0xb1c15a49cb8272 0x273e2178382939b) (w 0x274634382990661 0x19a2357c6af0e11 0xc1432647098c0e 0x2756061817293a7)) (q (w 0x152a4ebc0e902e5 0x22fc3d449d98382 0x12c026859a93b7 0x262c2ee826493bb) (w 0x102a4c5c23f044e 0x262c2ca49df87a2 0xed4223498b8b36 0x175a4f0c5e30bca))))) (q (q (q (q (w 0x193a4f1c42504de 0x16cc2cb49e58aba 0x27a6302867693cf 0x6da4f5c02104c9) (w 0xd1c33d49ed86b2 0x27c62d9867693df 0x16524f9c0a902e5 0x12c26649f58cea)) (q (w 0x166c2ca82270cea 0x27e6025816e93ef 0x27ee31986310a71 0x18e44fec63b0a71) (w 0x251e274894693ff 0x2a40b64a01898e 0x1e1e4e287869407 0x27162f9859d13d1))) (q (q (w 0x13424f4c13b0995 0x1e043b44a0587a6 0x19da504c707140f 0x98a505c67d05aa) (w 0x98a506c23f0486 0x19f4507c23d0482 0x7b41314a0d941a 0x7b400e81dc9423)) (q (w 0x99a509c26304ce 0x285e4e48a158096 0x19f433b82d50c55 0x286e14c832a9433) (w 0x28262c68a090659 0x1eb43b24a1d8416 0x19da510c6f3143f 0x11c422e4a238bf6)))) (q (q (q (w 0x18dc29b8602944b 0x28a62178408944f 0x1712515c2cb0569 0x37c0044a2d8bba) (w 0x14bc2c74a2f81c6 0xd1c2ce867c9463 0x1c0c343832d0b1a 0x1e843b347658eca)) (q (w 0x1e262f985890f12 0x1782519c6af0651 0x6e42ac4a358ae2 0x28e62ce85e0946f) (w 0x1c9a51dc47b0cf9 0x1c6a393c70f0f4a 0x65c3f2471b8f4a 0x24c449b8171147b))) (q (q (w 0x1bcc17180cf0186 0x181c4354a3f8d0e 0x249627089249483 0x1482521c5250a52) (w 0x291e2728a458866 0x134251eca3d1261 0x26a43f14a4987a2 0x29364b1816e9497)) (q (w 0x28f651e89931495 0x18f42eb855b0ab1 0xe0c41184a904de 0x21242928a170a76) (w 0x4e426183d10f96 0x102c1f3840d0d06 0x102421a8433085a 0x294078801f1262))))))) (q (q (q (q (q (q (w 0x17ac3bd816f02e2 0x33c17281b901ee 0xb6451f8299147a 0x20fa3bdc6f30d0e) (w 0x19dc1b448238272 0x132c1458a250366 0xf2428e8433145a 0x1400f840b0812)) (q (w 0xb5432d863c9093 0xda41d783910f3e 0x139427184090706 0x255c28d851d09c2) (w 0xcfc110884901e2 0x99c132823b107e 0x5cc49881990326 0x101c28e84cc9093))) (q (q (w 0xf444d5883e9497 0x5cc4dc88491496 0x1dec424c8231262 0x3dc06782e50372) (w 0x17ac3798687147a 0x28fc14c828d05b2 0x7fa3bdc505109e 0x24da0ffc3b1075e)) (q (w 0x1a0c4f243b18ef6 0x18dc42d88530932 0xa64424477b8c62 0xa340dc877b10b2) (w 0x1f9406782e305ca 0x65c16c86870de6 0x26841a0477b9262 0x6cc0da82c70516)))) (q (q (q (w 0x292c05383d1056a 0x2124411883f02e6 0x141442789bd0332 0x19aa411c931032e) (w 0x268c33548498b3e 0x167c10083470b1a 0x134c4808345067e 0x142c3418957014e)) (q (w 0x268609c81731262 0x744e385cb1045 0x24d428e84cb08ae 0x2400f8409085a) (w 0xf041e888551342 0x5cc0cb89bd1496 0x1414427883f0272 0x2b449c48239262))) (q (q (w 0x101a4d0c4c7099a 0x13842718383085a 0x24dc49880211342 0x141442783d11347) (w 0x141442783d10816 0x26f6205884e9373 0x178442b49c78a0a 0x213a4f2c59d0b3e)) (q (w 0x268e4e385051346 0x1d942ea859f10b9 0x1b8435886a70ef2 0x224c10582590dbe) (w 0x1b7e3438683104a 0x19dc33e82d5036d 0x16742cf885d141a 0x8ac14582628ecb))))) (q (q (q (q (w 0x28fe182885a947b 0x1a9c318879d0ef6 0x199c14c87ab10b2 0x12041a8860512d6) (w 0x6d450680bd10ba 0x20bc0678765147a 0x215c36f81d30396 0x10b4219851f0706)) (q (w 0x1a1c3418409081a 0xf044dc88550372 0x141442783c907a6 0x130c0898021000a) (w 0x1ffc0cc89a3098a 0x5cc09c883f024a 0x740b881970fca 0xcfa3b2c9371262))) (q (q (w 0x6c40d9822b06d2 0x155c0ef81dd1426 0x132c272851d0812 0x2a407480a70326) (w 0x24ec004817302de 0x26e449b89310eca 0x141442789a307a6 0x1d9600e817283bf)) (q (w 0x17523bdc4c502e5 0x6c41b449a38b3e 0x1d563d087549373 0x1e86427842d1269) (w 0x1ffa49ac4e30705 0x11d41c14a3d86a2 0x293e02582629497 0x101a528c0210815)))) (q (q (q (w 0x4cc0b94a538f42 0x295e032882494ab 0x213a52cc1b50515 0x99c4124a5b80ca) (w 0x21742cf89a694bb 0x224c2e283650cfa 0xdc42b81b10366 0x8c206842d0866)) (q (w 0x82c0ef86830812 0x297e41f8855104a 0x17842f281f90b01 0x16742cf885714c3) (w 0x1c1c35587690b1a 0x298e3438351065a 0x19ec2ce83471411 0x11dc531885d0cee))) (q (q (w 0x10041c185210952 0x82c52f83970726 0x20fc42a89c9104a 0x6643ff83d10792) (w 0x13449d84c30272 0x64c0cb884f0226 0x24dc282817302e2 0xf040ef86871262)) (q (w 0x297e23b83829413 0x149a531c24106c9 0x12bc1c14a658326 0x29a6319885a94cf) (w 0x271a18ec1b10639 0x15042c549c79412 0x1b843b485d304b2 0x1ac435386ab0ef2)))))) (q (q (q (q (q (w 0xcb438087030e0e 0x1a1c34183510b3e 0x138449a46ab8416 0x1414203884e8d63) (w 0x1aae44986aa8dc3 0xd44380c33f107d 0x12643264703868e 0x1b8650486e08e0f)) (q (w 0x215450b86ab1049 0x44c0ef865d1316 0xa2c13246ab907e 0xd942e281b313ee) (w 0x217433b867b048e 0x214c29c88570d56 0x10d4219847108ae 0x1e841cb87ff084e))) (q (q (w 0x4dc09c8125109e 0x133449b85051342 0x271c50481df098e 0x6c414346ab8dc2) (w 0x13841c142878512 0x1b841d586ab07de 0x2152144c931138e 0x1b8642986ab8a5e)) (q (w 0x101a3b4c9c50b11 0x88c1334935809a 0x274448d83b09317 0x214c182863710b2) (w 0x12a40e0820b10b6 0x285c52186df104a 0xf4442a83c103be 0x26ec4178a2f0fca)))) (q (q (q (w 0x59c261811307a6 0x24dc09c883f0512 0x215c21a87a1081a 0x24c4282884f0866) (w 0x7c282884f0812 0xec614489371276 0x1b7e34189a50cd5 0x216c302849913a5)) (q (w 0x21643ce8631144e 0x1b7c3d5852f0d4e 0x29c38189e50cd6 0xebc1c8800910a6) (w 0xf043418409003e 0x28bc3f283d110aa 0xa241e989bb105e 0x140448084d3126e))) (q (q (w 0xf2427083830f42 0x139c3ff8505109e 0x1a9e1d884cb1262 0x269a36fc3ad0811) (w 0x272441288930416 0x167c0b78823063e 0x103421a843310ae 0x24c40ef86830812)) (q (w 0xec41e888550782 0x1a9c05480f1003e 0x213c1e989bb145e 0x77e14489370a0a) (w 0x19ec1d8c2470b89 0x217423886838cee 0x10240ef87a10866 0x2a425f80f1003e))))) (q (q (q (q (w 0xf4c51789bb0d4e 0x24c414483d10792 0x77e282884f126e 0x77c4d0801f1379) (w 0xa2614489370a0a 0x24c414484e114a5 0x77e0ef8505109e 0x1c3a144c42d1265)) (q (w 0x1a9e1bd8001135a 0x1c0e1478297135d 0x18be33982d50c5d 0x5ba387c43f0705) (w 0xab41a24823826e 0x149c1d985249263 0x24de23b86769267 0xe6a4d2c46d098d))) (q (q (w 0x6640b741ff83fe 0x19cc16a8368934f 0xc60188382935b 0x1e0a4dec4250a2d) (w 0xf4420149c58e8e 0x2746272867a938f 0x132a4e9c0610f91 0x5924f2c4d107d2)) (q (w 0x19324fbc5070196 0x181c45bc689116e 0x289e45c85129413 0xf62521c2470ced) (w 0x294e26584c7009a 0xcfa535c3f50b8d 0xc9c2fc4a6d8272 0x181432443278b1e)))) (q (q (q (w 0x167c2c44a6f8ab6 0x122c4a5851694e3 0x12c4255838294e7 0x29de2ad85e694eb) (w 0x1c3a533c4a914cd 0x90c535470f8872 0xcf253cc5e70bc2 0x59253dc2cb05aa)) (q (w 0x99a1b7c36f022a 0xf042034a119422 0x29fe2dc859494fb 0x6540b84a818796) (w 0x27164e287449507 0xb8a542c12502dd 0x6540b448e391c6 0x1b063608164950f))) (q (q (w 0x5924a0c94105c5 0xdcc06d893f927e 0x2a2e20985169513 0x5a2546c4a50a25) (w 0x7b40ed41698186 0x1a243de873283db 0x1edc34447bd8916 0x2a3e26d8a268f6f)) (q (w 0x1eae3d587ad0f6d 0x1c641bd47ad8cca 0x36c1b987bc8e33 0x2a4620685208f7b) (w 0x166a549c433080d 0x144254ac5c9047e 0x1cca3d9c7b3116a 0x68429447338e8e)))))))) (q (q (q (q (q (q (q (w 0x2a5e35787be916b 0x5ba54cc6890662 0x1c3437d4a9b82ea 0x33c18288e28df7) (w 0x2a7e2198408953b 0x19aa550c40d0805 0x1d163a287470f62 0x5923a3c6fb05cd)) (q (w 0x235434447b181b6 0x2a8e2ae854491ab 0x2a963a0872f0911 0x101a389c71306f5) (w 0x186433b4aa787aa 0xf3427184c69553 0x1c5e38b837a9557 0x19222d7c2350b5d))) (q (q (w 0x1eec3444aad915a 0x152c0f2856c8f77 0x1ecc3444aaf8a8a 0x1c9e393837a8f67) (w 0x1a22558c13d09a1 0x36c1714a97952e 0x2ad627486769567 0xcaa55bc0e502e1)) (q (w 0x13cc33b4a97952e 0x22e428a4ab98c36 0x149c23a85289173 0x2af627088ca9577) (w 0x225255fc92b0ced 0x11ec3174ac18716 0x22be34888ae8c5f 0x22f247dc69111f5)))) (q (q (q (w 0x1a544de48bd8d22 0x1ec61b987b0937b 0x25aa4a7c94f11d9 0x1404539496b86d6) (w 0x1a86350800094e7 0x2351c6a30001 0x1a74000469b8d36 0x634f80008d3b)) (q (w 0x6ba34fc6c7035d 0x1b2c0d746c78d92 0x1b2e36681ae8d93 0x8e20d7c6cf035d) (w 0x1c441bd42398dba 0xdee38a837a8d9b 0x8e2344c7bf0d11 0x1c3435b42398f02))) (q (q (w 0x1b3e3d2874a8d6f 0x1e42369c7a50da5 0x1e9c34d46dd8f4e 0x1b1e3d386c68d37) (w 0x1a72366c7a70d99 0x1e64364469d8f32 0x1c363cc87128d93 0x1b2a000c7770001)) (q (w 0x1ddc1bd46cb8eee 0x1c4639d873886f7 0x1c5a350c73b0d41 0x1c2c35147138e76) (w 0x1c2e1f88a2c8d47 0x227238ac5070f61 0x141c3de47178d22 0x1cee4af88f08e73))))) (q (q (q (q (w 0x90c0d885810bcd 0x276c333474b8b8e 0x158c2b288c28eef 0x1c05689aa8f03) (w 0x1e6646a85d48f23 0x101a377c6a10ddd 0x16f453047a58792 0x179c12185c68f4f)) (q (w 0x4840b747b18bc2 0x1efe46a85d08f7b 0x55c04e82d3017d 0x149a05fc16d02a6) (w 0x13e421d889d833e 0x1ca6351872891ab 0x132a3ccc59f0f31 0x257e08988f1889a))) (q (q (w 0x25343a949db8912 0xc1cd8408945b 0x2b16238867a9587 0x1652563c23f0b91) (w 0x33c2444a95952a 0x2b2e06181709593 0x1d7a354c6a90c99 0x1a8c3b04acd8e26)) (q (w 0x2b464da85f2959f 0x5c2569c7130ee5 0x26445384ad581d6 0x2646303852f115e) (w 0x122a56bc1390999 0x2b6e3978ad991ca 0x230a56ec17d13ed 0x174256fc5ab0b52)))) (q (q (q (w 0x18843414ae18b3e 0x2b9608984ca95c7 0x131a573c6210ced 0x2a52574c44d0782) (w 0xb5433e4a9587a2 0x2bb603786a695d7 0x15aa3d9c4170f65 0x13fc1c14aef83d6)) (q (w 0x44c0b544fd89fa 0x13fe352877482d7 0x28643bac475126d 0x175c0f3864a926f) (w 0x167c3324af18ad2 0x28e62ad8a3895e7 0x2bd61d783ab0bc1 0x2bde2f283b50bc5))) (q (q (w 0x192432782c30c29 0x16cc2de8a5295f3 0xf841ee83fe95f7 0x2bfe00686a295fb) (w 0x1152580c3ff007e 0x2c0e243848b012a 0x132a582c3eb07b1 0x2bbc3264b07824a)) (q (w 0x1cdc26f4aef8c92 0xf342ca47378e1a 0xfc1e34b098b6a 0xf942d74b0b87fe) (w 0x16be2ae85d10bae 0x2c361f283dd0b11 0x2c3e334890d0a25 0x17da579c60715e5)))))) (q (q (q (q (q (w 0xf5c26646458c8a 0xd741144b11827a 0x17fc19f4b13868a 0x2a942894b158cf6) (w 0x2c5e097833e954b 0xd1458cc9cd0681 0xecc1dc89029637 0x2c7e1dc85e0963b)) (q (w 0x894590c12b0681 0x1334056845c9647 0x138c1e68aab164b 0x1c3c2934aab8702) (w 0x2ca62ce85e8964f 0x17423c8c0af0f21 0x156c5944b2b8b52 0xdf42b887b09653))) (q (q (w 0x2cb61e084cc8ae3 0x2b4597c3d90999 0x2cc6529845d000e 0x43c088809d0181) (w 0x2cd61ae81b69667 0x13be27784eb0705 0x16542cd83f5158d 0x1b2436c8212958f)) (q (w 0x2c2c38d89508427 0x1c6e0c8816e8db3 0x136c1a887450a29 0x2cde2de86768e8b) (w 0x133422683c10ed1 0x113426347698996 0x114c069848c9673 0x2cf62bb83829677)))) (q (q (q (w 0x2cfe26a84910a21 0x12b625a84ad0705 0x225e23a83ef112d 0x6da5a0c5b50bc1) (w 0x2c942634b4383ea 0x29fe1e68a7e964b 0x2d162dd835d0cf9 0x2d1e31183590cf5)) (q (w 0x2d260bf80cb14e5 0x1a403786a30e39 0x2c2e1c58b3b1616 0x2d2e3dc899b0be5) (w 0x18b25a6c55b0a91 0x5d40b842d585aa 0x2d46016810e969f 0x2d025a9c70f1205))) (q (q (w 0x9fc2f44b418e1e 0x2d5606481648bd3 0x2d5e1fa83eb098d 0xe0a5acc9130ed5) (w 0x105c57043ef87de 0x22602a808895c3 0x2aa25adc5bf0cf1 0x115c4a383830b7a)) (q (w 0x2b1c1c08b249553 0xf442034b5d952a 0x2d863d2838296bf 0x2c925b1c46d1195) (w 0x8fc1134b658792 0xe14297854496cf 0x2dae1e0840a96d3 0x17cc2fc82bf0c2d))))) (q (q (q (q (w 0x11ec23888ca96db 0x2b2624b8ac896df 0x2d92571cae30705 0x2b9c1c14b718702) (w 0x61428a4ae7928e 0xf445ae4b73884a 0x2dd6302865a96bb 0xe6c00f801b0219)) (q (w 0x17525bcc40916ef 0x13bc2664b7b938a 0xe0c2dc8a1896fb 0x2d8e23a8b628b73) (w 0x144a5bfc3910805 0x6f42a348ad915a 0xf4444c41bd8aca 0x2e062f782e29133))) (q (q (w 0x10222a7c54f0811 0xfa45254b83875e 0xf2e1e588a487d3 0x273a452c3eb0bc1) (w 0x1dd41c144298852 0x233a4e7c5b3163a 0xe0425b4b85875a 0x1340b74b8786fa)) (q (w 0xfac3a54b898816 0x229645287b08e97 0x1ec23a5c74b14c1 0x10225c5c409075e) (w 0x1bb414f4b8d886e 0x1e5638987948ddb 0x2e3e2e889c50a2d 0xf242a2855b0f61)))) (q (q (q (w 0x2e462048407070a 0x245c9c3970815 0x2e5e22c84ca972b 0x145a5ccc20f0b1d) (w 0x1ccc3c64aad955a 0x2e6e30285f68f1b 0x2e761c085bd1431 0xec25cfc3f10705)) (q (w 0xec633d867707e2 0x10225d0c3810b89 0x27142eb4ba38726 0x175a4e2c425137a) (w 0x231c3274ba58aba 0x2e9e074816c918f 0x16e25d4c7a514cd 0x12bc49545b99256))) (q (q (w 0x19da5d5c5290a4e 0x176433b46538ca6 0x2b46568872c975b 0x19da5d7c6af0659) (w 0x2ec62de85e10cb2 0x294a4b5c29912d5 0x2ed61c18bb388da 0x299a5dbc0af08b9)) (q (w 0x90c33c4bb9884e 0x10945bd89bc9777 0x2ef626d8b0e96f7 0x2efe26d8185161d) (w 0xa7a455c55d1155 0x17cc2fa845105b6 0x1a7c3a786eb0a62 0x1aa214fcadf0d4a))))))) (q (q (q (q (q (q (w 0x2b7a16dc6850c0e 0x15a375c6130c22 0x159c14f4adf87da 0xd541a983510ad2) (w 0x19943268649115e 0x1a14303866915e6 0x1cfc4a6873d0f0a 0xad214fc741114e)) (q (w 0x2a400443538c62 0x159e10f834086ab 0x222b4c2210689 0x8941a24bc18096) (w 0x2f1603988309787 0x2f1e08d811d0d45 0x2f2627c84f50705 0xd125e5c3e30b61))) (q (q (w 0x19f25e6c341058e 0x4bc1a04bcf89e6 0x2f4e2a8825e97a3 0x20c25eac35f0cf9) (w 0x9f41314bd780c6 0x2f6e110834097b3 0x8844b485dd04c5 0x2f762ef826492d3)) (q (w 0x2f7e09980df02e5 0x99a5f0c55117b9 0x19ea5f1ca1103ba 0x841334be5858e) (w 0x133405684c697cf 0x12a45a08a6697d3 0x2fae13e82649683 0x48c5f6c19302dd)))) (q (q (q (w 0x11d423684ca97df 0x14dc301863c97e3 0x12e41bf84bc97e7 0x12f63ca8af88973) (w 0x4bc1af8b150995 0x9f44c4479589e2 0x2c5621a852695f3 0x19f25fac55703b9)) (q (w 0x7725fbc2410486 0x190c3324bf983e6 0xd04055833c8c87 0x2fee12085e48ccb) (w 0x54c0aa824500ad 0x2ffe1c8838297fb 0x6e41334c01925e 0x30160c287f69807))) (q (q (w 0x17d2603c9470995 0x26dc2f94c098532 0x303610286a49817 0x15742c787630bad) (w 0x6c413b89848ec7 0x30465388876981f 0xda2609c3e7088d 0x2260ac241058e)) (q (w 0x11bc1f74c17814e 0x199a1f7c4d1099a 0x87c58d4c198b4e 0x30760e989c89837) (w 0x2d9e2cd8b670b29 0x102c20383ab07dd 0x3086503858e983f 0x151a611c44d0bf1))))) (q (q (q (q (w 0x26d42fb4c258ab6 0x30a63738258984f 0x1d4a615c29905c1 0x152c2c78c2d943e) (w 0xb5633982d4985f 0x432618c2470b91 0x181c3254c3383ee 0x30de22e84d0986b)) (q (w 0x133261cc13313e5 0xcfa61dc12509e2 0x11bc2664b139626 0xf4c558cab108ba) (w 0xc00380f0987b 0x31064dd8172987f 0x11723d7c7af0ccd 0xe4c5144c4388de))) (q (q (w 0x2e2e2178b8a9453 0xdfc2748ac5180d 0x3116217839a958b 0x29da623c0e502e5) (w 0xd2c1944a77881a 0xa22624c36b051e 0x312e292852909ea 0x162a626c0e30011)) (q (w 0x2eaa627c20b0a5e 0x24aa5d5c9271772 0xebc1cd4c518dbe 0x31562cf866698a7) (w 0x99a1cdc3ad0735 0x14bc2fa4c578aae 0x316e2bb85e098b3 0x31762cb83eb0b35)))) (q (q (q (w 0x317e03280730f89 0x317c40a80610f9d 0x259e4b3882e98bf 0x2e3e34a8417171d) (w 0x1f32630c0db0911 0x318e42888130302 0x165a632c4db0a25 0x105c4274c678b6e)) (q (w 0xd02635c5d118d3 0x30c662e85971862 0x204a519ca330d11 0x31be4278c6d80e6) (w 0x1d442a482571161 0x1a8436d42578716 0x4cc4ac42118422 0x31c60e982668db7))) (q (q (w 0x31ce33c847b0c55 0x1b3c29a4c758cfa 0x1a143d7864a98ef 0x31e610a81b68f5f) (w 0xdd418783130da2 0x1b464768943107e 0x1eba63dc8fd10ad 0x97a3d7c59f0aba)) (q (w 0x6dc368824105da 0xc3c189883f18f2 0x1b464a1837511da 0x181c3d7898510ad) (w 0xd1c429863910b2 0x6dc123824110b6 0x1ebe16682fb0626 0x7d463ec1ef04c9)))))) (q (q (q (q (q (w 0x1ebc4b3831b18ff 0x283c0db47af859a 0xc5418c89671903 0x99a3d7c2cd0f5e) (w 0x4c40b94c8398f2 0x4e43684c8581be 0x5cc417836b107e 0x99c10f800901c6)) (q (w 0x20bc1b5883f0da2 0xdac41f8c8512ce 0xcfa643c6d1105e 0x8fc4c24c898556) (w 0x136c24a82da9917 0x32363ff885106a2 0xdb4647ca171049 0x20fa648c139107e))) (q (q (w 0xcfc0c78197191a 0x18e442c8c9102da 0x216c17580e50b0a 0x1b4417d8c87062a) (w 0x38c4ae47af8f5e 0x20bc0ee836b107e 0x321e3d781ef0da2 0x321a456c8ad0c99)) (q (w 0xd023d7c7af05da 0xb343804c87941e 0x20bc18d836b058a 0xb14174831a8e03) (w 0xdac4a742e983de 0x253e4b3882f03ae 0x20944b1836d107d 0x20fa0eac1d503b2)))) (q (q (q (w 0x20bc0eb836b12c6 0x13420eac1d512ce 0x4140b94c8d815e 0x1b443d781d5129e) (w 0x1ebc36881d5188e 0x1ebe31b885883ab 0x8a4a7c8eb107d 0x16146484c47872e)) (q (w 0x754368810502e6 0xdac10f883e9923 0x259c417800904ce 0x5c407280e301be) (w 0x75636881d51922 0xbac2cb82470679 0xc3c0db821d13fe 0x20941b6883f0626))) (q (q (w 0x32460ea885512ce 0x18dc649c38b10a5 0x283c1a0883e992b 0x20bc0db836b0432) (w 0x325e18a83170632 0x20ba64cc1730da1 0x20fc0db836b061e 0x88410c81f51937)) (q (w 0x2264ec26704ca 0x16640268c9f8266 0xc3c0e981b70486 0x32640f781d510aa) (w 0x3266648825b0da2 0xdac166833d107d 0x96c64c882f0636 0x326617481ef1922))))) (q (q (q (q (w 0x326e11082191935 0x90c650c9fb0b2d 0x98c64c8317036e 0x215464e81ef1936) (w 0x1c02648cc9103aa 0x7bc4b18701992e 0x20bc1b58c9d107e 0x324407280e312ce)) (q (w 0x75636881d510aa 0x1c0664e81ef0e01 0xcf433c86190569 0xc5c0db835d0486) (w 0x325e166833c9923 0x4c464882e90636 0x20bc1b5883f0e02 0x98c0ea885d0da2))) (q (q (w 0xbb464e81ef1936 0x31cc5a242e9993a 0xcf4156835d0b76 0x20fc0db821d06ba) (w 0xdb418783150626 0x2174174882512ce 0x18e431542e983aa 0xc5433e867908f6)) (q (w 0x6dc0ea885d06ba 0xcf218ac30f0626 0xd7418a823f05d6 0xc4c0db81d510ba) (w 0x285c0b942eb861e 0x209436880e505d2 0xbb4175883f06da 0x9940fa8c7885d3)))) (q (q (q (w 0xd744cc42eb84ce 0x7bc0db8c79062b 0x2eec131470185d6 0xc6c63c835d0c32) (w 0xc6e17581ef036e 0xb3418d4619858a 0x21744b38619067e 0x20fc368813903aa)) (q (w 0xc6e174882f06d6 0x75442e82cd0e01 0x20bc1b5883f12ce 0x1c0230cc31b05d2) (w 0xc6c30c833f058a 0x20bc1b5883f0272 0x217436882e912ce 0x28ec31541d583aa))) (q (q (w 0x99c10c89c885d3 0x18662df8c0e8637 0x325a368c215190d 0xba43144701858a) (w 0x1064212886485d3 0x28ee4b188428c53 0x1f725ddc19702e1 0x179a639c80d094a)) (q (w 0xdac4174c878e1e 0x178a64bc83f1923 0x1d3c2994c998b66 0x285c0b74c9b8d4a) (w 0x2d665ac858e993b 0x328e26889e507b1 0x1f22652c1390681 0x305c0b94ca780ca))))))))) (q (q (q (q (q (q (q (q (w 0x290652088669953 0x20c2655c2b50689 0x14bc41a4cad8716 0x1a1c3428aa4995f) (w 0x32ce1fa85c49963 0x99265ac3590679 0x75c13341cb8396 0x32e60168090996f)) (q (w 0x5c265dcc9510b1 0x8842cd4cbd803a 0x330600e88dc997f 0x328a661c63717e5) (w 0x19ea501c0071406 0xb44659c6791966 0x331e0eb8264998b 0xe0a664c9a911d9))) (q (q (w 0x99221dc43b0882 0x9dc0db4ccb803a 0x319a667c27b199b 0x105c28a4cd18432) (w 0x33562ae85d299a7 0xffa66bc02f0211 0x2f4266cc487128a 0x1c3c2b84bd186be)) (q (w 0x2bac4f84cdb86fe 0x251c33e4aeb8b66 0x4fe026813e99bb 0x337e31183590cf1) (w 0x19e2670c70f0a41 0x188c33b4ce38b66 0x339e221838299cb 0x1512674c12f0995)))) (q (q (q (w 0x167c3df4c0b9816 0xd8433d47bf8d1a 0x33b6105858a99d7 0x101a677c4d30cf9) (w 0x24744284cf1886a 0x14bc46287ba923b 0x33ce0ea810a918b 0x33d63f2849910b5)) (q (w 0xdac67a8635105d 0x33de1da858299eb 0x33e607581d30045 0x33ee24a84990fd1) (w 0x33ec3f9849710e9 0x15144db85f899f7 0xdfc1c08448936f 0x33fe24b87e699fb))) (q (q (w 0x1fb2516ca2d0a8d 0x21ca3f6c86f092e 0x972680c7f1092e 0x1714340425d8402) (w 0x216a279c38109e6 0x2144681c635092a 0x2eea682c31f192e 0xc7c6828c9701ca)) (q (w 0x98a67ac94319ea 0x29d448a4d058446 0x111462f4d0786fa 0x7cc1324c5f8866) (w 0xdf45c541f383f2 0x34262bc87b49717 0x29ca5aac17716a9 0x258c0b94d0b8716))))) (q (q (q (q (w 0xd0410f8c169a1b 0x12402c4d0f867e 0x241627389049a23 0xe0a5ebcbd70f91) (w 0x90c38546278c4e 0xb5623d82d48e17 0x2fd256fc04915bd 0x186c55a4bf58042)) (q (w 0x268e34689a28c37 0x1c2255ac42f18b5 0x1a3442447098d16 0x31862838c609093) (w 0x2cfa689c0e31505 0x141c59d4b3f8a02 0x34561d986de9677 0x334a5c7c503171d))) (q (q (w 0x1a545704cd38d2a 0x2d2624b8b4895c3 0x280a354c6850d51 0x6c46844a038266) (w 0x232634888c89a13 0x1eca504c68b1411 0x1a4457847b38d2a 0x2dee34a8b7a95e3)) (q (w 0x31aa5dfc68f177d 0x141466c4c6b8d2a 0x2ab63498aac99b3 0x2c2a39dc9770e75) (w 0x1407945098a12 0x1a3c59f40ef81de 0x25de2808ac881e7 0x2bca564c50319a5)))) (q (q (q (w 0x1c60d4af38d22 0x1ece28187b29617 0x95a3a2c68f0e89 0x1a442d742578a0a) (w 0x16be11f85c48a0b 0x33c259fc27d190d 0x134c2654c1b87a2 0x345e297854699a7)) (q (w 0x2fe268cc3d1183d 0x1f6a2a9c0210aa6 0x200268dc86b0832 0x171a68ec7c30832) (w 0x8ac1314d1f86fa 0x348e17b81729a43 0x992692c38b0a91 0x4cc4eb4d278372))) (q (q (w 0x34ae64889431a53 0x102a696c1731285 0x34b2622c407188a 0x74c004804b05ee) (w 0x253c695826504c6 0x1602695cc91063e 0x1a145de45819a3e 0x47c5d34bbd8d0e)) (q (w 0x240ba89f89a3f 0x1a1406180e914e6 0x27e64a18c9119ea 0xcba697c04f0d31) (w 0x1ffa197c6850eee 0x1a1c4bd47778306 0x342e3428d0a92f7 0x1bf41854d31882e)))))) (q (q (q (q (q (w 0x15744484d338d8e 0x24ec0b74d359102 0xd443038bbe9a6f 0x32425dfccf50d0e) (w 0x3940b64d398c72 0x34f602a808e9a77 0x165c2ca804f044d 0x350631d8c909a7f)) (q (w 0x226a1c2a505f1 0xf444ab8a1703a6 0x23ac18f81730986 0x32444dd8c911286) (w 0x254c0b94d459286 0x101c6a28935009e 0x23ac6488943109e 0x14a26a2c40d082e))) (q (q (w 0x22c01a8d478776 0x213c20d87cd04f2 0x13402280e5080e 0xc206816f02e2) (w 0x352e31a885a9a93 0x214c0dc897b0aba 0x5cc37a82670186 0x101c49a8385009e)) (q (w 0x1f3420d884f0812 0x33d44288d490332 0x35142068d2b1922 0x106c42f497b91d6) (w 0xadc17c4d498fa2 0x66414581b303ea 0x74c075831b02e2 0x25ec4288d290012)))) (q (q (q (w 0x34ac648831f0c72 0x250c6a285cb11d6 0x34a61e8889a92f7 0x17262cb8c5d0b91) (w 0x31760b882f71939 0x223e43e855d111d 0x3a407589dd0011 0x27fc0b8816f18ba)) (q (w 0x66428b885098bb 0x1e0c4898c5d02ea 0x216c145855d0bae 0x1a140d981b510a6) (w 0x9a467a831f0d0e 0x25ec2e588eb1a56 0x324431a863b1286 0x2fdc1b2867a9a8b))) (q (q (w 0x181c0c9885d1202 0x229c28b88af10a2 0x175c3c1877d1226 0x214c42c885b0aba) (w 0x33d418f86870d0a 0x250c4bd8d2b04d2 0x324431a86390c76 0xc7c62e8d4502ea)) (q (w 0x1df64a188eb1922 0x1a1442988ab10b5 0x25ec695826919ea 0x181464886350c76) (w 0xf5434c477d8efa 0x26ec6a143d58006 0x166c12d82230012 0x34ac13d8277036e))))) (q (q (q (q (w 0x1df442b88eb1922 0x1e0e6a08d390a72 0x14742d3876910b9 0x27e436a88510d8e) (w 0x17c696816f038a 0x162c2ce85e1081a 0x7942ad82670402 0x26d42a585450372)) (q (w 0x1cc43968757140e 0x33d41b686870916 0xae413e87cd06d6 0x215c13d8277036e) (w 0xe2c69588eb0efa 0x27546a088530a5e 0x34e442c878310aa 0x1df442b8c45109e))) (q (q (w 0xbbc0b9405f9a82 0x254a02fcc9100be 0x17c0b989bb009e 0x216202fc8eb1922) (w 0x327c02f41c58c72 0x214202fc05f026e 0x21742ee8bbf0a42 0x13144f8846d0b2a)) (q (w 0x1f34512845d0982 0x23ac3be885704fa 0x33e21b5c8591a56 0x33e21b6c399006e) (w 0x164457a8ce10776 0xcba3c1c37f098e 0xbec2ce82f9051a 0x134c26186a90b2a)))) (q (q (q (w 0x21445dd836d0f06 0x33d45df83510c0e 0x9f43e6827b1a82 0x804695877d10ae) (w 0xdac089885904ce 0x5cc31a885b0ffe 0x27244ff863901d6 0xc7c0018c9103a6)) (q (w 0xcbe02f800511d6 0x2bac2d984c30b29 0x9dc0db832f10ba 0x34ac3be885704f6) (w 0x5cc4ff831f1392 0x3ac475800303a6 0x1652197cc9100be 0xcbc1e884070bba))) (q (q (w 0x27244ff8173024a 0x17c00181d301d6 0x34ac648831f10ae 0x17e4a1877d11d6) (w 0x162197c21511f9 0x49c19f405987ee 0xdb6052833e86d7 0x19f21fbc3091185)) (q (w 0xba45ad46a98b7e 0x28b433342e98b7e 0x1df6342859f0a5e 0x22223c1c2a3036d) (w 0x102a455c88d0c0e 0x181c41d48eb93d6 0xcf433283529287 0x25ee2ae864a86a7))))))) (q (q (q (q (q (q (w 0x27ae09d8c8d067d 0x2dca4fcc12f0999 0x1e0a516c6870d0a 0x2dce1a2834106b6) (w 0x9925dfc29f0a25 0x6d46624c5d83a6 0x1a1c3428a8c991b 0x12e628d84b88d0f)) (q (w 0x18aa546c41b1345 0x18ae6598c751742 0x2cd23c6c78d0bed 0x15743be4ba186b2) (w 0x90c63a477d8c0e 0x90c2cb4c758c56 0x72413242438b92 0x16062c087b48b93))) (q (q (w 0x334a648c3c109a1 0x13c2034c9f889a 0x1a2c3d58708998b 0x334e2ae85468f57) (w 0x2436289890d0e11 0x196a67ac38b1029 0xb8a16ac2d50a36 0xd6419f451b8532)) (q (w 0x34b61f484069a57 0x1992521ca430cf5 0x7044184d39842a 0x2740b94d4190c2) (w 0x17d43c38258813b 0x350e00186988f0f 0x20b250ec05f1439 0xe0a6a2c05f06e2)))) (q (q (q (w 0x28841704d4d887a 0xdc429781c119da 0x11945664a218532 0xe8c0f4856d07be) (w 0x152c2c785f90bea 0x82c51082590a8e 0x281c3ab86e50a5e 0xb8437989b50dee)) (q (w 0x1bce1b881c10532 0x20da510c1dd04c9 0x5ca566c82d0416 0x1a4c45c4d4f81e2) (w 0x6140c187c09aa3 0x355634988ba9aa7 0x3482615c05f1855 0x32c3f04d218006))) (q (q (w 0x5fc3e84d5781b6 0x1b8c6154d5982fa 0x21b410581c104b2 0x21cc419884310de) (w 0x18440846e39a8a 0x30a434448738f96 0x351621b85e69853 0x356e02f868d0f75)) (q (w 0x2d526aec0db05c9 0x17c54b4b55822a 0x357e1108a10952f 0x217a6b0c1d311b9) (w 0x38c0b94d6380e6 0x359e14b82e69acb 0x6ba6b4c24304c5 0x25e26b5c1e30586))))) (q (q (q (q (w 0x215a6b6c91d0c46 0x167c67648939126 0x22c0fb82849adf 0x65c4844d71811e) (w 0xc760da831c9213 0x35ce346841b0f31 0x5ba6bac4d50e25 0x107459549219242)) (q (w 0x35de4dd81709657 0x35e626c84d50e31 0x2a2a6bdc3d70b35 0x13646ba4a8b8942) (w 0x14ce3a685329aeb 0x71a6bec2a7067d 0x24d41a040138026 0x190e32185109aff))) (q (q (w 0x360618182ff0d49 0x25626c1c05302a1 0xf4c60f4959823e 0x361e503858a9b0b) (w 0x101a6c4c3d117d1 0x47434b4d8b87a6 0x363e1e88a929b1b 0x22c26c8c28b11d5)) (q (w 0x2ebc3444d9380be 0x16d41e68598975f 0x365621a85288b6b 0x10ea5c2cb850705) (w 0x365e294852509ea 0x9926ccc8d514ea 0x109c3d24d9b839a 0xe042718b649b3b)))) (q (q (q (w 0x367e1f88b5e96cb 0x29d26d0c0d70d2d 0x15cc64c4da3884e 0x369e57b89469b4b) (w 0x14826d4c3f114e9 0x119430b4dab8512 0x36b62bb8c868c2f 0x14926d7c18f1509)) (q (w 0x56a6d8cb270952 0x17c50d447988f2 0x149c255843a9437 0xa6454b4db38a4a) (w 0x36de1a6869e9b6b 0x15b24bdc69112f5 0x36e62a3854b0746 0x17944c483f50705))) (q (q (w 0xc0c0dd82e087eb 0x36f60b182e69b77 0x363634f811b1b19 0x36f41a781bf0376) (w 0x1bec54c83291892 0x36f602f86890d5e 0x151a6d0c0d11b41 0x82c5194dbf8a6a)) (q (w 0x299c48a4a3380be 0xa2453385289b83 0x299a6e1c4f509f2 0x3716293852909f2) (w 0x371e34f86cf0a61 0x17e26e4c6210851 0x17d230bc5f50c2e 0x1d340d785310c16)))))) (q (q (q (q (q (w 0x1b403386a09b97 0x373e2d985e49b9b 0x6646e8c4450a4d 0x2276222889c9ba7) (w 0x6ba1fac47507e9 0x368434f4dd59b9a 0x14946d489369baf 0x14926d4c4e50a4e)) (q (w 0x5d455b4dd99256 0x166c0258c1e9bb7 0x377e13e85e49bbb 0x17942f385c11679) (w 0x2cf621e8ce68b83 0x82c19445c18b82 0xe1c20983fe99cf 0xe1e38e8719078e))) (q (q (w 0xf1e16882cd0cf1 0x28d238ec0e10011 0x13fc2d84a358886 0x235e2ae88d689ff) (w 0x14bc3db8a1f0b1d 0x378e53a85209bc3 0x16322bdc57b0705 0x299c2924a7d94fa)) (q (w 0x36ce0d08db29bcb 0x379e27a870f1b89 0xa826f4c3b70211 0x87c59042a18dde) (w 0x2c8603088128ddf 0x145424a841910d1 0x15cc6a24deb8a26 0xd1411e83689bdb)))) (q (q (q (w 0x9944124def867e 0x9a40dc82511be3 0xa8604b82a09be7 0x250606d89410e29) (w 0x276213ac27504c5 0xb40864df58716 0x37e663788249bef 0x1f626fdc0610f85)) (q (w 0x37ae6f58513092a 0x20364068d1d11e5 0x136c4488d1b11e5 0x1f5a406cdeb101a) (w 0x18a631487cf082e 0xa7e26d829f1459 0x9923e7c4970fc9 0xa042f348f383ea))) (q (q (w 0x203a516c4370af2 0x28fc3f24bc5978a 0x355c06787de947f 0x37f61fd884e9bd7) (w 0x172252dca5b0f99 0x1843e64dff84f2 0x380e20b88ba9c03 0x2c12702c35d0d51)) (q (w 0x1662582c04f0b22 0x11fc0604e0787ae 0x1a5c3b7447f813e 0x382e03087ca9c13) (w 0x304a354c3630d51 0x9fc69e4c1395ee 0x39c0ec8c469a7b 0x1540ab41d9804e))))) (q (q (q (q (w 0x6dc3c18d2a82af 0x55e1b18156988f 0x13ac706c0bb02a5 0x2e605c81069c1f) (w 0x2d42367c6cf1b7d 0xa046f64b518626 0xdae155836a9b7f 0x15410e85b70495)) (q (w 0x34960e08d248497 0x37b6431859f10c9 0x384643580650fb5 0x22ea709c361036d) (w 0x1ed270ac4930826 0x54a70bc5e3048e 0x2d2a1b3c367048a 0x1afc1864e198c0e))) (q (q (w 0x386e26984ce8d7f 0x1a9a267c44d099d 0x5ec3ff4e1d889e 0x388611d81b69c3f) (w 0x30aa711c1c11a2d 0x6043e14e258372 0x30143e24e2782f6 0x5e44014c059c4e)) (q (w 0x38a621288ba9c4f 0x21a2715c17f0fc9 0x1f023f3c7e7094a 0x1f9c20c87d9094a) (w 0x1f0a28ac5130a2a 0x1f9e6a987dd030e 0x354e3fa84a51121 0x38b640084db10d5)))) (q (q (q (w 0x38be44684db1011 0x1f7a3fac4970fe9 0x1f020c0c181030e 0x5fe0c087c502fe) (w 0x21aa0c0c4970fd5 0x1cc42747c59bda 0x1b0439789da8fbf 0x2b6c3dc47eb8f72)) (q (w 0x2b6e039886093b7 0xf84453846b0979 0x1ee42ae88c90842 0x34fa235cd55144e) (w 0x2b145db4d3f8b66 0x4bc2788ce9067e 0x11ee23d862c976f 0x18b64468a091111))) (q (q (w 0x144c28b84171c59 0x18b6316888a9bdb 0xada716c55d118d 0xfac2024e318596) (w 0x1ed62b987b49c67 0x1cf271ac26b035d 0x95e20b851704ae 0x2d9a4f1c55d13c5)) (q (w 0x22ac62c4e3787a2 0x3152444c8891106 0x220443e88790c0e 0x18c3ec487d90f6) (w 0x9bc4e247d990d2 0x2716297876884df 0x261c08a880b100e 0x82c518480b8226)))))))) (q (q (q (q (q (q (q (w 0x289a62ac3c1130f 0x22c439e8ded1c5e 0x37b626d8af298b3 0xe041e68ac71649) (w 0x346c26d8d1c9c5f 0x1f0c21288089a37 0x223268ec8bb151e 0x1f6e68e87db1c52)) (q (w 0x232268ec4970fb9 0x4cc5d34e298c0e 0x16612480589c73 0x224a124c2d708fd) (w 0xb646f542d7849a 0xcae02f832a88ff 0xcc2196c05f0659 0x17c194433180be))) (q (q (w 0x224e1668c8c8653 0x1ef24acc18f12b1 0x29c1b647bd8322 0x2d561b98b5486db) (w 0x2a2a595c68d1655 0x1a4466a4a8b8a06 0x92e13f824a991b 0xba24f1c69113c5)) (q (w 0x4c44eb42e9836a 0x36b61bf8dac99ab 0x25026ccc19b1b31 0x141c544494186e6) (w 0x2a2602f8a988a0f 0x2eda54cc05f175d 0x14044064baf86be 0x190e34986428a03)))) (q (q (q (w 0x3572406cb5f1721 0x17c28d4bb786e6 0x2a2e3498a8a8a37 0x2aca6aec3711b75) (w 0xd6c125437386e6 0x2ace02f8ce68497 0x17023ccc68d0f31 0x2c2471745c184fe)) (q (w 0xe1e281838699cf 0x21944308a41115d 0x222c444887a8a07 0x11bc1c08b2e90cb) (w 0x1c1a444cca308ba 0x22ae3f7888b1156 0x189a520c23f036d 0x2cbe4a3867b173a))) (q (q (w 0x21ba137c55d04dd 0x2b442434dbb8b3e 0x33d667a88189bd7 0x151a705c1151c15) (w 0x22c4297858b04a6 0x32343bc8751131e 0x1ef400442538b3e 0x94e2ae82528ea3)) (q (w 0x2aee2948abb0975 0x34d64638a091a69 0x11e627a84790a49 0x38be40e81771011) (w 0x2c9271dc44d19d1 0x14a2466c527119a 0x1384271843b14ea 0x12ac5934e3d9b66))))) (q (q (q (q (w 0x1b7c55d4e3f8a4a 0x23e464d46df8a52 0x23ee2cf8d6f11f6 0x2264dc4e50a4d) (w 0x26ec4ae4e418556 0x391624a88429c87 0x223a000c0010dd9 0x2612376c8c71a6a)) (q (w 0x389c40b45818b02 0x18b2447cc050fa2 0x125443b462d8dda 0x301671787ee8ddb) (w 0x200a69ac0630fa5 0x134c3d5480398e6 0xd4408a832a98e7 0x38be0898c069c4f))) (q (q (w 0x2722425ce451095 0xdbc4024e458372 0x136c5df4e479032 0x1fc42ae8c34977f) (w 0x22846a988a30f36 0x18b631688b1094a 0xdd409a804f1561 0xdd409a83410fe3)) (q (w 0xdd414387bd182a 0x22843f883449143 0x1fc60048375026a 0x8ec1b481b30509) (w 0x6440b38345067e 0xa1c07682f5149a 0x1a647018502850b 0x1e6c112804f10ca)))) (q (q (q (w 0xa1e3db89b51162 0x215442e825310b1 0xd04432834710fa 0x14e409582870486) (w 0x26d445887a904d2 0x35fc62c42538f6e 0x241438253182a 0x142c67d8d55081a)) (q (w 0x29344094253851a 0x94c281c1751c56 0x20940f6828505f2 0x276c6fc42538fe2) (w 0xa161ba8d55081a 0xa143f8ce2b1025 0xaac17c80c301d2 0x142c67d81ed04a6))) (q (q (w 0x215c13787cc83db 0x9be412825390a6 0x217442c8bbf0ffd 0x9bc3de828590ae) (w 0xdd409a8a9b06ea 0x247c61e48a18012 0x35543ed80090c52 0x31623edc50b19f6)) (q (w 0x1ef609a87bd187a 0x24404680530349 0x7c60f881da834b 0x228e42e8e2910b1) (w 0xd04432834710fa 0x22c43d485391862 0x3162432c7b7136a 0xa1c432812b126a)))))) (q (q (q (q (q (w 0x6940f882f9051a 0x1ef46aa80ed081a 0x22840f687db0012 0x696281850b19f6) (w 0x6cc0d8819106d1 0x5d40ed826f067e 0x3a40988ba705f2 0x3552143c2ab06ea)) (q (w 0x8f41148b5d0c52 0x14e409d8345067e 0x6cc4dc47bd800e 0xbe40c881db067e) (w 0xaac0748131174e 0x2440a6808c83b7 0xf4417c8c5903e2 0x133419f87910152))) (q (q (w 0x1034269813b13d2 0x1ef40f68d55144e 0x142c67d82ab050e 0x4c45d3414d834a) (w 0x6940a681750fe2 0x214c4518856829b 0x9ba0f6c94f034b 0xb340ba83690322)) (q (w 0x22840988c89174e 0xbec316831d06ea 0x142c67d81ed029a 0xbc41ad833a829b) (w 0x260c50882670516 0x5bc0d58135043e 0x142c004813502e6 0x64414241ed829a)))) (q (q (q (w 0x258c2858cfb02de 0x264442a41ed83da 0x213c34c8c310782 0x87c0658d310256) (w 0x215c42e8859050a 0x204c00487e510a6 0x14e42858cfb03da 0x1cac56c412b829a)) (q (w 0x2ab4457840d0f36 0x34c42ae8607109e 0x215c42e88590196 0x4aa0a6c7e510a6) (w 0x33ec0a6881319aa 0x33ec0d2412b8a16 0x8846b4414d8a16 0x140c095814c83db))) (q (q (w 0x53602f883e8257 0x142c67d81a50256 0x20fc02f81a48257 0x4ae31c812a83e3) (w 0x213a137c191174d 0xa165c78aad1542 0x20ac413829f1051 0x63c12987c70ff2)) (q (w 0x4d40b68a8704a7 0x76c129428786ea 0x754143800912b6 0x3945a7837501ca) (w 0xe1414241db86ea 0x14bc2cf88bd0782 0x21542ae86071322 0x7b4429885d10b2))))) (q (q (q (q (w 0x4ac42b81db0a72 0x134c579885483b7 0x11344278ce916ba 0x14e424584891926) (w 0x1cac4a6885910ba 0x181c324879b0f3a 0x217442c87ff0aba 0x204c0bd816110a6)) (q (w 0x4ac42b81db1bb6 0x18e468181a51a06 0x4ae31c849503e2 0x2ac20b0c17306e9) (w 0x2469881a5925a 0x214c0b080c301d2 0x258c54d837512c6 0x58631c849506ea))) (q (q (w 0xd7410f8a11036d 0x3a4687800906b2 0xd7462341db92c6 0x2d6434341f18682) (w 0x132c26884d30782 0x80411088550a5e 0x3b405280a9068a 0x140c3f282f503b6)) (q (w 0x1a6402681f083b7 0x34c4129c84f1422 0x87c4b288130196 0x23cc17c428590a6) (w 0x34ac63c42878392 0xbc609d829f868a 0xa1400482ab050e 0x214c3f2850303b6)))) (q (q (q (w 0x34c410f825283b7 0x214c06180e10012 0x72409e81f084a7 0xa1610f8267043e) (w 0xaac17c81c905e1 0x75412982850012 0x1bbc1b5800884a7 0x94c0ed428586be)) (q (w 0x376c0bd881284a7 0x1ffc68181db04a6 0x58431c8859050a 0x215c02f883f0256) (w 0xf4c701884e82c3 0x2431c81db9562 0x1012129c96301d2 0x292442742878862))) (q (q (w 0x2940548b1300e6 0x204c07680070556 0x20943f284a504a6 0x209403981a484a7) (w 0x2468688130c72 0x696004813d04a6 0x94e1e889f517d1 0x213c09d8b13067e)) (q (w 0x69400382ab04ae 0x157441286390a72 0x140c3f284a510a6 0x76e0ed8008834b) (w 0xcfc12b8253109d 0x76c00382ab1626 0x20942ae86390a72 0x4ec00441db90a6))))))) (q (q (q (q (q (q (w 0x76c12bc13d04a7 0xbc61898df683b7 0x7c60f8821b188d 0x18aa0edcd0303b5) (w 0xab40048b230436 0xd0419f82ab0546 0x204c0bd87ff06be 0x1ffa18ec1751a76)) (q (w 0x258c409817b123e 0x6940ed831d06d7 0xcfa0d2c1610256 0xf4434c41db9c82) (w 0x6960d28856863b 0x18b642784d312a9 0x133422684d31549 0x13f40ab468789a2))) (q (q (w 0x1bbe0458d71005e 0x340c5138e030c59 0x38341c1462d82c2 0x1bbc218842b09fa) (w 0x5ec3ff8c6f00a6 0x1f340b787f11026 0x214c458877913c6 0x4ac3168175104a)) (q (w 0x275c004442b82c2 0xf444c388548c5b 0x11ac26984cd0782 0x287c458873d0a26) (w 0x18b46818c6f0f6e 0x18b641f88250cba 0x13f40ab8e1302a9 0x5420abc02d005e)))) (q (q (q (w 0xc4c0db805506c6 0x2d40ab8107061e 0x204c070817b0ffe 0x5d45d387f118c6) (w 0x142c42980090c5a 0x10ac0d281610256 0x2d40cd810682a3 0x10145b4885486c7)) (q (w 0x380c206884f154e 0x1d542ae8d5508d6 0x214c32e8d030f72 0x315442a404d809a) (w 0x134c42788cb17d2 0x1974513846b1c06 0x340c3db8a1f015a 0x20fc412804d0012))) (q (q (w 0x60c3f2404d90a6 0x4840b887ff01ca 0x13f433f40ad82ea 0x22c6b88241005e) (w 0x3234206859d011e 0x486458877911ae 0x484136826b1a65 0x231c46482c30c0a)) (q (w 0x1f3407b855d05b2 0x2094458877913c6 0x1ffc0ba8d0310a6 0x2b43f8881302f6) (w 0x204a022c04d008a 0x4cc09481219c3e 0x54402680450012 0x215c0958161034a))))) (q (q (q (q (w 0x1361118d7a808b 0xe1455185ed090d 0x380c206884f0812 0x1ccc464846b1aaa) (w 0x340c3dc875511c2 0x584095865d10a6 0x884155834482a3 0x376c14281208307)) (q (w 0x360c09041a58a06 0xb1c164817502de 0x14bc42c4285856e 0xf54427442b90aa) (w 0x15242a3838b0856 0x132a281c2f90372 0x1224226862d89e2 0x318c14285030186))) (q (q (w 0x18e424a81210a16 0x2384399817502de 0xbec2ae87b90eaa 0x214c0d284951c5a) (w 0xd7c0ed41a58012 0xbec0ab8362850b 0x318c05a84951c5a 0x1fc407081210a16)) (q (w 0x6944298175174e 0x54402281610256 0x2b40968120808b 0x24052817082af) (w 0x544022815702ea 0x10ac2dd8e12834b 0x13f42a387750cf6 0xbc31c81b9096e)))) (q (q (q (w 0xd8c17c810b005a 0x38b446482fb0c0a 0x5d42ae87b90eaa 0x4842858c630fe2) (w 0x29404f849510a6 0x55c0d280090156 0x5440b0812b008a 0x38542118076808b)) (q (w 0x1a8c34e87190d6a 0x215a03bc00d01a6 0x22022c85b008a 0x231442a409f8306) (w 0xe0a055c85310b2 0x29bc481412b8f4e 0x229c269840d13e2 0x5463dc8a271aaa))) (q (q (w 0xba20abc27b0b91 0x58669f89e7047a 0x97a0abc157036d 0x303a0d2c27b0392) (w 0x8f469f44238b6e 0x1c558442b93ce 0x32940ed84fd809e 0x241c5892c8a07)) (q (w 0x133422687911bd6 0x2c3c3ff84d319d2 0xdd42818347177a 0x172642c88550a5e) (w 0x30822b3c56703b5 0x17cc0d2878b0402 0x133422681b70782 0x134c674835b06ae)))))) (q (q (q (q (q (w 0xd1c5de8b0f0ffe 0x215429785c90ace 0x134c71d45c990b2 0x2a3c5138b4b0ffe) (w 0x215429785c90cff 0x172642c8853008a 0x33a45888c390011 0x2ef458787ff09a6)) (q (w 0x140e1ba8503068e 0x60c04f83d71561 0x14fe29f84868d3b 0x1ccc6748649089a) (w 0x19fc3ff84d30f36 0x2a3c51388b111c2 0x2164303869d0a06 0x216430388530b92))) (q (q (w 0x199a281c85d1a06 0xd022e4c6491652 0x1da227ec1db09fa 0xc450389b509d2) (w 0xa0404687310e5a 0x342c0d5848b081a 0x213c06180e51926 0xf4c1e7804902e6)) (q (w 0x14bc28580071562 0x26a45d7885910a6 0x19fe7208b12879f 0x215433f83cf03e1) (w 0x89472143cf86ea 0x14e41ba83cf13ce 0x19fe4e28854879f 0x544269899b143e)))) (q (q (q (w 0x216451387b90f6e 0x11428183cf10a6 0x19d46d343cf9a06 0x159c1ac81568d3b) (w 0x11428183cf0c32 0x113429f8b4a82af 0x289c32484d30996 0x20fc6c9879b0c0e)) (q (w 0x17c42988e10e66 0x2164681885d107e 0xb2c5f243cf82ae 0x55e0ab814c8a07) (w 0x14fe429867f10b1 0xe2c4e2840910c5 0x117c4a8467f870a 0x1c01c845d0d2e))) (q (q (w 0x1ad420483d88d6b 0x541c2881901a6 0x562268489090e 0xe2c33f840910cd) (w 0xe141cf8173002a 0x113424484870186 0xf8426584cd173a 0x266c50f84d3081a)) (q (w 0x54451388bb0e66 0x55c47087b90f6e 0x5602283cf092a 0x213a069c4290811) (w 0x18e400a41519926 0x217426d87fe802b 0x5341e7ca2702af 0x4a41e7467f825a))))) (q (q (q (q (w 0x95c33f814d0012 0xcb21e7c015092a 0x95c00a467f9182 0x11340a8848684af) (w 0x1bbe49a80088d6b 0x2e7437786b514a5 0x22ec2698733081a 0x540a68a2711c2)) (q (w 0x1ad612b83cf008a 0x216442a820b1bc1 0x1bbe4128853107e 0x1fac26b820f00ed) (w 0x215440987ff1bc2 0x134c429883f10b2 0x93451388bb07c2 0x134c5f483c10dde))) (q (q (w 0x4cc094814d144e 0x1de12b80150d6a 0x214c41f8c4f10b1 0xb341b246b590aa) (w 0x1de24a80768ddf 0x2bac33e812906c9 0x165460784c30012 0x1dc2d9816113ba)) (q (w 0x11429c83cf04ae 0x2c200ac639002a 0x2203bc2ab0f22 0x5d471c8a9b015a) (w 0xd1c639890a815b 0xc7c22e84fd19d2 0xdd40298e0f10b2 0x1fc42858c630012)))) (q (q (q (w 0x95e056812102ea 0x54421b83d30805 0xd2c3d543cf870a 0x7ac2b1830b1af2) (w 0x1e6c3038a090c92 0x18b442e430b9b26 0x1a8c37e830b09fb 0x122c59d80d90d36)) (q (w 0xe422e8495079e 0x20fc42c87b90e5e 0x3dc02282d91026 0x14c707837510a6) (w 0x95c09081750fe2 0x142c0568c630012 0x26245a84039802a 0x3840db83830502))) (q (q (w 0x92c673835708b2 0x1dc14281db0162 0x142c63181750556 0x2d407080070a72) (w 0x1de05681210fe2 0x14e427881610a7d 0x20c04085c883b7 0x13bc0aa8153068e)) (q (w 0x282417d8363005e 0x287c0ed885d0c0e 0x1edc3cd87a91336 0x21646818d930f72) (w 0x142c6318175107e 0x1fc405a80e106ea 0xe403b80ad0242 0x246431c8045002a)))))))))) (q (q (q (q (q (w 0xe600a80ad0242 0x2be45c3846d0705 0x386203bc0e119e6 0x216442a885d0a5e) (w 0xa14058844d00ee 0x318c0ba809f0556 0x2d407088530a16 0x1de09087f10012)) (q (w 0x1f32040c43711c9 0x3532041c7ff030a 0x2674707808f005e 0xbe13e8bd900a6) (w 0x484017863900ed 0x2b43f8850b18c6 0x11400a81750072 0xb421181b680a7))) (q (q (w 0xbec297836310aa 0xa343038a090bea 0x38405882a509fa 0x2e340a84077816a) (w 0x1dc2268487070a 0x21643dc872f1336 0x5d401780091a06 0x142c631812110a6)) (q (w 0x53402280390fe2 0x14e00a80ad00a6 0x14c22d82af0161 0xbc00480e1016a) (w 0x1fc401c8175008a 0x2b4090850b18c6 0x2b40908919002a 0xe642d8015802a)))) (q (q (q (w 0x362a029c4531c39 0x3ac0b94077886e 0x2a5419b89d0815b 0x277a0a6c3d10b36) (w 0x87c1a24153872e 0x92e495852083b7 0x95e003813d1561 0x2552142c133172d)) (q (w 0xfac59242a5826e 0xe6c20442af8702 0xd8e17a83448617 0xf3e1e989350999) (w 0x165c2e4c2211049 0x1da61e982568dfb 0x294a3cec8b30a35 0x223d3c38108ae))) (q (q (w 0x30fc0b947bd91d2 0x1f6e61c845c8f8f 0x2fd23f5c59f0b19 0x1fe64e4822b0362) (w 0x1492413c6b10a4d 0xf9c1ec4829832e 0x219617d865a9057 0x22c2433c8f11381)) (q (w 0x28fc417487d83be 0x1a44345888c9143 0x1a2c346888a911b 0x1fa46ac88169117) (w 0x9f43e6417f82fe 0x1f940bb88128fd3 0x18c3e641778ffe 0x213c458c8131147))))) (q (q (q (q (w 0x22f634688569167 0x2242460c1df1b25 0x77c45c488d911a 0x235e6dd88709173) (w 0x215a45ac4411169 0x238c41748e592e6 0x2142478c1df1142 0x16cc57b41218242)) (q (w 0x205420b881c91e7 0x24b634a8856923f 0x1ece42787b310ad 0x22324a7c96f10b9) (w 0x7043e4488b9116 0xaa463c488d8fa6 0x1ed60d887b492ab 0x25561a08955067d))) (q (q (w 0x72a4adc2b11355 0x235c43b496f84f6 0x22f645e885c90ef 0x235e43d81c11071) (w 0x14a23dcc1df0f71 0x1cf24b9c4410332 0x16cc66e498390fa 0x26762bc85e0930f)) (q (w 0x592456c1df1159 0x77c243416583be 0x145e0ef8516890f 0x1442289c1df0a25) (w 0x77c245451183be 0x12360ef848c8917 0xffa244c1df0911 0x77c51343ff83be)))) (q (q (q (w 0x26f60ef89bc9373 0xdba4e2c1df1411 0x77c471436f83be 0x276e0ef8a9c91c7) (w 0x1a2245bc1df116d 0x77c3db468983be 0x23860ef88e08f6f 0x2c023ddc1df0f75)) (q (w 0x77c54449e383be 0x28260ef8b0293eb 0x2bf2360c1df0d81 0x77c3a24a2783be) (w 0x1b660ef86d88e8b 0x22ea51fc1df16f5 0x77c3df48bb83be 0x23160ef88c48f7f))) (q (q (w 0x2322526c1df1695 0x77c3d648c983be 0x1eae0ef87aa8f5b 0x2d52537c1df152d) (w 0x77c6b94a8783be 0x2a5e0ef8d549513 0x356a54ec1df1aa1 0x77c5194aa183be)) (w 0x1e660ef87989467 0x190a552c1df1b79 0x77c6f0464383be 0x154f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,10847144907794660253719),(10,614087779472288341232139903070),(23,596739995343826685928989139083),(24,954875282531164297),(28,74961887142613322904117342),(34,614090803521052000414520320094),(38,129207784300683),(41,4243124977508542398470),(44,130302598029450),(47,516155),(59,132505043869835),(64,132505043869767),(65,85771571437601),(68,6494033124652764766344),(78,87421510394003),(79,71031291808897980798419078),(85,599233709660650295198338236454),(86,100615985512583),(92,55617266144289887205113992),(95,544757696257681158551681302668),(105,132505379922118),(119,100066162573463),(121,1585335794821406800),(144,123155906789409),(149,76473708761179823500034248),(159,7490215850328657715346),(166,4949502225542595410079590928310427),(168,15436726343),(169,129208120107143),(171,138548934877277),(176,626472622208528154501192302766),(178,10551816850933027127318),(180,87971601793047),(181,87971601760283),(187,86871888822305),(191,1008893188151312417),(192,1035911484024823897),(193,8670811988390866796691),(210,1085468127255675049),(215,222104838832168),(222,13208413748962376736809),(226,1499250),(229,96768768680071),(234,12416393279),(236,8523328107792261324935),(237,842270998598467723),(239,95),(246,9298240006267967332527),(248,9334894775043940892811),(249,15637799081),(255,69520577260741613749321862),(264,17531121683048928624328710),(265,32038452888361113923944458),(284,128452353101016640017219596),(289,9298240006267967250602),(292,134700644655253),(293,1139534415280079048),(297,102814740201606),(299,133054464483467),(302,96768768655403),(311,6752224489640446550161),(314,96218878656657),(322,120960574546067),(323,932356187030601873),(324,123709286916303),(335,9334894772295631700122),(336,34456525915544701768908806),(338,120960171892875),(343,133056813564109),(344,1094477525801844870),(362,616567288136508743590943850657),(363,131951059410991),(365,309521584070553927758970847288),(372,9335169527061702738093),(373,842274847224881318),(376,65288746528713412862705809),(389,1035947225267167366),(394,76473487157030168680571050),(397,837765749569536138),(398,129208052998278),(403,7505387856700126030729720984199195),(404,1414163272303001642),(405,1414163272303001626),(406,1414163272302936090),(407,132503701938349),(408,1414162721943142426),(425,9187325328253854843050),(426,116008611299462),(433,842273747041992855),(435,5111711970866114490478215791067284),(437,842258351462817825),(438,103366643605651),(439,10551803340134145040406),(441,1396146674501828639),(442,11678236735),(445,220457719136328),(451,8276050094276458852956317082550282),(461,126458401448070),(472,9335151511563212128465),(483,139104060121269),(485,129206509478033),(487,120960239394955),(490,129208052998283),(500,121510599155912),(503,114912522731674),(506,1085489020795486384),(507,299606879753503323454850826265),(511,1504246261309063238),(529,9150670557278186627245),(532,132505379938511),(533,76473450479738993235148974),(541,123709286916241),(565,174245177351909006016041866308099236151328),(572,8301994203254759858316),(573,1135041812513923252),(575,86871619592215),(579,188022394601542),(580,188022394601494),(581,188022394503190),(582,188021991850006),(598,136903761952921),(604,1117014218186694808),(606,62476312257366017395436919340032163912),(615,120959836307539),(631,14832697501),(633,626471413208890032881357258924),(638,115459258269820),(639,37480832969660159670714408),(640,7140032177226189398194074076061728),(641,139102986346675),(642,61147003124512628533347499552801423432),(643,3246942239185514520602),(644,6937411063155642406592555139039263),(648,12987084341976316444752),(649,12987084341976316444704),(650,58491062362195244701993486051009331232),(651,12987084341976047943712),(653,11437499272096421175318),(665,222109000056931),(671,916185046192999028430816903322),(679,128108608487631),(681,128106460790951),(691,6936818045462168944774),(692,1058448728716075162),(696,9298244509318174605513),(701,1085495617529675945),(704,623996742093032377854448730280),(727,1080994218401956011),(730,132506923409578),(732,76473708765686172778922184),(736,1121528812594897041),(740,129205167022126),(756,8892393620597372199057),(772,113643749955256794804297784),(779,921139219441970303187357696050),(780,9335169526511208620205),(781,139104530301141),(787,1139545409590984885),(788,1080977169931051089),(789,626472622208523650349258932396),(790,139102315061402),(791,136355885326525),(801,7708187196958688130282974519984208),(802,111830102944381927290249266),(809,1139547610761887961),(818,103366643761299),(831,1589803657770385434),(833,9335151511563212128460),(835,500174324238152177998924873750),(836,28992077886),(843,213856219643910),(844,126457730384006),(845,216055242899462),(846,1139543211708489904),(847,213308745809960),(848,222652312666118),(849,224851335921670),(850,224853617901608),(851,3099395317538511470598),(852,1139543211641249949),(853,128650578813027),(854,3514655),(855,3547451),(856,15101305032),(858,109416715953224384858914863),(859,3547417),(862,2744607),(863,4427475311459307946008),(864,4722645723640808816662),(867,216057524879400),(868,218256548134952),(869,220455571390504),(870,216059672625224),(871,117581244339748101895807014),(872,102816082665626),(873,3186983),(876,826975985876267147094949167174),(877,87971601784979),(878,3219829),(879,9150598484839198097560),(880,128658296430691),(881,40213893525861084426401216250113294383),(882,3481903),(883,3547439),(885,37783396502006285545832488),(886,1135030259722166361),(887,851282596570955932),(888,3383607),(889,2434173912501107104681488659439663),(890,127005875364010),(893,3547447),(894,1062978719843835950),(896,102816753819818),(897,17833685210871661313736710),(899,13872528070710124806169),(900,14020088512500852293692),(901,130307833077937),(902,218258695880776),(903,132506252378321),(904,3318109),(905,222656742391880),(906,1288059732145463322),(907,111227595520068409375907920),(908,224306009833544),(909,87421711761553),(910,824242854582894726),(912,3481935),(913,3514703),(915,186372858675272),(916,186368428949510),(917,3383639),(919,3449175),(921,3514711),(923,4575211411229903487004),(924,576509135513116703),(925,614090803299704552637644357664),(930,37782916796570231252451357),(931,15975159621249294188566),(933,623996742093032377856596467912),(936,716158662213771398),(938,3449191),(939,3481959),(945,21270102383927487263223519972598087722),(946,91819892490375),(948,133054800027787),(954,139104060383445),(955,85768416796697),(957,116012101132438),(958,2535600816706752625042968336105510),(959,3481969),(960,36573880323514957748928556),(961,842273747646120104),(962,3383667),(963,2353044269853599608671035514503206),(964,35063092006408789468790858),(966,1544798451580682290),(968,1053958323832209555),(970,139104529899677),(972,4612194984014522073136),(974,13909362977973501091862),(975,102816753819802),(976,123709286916174),(978,13960339661),(979,1094503367077175502),(981,4612231017210392854588),(982,4722929496601989447742),(983,1892466),(984,9298244509318241714380),(985,8855364950236311781438),(986,9298244509318174343337),(987,27918336062),(988,28186771518),(989,28455206974),(990,720663361822539914),(991,4612194984016132833342),(994,9298240005716868702286),(995,819742553691848843),(999,10201342041),(1004,1117005966950203423),(1005,133055135768735),(1007,13824811039),(1011,702645114417979425),(1012,132503030849552),(1013,13356005721448724906026),(1014,1053965468308422745),(1016,86871619936289),(1018,1134990677303369817),(1020,70729503089366741116346506),(1025,9150593952648576835612),(1029,33801262142564033243764414622006970452140884221979),(1030,108208159100004334048174178),(1041,10738720907),(1043,123709018407072),(1044,1013430876934234265),(1045,1053957225595887754),(1060,14020088508102268911676),(1061,1117015865373171770),(1074,1121530463204868153),(1075,111833755575368701075939378),(1081,837756401773658159),(1083,9298240005718076661856),(1086,27717009470),(1092,8929278087248261300362),(1093,138555110064257),(1094,8486322008206566809616),(1095,1008893188419747873),(1097,1139542662825058485),(1098,12322934001327489499206),(1099,14832836817),(1100,15772278865),(1101,13893189833),(1102,1085491220019650705),(1103,9150621011627119288416),(1104,136351656902713),(1105,9664323615),(1106,9298244509318241714379),(1107,3449209),(1108,309521583996834513706558095408),(1109,7626810007715158032248881940398136),(1110,316949224343182217754622492704),(1111,13872496542763753201752),(1112,10604380239),(1113,13825720464),(1114,1013428676904296593),(1115,4722911482202137542712),(1116,4722803382616404246560),(1117,4722803380417380991008),(1118,16913399937),(1119,3383611),(1120,27717009467),(1121,3099395317540793450536),(1122,38689869460746876463071270),(1123,38690090808160015501213752),(1124,4464634545523806371902),(1125,129207381934287),(1126,8929237562552424759456),(1127,119311240388806),(1128,113813212455110),(1129,76171219020309195453202601),(1130,123708816728209),(1131,8855473083357954695207),(1132,116562259992721),(1133,3547423),(1134,129205167055014),(1135,91277699689437103546294314),(1136,28723642430),(1137,4722645736836559159318),(1138,16644964481),(1139,10738720915),(1140,87971601784967),(1141,932356185352691847),(1142,12215107647),(1143,13893157003),(1144,74960116115567355374223382),(1145,1139543212648112304),(1146,123708951281809),(1147,123705729663121),(1148,14020088512500382261301),(1149,4237642543515028428393852329292736487647207468),(1150,132502896615594),(1151,88521223381088),(1152,14832074848),(1153,1139543212648366288),(1154,123705796829338),(1155,1139543212648317130),(1156,1013424278857834649),(1157,103914385932346),(1158,21270183533375360128731592733323919392),(1159,1139513522008596634),(1160,55314591967526261657600136),(1161,3514721),(1162,1085491219751575712),(1163,3449143),(1164,10537361542),(1165,3416379),(1166,16913268865),(1167,8855364983771751915550),(1168,720663362090975366),(1169,87421711769734),(1170,123709890896079),(1171,1139534415280070816),(1172,1139534414675706009),(1173,139103322218696),(1174,16107184225),(1175,139102114128026),(1176,1094477526070542490),(1177,123709823721632),(1178,114363102093451),(1179,9335169527061367455961),(1180,87421577478278),(1181,10671579270),(1182,2810143),(1183,232759326336506424613379719190),(1184,2066283061724913590298),(1185,9150404784419448447030),(1186,2810191),(1187,16980353224),(1188,1117015865104736310),(1189,2892119),(1190,3416445),(1191,16913465473),(1192,213310893555784),(1193,100617059385495),(1194,8965964399368870363290),(1195,14765252755),(1196,87421711753363),(1197,73450877460084016599351430),(1198,12550660246),(1199,14764630043),(1200,842269349062525062),(1201,102815008776326),(1202,102815008735371),(1203,12215238719),(1204,8892389104352958570671),(1205,34758831188952051053969430),(1206,12987084341976316379168),(1207,132502896582791),(1208,1896072624640409638),(1209,1013428676904345745),(1210,8301989706252201984112),(1211,1540284404378034201),(1212,16644833409),(1213,13872496542763753201720),(1214,13208413754460270542886),(1215,8633787858466026315806),(1216,8634085096041432768608),(1217,23690477630),(1218,9150670557827942449320),(1219,1139543212648104124),(1220,132505715417264),(1221,129204361674891),(1222,1080987070167130256),(1223,3383659),(1224,309521584070648513799190675530),(1225,10738720921),(1226,127007553347719),(1227,596758434119240261596547211430),(1228,8929070911221921120426),(1229,3449203),(1230,1121528814205796521),(1231,716158662750707862),(1232,120959836348550),(1233,13577366650333239574576),(1234,120960843423946),(1235,123705729695889),(1236,12550668447),(1237,8633918497494601515146),(1238,1103503417425625244),(1239,1918659564040838266886),(1240,32340684347767820887670790),(1241,9298275992726473170974),(1242,3416435),(1243,34760454700612563551961138),(1244,4722803382616941117472),(1245,100615985488010),(1246,12987016787981636993041),(1247,114363102060679),(1248,13651153631026661179442),(1249,1053944579265749130),(1250,4612231017210124419128),(1251,129206576603334),(1252,1053944579131490442),(1253,120960373448863),(1254,1089975025887764626),(1255,1139543212648243404),(1256,139104597319868),(1257,819734300642893855),(1258,10671570967),(1259,100615985512595),(1260,13208332681418425950255),(1261,4722911452513108901913),(1262,129207784136843),(1263,15772278982),(1264,72846488503903778604712080),(1265,123624987840968476690931730),(1266,14094540954),(1267,1139543212648317098),(1268,120960373448851),(1269,111063292403859),(1270,1139514622124327080),(1271,139104597278781),(1272,1139544862318485724),(1273,116009148301459),(1274,576493191252230170),(1275,10551816850933027127321),(1276,120959836577949),(1277,2040035),(1278,16242204855),(1279,1859767),(1280,139102315430088),(1281,1053955573241077907),(1282,115462613713035),(1283,3481963),(1284,12619095225769453584454),(1285,139104060407989),(1286,139102986297517),(1287,12685009069),(1288,11745444009),(1289,1035927981598785687),(1290,96218408771723),(1291,1053944579131490459),(1292,9335169527061367455956),(1293,11585073225236054728730),(1294,32644945066126123295170586),(1295,3416427),(1296,8486322025807343845510),(1297,1139544312227004627),(1298,134706416476306),(1299,1504253408134668358),(1300,132505044328583),(1301,1103514961828012178),(1302,1121528812259319953),(1303,87421443301514),(1304,13355960682153647882282),(1305,4722848401019082522671),(1306,1085497268072161425),(1307,1044962122311188519),(1308,132505110683753),(1309,8264857502583775559738),(1310,85770296074299),(1311,34156139337730741036646417),(1312,130304208887976),(1313,139104597278893),(1314,1085491220020134095),(1315,1139543211977146575),(1316,129206710821018),(1317,121510599164104),(1318,4722888963654916128830),(1319,96768768565387),(1320,113813010833543),(1321,1053963273178300620),(1322,10671538323),(1323,11677589521),(1324,1080963428250878096),(1325,13825605679),(1326,11409866798),(1327,134704738697416),(1328,9150670557827942711496),(1329,851282596235452572),(1330,1013430876397363357),(1331,136904298930380),(1332,1892472),(1333,1135037413930541228),(1334,103366643826847),(1335,576493741612089370),(1336,13356005721448725102666),(1337,38689205292379185615208470),(1338,123709622419609),(1339,132502963167313),(1340,9298244509318241820880),(1341,134702725243050),(1342,13356379571894910541866),(1343,139103993348301),(1344,1139539913509298381),(1345,87421443293329),(1346,10738720925),(1347,10551803352778528759833),(1348,37783101309046415067316241),(1349,12987052816778052313120),(1350,111225787599529898527817745),(1351,316950432568012044583183843357),(1352,123709823844433),(1353,132506252337354),(1354,9298240006267967496396),(1355,4464548963385447268384),(1356,4722789854223926640666),(1357,10671570977),(1358,4464548965584470523936),(1359,132506252337350),(1360,233104854622267),(1361,13208413754460270772294),(1362,316950431165883833704062992415),(1363,38689869460746876731506730),(1364,9335174031211086110920),(1365,133056679387341),(1367,891425031574052344718489616454),(1369,11585037196439035723823),(1370,1121528814205788361),(1371,100616052662425),(1372,1139544312227045589),(1373,9150598484838728335512),(1374,1058469621786099919),(1375,1139544861982859464),(1376,12322934004627232383050),(1377,1035942277397676171),(1378,139102516641946),(1379,9298240006267967611082),(1380,12987016787981905813536),(1381,10738720791),(1382,8633913996085943459883),(1383,198463056855046),(1384,1544798451580813394),(1385,200666509836360),(1386,100616052662407),(1387,120959836577951),(1389,1035941170838364191),(1390,10551816850382935760913),(1391,111611974123661),(1392,111225787599529900205940815),(1393,76473745650166570851860680),(1394,14765670427),(1395,1139547610761756872),(1396,14764630091),(1397,1139543212648267957),(1398,25390357139784014957264906),(1399,7627077366491404415415201427030088),(1400,113652604392412726822567977),(1401,114852565094406983399596124),(1402,132506990485703),(1403,132506990485680),(1404,1085486820698218641),(1405,9335137999114122969294),(1407,224851671531530),(1410,130305953980587),(1411,120960373219485),(1412,132506923581645),(1413,8929066404873044705419),(1414,1630361895557636173),(1418,1013430876330262673),(1419,103366643826845),(1420,73146911988722182323912850),(1421,8929066404872709161106),(1422,1139543212648243401),(1423,1085497267132694729),(1424,10603585553),(1426,133055672647882),(1427,1085491220020101280),(1429,13577366650333038387277),(1430,14765211723),(1431,76473708765689469635887285),(1432,8929278094948735500492),(1433,534854176828936409132123234440),(1434,1139514622124392616),(1435,1139544862318362829),(1436,14765604947),(1437,1540294299177181203),(1438,132505379938449),(1439,8892375602350840471697),(1440,9187564045425740357849),(1441,101716906614956),(1442,1139539913106481325),(1443,1139547609687875765),(1444,4722803376018663137305),(1446,1612416766616059942),(1448,65288746528717261354746001),(1449,9335137998015416770772),(1451,15906521293),(1453,1139544862318100653),(1454,9298249016216605442255),(1455,15772287183),(1456,116562192883912),(1457,129207180632271),(1458,133056008151245),(1459,8670987639222433071242),(1461,13893156939),(1462,921139219441970303187357958226),(1463,134705946730703),(1464,133055672606925),(1465,6899906535768945041562),(1466,1121523865061097589),(1467,69521204522110359302250644),(1468,569517707740312006178582503572),(1470,111064097464474),(1471,1040445877025063113),(1472,767558189680284468151704805398),(1473,128107064975561),(1474,119311240388812),(1476,932353985255563403),(1477,1135039612953682121),(1478,132505044304017),(1480,886441239347352598669689675874),(1481,127007486197895),(1482,1040445326933246090),(1484,13355924648406880313355),(1485,1666466560019677234),(1486,9335169527061703000269),(1487,130306356682952),(1488,139100906021032),(1489,114363102470279),(1490,111225898316026437949849648),(1492,1121520016837705935),(1493,1139547610023583904),(1494,9335151512112900833489),(1495,139104462790813),(1496,76473745654662473696542925),(1497,8634067137725399154892),(1498,8634067137724929376456),(1499,1396146674501730335),(1500,1121520016837714127),(1501,123705729687702),(1504,94018647244934),(1505,1058448728715903115),(1506,927841589400092719),(1507,1842004685268148230),(1508,123709890822301),(1509,13429788193594314203180),(1510,102816485294234),(1511,1139540463198052540),(1512,139100771664029),(1513,1049465718582927530),(1514,1139540462862295197),(1515,927841588460568607),(1516,132502896590993),(1517,1058449279075868826),(1518,1085495617328111782),(1519,10671562899),(1520,1085495618804785327),(1521,1035927981598785670),(1523,109413152407687),(1524,14765605011),(1525,132502896558225),(1526,123705729720474),(1527,123707608785053),(1528,14564368538),(1529,74962403881183749829214386),(1530,109413622153383),(1531,139102986313901),(1532,1049465169229701254),(1533,1085497266528559277),(1534,544755278406032920444406988938),(1535,1040448076048335047),(1536,9335092949373081411738),(1537,11745443879),(1538,8855148809893817745441),(1539,139102315413658),(1540,13651113095330338922551),(1541,35063091988392191936053318),(1542,15089918566044998656040),(1544,896344759033901351275193958474),(1545,596758433823993266230007300240),(1546,1135011021960126620),(1547,98416425255046),(1548,114852675792886373519163437),(1549,129207717453969),(1550,8633913996643820191879),(1551,13893189786),(1553,1666447868322136114),(1554,1612416766616289318),(1555,1878064824006098994),(1556,38689094494803559316799526),(1557,11437499272096421175334),(1558,2974055),(1559,32342566145363964701524006),(1561,65288783458239153595138196),(1563,1089987671613456530),(1564,14161272979),(1565,139101778206877),(1567,100065759912075),(1568,100615985512586),(1569,133055739748498),(1570,1085493967926673542),(1572,11585118260682304167978),(1573,1013428677307007133),(1574,716156463526068362),(1576,9335065932723790676175),(1577,128108541304966),(1579,127006949105834),(1581,1121528814205796553),(1582,100617126535303),(1583,1085491219281461295),(1584,1540279456575709215),(1585,123155906691105),(1586,871548477895258300936769241117),(1587,1085496717980573866),(1588,113257281757265),(1589,13577731441903123890273),(1590,10603847727),(1591,13825720367),(1592,100617059385479),(1594,626472622208523650349258932401),(1595,213862662881379),(1596,842272098110234792),(1597,96218878656624),(1598,101716638163113),(1599,12416573609),(1600,103915929854120),(1601,842272098110210214),(1602,102815008759955),(1603,1085495068646342832),(1605,74962293182675219765354664),(1606,13577348635934797389872),(1607,1053944578527420462),(1608,14094123083),(1610,16308101191),(1611,12483739711),(1612,1139543212648366256),(1613,139103322112160),(1614,8633913992245169881247),(1615,10335526995),(1616,136905037275306),(1617,1053957775351300234),(1619,819734302320672815),(1620,806231754809622662),(1621,73146911988722732079726738),(1622,927841585709244470),(1623,8486321992267675230262),(1624,29319845722926171457585174),(1625,9335151511563211866284),(1626,1139513522210095274),(1627,127005338452103),(1628,7674638261117061898385),(1629,7651057735),(1630,91819959640199),(1631,1058470170803527855),(1632,1058448728514551943),(1633,74962403921718345498804402),(1634,114363102224523),(1635,127005405601927),(1636,102816552321087),(1637,96768768532615),(1638,1085466478122492072),(1639,132503232192687),(1640,1085496717980590253),(1641,13208413754460270772262),(1643,65289410570967669760229521),(1644,3246996296128092782662),(1645,9298244509318174744777),(1646,139104060244156),(1647,1139547610761617589),(1648,1085491220020134100),(1649,1139544862318485692),(1650,1139547610761887925),(1652,120960373448861),(1653,1139544860908757149),(1654,13355929156955920621615),(1655,139104060145757),(1656,123708951314577),(1658,1035941174596657182),(1659,1117024664621293736),(1660,7305734908138730094727),(1661,136354475475033),(1662,1080981022584717456),(1663,927825092632322126),(1664,1089994265327452249),(1665,12281716825),(1666,129204428857483),(1667,1085491218744606873),(1668,9298280541963685331113),(1671,6936818041062713122950),(1672,918845935957803149),(1673,87421443252359),(1674,14564319433),(1675,13208386729564038815782),(1676,15772278938),(1677,76169927396920719559073873),(1678,702645111263797276),(1679,824246703410618515),(1680,8633913992795529773191),(1681,100616522424474),(1682,13208337187767436369967),(1683,11812593703),(1684,15772278985),(1685,1139513522210095258),(1686,995414828620832968),(1687,1035941725225443462),(1689,2103172047373022330904),(1690,1035907085978165279),(1691,10738720902),(1692,846779546028318867),(1694,8892267487368991449233),(1695,76473450479738993033724076),(1696,8486430115490425069607),(1697,126457730384011),(1698,1085495067438088337),(1699,1013424278857842825),(1700,8265069165717538734161),(1701,1499256),(1703,6715330999843625779334),(1705,9298275989428407902297),(1707,100065758928919),(1710,11437526291494759424041),(1711,129205167055017),(1712,1058448729051619463),(1713,1008919572671488031),(1714,87421510426759),(1715,93694038682141518159069203),(1717,1819518574713471015),(1718,134705208270977),(1719,109412398870107956040917039),(1722,1824026575072108616),(1723,100616052662410),(1724,1837537373954220104),(1726,846779546430816403),(1728,1842038771873669164),(1730,13892796555),(1731,1914089222441812010),(1732,129207381909651),(1733,13960339595),(1734,17833574498879822037737478),(1735,132506923573455),(1736,594273788221420419294094819463),(1738,1013428677307007121),(1739,1013428674152865937),(1740,123705595469969),(1741,127005405601961),(1742,15101190349),(1743,130307900170445),(1744,1751930493697449994),(1745,1013429227197423769),(1746,9335137998015349260457),(1748,9335169527060628766873),(1749,1013430876934668495),(1750,1121528813467541680),(1751,10671595673),(1752,1121528813467697312),(1753,123709823328401),(1754,38689869402176441069002778),(1755,14314948153214964662301),(1756,891425031574052344718489354278),(1759,1085494517682217105),(1760,9187564039926302974112),(1761,9187491980133442781341),(1762,1121520016233332893),(1763,3911169165217732329512),(1764,9335174032310597722319),(1765,8195009592078595304595239553302568),(1766,222654258995218),(1767,1139543212648169648),(1768,1085491220019675281),(1769,1085491220019667089),(1770,1918673077040220200978),(1771,16624648679265192862998538),(1772,1139534415280013472),(1774,1058470171139195019),(1775,1085497266528444561),(1777,1013430876397731993),(1778,1121520017038999712),(1779,9187564039927443488925),(1780,65289705903524282327285908),(1782,940872213253382008009491488797),(1783,9298001285247925452954),(1784,11812519982),(1785,401447),(1786,13208332681419029930031),(1789,702640709861367836),(1790,13825089607),(1791,100617059377297),(1792,9664061471),(1793,316946805790553200696800821280),(1794,1139543211641364653),(1795,129758144053387),(1796,200662080110598),(1797,6862837339606898417691),(1800,1135020365459718191),(1801,1139514621117661341),(1803,9298244509318241558704),(1805,115462278168669),(1808,98967926169768),(1809,108203104088588605979025455),(1810,11437733490063571353655),(1811,11585118260681968443421),(1813,83569393541151),(1814,316949224232528776009641082936),(1815,139102315413531),(1816,1103514962096447634),(1817,1067467474789310662),(1818,14905478146905801613352),(1819,8670987641971212140682),(1822,123705796796561),(1823,1085491220019675289),(1824,842273747645841542),(1826,1053944579131260967),(1827,5801338646820774734523060243922966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566992,get4 s2566992 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566992 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a62556c1df1851 0x77c28a4a9983be 0x2ac60ef8db48a2b 0x38b2235c1df08d5) (w 0x77c6324ad983be 0x231e0ef88c695fb 0x2432547c1df151d 0x77c00a490d83be)) (q (w 0x2ae0ef80aa802b 0x380a022c1df0089 0x77c49f4b0183be 0x1a1e0ef8686927f) (w 0xe2581c1df1c8d 0xfac329403983be 0x1a14065893e83bf 0x24fe13188248ca7))) (q (q (w 0x1ccc2454b0f80ca 0x355c23f880e9623 0x2c4e2198ba888ff 0x2aca591c63110b1) (w 0x21543ff883f06a2 0x24f42464ab390ba 0x2ca61c5848c927b 0x196a5a5c6b10a41)) (q (w 0x9844124b419682 0x12742518718969f 0x128e18782ea893b 0x21225aac3f50a51) (w 0x88c37a4b5989a6 0x2dee051815896d3 0x1a9a5c3c12f16e5 0x2fea5c7c4630132)))) (q (q (q (w 0x244c2884b978b7e 0x2e9e349849511c2 0x2f0a042c08502b5 0x21f43d4415b826a) (w 0xd61dd80349753 0x271a5dec20b13e9 0x1f925dfc3b3075a 0x2a441ff4bc38932)) (q (w 0x214c454885c9523 0xbec42a863b1126 0x1264188885b10ae 0x9a413e831110b6) (w 0x2374476826505d6 0x20fc0ea87e506ea 0xdd4132828b00be 0x2cc1ef86a69153))) (q (q (w 0x162c304805d004a 0x1e6c08080ff0b1e 0x1cc439586b7140e 0x960be86850e6a) (w 0x122c1c282ef0045 0x2c5148037004a 0x18c3ff8009109e 0x1f343cf812f0276)) (q (w 0x994100821f04fa 0x216429788a904ce 0x6d4188885b0c72 0xbec42a88ed0366) (w 0x20fc1ba88dd10a6 0x7543f280cb00be 0x17c41f82eb1026 0xc44175402586ea))))) (q (q (q (q (w 0x20fc012849910b6 0x1f94476837500be 0x37fc451402583aa 0xaac05283448167) (w 0x4060be87e481ff 0x2a8a0eaca1106e9 0xf0442b858f185a 0x216c0e58c1f04f6)) (q (w 0x214c15583390012 0x72431d82f90c6a 0x20fc10f820111da 0x215a177c37500be) (w 0x9ec24c89011322 0x214c0ff885b002a 0x132c31d86350782 0x38405487e509a2))) (q (q (w 0x1a1400f80090276 0xdd40e4863910b2 0x7fe02f883f11da 0xbbc304c52f10a5) (w 0x21641c281ff0c76 0x20fc10f88ed0c72 0x215a0ffc37500be 0x9ec20683c10ec6)) (q (w 0x332c4df840b04d2 0x37ba177c3750d0a 0x214426584e509ce 0x2400a813b0152) (w 0x6cc34282f505de 0x17c41f821f0402 0x18d442d885306ea 0x7dc01142ef91da)))) (q (q (q (w 0xbe415580090396 0x18ec429852f05de 0x18e442a885903fe 0x20fc10f88ed0392) (w 0x204a0ffc37500be 0x213c47683750166 0x4ec0548ca28167 0x7540ff80b285df)) (q (w 0x72402f883f11ba 0xd12059c8ed06ea 0x75602f883f027a 0x7fe02f813d107d) (w 0x159c3c1824500a1 0x23b410f81d50006 0xdd402f883f0166 0xf045388c7a848b))) (q (q (w 0x21743c58a07048a 0x1e0c68288550a5e 0x7540018567182a 0x2cc0f8821f16e6) (w 0x18ec429805f107e 0x91642c88ed06ea 0x9142fa86071a95 0x305468288550a5e)) (q (w 0x7c45b9856710ba 0x18ec429800303fe 0x87c42c81d5051a 0x20fc05988ed06ea) (w 0x7c6476863900be 0x2cc17c82a31905 0x23b41ba805f107e 0x16043be885683ff)))))) (q (q (q (q (q (w 0x96c1a3885510b6 0x60c31a885d042a 0x4ec14f83450ace 0x6e40e980090556) (w 0x7c4059885903fe 0x18ec429805f107e 0x23b431c88ed06ea 0x4ec0c182ee83ff)) (q (w 0x215c13e88a28307 0x122c39887571546 0x54442d852f0932 0x18ec31a8ccb10a6) (w 0x39c46e87e510aa 0x21640c1800903a6 0x7c40ff80c30c72 0x204c02f883f07f2))) (q (q (w 0x21420c1c8ed06ea 0xa2c0be84330a2e 0x215a0f8c40d0f9a 0x1de40f88437174a) (w 0x1dac4c784991226 0x14bc31a858f10b6 0x1f9413483c110a6 0x854205863b081a)) (q (w 0x26fc0738ccb0402 0x1a140e98267003e 0x60c42780b31026 0x23b431c885510b2) (w 0x7c602f883f06ea 0x1d540ffc4331019 0x163c4c8876710ae 0x14bc1e0849910a2)))) (q (q (q (w 0x214c34c885b002a 0x23b4342863b0c6a 0x80442e8183109e 0xbd61a38b58848b) (w 0xa7c42a824510b1 0xdd4059805f107e 0x29407087e501fe 0x18e40f88009182e)) (q (w 0x7c6476805f107e 0x88407f8c710011 0xdd402f883f03e2 0x87c4a940ff91da) (w 0xdd402f883f01fe 0xbcc0ea40ff91da 0x20fc10f826711da 0x99a0eac37500be))) (q (q (w 0x74c12941f185e6 0x7540f882f9068a 0x17c41f837501fe 0x11644f441f191da) (w 0xe1420489250f42 0x1a6442883c1185e 0x6e40e98009002a 0x21543c1852f05f2)) (q (w 0x7c41008221042a 0x18d431c885b10b2 0x3fc31d885303aa 0x1a140598183109e) (w 0x23b41ba805f107e 0x18ec17680248167 0x2172012c0b311da 0x31fc63c40b38c0e))))) (q (q (q (q (w 0x29c09883450f3e 0x17c41f80e912ce 0x2e0c16a40ff804a 0x21720c1c9250d62) (w 0x10243348431128e 0x122c2c783850bda 0x1cfc395898f129a 0x125c2898cb10e7a)) (q (w 0x21640c188510356 0x134c0ba87e50d0a 0x60e3188347029e 0x2fcc1328557077d) (w 0x7cc01882790862 0x139414f84e90356 0x216416d885d180e 0x228425c84991986))) (q (q (w 0xbbc4d6818310b6 0x88410a834710aa 0x134c0a783c10402 0x27942688345067e) (w 0x4c400380c313d2 0x1f944b380a9014e 0x20fc0748cc901be 0xc607f802500be)) (q (w 0x6da07fcc95109d 0xd141548a110da2 0x28a46514183843e 0xb240ac84bf09de) (w 0x6dc1458357067e 0x56656f805f107e 0xcfc51f859f1215 0x6cc13d82b510ae)))) (q (q (q (w 0x1b44665826902b2 0x2c2c004885502ea 0x17c41f8cc902ce 0x6ac3e68967004a) (w 0x59c585800901c6 0x259c02f883f1992 0x11720eac851004a 0x102465183d90702)) (q (w 0x1a1c66581d5010e 0x30c3428851092e 0x38c3f2801f02ea 0x33240b38b0b0012) (w 0xc44b3805f107e 0xad46f741d5804a 0x272c23881b30d06 0x10cc28e87a10516))) (q (q (w 0x6641fc89bf16ca 0x2466586d10326 0x20fc66481671616 0x22244b3802500be) (w 0x259c0188b0b03aa 0x20fc0128cc902ce 0x115c4e541d580be 0x20fc012851d0f42)) (q (w 0x113427e41f180be 0x1dfc42b89771346 0x1cf43a1827b0e56 0x6ac24b851702b2) (w 0x21c13481f110a2 0x307c3688ccb081a 0x20bc34283f9137e 0x33240b3817512ce))))))) (q (q (q (q (q (q (w 0x75402f883f10aa 0xc400480e30fca 0x9f442b4159804a 0x106420b87cd03e3) (w 0x1cac665873d0a2e 0x20bc342849712ee 0x20fc664817512ce 0x9407187e500be)) (q (w 0x229453c84cc848b 0x12643cd864f0ab6 0x123442d88a10e56 0x18dc1ac81510c62) (w 0x9ec38781b712aa 0x17c41f89670d0a 0x1674511429f8fca 0x268c2ea885d1202))) (q (q (w 0x3fc24642db8d0a 0x106c16d87790e56 0x332c134829f10ae 0x21544b380c30da2) (w 0x1f340ea845701c6 0x113412288510332 0x56442781671946 0x20fc66480310012)) (q (w 0x7540c1802500be 0x20fc664816712ce 0x6da07fc02500be 0x1b4450889cd0552) (w 0x3fc1108bdb0ad2 0x20fc4b38cc902ce 0x3fe018802500be 0x95c00441598c72)))) (q (q (q (w 0x20fc07f803101d6 0x5660ac802500be 0x17c41f896306c5 0x3ac0048159009e) (w 0xc6018802501fe 0x9402f895d107d 0x181c38340258062 0x110c21e8ae68063)) (q (w 0x56614c894081ff 0x20920c1c40d07fd 0x38242d841d58fd2 0xa7e2f58aaa848b) (w 0x24744a78a671646 0xbb621c87a485b7 0x18c4128ddf0f99 0x10e4176884f00e6))) (q (q (w 0x247445e894f14ce 0x1ac459185eb055e 0x24744a78a67095e 0x20bc067896a855f) (w 0x272400481b903a6 0x132408981370266 0xbb656b883f06a2 0x1f6c17686571149)) (q (w 0x12a42f58a5b104a 0x1ffc6e984b30fca 0x149c15788130326 0x299c21c84af0d62) (w 0x22f4591885d05b6 0x22f4589891d129e 0x2d02157c91d129e 0xb6e0d981f508f6))))) (q (q (q (q (w 0x29142198b5f14f1 0xbb648e88bd055e 0xbb41b1c5770d61 0x22f448e8a45129e) (w 0x65c40942ed855e 0x247406780db0fca 0x1c4ee8c3686eb 0x26d45cd8b4088f7)) (q (w 0x12340d1872d062e 0x214c1c5844d0fb6 0x1384176884f0c66 0x18d441783750aee) (w 0x2c8c2f585210d62 0xabc294894f117a 0xd4433644b9923a 0x2d04302885d0ffe))) (q (q (w 0x245c3d4851b05f6 0x44c1988705117e 0x2d9c59f84b909a2 0x166c1008a4108f6) (w 0x1384319853909a6 0x36b416d8c5b0b3a 0xa6429483750aee 0x1ac431a882f107e)) (q (w 0x247459185eb0a42 0x11ee4a788bd055e 0x77400c8bf5077d 0xa0c0cc8c6c83bb) (w 0xabc48e8529104a 0x23742c8847a877f 0xb6c0ee83bf04ce 0x316c6d686350b6e)))) (q (q (q (w 0xbb442786b10aee 0x2c8c2f585210c66 0x253c45e82af123a 0xabc48e852109ce) (w 0x14841b18a7885b7 0x253c45e82af123a 0x10fc35842db85b6 0x247445e82db077f)) (q (w 0xffc574848c88f7 0x1bdc37c87210e66 0x6dc3128b408973 0x994668827b0bbe) (w 0xbec0dc81c1104a 0xa6425c851b05ce 0x1034176884f0d0a 0x14e442982db0e1e))) (q (q (w 0x22f459185eb0c66 0x253c31a882f06ea 0x2474157847b0a4a 0xffc35e87148b6f) (w 0x131c26583c10226 0xf044b488248bdb 0xbb442783ff14b6 0x247445e8445081a)) (q (w 0x272c2f688128c4b 0x1c7c397848d089a 0xdd42db883f0c4a 0x213c4a78635105e) (w 0x5d416d840d05da 0x2474157847b0a4a 0xe2c319885288f7 0xbb4427894f0b6f)))))) (q (q (q (q (q (w 0xa64417447b88f6 0x113431a883f0bf2 0x1ac4529881315ae 0x26d41ff80630782) (w 0x15143ac87530e46 0x15bc429838b0a5e 0x213c4a78b230ab6 0x10fc21c840d05da)) (q (w 0x22f416d84450f9a 0x189623d8855123a 0xffc40983c115ad 0x146c390883f00c6) (w 0xdd424684b90e62 0x196c17d8635105e 0x294c292844d08e2 0xabc4a78b230d62))) (q (q (w 0x10e420682ed109e 0x11143e6870f087e 0x11ec48e88bd05b6 0x213c4a785b70c4a) (w 0x12402c42af85da 0x232024c407011a 0x9040db42db84fa 0xdd6496885085db)) (q (w 0x215442c86f3105d 0x16de412847b90a6 0x19e2312c385119d 0x19b61578cdf166a) (w 0x2392343c60310b1 0x1ade1578979148e 0xdd2379c651166d 0xc69746f78f42)))) (q (q (q (w 0x19b238fc22b0df3 0x1be4114473f8af2 0xc6418b81b68df3 0x1d4e0d98d908e87) (w 0x56642c8159105d 0x20fc3acc7011331 0x18fc31a863108f6 0x172c49f876385f6)) (q (w 0x15e40fa85e68ed7 0x2e5c16681b68efb 0x704417477f855e 0x1ad43b686e704b2) (w 0x214c13d88250416 0x266441f81b710aa 0x18d431986230ce2 0x16fc2d985db0cb6))) (q (q (w 0x18c413486850b3a 0x2e5c0db47e9855e 0xabc33e8a0b101b 0x22a60d9828a9147) (w 0x24113875306c9 0x2fa42cd814d0296 0xf442dd867b099a 0x2b8c573862107aa)) (q (w 0x14946ce842d0dee 0xfe41ba84e50a42 0x1adc4fd8633055e 0xafc6068796829b) (w 0x17cc5b685f90b16 0x1cbc2448d010a5e 0x1ae435d8a1f136a 0x204c23f882502ca))))) (q (q (q (q (w 0xcdc56b826318c6 0x44c157865d0d0a 0x20fc63f85b6844f 0x113411342bf85f6) (w 0x89e1578a0107de 0x4ec26280bd0901 0x26ac22c89cc87df 0x89c13283ef180e)) (q (w 0x7bc15f8baf0ed2 0xb340db81e10632 0x18fc2ec85dd0cb6 0x214c2e586310c6a) (w 0x290c33d845f0c66 0xe041bf8ae70b3a 0x1adc31089f110aa 0x7be157814d148e))) (q (q (w 0x89e2bc877d0cb5 0xe141f7c47f0919 0x6ac2dbc40902de 0x53452386b70c6a) (w 0x1d9c3978b79055e 0x113426288250d6a 0x176c38f848104c6 0x196c5a382d306c2)) (q (w 0x101c113877f036e 0x290c4f8859d03de 0xe043108ae70cf6 0x1adc318863306fe) (w 0x196a0f7c2af029a 0x1bde6b686bb862e 0x1bdc0db877d1865 0x26d429f46f78bce)))) (q (q (q (w 0x16dc398872d140e 0x2a437b87db0352 0x132c226845d0146 0xf4421486330c6a) (w 0xe0c55a85bf0aee 0x7bc3188b250792 0x53415786b7148e 0x1fa417d81588353)) (q (w 0x20fc4e18c631026 0x56608989e90266 0x13140ac8a290011 0x2ad42bb85e70352) (w 0xf241e983d10706 0x18d40f78b250852 0x53452386b70c62 0x33140284159855e))) (q (q (w 0x251a028c3d3126a 0x6a615781591136 0x6a4261879f1391 0x6dc0ee828300a2) (w 0x179c02d82270cb6 0x15dc2df866f0b66 0x13b42788ab5085e 0x18cc0a68159128e)) (q (w 0x14615786b70c6a 0x16e47284af06e9 0x5360948b7b0995 0x5664bc877d0efd) (w 0x24fa0d4cd1500a1 0x272c41f871f143a 0xf4442a81130782 0x204c23f816483df)))))))) (q (q (q (q (q (q (q (w 0x10242ee81ef18c6 0x16fc2ce86850c6a 0x44c33d83470eea 0x18cc25684a9180e) (w 0x11dc157894708da 0x1440d483c90706 0x16242978b2283df 0x214c0f786b9143e)) (q (w 0xf441e0863310aa 0xf241c187750b3a 0x7be15780510352 0x7be0f78a9f12f1) (w 0x2441280211391 0xa144e5883f143a 0x149c53a814b0346 0x1674236897910aa))) (q (q (w 0x11dc33d83470eea 0x29720a5c113055e 0x272c41f822b143a 0x194c3f244af90aa) (w 0x12bc63188130b6f 0x12b4319839b0042 0xe14200814b0952 0x301c1a3811303de)) (q (w 0x11b433d859d0b7e 0x251c1c184770eea 0xabc0d48051091e 0xf441e983c90782) (w 0x239453383748297 0x52e02883c90296 0x12a40f7c6311649 0x144472837509ca)))) (q (q (q (w 0x11721cdc14b055e 0x28045f4846d1552 0xabc0d48051128e 0x25e2028c39b0296) (w 0x52c1cd80511526 0xabc089892e80a3 0x52c31286528297 0x12a453388130fca)) (q (w 0x6640ba8521091e 0x52e02885270342 0x6a61be83810975 0xf0450e82db1049) (w 0x167403b84c700b2 0x10241c285b685b7 0x2e141bf846d1c5e 0xabc0a588130352))) (q (q (w 0x6640ba8521091e 0x52e02885270342 0xd400c827d04c1 0x44c50e82db104a) (w 0x121a00cc59d0996 0x123c226846d0c4a 0x16243b3872f0032 0x12b4203871f0782)) (q (w 0x2d1c41f85bd0b3a 0x21642978361068e 0x214c2d988550c62 0x6dc6b6867b0c66) (w 0x28b415788a30b7e 0x52c4bc805106ea 0x12400d84088033 0x120456184590012))))) (q (q (q (q (w 0x196c2bb85db0706 0xd8416986330032 0x6dc6b6867b02b2 0x28b445185bf0b7a) (w 0x1440a5897906ea 0x10d41ba4019855e 0x1d8a01ac051086e 0x9f432d88250df2)) (q (w 0x179c48186750cde 0x15dc55a85c10c66 0x144157894709d2 0xdd42e58979006a) (w 0x2e12024c0350032 0x12423a82af0b7a 0x1461ba80350032 0x1240288ab51a59))) (q (q (w 0xd400c897906ea 0xd4157801909ca 0x91201ac84f0033 0x2ed2024c20f040e) (w 0x329a028c9471762 0x1ad43b387551bea 0xdd4140827b104a 0x2164297831f006a)) (q (w 0x2b3a0a5c85510a6 0x2abc035800f08a6 0x1cbc3aa8259090e 0x1ad43b687670dce) (w 0x25e431f86850416 0x14bc18f83750b96 0x214c1c5885510b2 0x5c423f4159806a)))) (q (q (q (w 0x81c36341a98186 0x2abc2c581e50eba 0x1d5c50385450a96 0x6ac0d4848b0e62) (w 0x52c0db82b915f2 0xdd42e5863f0c6a 0x12d442a88590a5e 0x13c401a88530716)) (q (w 0xdfc1be80191662 0x25e40ac8825055e 0x16fc247839d04d2 0x1444c48c5b0b3a) (w 0x25e400c82af0c62 0x195c481414b86ea 0xdd44bc82af0296 0x267432c866c8297))) (q (q (w 0x25e415785b31206 0x196439f415986ea 0x83e1ba89790bc2 0x7943ae82050d8d) (w 0x15142a58aaf0b16 0x11fa102c757140e 0x1cc424580c312ba 0x185a102c825040a)) (q (w 0x80436e833d051a 0x26d4557858b0eba 0x1cc43968757140e 0x2be40d581a90916) (w 0x123c32e82b9040a 0xe2c1ba85cb0c7e 0x2ebc31a839d006a 0x18c442c852f055e)))))) (q (q (q (q (q (w 0x95a0d4c85512f2 0x266413d8229009e 0x2cc433a81a9036e 0x167400c86350c62) (w 0xdd42de84ad0b7e 0x26241bf8979055e 0x20fc0ac820f00a2 0x6415788530296)) (q (w 0x25e4319837512f2 0x70414c878680a3 0x6452d414b8d0a 0x6a64e78a5282b3) (w 0x11b400c8897087a 0xabc1ba8051167a 0x6da107c159040b 0xabc13b827b19ca))) (q (q (w 0x2cda122c37512f2 0xfc412285e30cb2 0x83c4128205088e 0xdd402888970766) (w 0x14600c82af12f2 0x14641578775164d 0x2c9a102c0510a3e 0xabc10285b31766)) (q (w 0x147c21c85190032 0x27fc661420580a2 0x33c417420f8c06 0x11b40d442578fca) (w 0xabc00c84750353 0x8c419642618702 0x139459842db846e 0xe6e00c8051055e)))) (q (q (q (w 0xe6a1cec4f71739 0x984157839d139e 0x144533839b80a2 0xecc27b8bb08767) (w 0x1441cd8205055e 0xabc29e812a8737 0xe6c2f58b2304c2 0x20321d9c3b9040a)) (q (w 0x8141d988530ae6 0x1784157867d1416 0x374c63743b3840a 0x14400c882514b6) (w 0x272450b87c687e3 0x1cd437d82e50372 0x20bc4508257090e 0x18dc42986390716))) (q (q (w 0xd641b0844d0346 0x1874281867b041e 0x2cfc4c4827b036e 0x29d41c183b907e2) (w 0x1a141d985bf0b7a 0x213c1578261091e 0xe6c2f58b230032 0xece02882050a4e)) (q (w 0x2bac2b982ed0cf9 0x4ac2d989031b9e 0x98410283b3163a 0xe6c2f58b23055e) (w 0x81633785e08257 0x14415784e50255 0x98631888e48257 0x121a176c15119b1))))) (q (q (q (q (w 0x13dc0ef439b95a2 0x144254805b0706 0x7bc09582af11ca 0x2394254838309ee) (w 0xabc095805100b6 0x13ec0cf852480a3 0xffc4a2848c80b7 0x18cc417815101b6)) (q (w 0x133422683c10c6a 0x103447280190996 0x197449689010a42 0x4ae0288375055e) (w 0x17b438a844d1279 0x18cc417815101b6 0x103447280190c6a 0x240429281750a42))) (q (q (w 0x144157865d125a 0x4ae095811306ea 0x20bc12b829905cd 0x1bec0ac882519f2) (w 0x6e40a88a910e4a 0x2441f80230c66 0x4cc09c813702ce 0xedc1e081970d0a)) (q (w 0x112431888590756 0x204c292819907ce 0x139429080190256 0xabc472805106ea) (w 0x18c467e87da83bf 0x4ac40985250332 0x239402885210032 0xdd427281df0996)))) (q (q (q (w 0x98459241df855e 0x14940cc8cfd03be 0x6415784e50a42 0x4ac409837500a2) (w 0x6644b98dd88257 0x13ec0c9852483bf 0x98648a8dd883df 0x1944387820519c1)) (q (w 0x15344c242058c42 0x6c45fb89e71932 0x2bac5e78365047a 0x14841f38a530b66) (w 0x139426389cb19c2 0x64157897903de 0x4c404e437580a2 0x16fc1698365017a))) (q (q (w 0x147424086770cf6 0xdd410281ef0e1e 0x4ac1308197089a 0x148204ec2af00a2) (w 0x142c32e809d1202 0x304a04ec2af00a2 0xd945cb82410b82 0x19dc505867d0c42)) (q (w 0x49457d8019055e 0x6426384cb1396 0xf1c32d40bd855e 0xeae02882af1ada) (w 0x9ec0acc1591049 0x14bc0a543b38256 0x2154319820b10a6 0x5620a5c82510b2))))))) (q (q (q (q (q (q (w 0x110c1d981b704ee 0xeac62d8af7076f 0xee605e89470aee 0x11341ba809d055e) (w 0x13c65543f18256 0x284c412443d800e 0xf64027876302e6 0xabc27680190986)) (q (w 0x77413344498c6a 0x11ec3b588250bba 0x4dc41f82bf0456 0xbec22484d10272) (w 0x19bc319865b0c6a 0xfc42df85b30cea 0x2f44a385770c62 0x11341ba863f013a))) (q (q (w 0x4ac2e58051055e 0x17740ee89c8813b 0x1dac31a82bf104a 0x8ac319865b0ec6) (w 0x172c2df86750cde 0x1442bb86310c7e 0x52a0eec2af12f2 0x90413b86790c0a)) (q (w 0x110c13483b3036e 0x18d462d8af7105e 0x15dc31881dd0756 0x25e409580bd128e) (w 0x4e441f8137055e 0x16cc4fd85948297 0x25e409584d10296 0xeac1db414b855e)))) (q (q (q (w 0x15dc2d9890311e6 0x25e409580bd128e 0xee44bc41dd855e 0x196a1d5c2af0256) (w 0x19d433786330892 0x15dc0a581dd0756 0x14415780bd128e 0x2f64bc812b0b96)) (q (w 0x25e4318837f08b9 0x16cc2de83d9000e 0xafa0a5c019055e 0xb3431a81b7087a) (w 0x18843198ac50cb6 0x13141ec814b0706 0x16fc31f85cb0032 0x14431885b30b7a))) (q (q (w 0x196a0a5c2af12f2 0x188456b867b0dde 0x25e40288383128e 0x27ca0eec2af1876) (w 0x64598845d0982 0xdfc4bc86310b66 0xabc2df85bd03ba 0xa644db414b8296)) (q (w 0x14bc417883f0716 0x214c31a8859168e 0x15bc4a38aa9036e 0x52c2ad85770af2) (w 0x4ac2df85b310aa 0x2f41578979013a 0x2b9c4a386f28297 0x77615789790aee))))) (q (q (q (q (w 0x56215fc2410bc5 0x17842f18b3d048a 0xabc33b86210256 0x52c09581dd12f2) (w 0x52c27487da8297 0x25e415780bd0c62 0x15dc2ec824a817b 0x2b5c21e88888297)) (q (w 0x196c16683650272 0x18d4310828513a2 0x16cc0a584e519c2 0x1440f780190b7e) (w 0x2f459185eb055e 0x814095414b8256 0x56615780bd00a2 0x19e42f182bf1685))) (q (q (w 0xabc0ac865b078e 0x5660a5812b00a2 0x5643288577157d 0xabc09580bd0296) (w 0xb941c28a368297 0x20bc4508257091a 0x56648b872f0d0a 0x16341008b0f0f99)) (q (w 0x27431d81590ece 0x52c130819703be 0x2f415780510256 0x1d5c3ae8aae83bb) (w 0xea41e1878b0d9a 0xe6c3c485f30c8e 0x816297838b1816 0x6e4100825514b9)))) (q (q (q (w 0x1d5c503854b0b16 0x190442d42458716 0x8141228731090e 0x2742e5838b0a5e) (w 0x20fa102c12b0296 0x133456b81131436 0x20bc0ac83c10e0a 0x814429863b03ba)) (q (w 0x14ec2ce85d90bba 0x27c433b834710aa 0x338422f847113a2 0x17ac27283750a42) (w 0x52c1308197013a 0x2f415780510256 0x643d38ce0813b 0x216405e80510256))) (q (q (w 0x2f415784e5013a 0x2ae42728ce08033 0x27442c80190b66 0x2f415780510256) (w 0x16402382628033 0x179449583bd011a 0x16c13e85210bce 0x18c41287cd088a)) (q (w 0xabc4bc881300e6 0x11e00c812b00a2 0x6da02cc5bf18b5 0x21945db408d98fa) (w 0x2cf425c85d90c42 0x27606d840d01fe 0x2fe40db8b471a41 0x2742f38dcf0af2)))))) (q (q (q (q (q (w 0x20bc42981b90716 0x18d43198a0d04ca 0x209403187cd04fa 0x144023881300e6) (w 0x1460958019055e 0x251c59e85770bcd 0x1f3413e805109d2 0x204c0398063104a)) (q (w 0x11c00c812b055e 0x11e5d6865a8033 0x19ea00cc0190069 0x19bc1134035928e) (w 0x89a028c1b712ae 0x28a40db83830c42 0x101c1e980510012 0x251c14240518f4a))) (q (q (w 0x1f3c4dc409d8706 0x5bc41281750dc6 0x325c11584d317c6 0xb3418b879f0cf6) (w 0x179c32d826905f6 0x24099809d0aee 0x291c31a86310032 0x188c2d986330f4a)) (q (w 0x1dec240409d80a2 0xd420482d3003e 0x28a42038383128e 0x1e940288623013a) (w 0x2ad457340519b16 0xe145bb83ee813b 0x11343dc872f0812 0x6dc16682d30902)))) (q (q (q (w 0x89c33d88ed0032 0xe0c4a385bf0c42 0x2f63d2809d0c6a 0x19c4095c227036d) (w 0x202c360414b8b7e 0x11fc439899b143e 0x69c59987b90f6e 0x1be4412814d1332)) (q (w 0x9ec0fb805718c6 0x195400481b7145a 0x641e7814b0cf6 0x16cc3d28a470c62) (w 0x16fc409863511da 0x19bc09540578bce 0x2c202bc5bf00ae 0x4ae20384bf0986))) (q (q (w 0x2422e89351409 0xc5c33d80ef0256 0x196c16282cf059a 0x15dc51480570c46) (w 0x16fc02880bd06fe 0x18c431a87a5013a 0x22e442840518c66 0x318c20680578032)) (q (w 0x14401284370866 0x125c18c87e4813b 0x214400c88bb036e 0x10cc631840d1486) (w 0x11c1668025086e 0x2742698dc90cf6 0x6445c409d80a2 0x4ae2178946817b))))) (q (q (q (q (w 0x21420a5cdc90cf5 0x15c0ba8a850fce 0x103421981b70632 0x52c02382cd12ce) (w 0x372433b85bf049a 0x15e09584370c6a 0x19dc2df85dd0119 0x372402382cd0caa)) (q (w 0x11c02b8824808f 0x14fa02bc12b0296 0x266c50f86b50272 0x167400c87b90f6e) (w 0x37244f886310cee 0x52c0238967104a 0x11e31a805709a6 0x27202bc4971175))) (q (q (w 0x11e3198051008e 0x1462fa899b0f71 0x1222023c047109d 0x9d2046c4990196) (w 0x1ccc246412b8432 0x5365d486668297 0x1eda0acc01911c1 0x10dc2f241dd984e)) (q (w 0x341c5e48e3e83ef 0xa40738910840b 0x59435681588053 0x89e24788ba8433) (w 0x9161a384d302a9 0x532125ca070f75 0x24a20a6c59f0d1a 0xf245ff4275832e)))) (q (q (q (w 0xa1646c84070812 0x22d2157c0af0569 0xb1649582bf8962 0x105c28b42cf9b66) (w 0xdd600c887c862f 0x279a1cdc4fb0a49 0x176c13143a98442 0x8160ce820484c7)) (q (w 0x22ea1d5c305116d 0x6434443b3881a 0xee65518852876f 0xf40068207135d) (w 0x1edc48d86c1065a 0x124c38c432d80be 0x104438c43c78922 0x644dc43cf882a))) (q (q (w 0x18dc29d855887df 0x177c0f98cf687e3 0x22e2208c6330ab2 0x2f8a20ac68f09b6) (w 0x13c3fc443d98ae 0x10f62048407087a 0x17c224c0191175 0x11ee58888e080bf)) (q (w 0x116c65144818716 0x12be00c87b88953 0x1eb225acc391945 0x4fc26544b98c0e) (w 0xbcc1a2413f898e 0x13de449862a8983 0x147600c80250f6d 0x2c52125c24b0b1d))))))))) (q (q (q (q (q (q (q (q (w 0x33c46ca84b107d2 0x147e715885087d3 0x56e0ad82251631 0x132a112c795175d) (w 0x17f42fd833f0c5e 0x19d4535453f8c62 0x1d1c344454b848e 0x15ce00c824a8adf)) (q (w 0x28ca2dbc0190f6d 0x16fc4c245c18032 0xa644fa45d98362 0xe561ca85588bc3) (w 0x11a2f6c68d11c1 0x2dbc4f845fd939e 0x10be2178429128e 0x432312c3d11bb9))) (q (q (w 0x66c66b402b8056 0x373c0fc89028c5f 0x2a4051810c83f3 0xcc256831908ba) (w 0x24ca1bec37f06fa 0x39c38e46318326 0x42c1dd8a4a8c6f 0x12c42dc4107820e)) (q (w 0x21c04245b98956 0xfd644b83f4810b 0xa8c0d28ccd04bd 0x14629780508c83) (w 0x205a323c78d0911 0x21b2328c7f10a3e 0x125c3e046539302 0x26e464f84888caf)))) (q (q (q (w 0x379232cc7b90e5e 0x19b65e488d5033e 0x23821f6c3ed1a21 0x2c44338c019004a) (w 0x18a46a488708d0b 0x1ad634988ac8c53 0x174442e859f10a9 0xecc20446b78032)) (q (w 0x1ae6067848a8767 0x7cc2bf46dd892e 0x26ec5b483d48dc7 0x1bbe468840a87ab) (w 0x10cc4938c510a4d 0xc6bb8c628de7 0xf0455346f782ea 0x214c02888588e0b))) (q (q (w 0x2dc2028c01910aa 0x9ec6cd471d89da 0xc560da83148e3f 0x22ba2bdc57b190d) (w 0xc542e24725892a 0x4e405645c58b5e 0xdfc31080348e5b 0x188624a8512806b)) (q (w 0x3132398c4950a2d 0x1d1e0b9873f990a 0x39c0e7831305f1 0x149423b88cc8627) (w 0xdb61b6817288ef 0x1f323a9c35f162d 0x1d8e3ff881302f2 0x319a28fc0f70a3d))))) (q (q (q (q (w 0x1a3c57e4767843a 0x13b62768b9c8ed3 0x299208fc11f04dd 0x85c47e426f89f6) (w 0x1dae1b888de842f 0x5218bc695062d 0x1a2c01840158d26 0xbbe00382ee8063)) (q (w 0x12a21f4c1a107d1 0x18d41a944a9800e 0x2ae01280aa86a7 0x16e201cc0190071) (w 0x17142e145b98966 0x171644588aa8b87 0x2432347c68f151d 0x1c0ad476d8d16))) (q (q (w 0x146012805082b7 0x23c2017c19b005d 0x18fc00a477d8032 0x1a463488ad8802b) (w 0x12e2055c0190155 0x1a5458044b98d16 0xbe096802e8d17 0x171a34ac0250ef9)) (q (w 0x14fc301477d848e 0x180e0cb816e8a7f 0x8a3bfc125133d 0x125435a43ad875a) (w 0x76e09e81da8d6b 0x101a3c3c0db1651 0x30623c4c89b173e 0xf040c1478b869e)))) (q (q (q (w 0x2c9c21c81a88f1b 0x37cc4be41a99936 0x1fd420a8d1c8873 0x346c4dc47959176) (w 0xd9c0aa47a79176 0xa8615d82a086cf 0x33aa3d6c0191305 0xe2c24347c18c3a)) (q (w 0x1f6e0c88ad48f8f 0x13462668c4309a1 0xfda3f3cd1f1241 0xfde24f84a7060e) (w 0x173c20283850a91 0x127e206876b0382 0x10543ff818f0f9d 0x5d401280191176))) (q (q (w 0x35945ef8008894f 0x129e20684a68b9f 0x1dee20389bf0ef5 0x1c2c25f8bd50355) (w 0x272442e840b010e 0x1d94253801f1996 0x243bd885102e6 0x29444e447cf9872)) (q (w 0x243e78139098a 0x129c27e47cf9872 0x272c49288510356 0x26fc66589c9010e) (w 0x5bc2e78a490eca 0x2c8c45044a782e6 0x33c17382e50532 0x245c0dc883f0fca)))))) (q (q (q (q (q (w 0x27240e9882f0f72 0x9400c84a70272 0x1954124802a89fb 0x216c02386830896) (w 0x22ec0ab848f092a 0x344c0cb885112da 0x130c206873d09fa 0x102c20486ef10fa)) (q (w 0x9400c89c90042 0x5d4092813907f2 0x25b2124c4a702ce 0x21441a882010cfe) (w 0x134c492885d04ce 0x226c500840d0042 0xf445af89df1196 0x44c00c81750492))) (q (q (w 0x4943ff8139107e 0x277c4e44249894e 0x195600e801f09fb 0x129c09c824902e2) (w 0x21c49281aa8493 0x214424b8658894f 0x30c01280190cff 0x5cc2e787e502ea)) (q (w 0x1d96124893b02de 0x1ac46f78af51151 0x10243b284e50332 0x8540a7854b094e) (w 0x2724132836d13d2 0x29242e7816f04ce 0x24ec0b98009014e 0x6cc5fa44a78492)))) (q (q (q (w 0x13944928def0812 0xdb44f48765029e 0x2405389d702de 0x129c124893b02e6) (w 0x132c492843c814f 0x29c33f893b1492 0x275c06181750fca 0x240b9816f0b9e)) (q (w 0x9400c82491276 0x1a0c3cc885c814f 0xa24219847110ae 0x9a425f88550f9e) (w 0x332c20586ef13be 0x940b985cf003e 0x30e4004877b081a 0x274454a414f814e))) (q (q (w 0x11c40d9853906ca 0xa24213828b08ae 0x89c5bb42499b1e 0xa2c0d981f50182) (w 0x10340128019131a 0x115c29c40c190a2 0x3042ee84290b2a 0xc6c04382490356)) (q (w 0xe5c01082651392 0x13143bd889b0816 0x49449d8137014e 0x860ba81390266) (w 0x860108d85029d 0x4e449d81370ca9 0x86010816f02e2 0x1782053c1871175))))) (q (q (q (q (w 0x1bdc3f340c18032 0x6143ff8c6302ea 0x27f20a7c8510f9a 0x96c20841858bd6) (w 0x36c40c41878b26 0x20c42841ab906a 0x7d663488568107 0x89e1ff83dd0db1)) (q (w 0x121c6308cad0355 0x9262438cf50912 0x144c28b84131af1 0xf7609789048517) (w 0x19b2208c385090d 0x297a21ecdc50882 0x16e27d805b1266 0x1022220cb131695))) (q (q (w 0x2e9442d44878aa6 0x129e00c885710a6 0x29322e7c0190f75 0x14bc55146558032) (w 0x36c5eb466d8716 0x82c54c467f8d82 0x1d9613d8da48db3 0x2d14302863b00a1)) (q (w 0x19f411f833d051a 0x18e42728a4306ba 0x1f3416b8a8c847f 0x3546b3477b90ae) (w 0x1bc45c084888f33 0xf8c2c446f18e56 0x78c2a343db87b6 0x1ddc42843e383d6)))) (q (q (q (w 0x32bc41b47778fca 0x1f3e24a88ba8f73 0xe0a3f3c20b0ed5 0xeda3f4cb63177e) (w 0x37c5e047f1804a 0x2a0c0b78bd911d2 0x373c0fc82828feb 0x202e18781b68ff3)) (q (w 0xb9215fc2bf0d61 0x1d3c6c088c7090a 0x1eec3ab85470a6a 0x318a29ac6890df6) (w 0x1d3e0ba8083150a 0x4063e682050201 0x29d403187a10a51 0x5d43e6817d0fca))) (q (q (w 0x1d8c63184f509f2 0x12c4216852289eb 0x29e20c80a689f3 0x39c3f2865100ad) (w 0x21440ae8019004a 0x6428f80568f43 0x173457384a680af 0x16242a3885d0b3a)) (q (w 0x8c29781b914e2 0x1f940ec802710a6 0x1de43ab8a0700ae 0x64012887d0f76) (w 0x215c3d088510782 0x15c1e8885480af 0x10dc218843510b2 0x1bbc2058409081a))))))) (q (q (q (q (q (q (w 0x28e42c440578012 0x1eec3ab8a070a8a 0x21520ecc0190a5e 0x101c1e081d916be) (w 0x944298859086e 0x434178880a83b3 0x28042ca84730b76 0x1f941c18b5d0fd2)) (q (w 0x10d420088511692 0x641e58b5f081a 0x6c00f81d90a72 0x4361c283970726) (w 0x1eec3ab8aa31a95 0x215c08688550a5e 0xe141cb885303b2 0x2400c802500ae))) (q (q (w 0x1c14203405790b2 0x22ec42a840d0416 0x4e4412883f1c6e 0x216400c80250042) (w 0x125c1cb88530a72 0x125c1d98d130fca 0x5d40cc87e510a2 0x3ac56a8d1302e6)) (q (w 0x6401280571026 0x2b5432840578012 0x18e402b410d82ea 0x215c16b89a280af) (w 0x53c68188ba83b3 0x64012843310a2 0x18d425342f1881a 0x101c20682f105ae)))) (q (q (q (w 0x64012887d0ef2 0xece60e882485e3 0x2162178cb9305e2 0x92c31c863b0c12) (w 0xf0400c883f0416 0xbc41d98855004a 0xc3c71042f18012 0xa34073831305f2)) (q (w 0x1abc56e83310fca 0x204c344820111b6 0x1f3400c80250042 0x74c1328267107e) (w 0x44c68c43138012 0xc4e17883130663 0xbc418989ff1c6d 0xc4e09c8b2085e3))) (q (q (w 0x20941e8863909a2 0xbc43e680091ac2 0xc4c3e643b380ae 0xc4c0568b208627) (w 0xbc441280090f9a 0x128c3f2431380ae 0xce400f8add05f2 0x1ab4268840b0226)) (q (w 0x214c55388e10782 0x18e440988590c76 0x74c13382010042 0xbc41d988550626) (w 0x9400480570f9a 0x11b408440578032 0x21bc3298c1085e3 0x1d2c549431390e2))))) (q (q (q (q (w 0xc00280568767 0x21fc398886c8797 0x10c639984888803 0x21205cc30f0171) (w 0x236405d810908ea 0x22402a82410116 0x22631c82b6810b 0x8c05d8393096d)) (q (w 0x6dc0e7802916a2 0x2b5409080b9010a 0x18d40ba86f7004e 0x26f442b402981ce) (w 0xbc2042c8510f9a 0x22417c408b88e6 0x2e60018c1c8113 0x2922014c0290219))) (q (q (w 0x1d8a05dc0a9014a 0x4260bb812107d2 0x160a086c1b314b1 0x1ad20e7c3bd03fa) (w 0x368c29241fd8c0a 0x373429942b78a4e 0x3752178c20b0ed6 0x35bc178826b04da)) (q (w 0x21740ec885485e3 0x6060c0886c8727 0x16c23c805509e5 0x13ec29388d50876) (w 0x16e24a876880ab 0x11d668386b11c7d 0x36c42718dc10d61 0x128e3128e3688f3)))) (q (q (q (w 0x12de3dd8a0714f9 0x149a279c4f113f1 0x1254245453396aa 0x2e5c17445bb8716) (w 0x9410c46098ff2 0x1bde18282e48c73 0x1ae2382c4170829 0x1a744f846b98932)) (q (w 0x1d2e2618a0a8e63 0x33723b4c8f3130d 0x6454c476b95ee 0x1fe600c89f48f43) (w 0x74c044850305f1 0x992405c00501ce 0x1562243c5e7090e 0xf0444d45db8bb6))) (q (q (w 0x203624c86848bcf 0xd02193c3c1064d 0xf0410084cd05ea 0xbd62cf8a710b16) (w 0x1c3414a84510bf1 0x13fc3b787710d2e 0x8d40f485cd0b62 0x2ab41d1803f0022)) (q (w 0x26d43dd87571a2e 0x14bc12583df0f6e 0x8d61a887aa83d3 0x29ba0a6c6070299) (w 0x12ea125c68d06a2 0xa562d98b1d0eea 0xbc21d1c20b1549 0x281c14c828f052e)))))) (q (q (q (q (q (w 0x1a243dd83a30dce 0x17844af81dc851f 0x1c65442f18532 0x1fbc067883887bf) (w 0x4e44f584d088a3 0x1a2634985168977 0x1a366fd8e0b0d81 0x1bcc13084e50351)) (q (w 0x32606487e48353 0x18f2349c4e50995 0x17c4591463d8bd6 0x2f3464083408d83) (w 0x215a386ca110de7 0x1dbe42e8855029a 0x5dc3b181751c79 0x2bc23bac1210ee3))) (q (q (w 0x442291c523081a 0x73e0e7858303f6 0x15ba0fdc3b910ad 0xdc42f0829904aa) (w 0x1946a043718032 0xaa442c43b9911a 0x15be30f88588553 0x21622f0c61d10b1)) (q (w 0x17ac29d42b18562 0xad62f582b48a77 0x144a28bc0190a2d 0x6432645138032) (w 0x187e00c864e8c3b 0x192a324c0190c91 0x115c42c464b8032 0x11762f5845c88af)))) (q (q (q (w 0x216222dc45b10b1 0x17fc42c46018c02 0x175600c85d48bff 0x19aa2e8c0190ba1) (w 0x642e9464d8032 0x193e00c86668ba7 0x1442333c01912d9 0x6433445118032)) (q (w 0x17ee2fd88588cd3 0xaca156c2ad10b1 0x642eb42b38bd6 0x19ae2f58a248baf) (w 0x29ca29cc5eb0a71 0x6447147b78032 0x1fbe00c89da8f77 0x1ce2432cab910b1))) (q (q (w 0x17ac50c47398032 0x21f600c88b690e7 0x2162445c01915dd 0x17ac598461b8c36) (w 0x224e2f58b24911b 0x230244bc5eb126d 0x17ac5ae48a38032 0x22ae2f58b0a9153)) (q (w 0x231225ec0190979 0x17ac17448ad8032 0xb562f582d485d3 0x31d2315c5eb0c55) (w 0x6438348af8bd6 0x22d600c8a6e8e0f 0x2d9245bc5eb1b51 0x6455348b98bd6))))) (q (q (q (q (w 0x22f600c8aac9177 0x1452280c0190a01 0x6455845158032 0x11ae00c846a917f) (w 0x2cba2e2c5eb0b89 0x6446348c18bd6 0x2ae2f580aa918b 0x582022c0190089)) (q (w 0x17ac27641618bd6 0x231e4aa885889db 0xe72466c95b10b1 0x24c442c439d8bd6) (w 0x22262f58888919f 0x21623acc5eb0eb1 0x17ac515420f841e 0xcb600c832c91a3))) (q (q (w 0x1202254c4a910b1 0x17ac0ad44818032 0xdf62f5837c82b7 0x1962310c0190c41) (w 0x17ac2e146598032 0x11ee00c847a8b87 0x1e52028c5eb00a1 0x17ac38e47958032)) (q (w 0x237e2f58b1a8e3b 0x16e223bc5eb08ed 0x643d345b98bd6 0x77600c81dc8f4f) (w 0x1e2a29fc53f10b1 0x17ac18a478b8032 0x13462f584d0862b 0x216233fc0190cfd)))) (q (q (q (w 0x645de47c18f82 0xeae00c83aa90b3 0x1b62145c0190515 0x6420046d98032) (w 0x18262f586088803 0xaba470c5eb1c61 0x6405342af8bd6 0x12de00c84b6814f)) (q (w 0x1f3a29ac0190a69 0x640f447cf8032 0xe8e00c83a283d3 0xbc2147c019051d) (w 0x17ac27b42f18032 0x12ee2f584ba89ef 0x36ca00cc0190d19 0x6c446942bf857e))) (q (q (w 0x17ae1ba87a88363 0x1a361ba873d0109 0x2f8a469c4190179 0x213a471c0030446) (w 0x16f431348d391a6 0x361a2dec67d0cf6 0x218c313c5cf0a5e 0x345a33dc02510c2)) (q (w 0x3c0e348e58aba 0x20b2369c69f0da6 0x211e42388451c46 0x23b6417829900a1) (w 0x214c42a8e23105d 0x23f614c885891e3 0x83e107860510f9 0x8d2485c59d0c9d)))))))) (q (q (q (q (q (q (w 0x2694449490d89b6 0x24560cb88a09223 0x2fa48dc06900a5 0x2fb205fc38307e6) (w 0x1cf428b43f3824a 0xe0423e81068a2f 0x23a4491816e820f 0x24760cf8d9688fb)) (q (w 0xadc62584b11791 0x197c05e42b7833a 0x154c71985c68963 0x99421b8d4503ee) (w 0x214424a83ee83ef 0x9fc041885b004a 0x154e27284f109a6 0x2bda2e3c7570b9d))) (q (q (w 0x154e4a385bf0aa6 0x19f412087af0bb1 0x154e59185bf0aa6 0x24865ad82410d39) (w 0x248e05e840d18b5 0x1f443b5827714ad 0x11c4918059167a 0x24844a3867309d2)) (q (w 0x942df84d309ca 0x123c289885080b3 0x1cf426984e500b2 0x17a202cc02506ea) (w 0x20c02c44438886 0x16fc4a385770886 0x133a02cc4f109ca 0xa6445f85f70226)))) (q (q (q (w 0x18145cb83e7107e 0x2b9c01284af1336 0x16fc33e83470aee 0x16452185531c0a) (w 0x16433e82410bc6 0x170442a40598b7e 0x584412883f0532 0xd741a385390c32)) (q (w 0x110e2a9805905d2 0x21542e08bd31049 0x178c11e83470532 0xba412085bf0886) (w 0xd7441f855300b2 0x133e2a9805905d2 0x178c267854d0b2d 0xba4120823d0886))) (q (q (w 0x1662df855300b2 0x151a11ecd130011 0x36c10c42418b8e 0x110e2d6864c85d3) (w 0xb82267c41d0a21 0x2402009c2e30026 0x1ddc288c50b0cba 0x1444041454d89e2)) (q (w 0x1444162854c8a23 0x1d7c44542c58242 0x153641d8d751286 0xad22a9c1f3036d) (w 0xcfc0aa82c90142 0xace16382b28143 0x1a222d6c1351155 0x33fc42f45bf9296))))) (q (q (q (q (w 0x17a632b87d08b8f 0xdb22fbc3fb0891 0x244f6836d8262 0x18ec0e681d70b5a) (w 0x22339c8dd0caf 0x1f461ac833f054e 0x126438385ef0821 0x22843f2869507e2)) (q (w 0x229c39787470aa6 0xcdc0b984af0186 0x9431985ad06b2 0x195c13386730c76) (w 0x154e13d81b68823 0x7c2ed4707915e 0xcfc16587d10cf2 0x176e09c853b02e6))) (q (q (w 0x176c65982cb14d9 0x9942d684110e0e 0x18ec32b86330ce6 0xb2e412863310b6) (w 0x22220a5c14b02b1 0x272c2b484119872 0x1eac269813903b6 0x220edc85d10b6)) (q (w 0x4c409a8337196e 0xd1c16381da8bb7 0x1a320edc021004a 0x63c0db8cfb0e3e) (w 0x76c1b48bef0322 0x942ed816f02ea 0x76e3b7885a8323 0xdb60eb836d0011)))) (q (q (q (w 0x1cf417385011065 0xa342578375122e 0x5d40c78197032a 0x5bc61f833b0186) (w 0xdb410f8965026a 0x29b219dc0250372 0x228441787bb051a 0x99c10f80250e7e)) (q (w 0x64419d895d0186 0x18cc0c8c2cb0042 0x2172165c8250c76 0x17ac424433b947a) (w 0x176e2cf862686db 0x17522f5c0b90029 0xf2c0764657881a 0x3b647786370152))) (q (q (w 0x113431bc0250295 0x19e606183850ce7 0xe1431b40ed81da 0xa2431e84568d1b) (w 0x3b405480f5137e 0x12fc1e48de28e0f 0x37bc00c473f880a 0x1a0c40982b5104a)) (q (w 0x5d40ce81b303e6 0x131429285830cd6 0x24946d184350866 0x1bbc1f887af085a) (w 0x9438389950816 0x277c00e80ef0186 0x3b405480f5003e 0x1de435b88568e0f)))))) (q (q (q (q (q (w 0x196c2ad8ae306ea 0x109c2928471020a 0x10b449282890866 0x1c1c259873f081a) (w 0x7c4ef80ef004a 0x10b607680a901ea 0x1f243e98e230fa9 0x206c71188188e0f)) (q (w 0x1c1e3838061101e 0x2ff46f780191025 0x196c35d8105056a 0x3bc06187070ab6) (w 0x12bc3aa80f50006 0x1aec17589c88033 0x20945ee82eb8cb6 0xc0778c630032))) (q (q (w 0x9402380f5003a 0x102c25f84c507f2 0x277c33580ef095a 0x11741bf844b08e6) (w 0x7c377842d137e 0x6607680a901ea 0xbae00186e305d5 0x26ac11481b50569)) (q (w 0x55c33343f991be 0x1aec08283670242 0x235c68b41058cb6 0x66c35b8b031106) (w 0x211c18c811102ea 0xfe4082855b0afe 0x287c18982eb104a 0x1ab448987790eaa)))) (q (q (q (w 0x5641ba84af0b6e 0x11cc00c843715c6 0x9422e866b06fe 0x5c00e80030186) (w 0x26fc206842d13be 0x102c25f84c50782 0x7c37780ef095a 0x2c8c07680a901ea)) (q (w 0x41637688908033 0x66e1ba8779094d 0xbae42887cf10b5 0x26fc206802518c6) (w 0x6407680a901ea 0xcec41f4319885a 0x12542df84888677 0xc4a1b3c88510de))) (q (q (w 0x216c0aa835f092a 0xbec28d884b0242 0x4464a481750222 0x17e414c88df0e75) (w 0x100445d852f0402 0x12244a4811106ce 0x1ccc37d899b143e 0xedc25785b70e7a)) (q (w 0x11cc22b837502b2 0xc6421b88d908da 0x113406180250032 0x10b44ef801701de) (w 0x13141e089bf081a 0x3d400f840b097e 0xbaa00bc0ed0152 0x4462068019804a))))) (q (w 0x2ff444741598c66 0x5640ba81cf086e 0xed422e846d08e6 0x5c1f886330f5e) (w 0x102c37784c5097e 0x7400180ef137e 0x2a407a801f13be 0xbc42d01da))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,6288274916705013683695291581448232),(10,1035928528602734689),(11,116012369559703),(12,136354474885152),(16,13892968607),(18,63),(20,1008920128266493985),(21,65289410679054060817121415),(23,8892118859784725340299),(24,13872514559911175585817),(26,139104932765884),(28,1117019163707097185),(34,9150666050926625734753),(35,1139547611097399374),(36,2515296122368783587787465577086982),(38,129207784300683),(40,1053968764427460658),(41,4243124977508542398470),(42,626470204061668936626499461265),(43,113811735593098),(44,139104395567159),(45,12987070844371908952093),(47,436897547735752736),(59,132505043869835),(64,132505043869767),(65,123155772473377),(66,12987588814957059964960),(68,56221839838157080735432850),(69,7859263322892843270280),(70,1540297598517370905),(78,9335174030109896728734),(79,71031291808897980798419078),(80,544750443698991235197847158899),(83,3579064710501731868689),(85,1053968764359983142),(86,100615985512583),(89,138546586230899),(92,1053944579668435079),(93,129206509035667),(94,436899746759032864),(95,4462655062553777987662172801679512),(96,517946396431958042),(100,83566574952471),(105,132505379922118),(121,1585335794821406800),(127,9335174030111238922385),(128,8892344039765488967711),(130,1135043460572610649),(131,8154420248466060157078),(132,113810057953313),(134,131953543487632),(136,136354475941920),(143,824246153520504977),(144,123155906789409),(149,129204361732241),(159,8117513250619136376978),(165,45084674867222),(166,37783396492999086156791868),(167,123157584412705),(168,15436726343),(169,129208120107143),(171,138548934877277),(173,71031291804385585078034547),(176,626472622171607639805522198643),(178,10551816850933027127318),(180,87971601793047),(181,87971601760283),(187,86871888822305),(191,1008893188151312417),(192,1035951069798907993),(193,1504317179809054790),(194,15235211379),(195,581901641641864836435907305643),(200,5030609566527761580877169369702446),(205,9150666050919712931888),(210,1085468127255675049),(212,139104395993248),(213,1035927980457377815),(215,222104838832168),(216,9298244509315087335593),(222,13208413748962376736809),(226,1499250),(229,96768768680071),(234,132503029792784),(236,111230030490288337657135151),(237,76171477301774759091486780),(238,522480784197009458),(239,1139534415279677585),(244,20605366681673887102344423472401563686),(246,9298240006267967332527),(247,1139534415279677597),(248,97318524297328),(249,15637799081),(250,131955220553809),(251,5111763977948954719381432126767249),(252,1139543212648169641),(253,13208949747138566045766),(254,9039449585005080543264),(255,108208159100013679897010274),(258,132506251927705),(263,5030617001119172938764076362219576),(264,17531121683048928624328710),(265,32038452888361113923944458),(267,132502896615563),(268,279240771163602966),(274,16980074653),(275,826975986208326555370187718726),(282,37783396492987538264776733),(284,128452353101016640017219596),(286,716156463190515850),(287,1139534413333717165),(288,468430992672538662),(289,9298240006267967250602),(290,5903665253400881897533),(292,103371644007166290231492690),(293,4612194957624229470234),(297,102814740201606),(299,12215058455),(302,96768768655403),(304,1139543211977146528),(305,1085497817961980074),(311,1139534414742806685),(314,1139534414675697817),(322,127007821783185),(323,932356187030601873),(324,123709286916303),(325,123323420671523352985853984),(327,309519165923631669388991914015),(330,9335169526511544508568),(335,129207717437555),(336,34456525938062699905761286),(338,120960171892875),(340,102816485367922),(342,102816619585650),(343,950359589014364275),(344,842271545871089778),(345,851282596369686643),(346,819754100241612915),(347,123708950945945),(351,15100747921),(354,1139532212364083233),(357,8523238029752802369582),(359,139103321661585),(362,616564265563687257995042103411),(363,131951059410991),(365,1414190210337841178),(372,279253415614472218),(374,69520835082761398435569738),(375,1053955575052951699),(376,66495200241377751192756266),(378,940943844543340039500693594210),(389,1035947225267167366),(394,9334894774494520754291),(395,12987016787981637378080),(397,837765749569536138),(398,129208052998278),(403,7505387883296789250697935456788507),(404,1414163272303001642),(405,1414163272303001626),(406,2170366398229017461856369264246802),(407,132503701938349),(408,15772278811),(413,138550948626493),(425,1121499673859096746),(426,116008611299462),(433,1121528814004609245),(437,842258351462817825),(438,4612194984015327379516),(439,10551803340134145040406),(440,4243016879570935824406),(441,1396146674501828639),(442,3383358),(445,220457719136328),(446,9187428918740993122419),(451,8276050094276458852956317082550282),(457,111230473644551596780683311),(458,8560329705973458714759),(461,1139534415279685789),(462,9335169526510873321587),(465,37782879731931553494065183),(468,9335137998015013806255),(469,4464634531777159290905),(470,8006792242784579420295),(472,9335151511563212128465),(473,5111781311226121239410584449573064),(476,8486430115494854254631),(479,132506252452049),(483,224306882355276),(485,13893034119),(487,1837530776011939919),(490,8670902060383414247575),(493,1630361895557537869),(494,123707608793245),(495,806231754809696390),(497,1612345298024603689),(500,123708950913169),(502,111611974221965),(503,436899747295903776),(504,1053969871657287846),(505,15100797085),(506,132505983983792),(507,4464512927989814886425),(511,1504246261309063238),(520,70729945901283856899719283),(522,4612122911575868964893),(529,9150670557278186627245),(532,132505379938511),(533,76473450479738993235148974),(535,1139543212648177871),(536,235851150409750),(540,13208413754460270542897),(541,123709286916241),(542,1121520013012082833),(544,9187564039926571458760),(545,14020088496555383291949),(548,436897547735777312),(552,1080963976328511511),(555,14295916658),(557,14161174642),(558,116562393710707),(565,2515318406800869481697668424515616),(570,132506251952281),(571,1103505618529157235),(572,136905372737696),(573,48383209750550),(574,87971601817753),(575,100066162573335),(576,463919145432891414),(579,8892267506062165672111),(580,188022394601494),(581,188022394503190),(582,188021991850006),(590,1837521980254421017),(591,59489078611643519304379446552884011050),(593,1058470171139063982),(596,1053955572838326386),(598,136903761952921),(599,3440702),(600,37783248892016100811194400),(602,8634004055440818856074),(603,7674777839166848221226),(604,4612231017211466842174),(605,909830491372511347),(606,7626493056676983223126425174900808),(608,842273747042099354),(615,12987016787981905887309),(616,111061010366579),(630,1139547061341495411),(631,14832697501),(633,139101778436253),(634,995382388731420703),(635,626472622134709627167687671923),(636,8302025738900263403673),(638,7637843861508300521610),(639,37480832969660159670714408),(640,871585959134056323021737304096),(641,139102986346675),(642,61147003124512628533347499552801423432),(643,3246942239185514520602),(644,6937411063155642406592555139039263),(648,1139532212229767201),(649,1585320401323098144),(650,871584748658467005220858331168),(651,1855536378696826912),(653,11437499272096421175318),(654,416),(655,123147517157401),(657,62481180285764706409408955042008801321),(665,1085491219214500000),(666,20106885893416393068258079256806260774),(668,15436898419),(669,15705333875),(671,8338874180054748971122),(677,130307833176253),(678,4192877687674215211631825992392432482469347382),(679,128108608487631),(681,1085466478122492076),(691,6936818045462168944774),(692,1058448728716075162),(695,134704470073458),(696,9298244509318174605513),(697,481939041164967978),(701,8892344070006086434985),(704,623996742093032377854448730280),(726,6899902034917492613235),(727,1080994218401956011),(730,132506923409578),(732,9335110970919087186035),(733,12618117938603604172822),(734,9335137989766931775669),(736,481918149437308975),(737,72544293987523164351414387),(738,931007081019907696403256574008),(739,1008919576429928526),(740,129205167022126),(743,3473470),(744,1657386792527921232),(745,1657386792527921200),(746,1657386792527724592),(747,1657386792259289136),(748,9335169526511208628397),(749,37783175123059703584112682),(752,139104664068210),(755,13893181515),(756,1008889889079107600),(757,70730646787499860863950945),(758,235303877877822),(763,3579064710502336151584),(765,16443400306),(766,9335174030111171772494),(767,134704335839346),(768,14161436786),(769,123705729695897),(772,626472622171607629909111996531),(779,921139219441970303187357696050),(780,9335169526511208620205),(781,139104060350578),(782,1693419988130136120),(783,1693419987324829752),(784,1585333595798208544),(786,129207784562827),(787,4243237584543737692202),(788,1080987069696835665),(789,626472622134709627167352127603),(790,139102315061402),(791,65289410557456870878118033),(792,1013430875927601309),(795,5503500310),(796,17594266632214),(798,136354878374003),(800,72844680538322124993282214),(801,7708187196958688130282974519984208),(802,111830102944381927290249266),(803,4280162587441778540566),(804,1693419988130267224),(805,1693419988130267192),(806,1711436585126035516),(807,1711436585663037500),(808,123155906756641),(809,8634112177563386011744),(810,522480785270915134),(811,1657439569421631536),(812,5682034072249069469718),(818,103366643761299),(819,1585320401323032608),(820,1711436585662906428),(821,134704335569011),(822,108203325485551235583762511),(824,428),(825,14160543766),(828,14161600663),(829,70730646877534465519370282),(831,62266394973548666123706394),(833,9335151511563212128460),(834,5906153494),(835,1099002567986659442),(836,12987052816778656350240),(837,4169401058206027333664),(838,13355335702),(839,4612122915973915475997),(840,4464621029226359275576),(841,139103322128538),(842,1116992773346967574),(843,213856219643910),(844,126457730384006),(845,216055242899462),(846,1139543211708489904),(847,213308745809960),(848,222652312666118),(849,224851335921670),(850,224853617901608),(851,3099395317538511470598),(852,1139543211641249949),(853,128650578813027),(854,3514655),(855,3547451),(856,15101305032),(858,4464634536726974890016),(860,1540297597712261145),(862,2744607),(863,4427475311459307946008),(864,136895842115635),(867,216057524879400),(868,218256548134952),(869,220455571390504),(870,216059672625224),(871,117581244339748101895807014),(872,102816082665626),(873,3763370003509092352039),(876,481918149437284378),(877,87971601784979),(878,1540284403572727833),(879,9150598484839198097560),(880,128658296430691),(882,3481903),(883,3547439),(885,37783396502006285545832488),(888,1022573837773095322779061248022),(889,842269348995596442),(890,127005875364010),(891,93696215411453014768295958),(892,8634112168221497196715),(893,3547447),(894,1062978719843835950),(896,102816753819818),(897,17833685210871661313736710),(898,37783101264010418793480221),(900,14020088512500852293692),(901,130307833077937),(902,102816082641050),(903,132506252378321),(904,3318109),(905,222656742391880),(906,1288059732145463322),(907,111227595520068409375907920),(908,224306009833544),(909,87421711761553),(910,139102114127987),(911,132506654728361),(912,3481935),(913,3514703),(914,13872496542763753201761),(915,186372858675272),(916,186368428949510),(917,3383639),(918,102816619421831),(919,3449175),(920,9335151512113034797232),(921,3514711),(923,4575211411229903487004),(924,48383209693215),(929,136901614207129),(930,37782916796570231252451357),(933,1139540461721395355),(935,15033565217),(936,716158662213771398),(937,139100771729565),(938,3449191),(939,3481959),(940,6936818046562150465651),(945,86871888756769),(946,9335137998015349252265),(947,1085496717980688557),(948,1139543212648005808),(949,1139543212715114672),(950,309521584070576447957808676896),(952,123705662603297),(954,10604478497),(955,123155772538913),(957,111230030490288337657126959),(958,1135037413930401981),(959,87421711753366),(960,36573880323514957748928556),(961,842273747646120104),(962,3383667),(963,12618036862264231256095),(964,130306356666570),(965,14020088509751536082989),(966,1504317188130594886),(968,1053958323832209555),(970,76168082704473110430072864),(972,11437260581316103290899),(974,13909362977973501091862),(975,102816753819802),(976,32989308600346),(978,13960339661),(979,623984045235574534627597467680),(981,4612231017210392854588),(982,2891838),(983,1892466),(984,9298244509318241714380),(985,8855364950236311781438),(986,9298244509318174343337),(987,3579064711052024610838),(988,8634112154473641828406),(989,279253966913945622),(990,720663361822539914),(991,4612194984016132833342),(992,1139531664151781490),(994,9298240005716868702286),(995,1540287703315791951),(999,544988886594994208),(1004,1117005966950203423),(1005,824246153520488583),(1007,13824811039),(1011,91277847448039477437923375),(1012,129207180583116),(1013,13356005721448724906026),(1014,1053965468308422745),(1015,544969643463688217),(1016,432),(1018,8892118861434395500689),(1020,32438948806682),(1025,9150593952648576835612),(1029,626464157661498782072014315655),(1030,66525151305750),(1041,10738720907),(1043,123709018407072),(1044,1013430876934234265),(1045,1053957225595887754),(1068,481917599077490714),(1074,1139540463198052466),(1075,111833755575368701075939378),(1081,9335169523761758765171),(1083,9298240005718076661856),(1086,544999332492329016),(1092,8634004052691502841971),(1093,931039717331005828323848421448),(1094,8634067134976150306931),(1095,1008893188419747873),(1097,120960507789427),(1098,12322934001327489499206),(1099,9335169523761758806131),(1100,15772278865),(1101,13893189833),(1102,1085491220019650705),(1103,9150621011627119288416),(1104,136351656902713),(1105,3383355),(1106,9298244509318241714379),(1107,3449209),(1108,9298240006267967496307),(1109,6899902034917157068915),(1110,4243233078742872473638),(1112,10604380239),(1113,13825720464),(1114,32989308665882),(1115,9335169517710417797235),(1116,123708951339123),(1117,4243233078743140909098),(1118,279249568330498086),(1119,517946946456313882),(1120,76473708761163329214783603),(1121,3099395317540793450536),(1122,544992735422562360),(1123,6936818041063652671602),(1124,4464634545523806371902),(1125,129207381934287),(1126,70729060313450380912541810),(1127,842273747041992818),(1128,1103481976277581939),(1129,7600495458113886093329),(1130,123708816728209),(1133,3547423),(1134,129205167055014),(1135,6899902032168378056819),(1136,1103484175300837491),(1137,1058472368484507787),(1138,108203325485551235583762470),(1139,10738720915),(1140,87971601784967),(1141,932356185352691847),(1142,8634112154473709068347),(1143,13893157003),(1144,108207494967663784778072111),(1145,1139543212648112304),(1146,123708951281809),(1147,123705729663121),(1148,14020088512500382261301),(1149,4237642543515028428393852329292736487647207468),(1150,4243233054552609906714),(1151,88521223381088),(1152,14832074848),(1153,1139543212648366288),(1154,123705796829338),(1155,1139543212648317130),(1156,1013424278857834649),(1157,1711498158918238268),(1158,37783396492990287043846173),(1159,1139513522008596634),(1160,120960843333747),(1161,3514721),(1162,9150598470542459920441),(1163,3449143),(1164,10537361542),(1165,34759679829262981394587654),(1166,123709554925713),(1167,8855364983771751915550),(1170,123709890896079),(1175,139102114128026),(1180,87421577478278),(1181,10671579270),(1182,157785422086166),(1183,11812552750),(1185,9150404784419448447030),(1187,16980353224),(1188,1117015865104736310),(1190,3416445),(1192,213310893555784),(1196,87421711753363),(1198,12550660246),(1199,14764630043),(1200,842269349062525062),(1207,132502896582791),(1208,1896072624640409638),(1210,8301989706252201984112),(1211,1540284404378034201),(1213,13872496542763753201720),(1214,13208413754460270542886),(1215,8633787858466026315806),(1219,1139543212648104124),(1221,129204361674891),(1225,10738720921),(1226,127007553347719),(1227,596758434119240261596547211430),(1229,3449203),(1232,120959836348550),(1235,123705729695889),(1236,12550668447),(1237,8633918497494601515146),(1238,1103503417425625244),(1239,1918659564040838266886),(1240,32340684347767820887670790),(1241,9298275992726473170974),(1242,3416435),(1245,100615985488010),(1247,114363102060679),(1248,13651153631026661179442),(1250,4612231017210124419128),(1251,129206576603334),(1252,1053944579131490442),(1253,120960373448863),(1256,139104597319868),(1257,819734300642893855),(1258,10671570967),(1260,13208332681418425950255),(1263,15772278982),(1264,72846488503903778604712080),(1265,123624987840968476690931730),(1267,1139543212648317098),(1268,120960373448851),(1269,111063292403859),(1271,139104597278781),(1275,10551816850933027127321),(1276,120959836577949),(1277,2040035),(1280,139102315430088),(1281,1053955573241077907),(1283,3481963),(1284,12619095225769453584454),(1287,12685009069),(1288,11745444009),(1290,96218408771723),(1291,1053944579131490459),(1295,3416427),(1296,8486322025807343845510),(1299,1504253408134668358),(1300,132505044328583),(1302,1121528812259319953),(1303,87421443301514),(1304,13355960682153647882282),(1306,1085497268072161425),(1309,8264857502583775559738),(1312,130304208887976),(1314,1085491220020134095),(1315,1139543211977146575),(1316,129206710821018),(1319,96768768565387),(1321,1053963273178300620),(1322,10671538323),(1325,13825605679),(1326,11409866798),(1328,9150670557827942711496),(1329,851282596235452572),(1331,136904298930380),(1332,1892472),(1336,13356005721448725102666),(1338,123709622419609),(1339,132502963167313),(1340,9298244509318241820880),(1341,134702725243050),(1343,139103993348301),(1344,1139539913509298381),(1345,87421443293329),(1346,10738720925),(1347,10551803352778528759833),(1348,37783101309046415067316241),(1349,12987052816778052313120),(1353,132506252337354),(1354,9298240006267967496396),(1355,4464548963385447268384),(1357,10671570977),(1358,4464548965584470523936),(1360,233104854622267),(1361,13208413754460270772294),(1369,94909975052706117683920943),(1371,100616052662425),(1373,9150598484838728335512),(1374,1058469621786099919),(1376,12322934004627232383050),(1379,9298240006267967611082),(1380,12987016787981905813536),(1381,10738720791),(1382,8633913996085943459883),(1385,200666509836360),(1386,100616052662407),(1389,1035941170838364191),(1392,111225787599529900205940815),(1393,76473745650166570851860680),(1394,14765670427),(1395,1139547610761756872),(1397,1139543212648267957),(1398,25390357139784014957264906),(1401,114852565094406983399596124),(1402,132506990485703),(1405,9335137999114122969294),(1407,224851671531530),(1410,130305953980587),(1411,120960373219485),(1412,132506923581645),(1414,1630361895557636173),(1417,1121528813467672783),(1418,1013430876330262673),(1422,1139543212648243401),(1423,1085497267132694729),(1425,2039922),(1429,13577366650333038387277),(1430,14765211723),(1433,534854176828936409132123234440),(1436,14765604947),(1437,1540294299177181203),(1438,132505379938449),(1441,101716906614956),(1443,1139547609687875765),(1446,1612416766616059942),(1447,96768433111086),(1449,9335137998015416770772),(1451,15906521293),(1455,15772287183),(1456,116562192883912),(1461,13893156939),(1462,921139219441970303187357958226),(1466,1121523865061097589),(1470,111064097464474),(1471,1040445877025063113),(1475,842273747042107549),(1476,932353985255563403),(1477,1135039612953682121),(1478,132505044304017),(1479,28110587807869520008265734),(1480,886441239347352598669689675874),(1481,127007486197895),(1482,1040445326933246090),(1484,13355924648406880313355),(1488,139100906021032),(1489,114363102470279),(1491,544988887400448062),(1493,1139547610023583904),(1499,1396146674501730335),(1500,1121520016837714127),(1501,123705729687702),(1503,129207180583113),(1505,10201538649),(1506,927841589400092719),(1507,1842004685268148230),(1509,13429788193594314203180),(1510,102816485294234),(1512,139100771664029),(1516,132502896590993),(1519,10671562899),(1520,1085495618804785327),(1521,1035927981598785670),(1523,109413152407687),(1524,14765605011),(1525,132502896558225),(1526,123705729720474),(1528,14564368538),(1536,9335092949373081411738),(1537,11745443879),(1538,8855148809893817745441),(1539,139102315413658),(1540,13651113095330338922551),(1546,1135011021960126620),(1547,98416425255046),(1549,129207717453969),(1551,13893189786),(1553,1666447868322136114),(1554,1612416766616289318),(1557,11437499272096421175334),(1567,100065759912075),(1568,100615985512586),(1570,1085493967926673542),(1572,11585118260682304167978),(1573,1013428677307007133),(1577,128108541304966),(1581,1121528814205796553),(1582,100617126535303),(1583,1085491219281461295),(1584,1540279456575709215),(1585,123155906691105),(1589,13577731441903123890273),(1591,13825720367),(1595,213862662881379),(1605,74962293182675219765354664),(1606,13577348635934797389872),(1607,1053944578527420462),(1608,14094123083),(1613,139103322112160),(1614,8633913992245169881247),(1616,136905037275306),(1617,1053957775351300234),(1626,1139513522210095274),(1627,127005338452103),(1628,7674638261117061898385),(1629,7651057735),(1630,91819959640199),(1631,1058470170803527855),(1632,1058448728514551943),(1635,127005405601927),(1639,132503232192687),(1641,13208413754460270772262),(1645,9298244509318174744777),(1647,1139547610761617589),(1648,1085491220020134100),(1649,1139544862318485692),(1652,120960373448861),(1654,13355929156955920621615),(1655,139104060145757),(1656,123708951314577),(1658,1035941174596657182),(1659,1117024664621293736),(1661,136354475475033),(1662,1080981022584717456),(1663,927825092632322126),(1665,12281716825),(1666,129204428857483),(1667,1085491218744606873),(1668,9298280541963685331113),(1671,6936818041062713122950),(1673,87421443252359),(1675,13208386729564038815782),(1676,15772278938),(1681,100616522424474),(1682,13208337187767436369967),(1683,11812593703),(1684,15772278985),(1685,1139513522210095258),(1689,2103172047373022330904),(1690,1035907085978165279),(1691,10738720902),(1692,846779546028318867),(1694,8892267487368991449233),(1695,76473450479738993033724076),(1697,126457730384011),(1698,1085495067438088337),(1699,1013424278857842825),(1703,6715330999843625779334),(1705,9298275989428407902297),(1710,11437526291494759424041),(1711,129205167055017),(1713,1008919572671488031),(1714,87421510426759),(1717,1819518574713471015),(1724,1837537373954220104),(1726,846779546430816403),(1728,1842038771873669164),(1730,13892796555),(1732,129207381909651),(1734,17833574498879822037737478),(1735,132506923573455),(1740,123705595469969),(1742,15101190349),(1743,130307900170445),(1744,1751930493697449994),(1749,1013430876934668495),(1751,10671595673),(1752,1121528813467697312),(1753,123709823328401),(1755,14314948153214964662301),(1756,891425031574052344718489354278),(1759,1085494517682217105),(1761,9187491980133442781341),(1762,1121520016233332893),(1763,3911169165217732329512),(1765,8195009592078595304595239553302568),(1766,222654258995218),(1767,1139543212648169648),(1768,1085491220019675281),(1769,1085491220019667089),(1771,16624648679265192862998538),(1779,9187564039927443488925),(1780,65289705903524282327285908),(1782,940872213253382008009491488797),(1783,9298001285247925452954),(1784,11812519982),(1785,401447),(1786,13208332681419029930031),(1790,13825089607),(1791,100617059377297),(1792,9664061471),(1795,129758144053387),(1800,1135020365459718191),(1801,1139514621117661341),(1803,9298244509318241558704),(1805,115462278168669),(1808,98967926169768),(1810,11437733490063571353655),(1811,11585118260681968443421),(1818,14905478146905801613352),(1824,842273747645841542),(1826,1053944579131260967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566992 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43433b82b51bdd 0x7413289c90e16 0x59c0788c3f1a32 0x10d429288290326) (w 0x11bc23684710866 0x3b605480170512 0x9a43d78b230335 0x20a4078801d04ca)) (q (w 0x1034054802501da 0x11bc00b846d0866 0x59c68c40ed8512 0x1a0c1c940ef802e) (w 0x103407783750ef2 0x11c42138433086a 0x3b4412828908de 0x11b42378525004a))) (q (q (w 0x242441340ed8512 0x26fc05480f1032e 0x712076c01701da 0x148423780ef88ba) (w 0x3ba07ac0ed0152 0x3b405480f508da 0x1f94406885a81df 0x11bc152800881eb)) (q (w 0x3b407580ef0512 0x145a076c0170152 0x19e447740ef8e56 0x5c05480eb0012) (w 0x3b6076885082b3 0x25dc4df840d01dd 0x1f9441780f1092e 0x3b40ac80a9089a)))) (q (q (q (w 0x38c1e9800881db 0x3b600b80ed0152 0x3b607686790815 0x7c20584c502dd) (w 0x3b40ba801706aa 0x1a340ba8b8881df 0x5c077844d0186 0xee445e401781da)) (q (w 0x1a5c1a48db681db 0xa6408c81170b82 0x3be0dd81bf11fa 0x328a078c0cf0ded) (w 0x6c42c04159889a 0x264394845482cf 0xe2c240814b08c2 0x52e10c803b00de))) (q (q (w 0x29820cdc42f16bd 0x367c2ca41b195ea 0x33820e7c3d1152a 0x8661bf84e5163a) (w 0x27a152c4e915c5 0x27e0e9804d04a6 0x15ca129c3571af9 0xbae2c280250dc2)) (q (w 0x47e08f87db0ea1 0x14aa189cb3d0bc9 0x140c15a431989ce 0x8846af86f286ab) (w 0xd9e25283ee8443 0x1f943e6817d1025 0xe4e1c2873882fb 0xede038806b0d2d))))) (q (q (q (q (w 0x158c2a283a10c91 0xfe62088ca28773 0x1eb2200cb0510e5 0x941204411804a) (w 0x1e9c20c85e88483 0x1a22216c0250f2a 0x941ba442f892a 0x136c1a8876c86eb)) (q (w 0x1126012844888ab 0x118638a81130441 0x11be0db87831969 0x5e443882bf0fad) (w 0x202440e8c0502f6 0x1046208862082f3 0x11ea253c0250f75 0x123223dc0250bee))) (q (q (w 0xb7e01288ad05be 0xfba262c1970db5 0x70407843ef804a 0x9417440f1804a) (w 0x966012825885d3 0xb8a0b2c02502c9 0x9417242e3804a 0xb8601282e085cb)) (q (w 0x27da173c02505cd 0x944e244e9804a 0x145e01287ee8a07 0x12ba2bfc02510f9) (w 0x942e744af804a 0x16fe01287be8b6f 0x19522e7c0251159 0x9405e45e9804a)))) (q (q (q (w 0x17de01288c8817b 0x2a2232ac0250f55 0x9454b4679804a 0x1a360128a9c8d13) (w 0x22f234bc0251175 0x9423546b7804a 0x1a46012869088d7 0x1a3a35dc0251189)) (q (w 0x94345468f804a 0x1b6e01287b28d17 0x12e2371c025174d 0x9424044b9804a) (w 0x15ce01285728903 0x10522f6c0250bd9 0x9432c4415804a 0x1bb601287a68cb3))) (q (q (w 0x19fa0eec02503b9 0x94378467f804a 0xeae01283aa8ddf 0x29a378c0250f31) (w 0x9425b40a7804a 0x14d60128534896f 0xa3a379c0250e09 0x940f4428f804a)) (q (w 0xbc601282f083d3 0x53237bc0250f9d 0x94076414d804a 0x1c16012890c81db) (w 0x176a383c02511a5 0x9411a45db804a 0xdb6012836c846b 0x83a313c0250c4d)))))) (q (q (q (q (q (w 0x940ed420f804a 0x4e012801283b7 0x52a258c0250961 0x941b3414b804a) (w 0xd9e0898638804b 0x13d2385cde71b61 0xf4c6a144f582ba 0x318c08087628e53)) (q (w 0x1cae31d87288203 0x1cee41f88bf105d 0x102c2ab8a15183d 0x155e1e980030d32) (w 0x1cfe06d893d0e29 0x20823a3c40d0179 0x1d4640b87f7082a 0x210a3b7c29b05cd))) (q (q (w 0x1ff43e5817b086a 0x223a0bdc37100c2 0x4b41e980771526 0x5ea03bcd85026e) (w 0x4b4203813d0226 0x20bc06d8557104a 0x5ee3958d8507a6 0x28021b8c7af0e51)) (q (w 0x1894410852d1846 0x12bc40d824b1336 0x1fdc40888fd0532 0x1dc0bc837102f6) (w 0x44c2ab8825105e 0x226c09b813d025a 0x1de3958d8507a6 0x205a0bcc9b50a39)))) (q (q (q (w 0x280455e88210e8a 0x1e240bc85f9089a 0x18942cc852d0b3a 0x209447e82991036) (w 0x226c02581130aae 0x203c03b8407081a 0x4b43fb83d30e56 0x361409e81371022)) (q (w 0x1e82025c7290f5e 0x1cfc566882d13de 0x28044a3844d0cd6 0x44c2ab8825000e) (w 0x1dc20583851136 0xdc439583d30096 0x1e820bccd85027a 0x1fec416883d06a2))) (q (q (w 0x5e41748825159a 0x4f409681130aae 0x1cac6c2804b00ee 0x12c2aa86248097) (w 0x12e1e987290816 0x1de0258d890011 0x16da0bcc9c91049 0xdc668b817b8eae)) (q (w 0x12144f18a27078d 0x17bc21843d381aa 0x33c1d584a70ce2 0xf845c74305860a) (w 0x1ccc338439f873e 0x10c60cb84748757 0x97a21acc5d1049 0x2d0c04442438486))))) (q (q (q (q (w 0x181c4bd408984ca 0x1714429885b10ba 0x71412fc3750f36 0xb3416889d10c76) (w 0x22417d830f0622 0x74c00280030636 0x1a418489ae859b 0x1f941948b3b069e)) (q (w 0x213c409815110ba 0x1ccc3f886af107e 0x274412f885b0ce2 0xa3447082c7057e) (w 0x18ec17c8635038a 0x8040058c1b059a 0x43447b82b904ce 0x2374001831b0112))) (q (q (w 0x4360e98265000a 0x14a455d83bb0759 0x9962728aea84bf 0x24442c88b1f14c1) (w 0x2cc42d42b98a42 0xbe4226828d03ba 0x814218830f027e 0x10fc1cc8023006e)) (q (w 0x2fac0d982670572 0x9946c786350c76 0x14001831b0112 0x4340e281d311ba) (w 0xbe4164802a806f 0xae0e9830f14ea 0x5cc08987a1107d 0xcec015825f0346)))) (q (q (q (w 0xdc1df86b109ce 0x71431a829f04ca 0x14044810d17d6 0x80400188dd0636) (w 0x1f32015c1d304ce 0x18c3ff848f123a 0x18ec429836f0902 0x20fc02b884f1026)) (q (w 0x1fc446d80050006 0x237401580eb0186 0x54407a403783a6 0x5dc21e88f50c76) (w 0x30c01b817502fa 0xac073801f01d6 0xae1e28b98803f 0xde19480410655))) (q (q (w 0x189a020ccbd0011 0x6e42e7408983d2 0x4361118e0681cf 0x1a8209fc5410be9) (w 0x9e463140c5818a 0x30ac07c82e68347 0x82438140f98532 0x1abc19587a10406)) (q (w 0x6e417342238fe2 0x35746e385f484bf 0xae619d88be84cf 0x2092163cbd91049) (w 0x31ac42842c997d6 0x9f441242cd8aba 0x41e083843a85a3 0x12ba184c3b70d3d))))))) (q (q (q (q (q (q (w 0x1932187c53512e2 0x174c0d7850f0466 0x2cac37587130ba2 0x197c2e842338c22) (w 0x192411984210dc6 0x1de43cd830305fe 0x14741ba86bb129a 0xe4c2044233892a)) (q (w 0xc6e06f8a828623 0x1bfc1a7844306f5 0x19a2186c30d0d7e 0xc3618682c10586) (w 0x113c30684910c8d 0xeb630386b48733 0x2f1a1ddc28d05cd 0x391417343bf80de))) (q (q (w 0x1aea21fc7f10df6 0x173a221c44914ee 0xb9a23ac00f0022 0x78c12c450f8532) (w 0x9dc41241e783ce 0x85610a882484ef 0x209229ac38b0301 0x1b0417345418da2)) (q (w 0x20922aac1c11bea 0x884412446188c2 0x213c24088528443 0x5ee0bd8df48aaf) (w 0x441f7839f0891 0x1ccc24486390076 0x1716342839f8ce2 0x1ccc42f839f0915)))) (q (q (q (w 0x21b21cfc6710902 0xe7e1cf886108f6 0x28222f7c1b905c9 0x289c26a84130e4e) (w 0xfbc224872f0e42 0x1a12323c4af0b6e 0x1f1a1cfc39f19ea 0x1c8451384131236)) (q (w 0xfbc22480d90e5e 0xe2c24084af0b6e 0x104e65f882481b3 0x1a6a326c6a10dad) (w 0xc0c0e386d500d2 0x1bec14c851b05ce 0x49c12941c78fe2 0x94e06d850e824f))) (q (q (w 0x105c1c58a270a11 0x4f438645099592 0x20c2287c009043e 0x21ea06cc0db01b2) (w 0x35aa32fc8610d16 0xf1457646698e26 0x2b042848a271676 0x11221e2cac90716)) (q (w 0x36432f44218842 0x125423540d9873e 0x20d4235883a8893 0x1a162ae82328cbf) (w 0x9f4189469f90ae 0x1b0648f87508627 0x1b4643f814b10d1 0x7da36acbeb0fb1))))) (q (q (q (q (w 0x7de21b827d1a7a 0x71a36bc0db105d 0x1ae43f246eb80de 0x103c26c86668dff) (w 0x1cc42388c06881f 0x13b43b488f30706 0x1c4e4a38aea8e07 0x1cf45e3840f078d)) (q (w 0x11ec1ba863900de 0xf1e694894680df 0x20bc24a80db0b89 0x11ee428885b0c76) (w 0x1c9e358892516fd 0x1394480833b0e11 0x1c2628584d309ce 0x36c31c811b0dd5))) (q (q (w 0x14f43ef863b105e 0x1ebc427885b107e 0x1c9c5f48b948dd7 0x11ec37583d10096) (w 0xa1e1c8828688f7 0x5c045c0270115 0x13bc46580771126 0x402375c3d1050e)) (q (w 0x1ca60ba815d1ba2 0x31841c68453038d 0x18ec41780db0e72 0x213c33887330fbe) (w 0x214424a883f0a7a 0x5d437581c790b6 0x11ec63186510eea 0x14921c6c7af02ba)))) (q (q (q (w 0x36c14c869514ea 0x20fc0ba863b105e 0xa7c0ae877509ce 0xe363d7838d08f6) (w 0xa2a037c0db00dd 0x103c54587190936 0x15341d386488517 0xa1422f8736881f)) (q (w 0x10a46008408850b 0x11ee094862d08b2 0x6424a840d0621 0x20bc428885b038e) (w 0x2092375c63b0a9b 0xa6442e81f70746 0x2431d882f08f6 0x4846318437132a))) (q (q (w 0x12c0ae86eb02ea 0xe3442a883f038e 0x1c7427886828747 0x8cc324885d0c0a) (w 0x4840dc85590ab6 0x20bc2a6839304a6 0x125437d879b0c76 0xe8c42b87f106ea)) (q (w 0x71c41f885b10a2 0x1ebc1c6815d0a76 0x8ce1df8638838f 0x8cc06b80d10d45) (w 0x11dc1d88c9a8467 0x1ac20d4c4e50352 0x20aa1d1c72919b6 0x14944828911025a)))))) (q (q (q (q (q (w 0x3182096c4e70a4e 0x294c22683730c8a 0x32434a43b189da 0x389c3ff8205077f) (w 0x1c2414c83b110ba 0x20bc42d883f038e 0x19c439983750f52 0x1abc257899b122e)) (q (w 0xec631d838d0fe2 0x18c3f281a10f99 0xec43d74477950e 0xefe1df882e8763) (w 0x67623b819d0ffd 0x1ba42ea806304e5 0xc0c6c086c9079e 0xd2c1a7846306e6))) (q (q (w 0xa3c2cf8af31382 0x6740d4885d03b6 0x20fc0e38299077e 0x20bc427885510b6) (w 0x1ab41ba87a90ef2 0x12bc4cd89170ce2 0xec442b863b071a 0xdbc3ff419d8f5e)) (q (w 0xefc06d86ad056e 0xa640ce81c70ce2 0x1ebc31d882f107e 0xc0c3698252833b) (w 0xd3c25784a7122e 0x76c14c828f0696 0x216c42a885d10ae 0x14f40d483a3107e)))) (q (q (q (w 0x36c0ba81c7071a 0x67631d819d105e 0x5d415b8b1502f9 0x6760ce87ae838f) (w 0x1412139c44d064d 0xa3e3bc849b0942 0x2b24545849b0a09 0x1bda193c4170d16)) (q (w 0x9721a5cb5f081a 0x20942eb858f04d2 0x217c6b183fb07fa 0x162a12ec3750ef2) (w 0x261a1b7c2070b4e 0x67c02a43a38432 0x298c2ec836480ab 0x86610c8265130e))) (q (q (w 0x134c3e68d290e0d 0x1da44c3867d03e2 0x384a0f8c5b30b96 0x45438187ff04f6) (w 0x7c41a387a10226 0x5844f384230402 0x7c60ce883f0a72 0xd96313832509d1)) (q (w 0x2c341b2823709fd 0x216c41f87e5004a 0x147450f86710d5a 0x214c257875507c6) (w 0x34ca1b2c2c1033a 0xc9411786391bae 0xf8c2c486270086 0xec616084af0eaa))))) (q (q (q (q (w 0x13fc1ed83e50d19 0xd9407b83b1046e 0x287c42d883f0582 0x12bc3aa83e30a3a) (w 0x2cb21b2c19d10a6 0x1b641dfc2eb0226 0x134c2f588250416 0x6743f288a1004a)) (q (w 0xf9642a885b107e 0x521fdc1130999 0x134c1fd873b1016 0x162441283c10822) (w 0x147450f883f19da 0xff642a86e105f6 0x20fc11883bf05b5 0x182c1498050877f))) (q (q (w 0x134c58683bf09fe 0xd941f283fd0822 0x7c4370885507c6 0x2174429885b107e) (w 0x1abc25787550b96 0x67428e8a1f0fe2 0x9942a9870286cb 0xe8c1a387a10226)) (q (w 0x5844f384230402 0x58641f819d0a72 0x18e40d780c70189 0xec40218325045e) (w 0x1d541f185890c4e 0x19f2062c2c1095e 0x3142ce80c79202 0x147450f885d068e)))) (q (q (q (w 0xe8e27283fa84cb 0x22d404982930659 0x9cc349432d8c72 0xcb41d1c1130746) (w 0x1b8442a83e304ca 0x20fc1b2885102c2 0x266c3aa885d10a6 0x67428e8a1f095e)) (q (w 0x7c40b0885084cb 0x159424a861e82c3 0x182c04a86a1035e 0x18e402885f9001a) (w 0x10c192822f0642 0x214c41f85890c4e 0x12bc4cd83750f36 0x2154370851d143e))) (q (q (w 0x2f2c24d8ad28087 0x2f41f783db074a 0x167411b8cef03e3 0x21742e583470086) (w 0x2154370851d143e 0xfec2f5873a8087 0x20941e0841109a6 0x287c41f8ced0b12)) (q (w 0xc9642a86e10a3a 0xefc08a84f10ffd 0x21ca1b2c83f05b6 0x20fc08a84df08be) (w 0x1221d2c4d310ba 0x1e8445a800d053a 0x1dcc38883a50c72 0xd940f88b0d0b62)))))))) (q (q (q (q (q (q (q (w 0x20fc02183250b3a 0x1fc435785cb10b6 0x1b84132851d143e 0x21740b08855033a) (w 0x14430289d08087 0x215442986270642 0x31c42e4049868e 0xd1c024859d018f)) (q (w 0x21740b0819d107e 0x20fa024c04310a2 0x287c257899b0746 0x300c1b841f18a3a) (w 0xcb441282010aca 0x1240f886d90f42 0x1b8442a804310a2 0x214c42d883f02c2))) (q (q (w 0x1652021c85d033a 0xe1421c404987a2 0x32342e8840d0812 0xc9c42780490b3a) (w 0x215c2ae853910a2 0x1de439e885310b6 0x10c257875506ea 0x37f20b0c585033a)) (q (w 0x10e420683850812 0x215c2ae8c8d0ba2 0xdd43bc885310b6 0x67402184af0eaa) (w 0x19dc238887283e3 0x996089869309ca 0x31e2ce850b018d 0xd1c3d082010b2d)))) (q (q (q (w 0x7c42ce8265018e 0x217441f853902c2 0x9cc1fd40c7833a 0x4543ff84f10c5a) (w 0x12bc4cd883f0226 0xbaa0b0c51d143e 0x82c52e41f196d6 0xe140a881f10402)) (q (w 0x1d542ae85470372 0x20fc42986e1095e 0x31c37081fb10aa 0x10c42b84af0eaa) (w 0x219a021c19d10b6 0x12e432784d30646 0x20ba063c1130c0e 0x1a8c119800b0072))) (q (q (w 0x1674024884f0516 0x14e408e811b018e 0x1cf4021885b107e 0x12bc4cd83750f52) (w 0x1254324411b833a 0x136426a834f0f02 0x20fc25c864f11f2 0xdd43d4879b0c0e)) (q (w 0x1a414e86a2823b 0x80442787f90516 0x4742ce85970092 0x14e408d8639001a) (w 0x216c0218853107e 0x1260ce83750e7a 0x22742f2833b1215 0x20943e6844504fa))))) (q (q (q (q (w 0x5744278c6f00c6 0x21443848d8f0cba 0x216c02186070092 0x1c92024c3750f52) (w 0x214c42b83750f36 0x216c0218607033a 0x23fc2918d328237 0x27043f282990526)) (q (w 0x16a42d5844d07ee 0x1c243ff80c70996 0x181c41f8113022a 0xdd43d4879b0ef2) (w 0x214424784af1336 0x6dc05b8008818f 0x4ac01680270876 0x684085810f0a56))) (q (q (w 0x18c41287cd009a 0xb60ae884f18de 0xb454a842716bd 0x30c07d87e50e12) (w 0x46c42880c70c72 0x17dc4bd848f05f6 0x214c29c804910ae 0x216c02186070cba)) (q (w 0x6741ba87a90f36 0x192426a8780805b 0x4742d284950a26 0x1e2c3cd873d10a6) (w 0xa4c1ba87a90c0e 0x322c2c04049907e 0x1f346ff827d17b2 0x213c6378063104a)))) (q (q (q (w 0x214432e81ff02ba 0x1d5442a88ed0092 0x1443708853095e 0x216c0218607005a) (w 0x312024c19d107e 0x215c0ed897b0b3e 0xb437088550092 0xdd428e879b143e)) (q (w 0x19740ce8853107e 0xb642d80430c0e 0x20e2021c4f90705 0x2092024c4950cbe) (w 0xc4c412404d8172 0x16ec18b887a816f 0x341441240b9892a 0x10cc5c583b2818b))) (q (q (w 0x3ee0e2882e818f 0x1a32085c1c50dad 0x43e1ba868b051e 0x171208dc71501f5) (w 0xb442d84950216 0x132c27387fe8217 0x1f3208ec113022a 0x32c3f28063057e)) (q (w 0x32e429884f0296 0x1f941e488ff0085 0x115c273808d099a 0x45408e87ff089a) (w 0x32c08d88510226 0x1ab4399810b10a2 0xb441f885b0ce2 0xfa4080402d833a)))))) (q (q (q (q (q (w 0xf84282404382ba 0xf842e8408d86ee 0x57c24040cb8b42 0x22e04580088217) (w 0xc6408ac78d098d 0x122c246848f089a 0x5d41c5815f09ce 0x46e33887330e46)) (q (w 0x16cc0fc861b1679 0x214401480388257 0x125408588528297 0x42e427885b10a2) (w 0x1aa43e0812b036d 0x674085412b89e2 0x13f4412415f805a 0x20fc12981b90382))) (q (q (w 0x52c417804b10a6 0x6861c2819d005a 0x232c26780cb10a9 0x217423284f1097a) (w 0x215c34f855d0bee 0x318422681a1171a 0x1ccc48b83850712 0x1ce439e87790f36)) (q (w 0x1dd41ba8671095e 0x12540ae8c6310a6 0x52c417885b10a2 0x32e0ce802d02be) (w 0x674427811b10a5 0x32c0ae802d0eea 0x46c27381c68237 0x57401687750196)))) (q (q (q (w 0xb2065c633005b 0x8ec3b4411b9646 0x52e21589e71a7e 0x3fe2d980ff1b9d) (w 0x57e2d98a7f13c1 0x11343418b570ced 0x6862fa85f90c0a 0xb120f8c4950b89)) (q (w 0x28c6f441f989e2 0xa1c52489c702fe 0x13bc0948391177e 0x4a605d83d102ea) (w 0x94a0bfc44d041d 0x113470d41ff8382 0x102c5f38be2841f 0x107404680bc8477))) (q (q (w 0x9964a4865e811b 0x9ce694844b16bd 0xb9a13ec4a10841 0x10dc243428f9a4e) (w 0x12bc48b828e8527 0xa6c14889b0851f 0x245c173806d0627 0xa841724317895e)) (q (w 0xec0e0806d05ce 0xdd43bc808c8543 0x1bec1508164811b 0x1a6c359416591b6) (w 0x115c265407580ea 0x239c0208a168543 0x7a44ec404182de 0x1fe03f87e683d3))))) (q (q (q (q (w 0x8e218cc9590f79 0x1e647d834f00f2 0x89a11cc0c30cb1 0x124420b8ac90716) (w 0x125434542278926 0x4dc1eb84d08643 0x125422a4137800e 0x124c23a80528647)) (q (w 0x25fc0158b0d0bf2 0x207414c868b1592 0x244c40888151032 0x287c257899b0ce2) (w 0x7a467643258a3a 0x20940dc8c9c83d3 0xd3408b8308864f 0xa642e088fd0692))) (q (q (w 0x126c0468950822f 0x1142046c27d08d6 0x1a2c31480c31506 0x1ccc24a86f70172) (w 0x1da05cc6711226 0x10b42e34077878e 0x32442b943098dda 0x12bc4cd85f9089a)) (q (w 0x200c0538800865b 0x1052053c7dd0f86 0x1f2c3fe88410832 0x136c28a4349909a) (w 0x29e37680a71aa6 0x192a1a6c5430d75 0xa643038c2b027e 0xc1624c8304827f)))) (q (q (q (w 0x20644bf89b31811 0x123c24043659022 0x14842bb8a7886e3 0xe262198b130882) (w 0x20920e4c1c91049 0x75c41241d383a6 0x9ee13d882483af 0xa0a114c24d0451)) (q (w 0x87c4124283849a 0x7360e68824843f 0x209213cc2791049 0x93438b425b84b6) (w 0xe9650788248747 0x20921d8c98b1049 0x9343c843b39422 0xf1e5f08824877f))) (q (q (w 0x20921ebcbe31049 0x186441243e59156 0xfde687882487d3 0x20921fdc8eb1049) (w 0x7cc41243fd8dea 0x72e0e5882483e7 0x209220acd391049 0x93425144179bfe)) (q (w 0x6960d28824883b 0x52a210c5671049 0xbc412414b849a 0x108e4638824805f) (w 0x2332213c24d1355 0x331c412442b849a 0x10e612686f8885b 0x2092220ca211049))))))) (q (q (q (q (q (q (w 0x15a4412444b949e 0x85e10b882488a3 0x20921d4c3a91049 0x25bc41244558e3e) (w 0x118e65b882488bf 0x2092235c6411049 0x8441243d587aa 0x61e0c388248043)) (q (w 0x1822238cccf1049 0x1fd4412424d849a 0x7b60f6882488ef 0x209223dccc11049) (w 0x1c34412426384c6 0x126e4b08824890f 0x2092197c32f1049 0x64441244a191c6))) (q (q (w 0x128e2d688248323 0x209204fc09f1049 0x434412443f887e 0x68e0d18824821b) (w 0x209200fc01f1049 0x90c41244b98a1e 0x133e3b288248487 0x2092149c2931049)) (q (w 0x1b54412428f851e 0x106020882489ab 0x209211dc23b1049 0x31dc12041f783ee) (w 0x6c62942418d86 0x38c67d401b8122 0x30c05280090902 0x2960ba816f02e2)))) (q (q (q (w 0x22d2020c04b0081 0xca20a2c149028a 0xbfc1338203069e 0x140c37d86af1336) (w 0x52614c87f1095e 0x50e42c81430b81 0x204a133c6f71075 0xb6431e44db805a)) (q (w 0x2343aa86ce89bf 0x962046c55d095e 0xc3c373820304d6 0xc3e0e0855d0fe2) (w 0x214c42d88570042 0x20fc26d84df0b0a 0x7d4087884e89d3 0x1614429885110ae))) (q (q (w 0x213a087c4e90cba 0x13e642980a5814a 0xb6425084e9021e 0x215a087c85b09b6) (w 0x161441f8853061e 0x43e42d810f09be 0x7546e7430f8336 0x125402f840d0832)) (q (w 0xc3c41f8851109e 0x128427c405f821e 0xb6426d805f0042 0x5ec427405f90b6) (w 0x52c29688530336 0x277a02fc10f00be 0x840e08549070a 0x2174550855d0eae))))) (q (q (q (q (w 0x136c41f885310ae 0x2e4427410f80be 0x43c26d82d910a2 0x215c342885c8173) (w 0x17c4298851021f 0x214205cc85b0172 0x28bc3bf417b8696 0x4fc3ff88a10337)) (q (w 0x1e6c42888530e0a 0x266c3f886fb06ea 0x20fc02f885d095e 0x75626d82d90942) (w 0xc3e0a884950c8d 0x17c42e885103aa 0x2bfa0eac17b109e 0x1bec17082e50126))) (q (q (w 0xd2e03581c10fe2 0xca403882970d45 0xd2c6c08203069e 0x1abc14581d500d6) (w 0x213c1ba87f10e7a 0x214c428885d02f6 0x292038c05f107e 0x214c16c84a10042)) (q (w 0x1b1420f8188814b 0x198c3c086c70c86 0x88c1a783510cc2 0x184c06180dd02d6) (w 0x15fc17285650c22 0x70424a81750d76 0x3c41ba87a90e7a 0x20a0b5c7f10df6)))) (q (q (q (w 0x2d7c68c8437024a 0x198c3c0864882f7 0x1f437180f309b2 0xd4436386c50312) (w 0x1e6c39e8495069e 0x80c194407d86ea 0x1ac06e82dd135e 0x1f40bd884f0902)) (q (w 0x1bc40b5830305fe 0x1fc437d86af01e2 0x214c42e80a50382 0x17c26d802d107e) (w 0x214403884950172 0xe6c3ba405f90b6 0x9d45e1407182ea 0x16744808676814b))) (q (q (w 0x294427841b0ba2 0x123c30281df0f9a 0x1974285869112f6 0x15741ba879b0ef2) (w 0x2e62628008814b 0x294450891511d2 0xb64250885310ae 0xa52052c4db00be)) (q (w 0x29410c81ef040a 0xb92052c4db00be 0x1fc437d86bb090a 0x1d542ae81c112fa) (w 0xb3c52d40f3895e 0x215c07988a104ea 0x2d4a0bdc2d910a6 0x214c43281c1184a)))))) (q (q (q (q (q (w 0x16cc0a5852d0a72 0x17c257875502f6 0x264a052c0a509b6 0x1a445e1817b832e) (w 0x7540bd88a083ab 0xb6426d805f10a6 0x1bfa0efc85703ab 0x88e102802102a2)) (q (w 0x1ae4145c4310fc9 0xa5633887331976 0xc0c17f82310425 0x4fc01b83290c9e) (w 0x213c14a82990c0e 0x2174111833b0042 0x1e6c2c2883f10a6 0x1abc37d83750f52))) (q (q (w 0x266c33887330fe2 0x136c02f81df095e 0x81412b40a5814a 0x77e2188256827f) (w 0x1fc437d82d905ca 0x88c21888a08447 0x17c16c88530382 0x2940ea885709b6)) (q (w 0x2962a186b880bf 0x1c5202fc05f10b5 0x236c0eac8130662 0x142459142238fe2) (w 0x204c2c28223109e 0x1cf442b885110a6 0x19c4399872306ea 0xb0435f429580be)))) (q (q (q (w 0x78c39d80c1045e 0x2c8c28d82530662 0x1bec41f863f05b2 0x8be06d805f0fe2) (w 0xf0422681f9098d 0x213c0a88ac10c6e 0xa5428f80db045e 0x214442b86710e46)) (q (w 0x1f92117c81310a6 0x89c34542959b5e 0x215c0108227909e 0xdd439e885310a2) (w 0x8bc2c286710e46 0x66c5418082852f 0x5d4474800901be 0xb0454287768583))) (q (q (w 0x5d416c822f0942 0x14e420e422f852e 0x17c1178b23052f 0x2b241e982e68583) (w 0x7d414c81c10d16 0x214c4288857109e 0x1bec1ba873d107e 0x2c8c33887230fe2)) (q (w 0xd2e02f822f0582 0x7041738acb18dd 0x1bec41f88530532 0x5d4117834f8fe2) (w 0x17a117c2c10696 0x8bc59142c19646 0x840ea422f80be 0x20a20eac7f111b6))))) (q (q (q (q (w 0x204c1a5c4b31202 0xb6428d837304ae 0xd4614c850b0cba 0x1c5431b844d0239) (w 0x20fc3f888db01b6 0xd2e285834a823b 0x123c22681150a41 0x95c24086371202)) (q (w 0x54408e88130696 0x197416c8853109e 0x19c4391822f0a16 0x363208ac1d500be) (w 0x3e1298715001e 0x299c0be88d502ed 0x1202038c0710966 0xd2c12b87e501fa))) (q (q (w 0x1974429884f06a2 0x1c416c81751756 0x4543f886fb107e 0x17c591822f00be) (w 0x95c16787cc81fb 0x213c0e082e700ca 0x1fc437d82d910a6 0x8bc14b883f0532)) (q (w 0x3f602f8b2301fa 0x73a08ac29906e5 0x215a0eac53901fa 0x1cf44298851044e) (w 0x754338872306ea 0x2b1c59c41d58b0a 0x225406d83c10c6e 0x1c8c42888571026)))) (q (q (q (w 0x22a4427838b0ce2 0x89e29c80fd10a6 0x1ccc36e89930fc9 0x217401081510bda) (w 0x89c07e885110ae 0xd3a113c1d502ea 0x89c0ea8175052e 0x22c40cf843c83ab)) (q (w 0x389c3ff8223109e 0x20fc14c81d51026 0x1fc435780fd10ba 0x2fb419d419f80be) (w 0x80406083290226 0x95c17381b90486 0x1bec41f829902f6 0x75429c87f10d5e))) (q (q (w 0x213a060c2d901fa 0x10f40be88b1056e 0x67c0ba877501fb 0x30602f81d50182) (w 0x5ee0ba8dc3038d 0x3712113c43b0ec5 0x8be0c98c4b1772 0x65c3e681070a51)) (q (w 0x95c03284b31052 0xbec061841d109e 0x214c0e08c2b05ce 0xb6441f8299033e) (w 0x1fc437d81d50a72 0x204a083c05f0182 0x20fc0cfc85303fe 0x7fe06087f10df6))))))))) (q (q (q (q (q (q (q (q (w 0x1b12121c55f1185 0x19406e818b0d36 0x3e437882e700d6 0x214c20e81c1109e) (w 0x1fc437d850b0a72 0x7fc41f829902ba 0xb040ea80c1020e 0x88c20e802080cb)) (q (w 0x2dd2060c2c10a72 0xfea07cc64f04c6 0x2d7c62285950bba 0x84631410787a2) (w 0x75616882928317 0x19406082970316 0x363c02f8b2305b2 0x188c67140c180ca))) (q (q (w 0xca413d8e21068e 0x279c573820111e6 0x21720c5cb090b66 0x2144427881300de) (w 0x14e43f886af0316 0x8c407c406f8532 0xca410082130b2e 0x20fa07cc585006e)) (q (w 0x194060805f00de 0x124c0f1830c80df 0x94c1b983990a1a 0x214440980db0e72) (w 0xdd43d4865101ee 0x217414c87f10df6 0x213c1c582d101fe 0x1bc429883f18c6)))) (q (q (q (w 0x304032805f0c7e 0xf040c18c5a80df 0x2c242d9890715ce 0x1dfc541834881ff) (w 0x1b743f180ff145e 0xe2c33887230e66 0x30442188451082 0x17c03784a10a72)) (q (w 0x1f3207fc2d900ca 0x2a0c0c1c1570e0e 0x1b743f28a2f0efe 0x11da0ffc85102a2) (w 0x62c0ff4213832a 0x1fc433886af0e66 0xa6416c84a10a72 0x304032805f01fe))) (q (q (w 0xc6404140ff80de 0x54436e87e50426 0x19c4399817510a2 0xb6403784a101fe) (w 0x17c59180c100ca 0xddc1bc838680df 0x37435187610ada 0x30ac17386f103d6)) (q (w 0xa640e0806b1a4a 0x20fc4298851109e 0x19c439187f10df6 0x18fc2c284af0eaa) (w 0x30403780650b96 0x1ae02f8b2300be 0xbec18082fd01f1 0x1f9412b833b0a36))))) (q (q (q (q (w 0x299c40981970326 0x1ac23c829f023a 0xb6437d83750f52 0x1abc0c5885d02a2) (w 0x14e441f82990fe2 0x1be02f80650182 0x70417381df033d 0x19403582d910a6)) (q (w 0x20fc14c87f10df6 0x1be02f8b2300de 0x1ac037817508f1 0x204a02fc05f00ca) (w 0x4cc68c40658042 0xf445c988130012 0x1ae02f838d0096 0x214442b8321109d))) (q (q (w 0x1ae035806f90b6 0x30602f838d1025 0x2e207cc0c31775 0x3e417381b90762) (w 0x1bec3f2819711d2 0x216c14c87f10a2e 0x3e606787f28173 0x1ac06080b9107d)) (q (w 0x4760948d8881ff 0x1f940a2847d0ffd 0x840fa85170dc6 0xa640ba885b10a2) (w 0x3fe07f80c1107e 0x302094c5b903dd 0x2e641f80ff0172 0x16e416785111051)))) (q (q (q (w 0x134c0fe8ce281ff 0x133c0db8aeb06c2 0x66c12b413380b2 0x1e8c37d81370a36) (w 0x217430384950c3a 0x2282099c2d90266 0x216c16c81331b5e 0xdc32680128267)) (q (w 0x30ac30f834703ca 0x229c67180dd01aa 0x181437786fb0d5e 0x1ad43a4873d0e82) (w 0x2bac24a84d30a26 0x14f402c84cf036e 0x55c1d640138532 0x2c2009c01310ba))) (q (q (w 0x166400484bf01be 0x44c1008d65026e 0xacc169832b0652 0x2bd40c340b1868e) (w 0x251c48389e71206 0x17d4324852d0ab6 0x2c467187690c0a 0x1d043578785114e)) (q (w 0x134c28987490e7a 0x133c0db8aeb092a 0x17c16c80590b66 0xc8c42e40b18532) (w 0x1ffc00988a10162 0xb6442d88510266 0x30441f80b900be 0x2c612b86948027)))))) (q (q (q (q (q (w 0x1dda06ac2d91b5e 0xa6406a80830426 0x30405c8013107e 0x6dc4808aea8027) (w 0x142c26780590cba 0x95c3ce803081ab 0x217421888a10fca 0x17c06a803185b2)) (q (w 0x2e40608013107e 0x139c583401390b6 0x4a442e89c1089a 0xa6440985170fca) (w 0x12bc4cd885b00d6 0x2e602f838d107e 0x270412584d312bd 0x65c45b885d046a))) (q (q (w 0x2e43ff85170fca 0x216c42b84af1336 0xa6402f838d1026 0x1222035c06b107e) (w 0x13c4265844d02d2 0x226436d40b9824a 0x12543ff81450dc6 0x181c0a440c190a2)) (q (w 0x30405c885d01ab 0xa642c28851092a 0x2e60ba86710e66 0x1a82060c12901fd) (w 0xb9c3a68209037e 0x120c298870905e2 0x27040a485f508a6 0x2e4060885d0c0e)))) (q (q (q (w 0x1ea437d899b0fca 0x228c3f884af0a2e 0x161441f885b0532 0xe3400988130a7a) (w 0x1342035c06b00be 0x145c14540b987a2 0x204c42d806b0183 0x20fc14c805f071a)) (q (w 0x3740df82e681bf 0x216c6ae8dca81bb 0xdc10180dd0d42 0x181467183470652) (w 0x266c2fc85f508a6 0x1fc425786fb0d5e 0x14b414c853d0b0a 0x1ac41f80130296))) (q (q (w 0x125406a406b80be 0x216c2c2885110ba 0x17c29e883f00d6 0x30fa009c0df0026) (w 0x3560b9806b832a 0x49406fc23902e5 0x17c00987ae81ff 0x4260bd81088027)) (q (w 0x4e02f86330025 0xa6402fc0db087d 0x12c009883f00ca 0x4ce1bf82a48253) (w 0x1c5202fc01300bd 0x204c42a86e102c2 0x4de00987f111b6 0x4c40b83251035))))) (q (q (q (q (w 0x13440278a5c828b 0x17c08981b9000e 0xa640a2871504a6 0x1bec46d8129107e) (w 0x78c35f40078fe2 0x1fc437d825306e6 0xdbc30788130532 0x17d428e8a1f0c0e)) (q (w 0xa64257899b0a5e 0x21740fc81a0809f 0x14bc14c80f7009e 0x2154429883f0ca2) (w 0x4c257899b000e 0x2f426981a0800f 0x266c42881f50dc2 0x840098299095e))) (q (q (w 0xae2027c007107e 0x97a02fc113024a 0x12c0b981790186 0xf0410740bd8026) (w 0x1b845388ac90bf2 0x217442b884f10aa 0x266c1ba873d10a2 0x2f428e8a1f095e)) (q (w 0x4c3f886fb00be 0x13c41f8299000e 0x2a1411e8776809f 0x5d44118a030e9e) (w 0x13c0ba8041017b 0x682003c013000e 0x12bc4cd84e50dc2 0x20fc14c80070026)))) (q (q (q (w 0x13240648366809f 0x1ffc22682b709ce 0x29c471385f90782 0x215c03288550dc2) (w 0x266c3f886af10ba 0x4c28e8a1f095e 0x13c41f8299000e 0xf3c2af85be8253)) (q (w 0x18341e182330e32 0x1b844768a710056 0x215c427881310aa 0x287c16c885310ba) (w 0x13c41f80130a3a 0x9c412141458252 0x106c33c83c30b7e 0xdbc538860f0c1a))) (q (q (w 0x215437088ed0f9a 0x214c42e8857109e 0x17c4d3851d143e 0x20fc0278129028a) (w 0x4a6003801305b2 0x4c084802d06c9 0x5160ba80130082 0x114c0f281c3135d)) (q (w 0x17e430785cf0a8a 0x23b40a8836f0056 0x217442788550dc2 0x287c3aa82d910a6) (w 0x12bc4cd82990a3a 0x13c41f81450293 0x12bc4cd80070252 0x173467640078026))))))) (q (q (q (q (q (q (w 0x215437088f10fce 0x20fc16c885310ae 0x12bc3aa87f10dce 0x1c009851d143e) (w 0x13e032806e800f 0x22da058c2750161 0x13c28b87e5032e 0x1c0ce885b1026)) (q (w 0x1c319883f0532 0x1940d480bc809f 0x5d4009819d1026 0x13e003804f0c66) (w 0x2f638e894715c5 0x32e00380cb1025 0x76c28b82950675 0x18cc027801310b6))) (q (q (w 0x20fc14c80cb000e 0x20fc02f816e809f 0x51c142405f82ea 0x1044344808507c2) (w 0x9f41ba873d092a 0x1bc42b885110b6 0x21542e088fd000e 0x13c41f82990026)) (q (w 0x4a632e80070c66 0x5540b68103017d 0x64c02a8cfd0c62 0x1ffc13784fb03de) (w 0x2c46ae884f022e 0x1fc437d82d910b6 0x17041a388fd0226 0x4a4319829910aa)))) (q (q (q (w 0x32c009804f000e 0x11743164007907e 0x10940ec4035806a 0x15638d88570f9a) (w 0x32c1ba877910a2 0x44c3f886af1566 0x23f4003885d0532 0x13c009883f10aa)) (q (w 0x2bcc10789c08163 0x213a05fc3c10226 0x40e117843d0ef6 0x2c40c980bf10b6) (w 0x82c47e859f0b1a 0x215c42a885d1566 0x1abc1ba87a90ef2 0x287c257899b0fe2))) (q (q (w 0x32c009804f0a3a 0x1e003883f0532 0x55423980b508b9 0x1f94058c4f10c5a) (w 0x45e08982990a2e 0x18b401a80a302a9 0xd1c089885b09e2 0xd1c3ff81170ffe)) (q (w 0xa6447e85c10286 0x4c027883f10aa 0x15201ac00702ea 0x214202ac3750ef2) (w 0x2fc42d80550206 0x167c55981130b1a 0x217414c820b11fa 0x20fc42b88550196))))) (q (q (q (q (w 0x1abc1ba87a90ef2 0x287c257899b0fe2 0x5d4009804f0a3a 0x2c8c003c035000e) (w 0x30c2f78c8e806b 0x2144224885a809f 0x215c003865d10a6 0x213c06185ba80ab)) (q (w 0x216c409804102e2 0xb4009885310a2 0x19c439980a382ea 0x1194244405580aa) (w 0x1e5c42c861505ba 0xe3c4d78d810076 0x1bc418182ff04d6 0x1c943f3849512fa))) (q (q (w 0x214442d81c101e6 0xdd43cd865d10a6 0x1ccc3f886fb0dce 0x1c25787550ce2) (w 0x4c42a883f00aa 0x2c8c00387af10ae 0x2b844274055800e 0x214442d80650aba)) (q (w 0x215c42a885310ba 0x4c02a83750ef2 0x2fe00387af005a 0xb342c683c1093d) (w 0x216c2ae859f0b7e 0x1b9c3bc885310ba 0x287c25787550fe2 0x215410588570a3a)))) (q (q (q (w 0x20fc009805506ea 0x15600387af017e 0x4c0b8804f02dd 0x2c8c02a404f82ea) (w 0x161c1ff4055800e 0x106c2e8815103f6 0x9d4167884f0f9a 0x204c3d788530aba)) (q (w 0x2fe42d8857005a 0x1f9445084990d21 0x1ebc42980bf0197 0x215442b82d910b6) (w 0xdd43bc8055000e 0x12bc3aa86710e46 0x280c00440bf8026 0x23a402080f39046))) (q (q (w 0x32c02a8013032e 0x204c42d885710a6 0x3ca020c2d9005a 0x204c0cb88e900ca) (w 0x1c3d780408197 0x323403c4041806a 0x82c16b87cd03b2 0x32ec07a40798b3e)) (q (w 0x33c442782bf04ae 0x167c2c683c100f2 0x154003885b10ba 0x287c3d487790b6e) (w 0x215410588570a3a 0xb6400980bf06ea 0x1e01a8041107e 0x84c6f888a11c49)))))) (q (q (q (q (q (w 0x1c41f82d905a2 0x5ca01ac02d1026 0x1060dc80c3191e 0xb9a02acc2b0a36) (w 0x1bec0b880c3064e 0x10ba03cc0130fe2 0x216c032884f0832 0x20fc451873d005a)) (q (w 0x1fc437d80350f9a 0x1a540208c2a806b 0x323c00e8d368083 0xd40ba817102de) (w 0x214401688130026 0x1064032884e803b 0xd640982130f9a 0x95c35d80a505c9))) (q (q (w 0x6401a88a10fca 0x19c437d87330146 0x1ebc42984950fe2 0x216c16c8851003a) (w 0x10200ec02d000e 0x228414c87f10df6 0x204c00e843105b2 0x4c003883f005a)) (q (w 0x341c2558974806b 0x19742e5819704c2 0x12641a686b88083 0x22843f2825705ca) (w 0x19c437d87330082 0xd43d788530fe2 0x216c00382d9003a 0x2c200ec02d1026)))) (q (q (q (w 0x10440a387ff031e 0x44c016881310b6 0xa642e0834711fa 0x4c42a801d107e) (w 0x50c05887fe806b 0x23f4089803502ea 0x20fc14c85c1068e 0xd60098855003a)) (q (w 0xa6401a85170fc9 0x1f3201ac85b107e 0x1f9c03f82691972 0x1ebc4294065881a) (w 0x134c3e081b700ca 0x1640c786f70c42 0xb4409885b107e 0x1fc437386711226))) (q (q (w 0x4c0038855003a 0x2682032c851006a 0x244047802707da 0x1fc13487cd032a) (w 0x132a013c40d0fce 0x12c49d800908b6 0x6b430a407f932a 0x1e4c3ae856b1116)) (q (w 0x2a2c1bd86cd097a 0x9c429807f109e 0x10341f084d309ae 0x1ffc24a86f70c42) (w 0x16432e85cb00ca 0xb4409885b107e 0xdd43cd86711226 0x215400e87f10dce))))) (q (q (q (q (w 0x214401a8013000e 0x10dc00d8408804f 0xedc427801b9a8a 0x1ec3e681890d86) (w 0x7043f386f104d2 0x5043d7817510a6 0x1963f886fb0dce 0x12043e382dd02fd)) (q (w 0x1f9c134801b109e 0xa3442a885b10a6 0x20c3ff81430f5e 0x9c0ba849500ca) (w 0x20fc016885b01ee 0x1fc437386710e66 0x4c0038855003a 0x214a00dc851006a))) (q (q (w 0x1fc437d802781e2 0x6c3f287af00cb 0x7442d8851006a 0x4fc07787fe8037) (w 0x1bec16c851b1856 0x9c42d40358fe2 0x1043f287f10df6 0xb4409801d0036)) (q (w 0x228401a87af000e 0x204c00e801b0082 0x4c16c883f10aa 0x20a00dc007005a) (w 0x1bec02a401d8426 0x7a2013c0130fe2 0x214c370820b0382 0x147450f875510aa)))) (q (q (q (w 0x4c02a4041895e 0x20fc013813680ab 0x20fc32e80130082 0x189c11b8328804f) (w 0xf8c3c986cb040e 0x214c37082c30c2e 0x1fc4357885500a2 0x1fe257899b0eaa)) (q (w 0x4c41f8299004e 0x2c8c00d863f0cba 0x9e00d86330036 0x1974009804100f1) (w 0xa641b9881302ea 0x9c3f886fb107e 0x197441f829900fe 0x2c8c009801b0c7e))) (q (q (w 0x6e00d86330036 0xa6442d80b300a1 0x9e009801b107e 0xdbc08a83e3001d) (w 0x1b8442e88130c1e 0x236c42a805110a6 0x287c3aa87f10df6 0x3e25782990a3a)) (q (w 0x1cec01b80990d41 0x127201bc29905b2 0x198c1f7866707b6 0x1d746dc81c3006e) (w 0x1afc0d786c70d4a 0xdbc2fc805507c6 0x214c370885d0c1e 0x172c42a885100a2)))))))) (q (q (q (q (q (q (w 0x1abc37d83750e7a 0x147450f87550fe2 0x12bc4cd82990c7e 0x6c013883f001e) (w 0x33b2013c013000e 0x1b8402085c10cc2 0x147450f885500a2 0x10641f80378532)) (q (w 0x522013c013004e 0x17c0908c6303ee 0x9c0ba800705b2 0xdc41f80130036) (w 0x3a013c013107e 0x20fc0a481450042 0x6c257899b004e 0x4c020400f8026))) (q (q (w 0x2d34452400f801e 0x10a40698407070a 0x3c08d8812804f 0x1060078b22806f) (w 0x3c010830f109d 0x15600d885d006e 0x15402fcb2310b5 0x120202ac00f10a2)) (q (w 0x8442780cf0932 0x57406587e510a6 0x17e007805f0026 0x1ffa02ac03700aa) (w 0x3c402d87e51b5e 0xdc37d83750e7a 0x6c42987f110ba 0x10442d885100aa)))) (q (q (q (w 0x1ac46a3809080f3 0x296c2228dd30332 0x1fc02080c680ff 0x214c3f3826900f2) (w 0x1fc4373800710aa 0x15441f80130036 0xe3c03a4055806e 0xec16e85bb0916)) (q (w 0x1f403d86d90b82 0x125462486f10606 0x1f9c0e0816b01e2 0x28c42d88130416) (w 0x1abc37d86e7005a 0x215433887330fe2 0x214c41f80550026 0x2c8c428801b10ba))) (q (q (w 0x1c2c016400f801e 0x1c02f87751026 0x156007805502ea 0x17e22282d10a65) (w 0x1f9c13480c700fd 0x1c41f885510a6 0x4c00d87f10dce 0x10401b8055001e)) (q (w 0x106438d87cc801f 0x840ab884f024a 0x1cf442880190c42 0x216a01bc85b06ea) (w 0x204c01b87af0062 0x1c016800f107e 0xe9c44540318036 0x1d8424a86890c92))))) (q (q (q (q (w 0x181c6ae878b0d4a 0x14f400385cb0532 0xdd43d4879b001e 0x1abc1058c490df6) (w 0x6c42e883f0fe2 0x2aca020c00f0f5e 0xd414c88a1040a 0x1c009801b05b2)) (q (w 0x10442887af107e 0x1fc4357800f10b6 0xc6018801310aa 0x13c4508daf0039) (w 0xb4409800705b2 0x1ebc14c80c0803b 0x20fc409885b003a 0x1fc437d802d001e))) (q (q (w 0x1d8a003c031000e 0xec4d7401d840a 0x2646ae80dd0f16 0x23f414c86071382) (w 0x266c37d83750f52 0x21541058c49095e 0x4c3f886af000e 0x216c00d885d107e)) (q (w 0x3c319800f0f5e 0x1a640438434800f 0x5c41e8827316be 0x20bc29c8a8107aa) (w 0x20ba007c4db000e 0x3c0e74013800e 0x23bc0bc400f8a72 0x6e2a281b9070a)))) (q (q (q (w 0x194c437889f11ca 0x114438886d10ea 0x12bc3aa8013009a 0x1c07d400f801e) (w 0x4a007c00f0063 0x3e00780358c76 0x3c01dc6350025 0x21743708a70801f)) (q (w 0x22020c85710aa 0x12c027c9bb14aa 0x1d61c0813280ab 0x1e6009863509b5) (w 0x4c007801f00a9 0x6c68b400f80f2 0x12bc2ae852f0eaa 0x207c40d8819103a))) (q (q (w 0x4c31a800f005a 0xb602680548037 0x71400780130036 0x6c2007c0350026) (w 0x10241e085890b3a 0x3a00dc4331526 0x4c0168539020e 0x18ec00981c500f2)) (q (w 0x71414b800f8026 0x10341d1402d8026 0xf041c28cf1080a 0x1b84105869703f6) (w 0x215c42a885310b6 0xdd43bc802d107e 0x214400784af0eaa 0x4a007c013008a)))))) (q (q (q (w 0x714007804d8796 0x1b840e2400f8026 0x215428e8a1f0036 0x3c01c8851005a) (w 0x4c31d804d0026 0x47c55b8776801f 0x3a00dc175029e 0x340c345400f8076)) (q (w 0x1c42b884f105e 0x1522016c851001e 0x1de43ab85d71be6 0x228c2db855d0836) (w 0x214c42d87cd02a2 0x136007883f109e 0x269c07580e91271 0xb4026807b91ee))) (q (q (w 0xec42b84db0026 0x3c03d8a5a805b 0x1f60078a5a80f7 0x2142016c0350059) (w 0x5d456a807f808a 0x1c016882f09b6 0x26ec17b83b0805b 0xbdc647408791ee)) (w 0xb447b89a7010e 0x21e003882f09b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(3,1523767),(7,1695930),(9,1523894),(10,1035928528602734689),(11,14161666199),(12,136354474885152),(13,123157584535585),(14,8892344040315849670689),(15,1058469619772219438),(16,13892837422),(18,544988887400054809),(19,886441239347352600868712931366),(20,1008920128266493985),(21,13355924648407215857675),(22,1117024664420090042),(23,8892037792791872495662),(24,1523826),(26,1892538),(27,9298276029013174894624),(28,1117019163707097185),(29,2039994),(32,109417084915129658790273098),(33,8892344067253883641887),(34,9150666050926625734753),(35,1139547611097399374),(36,41210936217144697232324686803599015968),(37,1695883),(38,1117019163908505713),(39,100615985381510),(40,1053968764427460658),(41,4243124977508542398470),(42,113811735699590),(43,113811735593098),(44,139104395567159),(45,12987070844371908952093),(47,1085491215993020462),(50,1035894438440067097),(53,6715340009791592472715),(55,1117024664017289248),(56,1139547610023182369),(58,1139547611030438101),(59,139103993192582),(60,1523870),(61,1013412183021969455),(62,12483428399),(63,9150666050929377599622),(64,132505043869767),(65,123155772473377),(66,12987588814957059964960),(67,9150666050926827151406),(68,307043890308155370335036063782),(69,527426233476203905599208038538),(70,2515318406800869495211766445293600),(78,9335174030109896728734),(79,8670987630975894478894),(80,544750443698991235197847158899),(83,58491143595842385560922584426161643552),(85,1053968764359983142),(86,100615985512583),(88,76471494787059272469651571),(91,1085497266796634158),(92,1058459722221502579),(93,129206509035667),(94,76473745650166569979412595),(98,129204428562478),(99,76171477306278366437712079),(100,83566574952471),(106,6715340009791793799307),(108,326709292092749578782299840785132304990239),(111,716157009657528352),(115,752164366870962246),(118,69520835506133846121111594),(124,1116976278525108247),(126,9187491946595049775137),(127,716158658924970016),(128,1085454381278830623),(130,1135043460572610649),(132,1121520016166207521),(133,9150621011633359822879),(134,129758143799342),(135,76171181617869204861935649),(136,136354475941920),(142,581901642195285151054128373793),(144,123155906789409),(147,102816485187731),(149,9335137998010382950514),(150,8634089649672664883315),(165,9335137998015013797935),(166,4612231017211802509372),(168,15436726343),(169,129208120107143),(171,138548934877277),(172,1053955572838252627),(173,71031291804385585078034547),(175,626470506330021851825136074896),(178,8782565639842110285384908540207126),(179,623996742093032377855052742828),(187,86871888822305),(190,86871620321313),(192,1035951069798907993),(193,9298086840444423774240),(194,15235211379),(200,614088081851533394453029871662),(209,8264938575075259826209),(210,1085468126920122414),(213,1035927980457377815),(222,13208413748962376736809),(226,1499250),(227,8302025738897377697825),(228,100616656707630),(229,96768365748270),(230,127004935774254),(231,1135039063265132751),(233,100616522227758),(234,1085481321864765486),(235,127004801294382),(237,9298276037814301646908),(238,63779392602162),(243,1360118426701742121),(246,9298240006267967332398),(248,544988883373514774),(249,15637749806),(250,131955220553809),(252,139103053266977),(253,13208949747138566045766),(258,132506251927705),(264,17531121683048928624328710),(265,1085454931639541806),(266,102815948431406),(267,132502762119214),(268,626472622171607642007162798236),(271,102815813951534),(272,129205166882862),(274,16980074653),(275,8301989711199870353441),(276,1053936882281431087),(279,1121520016166215837),(282,4612231017210392829981),(285,8486434630092149047342),(287,1139534413333717165),(288,10662731543242737508390),(290,5903665253400881897533),(292,103371644007166290231492690),(294,626472622171607629907098492975),(299,12215058455),(300,1360113478899417126),(301,97318256042030),(302,492766089863988281340797067516580282818591),(305,1085497817961938990),(306,41210733378193380244164358285149257760),(307,9150404769023802130464),(315,132503030833198),(316,97318121644078),(317,132503030800430),(321,797231703320035375),(323,1040445326933696657),(324,123709286916303),(327,792663774342791190),(336,120960574505074),(340,102816485367922),(342,102816619585650),(343,950359589014364275),(344,842271545871089778),(346,819754100241612915),(347,123708950945945),(351,15100747921),(354,1139532212364083233),(355,132502560841774),(356,132502292406318),(357,8523238029752802369582),(360,132503030603822),(362,616564265563687257995042103411),(363,131951059410991),(365,1414190210337841178),(367,846785747436581176239911788595),(368,1396146674501828646),(369,1396146674501828630),(370,1396146674501730326),(371,1396146124410372118),(372,30238717501466),(373,1035891143395065898),(374,69520835082761398435569738),(375,1053955575052951699),(378,940943844543340039500693594210),(386,66528171450393),(388,623989487246491281265695399968),(389,1035947225267167366),(392,936862527852568607),(393,284758549830683712087677796358),(394,9334894774494520754291),(395,2332742040212813377453618920415254),(397,87421443268753),(398,129208052998278),(406,5682115147490138669098),(407,132503701921838),(408,15772278811),(413,138550948626493),(425,1121499673859096746),(426,9335043393282626437235),(433,1121528814004609245),(437,842258351462817825),(438,563012083009683516),(440,119303924473878),(442,413),(446,9187428918740993122419),(452,9298280541963685732559),(457,109407312994335),(458,8560329705973458714759),(462,9335169526510873321587),(463,69521499697014589987487766),(466,12684992558),(468,9335137998015013806126),(469,343),(473,11409891374),(476,113652235457531251960594505),(477,1396214294466838550),(479,1053958323831988271),(482,3925396716716939097658544245679491916912394271),(483,1085495618804785198),(485,13893034119),(491,1035927981262946350),(494,123707608793245),(495,806231754809696390),(497,1612345298024603689),(498,6899902023371278147630),(500,9335169526511208603694),(503,53332488683552),(504,1053969871657287846),(505,15100797085),(506,132505983983792),(507,6936818029517639565358),(508,8634004055440818782323),(510,127005875322926),(512,626472621396740794924316057715),(519,281379258510763385941133587263205122780148179197894710),(521,1058470170803527726),(522,846779545893888046),(523,100616656527406),(528,6936818045460759494702),(529,6936818037214422122542),(531,8633918497493259206703),(532,132505379938511),(533,70729060223369592003510319),(534,127005405274158),(536,132506251944089),(538,100617126207534),(540,8634112168221362970671),(544,8486322025806873804846),(545,72844274430684240670031904),(549,96767426256942),(552,1058448728715903022),(554,132506654679086),(555,14295916658),(557,14161174642),(559,132502493650990),(560,86446866914363999456067615),(561,127005002620974),(565,72844680538322124657705006),(567,9334894775044209459368),(568,132503232192558),(570,63229100089351),(572,136905372737696),(573,1058448726903808046),(575,100066162573335),(576,56630755057686),(579,102815746965550),(580,188022394601494),(581,188022394503190),(582,188021991850006),(589,842267148361449518),(593,6899902026120057217070),(595,30790016974870),(596,1053955572838326386),(598,136903761952921),(599,420),(600,4612212999513684181024),(602,8634004055440818856074),(603,936862529195171882),(604,102814136188974),(605,909830491372511347),(608,842273747042099354),(616,111061010366579),(618,74962293074583327592529951),(621,16644522142),(630,1139547061341495411),(631,14832697501),(633,139101778436253),(634,121505698816031),(635,626472622134709627167687671923),(640,871585959134056323021737304096),(641,563016481593032760),(643,3246942239185514520602),(644,479174403896110729694757221858359199924255),(654,416),(666,8486511163791781781575),(668,15436898419),(669,15705333875),(671,8338874180054748971122),(672,102815948292142),(677,130307833176253),(679,128108608487631),(682,7261870236191087621675607182925846),(683,126457662341142),(695,134704470073458),(696,9298244509318174605513),(697,58830449360938),(701,8892344070006086434985),(704,623996742093032377854448730280),(727,1080994218401956011),(730,132506923409578),(731,424),(734,9335137989766931775669),(737,72544293987523164351414387),(738,436897544514297878),(739,1008919576429928526),(740,129205167022126),(743,517972787932479526),(745,1657386792527921200),(746,1657386792527724592),(749,4612203994514123972650),(752,139104664068210),(755,13893181515),(756,63779392733266),(765,16443400306),(766,9335174030111171772494),(767,134704335839346),(768,14161436786),(769,123705729695897),(784,1585333595798208544),(786,129207784562827),(787,517973337956999210),(789,626472622134709627167352127603),(790,139102315061402),(791,65289410557456870878118033),(795,5503500310),(796,17594266632214),(798,136354878374003),(804,1693419988130267224),(807,1711436585663037500),(808,123155906756641),(809,8634112177563386011744),(810,563016481593065532),(811,1657439569421631536),(812,693607674834845718),(818,103366643761299),(820,35364179619045444489150503),(821,134704335569011),(822,108203325485551235583762511),(824,428),(825,14160543766),(829,70730646877534465519370282),(831,7600878292667501633562),(835,1099002567986659442),(837,508960090113040416),(839,563003285641101341),(841,139103322128538),(843,517972787932512298),(846,1139543211708489904),(849,224851335921670),(851,3099395317538511470598),(853,128650578813027),(855,3547451),(856,15101305032),(859,26391433527334),(862,2744607),(864,5111761499046524597998770563842078),(872,614087780320775510525441466390),(879,9150598484839198097560),(880,128658296430691),(882,3481903),(883,3547439),(889,4612194978516896579613),(891,66526963695648),(893,3547447),(894,1062978719843835950),(896,102816753819818),(897,76473708761182569862742131),(900,14020538927443935699059),(903,132506252378321),(905,1139543212648104117),(906,1288059732145463322),(910,139102114127987),(912,3481935),(915,1040455223813464266),(918,102816619421831),(919,3449175),(921,3514711),(929,136901614207129),(931,114905475416096),(933,1139540461721395355),(936,76170591488721168286089246),(937,139100771729565),(938,3449191),(939,3481959),(940,6936818046562150465651),(945,86871888756769),(947,1085496717980688557),(949,1139543212715114672),(950,309521584070576447957808676896),(951,11437499269896189689875),(952,123705662603297),(954,10604478497),(955,123155772538913),(958,1135037413930401981),(959,87421711753366),(960,36573880323514957748928556),(961,842273747646120104),(963,12618036862264231256095),(975,102816753819802),(978,13960339661),(983,1892466),(984,9298244509318241714380),(986,9298244509318174343337),(987,3579064711052024610838),(988,8634112154473641828406),(994,9298240005716868702286),(995,1540287703315791951),(1005,824246153520488583),(1007,13824811039),(1012,129207180583116),(1013,13356005721448724906026),(1014,1053965468308422745),(1016,432),(1045,1053957225595887754),(1068,481917599077490714),(1081,9335169523761758765171),(1083,9298240005718076661856),(1092,8634004052691502841971),(1094,8634067134976150306931),(1097,120960507789427),(1099,9335169523761758806131),(1103,9150621011627119288416),(1104,136351656902713),(1105,3383355),(1113,13825720464),(1115,9335169517710417797235),(1116,123708951339123),(1120,76473708761163329214783603),(1127,842273747041992818),(1128,1103481976277581939),(1133,3547423),(1135,6899902032168378056819),(1138,108203325485551235583762470),(1140,87971601784967),(1144,108207494967663784778072111),(1152,14832074848),(1155,1139543212648317130),(1159,1139513522008596634),(1161,3514721),(1162,9150598470542459920441),(1163,3449143),(1164,10537361542),(1166,123709554925713),(1170,123709890896079),(1175,139102114128026),(1181,10671579270),(1183,11812552750),(1185,9150404784419448447030),(1188,1117015865104736310),(1198,12550660246),(1215,8633787858466026315806),(1226,127007553347719),(1227,596758434119240261596547211430),(1229,3449203),(1235,123705729695889),(1236,12550668447),(1238,1103503417425625244),(1239,1918659564040838266886),(1240,32340684347767820887670790),(1241,9298275992726473170974),(1245,100615985488010),(1247,114363102060679),(1251,129206576603334),(1253,120960373448863),(1256,139104597319868),(1257,819734300642893855),(1258,10671570967),(1260,13208332681418425950255),(1268,120960373448851),(1269,111063292403859),(1276,120959836577949),(1277,2040035),(1283,3481963),(1295,3416427),(1300,132505044328583),(1302,1121528812259319953),(1304,13355960682153647882282),(1306,1085497268072161425),(1309,8264857502583775559738),(1312,130304208887976),(1314,1085491220020134095),(1315,1139543211977146575),(1316,129206710821018),(1321,1053963273178300620),(1325,13825605679),(1326,11409866798),(1331,136904298930380),(1332,1892472),(1336,13356005721448725102666),(1341,134702725243050),(1345,87421443293329),(1346,10738720925),(1349,12987052816778052313120),(1357,10671570977),(1361,13208413754460270772294),(1376,12322934004627232383050),(1380,12987016787981905813536),(1386,100616052662407),(1389,1035941170838364191),(1394,14765670427),(1401,114852565094406983399596124),(1402,132506990485703),(1405,9335137999114122969294),(1410,130305953980587),(1412,132506923581645),(1414,1630361895557636173),(1417,1121528813467672783),(1425,2039922),(1433,534854176828936409132123234440),(1437,1540294299177181203),(1443,1139547609687875765),(1447,96768433111086),(1456,116562192883912),(1462,921139219441970303187357958226),(1470,111064097464474),(1475,842273747042107549),(1478,132505044304017),(1480,886441239347352598669689675874),(1488,139100906021032),(1489,114363102470279),(1499,1396146674501730335),(1506,927841589400092719),(1510,102816485294234),(1512,139100771664029),(1519,10671562899),(1524,14765605011),(1528,14564368538),(1546,1135011021960126620),(1547,98416425255046),(1551,13893189786),(1568,100615985512586),(1573,1013428677307007133),(1577,128108541304966),(1583,1085491219281461295),(1584,1540279456575709215),(1585,123155906691105),(1591,13825720367),(1606,13577348635934797389872),(1616,136905037275306),(1617,1053957775351300234),(1641,13208413754460270772262),(1645,9298244509318174744777),(1647,1139547610761617589),(1648,1085491220020134100),(1652,120960373448861),(1658,1035941174596657182),(1659,1117024664621293736),(1661,136354475475033),(1663,927825092632322126),(1668,9298280541963685331113),(1673,87421443252359),(1676,15772278938),(1681,100616522424474),(1685,1139513522210095258),(1690,1035907085978165279),(1691,10738720902),(1703,6715330999843625779334),(1714,87421510426759),(1724,1837537373954220104),(1732,129207381909651),(1740,123705595469969),(1742,15101190349),(1744,1751930493697449994),(1749,1013430876934668495),(1753,123709823328401),(1756,891425031574052344718489354278),(1759,1085494517682217105),(1766,222654258995218),(1782,940872213253382008009491488797),(1783,9298001285247925452954),(1784,11812519982),(1792,9664061471),(1800,1135020365459718191),(1803,9298244509318241558704),(1808,98967926169768),(1818,14905478146905801613352),(1824,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566992 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4003807b105d 0x18ec026808709b6 0x18d442b8007105e 0x110a016c007105e) (w 0x20ec45087e1094a 0x13601680071066 0x1340e980c5009d 0xb4403c8df10426)) (q (w 0x112c691404f805a 0xb46f883e90456 0x26ec10b858080f7 0x74c20b893b02e6) (w 0xb1c168807b1be2 0x1340278079005a 0xb403c821305a2 0x6dc3a58172809b))) (q (q (w 0x4340af89bb04f6 0x3c1f485b3120e 0x2142027c02d00f2 0x3c1ba873d0a02) (w 0x4c03dc0e50efe 0x214407f8308810f 0x13c043800f19f6 0x1e402680130a72)) (q (w 0x74c1158a5c809b 0xe4428404f8006 0xb41f4804f010f 0x1e401b804d0026) (w 0x1360728a82806f 0x1f6c24a815707dd 0x14e4016814b002a 0x214403d804f90b6)))) (q (q (q (w 0x4c29c802d0296 0x5203dc079006e 0x29c092885b015a 0x244c428804f00f6) (w 0x14e4016814b0ce2 0x1e401b8013001e 0x135c14e86a6809f 0x2a2c012802b161a)) (q (w 0x1b843ff885510b2 0x244c41f884f0fca 0x3c2db8a070ce2 0x3ac3ed81730226) (w 0x13442d80150016 0x13c009885100fa 0x2e01a8079006e 0x294a009c3f300f1))) (q (q (w 0xb4007821909da 0x14c08c82da804b 0x137418385630f02 0x8d428186490c9e) (w 0x9442e833b0c0e 0x1f1c066844d089e 0xd442984990902 0x10c43f2800f109e)) (q (w 0x1abc3cd8079005a 0x1ffc33887330fe2 0x228c3d487090026 0x2c007c85b107e) (w 0x5400788508017 0x20bc56a885b006a 0x2c0ba8079000e 0x1a3c43540078076))))) (q (q (q (q (w 0xc2005c85f1002 0x3e18f8007800e 0x9a442b8c8d10b5 0x1bf42ce85c9127e) (w 0x1de442980070a72 0x130c1aa401386ea 0x6e40468852802b 0x216c428812114ba)) (q (w 0x161432e8bd110ae 0x214a012c0070b92 0x216c52e81b919a6 0x940f6852d10ae) (w 0x4c2e485b70eae 0xf4411d4013800e 0x14e40e280070b92 0x9600383d10826))) (q (q (w 0x214c23086bd1581 0x20bc42b881310a2 0x237a015c007109e 0x27a200ac007002a) (w 0x5433280af0cea 0x4840154015800e 0x7b42cd8bd10782 0x1c01285c90a72)) (q (w 0xb611080068057 0x18d40158b230025 0x44420140138026 0xbac0fd83c1070a) (w 0x1d5c42a885b0dc2 0x176c448402b8b6e 0x176c429403190fe 0x21dc313403590ba)))) (q (q (q (w 0x1bcc402403790da 0x1e3a01dc5db10c2 0x113431c8b6d1b42 0xf0426684c70226) (w 0x14bc26984670ae6 0x22043458ac900d2 0xdd439e883d10d6 0xec026c4af1336)) (q (w 0xf941578ca28077 0x13e0038bcd068a 0xcfc13c828d051d 0x132c59989ad034e) (w 0x1d0c1be80330cb6 0x44c2e2848f0fda 0x20dc40d871501b6 0x15f409087f111b6))) (q (q (w 0xce0038215036e 0x1a5a034c5e705d5 0x1a401940798bce 0x89405e80750402) (w 0x4c38e85c319be 0x21ba019c0070c7a 0x2f4019886d00f2 0xce100863d0026)) (q (w 0x2064034c5db1041 0xdc4374079903a 0x215c01a8854806f 0xce10080130066) (w 0x1a01ac2a3000d 0xaa4003407b854e 0x2361ac800680fb 0x1a047c357000d)))))) (q (q (q (q (q (w 0x17240034091843a 0x29615880068147 0x1a053c13d000d 0x4bc00340b38276) (w 0x2fe09c8006817b 0x1a060c135000d 0xcd400340c58672 0x33609180068197)) (q (w 0x1a067c131000d 0xd0400340d3867a 0x3961a1800681bb 0x1a074c33f000d) (w 0xd1400340eb86be 0x3c6156800681df 0x1a079c215000d 0xaac00340f5843e))) (q (q (w 0x3fe199800681f7 0x1a081c21b000d 0xd6c003410786ba 0x44619b8006821b) (w 0x1a08ac79f000d 0xefc003411794f6 0x46e5a380068233 0x1a08fc95d000d)) (q (w 0x3c108412387ca 0x4a60078a3a824b 0x1a097c541000d 0x33a4003413199be) (w 0x4d65e880068267 0x1a09bc701000d 0x1e0c003413987ee 0x4f64f580068277)))) (q (q (q (w 0x1a09fcd2b000d 0x2e840034143882a 0x51e2108006828b 0x1a0a4c36b000d) (w 0x37bc003414b8846 0x5562138006829f 0x1a0aec42b000d 0x233c003415f93f2)) (q (w 0x5a63ac800682c3 0x1a0b5c451000d 0xbbc00341719396 0x5ee5c3800682f3) (w 0x1a0bfc9a9000d 0xea400341878dfa 0x62e26080068313 0x1a0adc15b000d))) (q (q (w 0x170c003419386a6 0x6663a98006832f 0x1a0cdc72d000d 0x237c003419d88d6) (w 0x6863b38006833f 0x1a0d3c53f000d 0x8fc00341a9862a 0x6be1ee8006835b)) (q (w 0x1a000c00f0001 0x11ec00341b183da 0x70e17a8006837f 0x1a0ecc487000d) (w 0x12ec00341df979a 0x79624d800683c7 0x1a050c0a1000d 0x64400341e9865e))))) (q (q (q (q (w 0x7b625180068323 0x1a0f7c2cb000d 0x3904003409f813e 0x49e093800683ef) (w 0x1a0fdc4f3000d 0x243c00341fd88de 0x1e25c800683ff 0x21e2007c00f02c9)) (q (w 0x220c40d88630a12 0x1c841ba873d10de 0x4c33887330b6e 0x2b2442741658066) (w 0x15cc1e0889309a6 0x8041ba873d0a5e 0x4c03a816510a6 0x1232101c0330c7a))) (q (q (w 0x36c1c5811302b2 0x205c436885f0e2a 0x236c42b82031066 0x4c33887330fe2) (w 0x57a0acc03301ea 0x163456483c109a6 0xec026859f0cf6 0x16dc50383750e7a)) (q (w 0xdc03c88570077 0x18fc009816502b2 0xce01982010c7a 0x176c1e081fb10b9) (w 0x215409088530d2e 0x4c100803310ae 0xde1d981b68067 0x6a438e81970262)))) (q (q (q (w 0x12441e28830809b 0x36438a81ab0926 0x1fc446d83750e7a 0x19c439985b70e42) (w 0x7d42ea40798c72 0xdd43bc85a3045a 0x2543dc85f881b3 0x492049c0d10126)) (q (w 0x1e204ac03d01b2 0x484026804f0226 0x1c544194079826a 0x20e206cc7f111b6) (w 0x236c06c80790e2a 0x13402781130fe2 0x13640981350242 0x77c06e810d006d))) (q (q (w 0x44c0ec4079817a 0x236c417810d8e2a 0x8ea092c0330fe2 0x206c2978a710782) (w 0x49440e88191042 0xcc02685b7140e 0x218a092c0130c7a 0x4c644388070de6)) (q (w 0x36409880950075 0x3405e804d0c7e 0x13c08986390126 0x205a01dc4af1336) (w 0x2f442b803b0d82 0xcc0268125009e 0x70a01dc0130c7a 0x214c42e80bd0a5e))))))) (q (q (q (q (q (q (w 0xec42b88550242 0x281c31e8033009a 0x4c1ba85b70f52 0x16bc2ff86808067) (w 0x664278892f0c5a 0x216a01dc0bd01d6 0x197413280db03e2 0xcc409885110ae)) (q (w 0x29422d81a6809b 0x16c3fd409583ca 0x224202dc83b107a 0x20da06cc8850fd6) (w 0x7c406d883d0fd6 0x3662db8a0701b2 0x99c428412590a2 0x101c089840d0e2a))) (q (q (w 0x215c09283c1183e 0x4c3f888db1026 0xcc591804d0402 0x21440f886d0809b) (w 0x496417881301b6 0x4920acc2790395 0xcc5918033009a 0x21440868048809b)) (q (w 0x1fc446d885b1026 0x134019865d1646 0x16e03c805a8093 0x16e02d810d1025) (w 0x16c419810d102d 0xdd43f8873d11b6 0xcc5918049009a 0x2e345800a8093)))) (q (q (q (w 0xee3ba803b0269 0x20bc42d810f10a5 0x4c02480330076 0x42c409403b90a2) (w 0xcc59180490076 0x80401581c48067 0xee07a88888057 0xbe2024c045000a)) (q (w 0x18e4409404d89ee 0x314088804d0186 0x74c07980490226 0x37b4018404d808a) (w 0x1ffc0058131020a 0x1ea40268049017a 0x714100885706ea 0x21bc336886c8017))) (q (q (w 0x217c0e285b70eae 0x4c015800b10ea 0x3ba005c03310ae 0xf2c0fb80090166) (w 0x74c52e402b8096 0x6e412e4031808a 0x227c32988e51546 0x205c43a886d10de)) (q (w 0x16dc3ab8a070062 0x2c01581c510ae 0xcc31a80130066 0xd1c0a681c48017) (w 0x215c0cc80e910ba 0xc642d8121017a 0xcb442782010055 0xa34078852f0cda))))) (q (q (q (q (w 0x215442b885b0062 0x16dc3ab8121017a 0x4c019800b10a6 0x21a2005c0330c6a) (w 0x125440f887f0f0e 0x1332009c2491292 0x6dc1ec827b0d3a 0x3d4051808d09da)) (q (w 0xce16881828063 0x1ee441e89430be5 0x19c43998012808b 0x167405b87cc8093) (w 0x204c427858b00c6 0x28c10086e110aa 0x2d82026c8c106fe 0x12402dc4291452))) (q (q (w 0x116c22b88510012 0x3d400581a7089a 0x12605185370c7a 0x6dc22b856f0d0d) (w 0x2bea031c45f00b6 0x6dc13d876b0cde 0x5642c040798bc2 0x1a1c03c850105a2)) (q (w 0x2f40888013089a 0x19c439983750e7a 0x124059800900c6 0x7a429b863d01ea) (w 0x205a009c0a30016 0x236c00988330e2a 0x4e02481130fe2 0x1f40a584710395)))) (q (q (q (w 0x31407f863d014a 0x4e00580f50026 0x204a019c03310a1 0x12646d882f0e2a) (w 0x1f4031c471127d 0x7a40ef803680f3 0x29604681b680fb 0x2de08980490fe1)) (q (w 0x4c31e807901de 0xb1c63140138016 0x19ca03cc00b0146 0x7544278ca30716) (w 0x2f4017881301b6 0x19440908c6310a6 0x2c009882f00f2 0x11fc0a8848a8027))) (q (q (w 0x1cd432d848f095a 0xda40248117026e 0x11fc1cf40498146 0x234432d848f095a) (w 0x2cc024816901a6 0x98c0168113017a 0x16d465080790312 0x27ec0f480a3004a)) (q (w 0x126009800b1646 0x2fc402d84290615 0xbac42a405b813a 0x1e61008c1f0782) (w 0x4c591804900fa 0x75463180b70016 0xfac446409d8016 0x15e434e85e317d2)))))) (q (q (q (q (q (w 0x2c8c09f81b704f6 0x342422040c581d2 0x2bc22c80c5000a 0x2c8c09188891946) (w 0x49c01940f183d2 0x314078827b1c42 0x328c44480af08b2 0x2c8c0f4812300fa)) (q (w 0x12404e80130016 0xe2c07382c880fb 0x1c540d588371062 0x1fc446d867f0c72) (w 0x2c8c03e81131026 0x12404e80130016 0x2f416880f080fb 0x27403e812118c6))) (q (q (w 0x4e00580130092 0x5840ce8539013d 0xbe2024c0a302d6 0x4dc00481bf03a6) (w 0x4ec069814506d2 0x29c059893f04ee 0x28c0d2817b0092 0xac03c81c48093)) (q (w 0xae00580130092 0xc41ec813d1111 0x2d3a03cc4ed01ea 0xfa403c807d8316) (w 0x79204ec0490c6a 0x72417c409f886a 0x5e4062c58102ce 0x3cc07a888901f6)))) (q (q (q (w 0x76404e86350092 0xc4047803281cf 0x4ec07780e91c42 0x714073827704f6) (w 0x181c2f440e78c6a 0x328c04e844d10ba 0x214c01782d10a5e 0x2154328812118c6)) (q (w 0xac0e280e710b6 0x4c00580490c6a 0x2cc04f893e8057 0x3882017c0130056) (w 0x16dc5038111009a 0xac05380b300ae 0x2c31a802f04f6 0x9ec13b81fd0026))) (q (q (w 0x1260058013005e 0xca026c34701a5 0x2f4090802f0092 0xac05380b300ae) (w 0x4c0e280130016 0x20d42ed883c8017 0xae3e2867a8027 0x216a017c08d006d)) (q (w 0x2154429884f0cda 0x14bc5c8403390ae 0x6dc0838142806f 0x86010800a8093) (w 0x2fc67d8d65000d 0x15e061811e800f 0x2fc254800701bd 0x2c05f802d0042))))) (q (q (q (q (w 0x2fc54d88510c7a 0x52409440078016 0x2a143bb816f11d2 0x1fa04fc175013b) (w 0x66c05f805501ce 0x1c00d80070016 0x28c40c040078016 0x16dc32c8a070fda)) (q (w 0x305c1008bdf034e 0x14dc02583d70012 0x307c1e080c3004a 0x2c05f8173002e) (w 0x6c3a389be8037 0x5cc00b84cb09a6 0xb200dc00b017e 0x1fe0058055817e))) (q (q (w 0x13c0f684b503c9 0x6c03f800b017e 0x33fa06fc0071646 0x39e31b86590a6a) (w 0x328c08f844d0186 0x1fc06f80031aca 0x6e00580bf0036 0xcb4651844d05bd)) (q (w 0x13c32981ed0402 0xe2c4378833017e 0x19c4399886d10be 0x8403f80071646) (w 0x2a00dc01b0016 0x18d400d817502fe 0x10042664007800e 0x2e8c1c1400b89ca)))) (q (q (q (w 0x1384150401b8512 0x2546ce801a8043 0x12c01281d90a6e 0x25200dc0070042) (w 0x14dc0ec807f81ea 0x92204ac63d005a 0x1484338848f0e66 0x139426683d907ce)) (q (w 0x148206fcca3089a 0x2402082c4cd1056 0x134c42a885706da 0x42e0a8848c820f) (w 0x96c1de80230186 0x160438787b115ea 0x53c0d981070a96 0x41427384e30d62))) (q (q (w 0x19c43998249091e 0x8428580e9068e 0xc06f8ca3089a 0x3cc003801b005a) (w 0x328c300863d012a 0x6c01680950006 0x18aa010c1d90c7a 0x1a440d402381fe)) (q (w 0xd1c0ed40699032 0x37e01680e9012b 0x4e41b80131071 0x34a034c0691039) (w 0x2dc010402f805e 0xadc28c86de8043 0x41e0ba81c71896 0x1c010810d8eea)))))))) (q (q (q (q (q (q (q (w 0x4b41138528822f 0x740be411f82ea 0x155a00ec17500be 0x149202fc91d091e) (w 0x213c27a885306e2 0x20bc0ba80db00be 0x8408b88130eea 0x540d84021800e)) (q (w 0x28c0b5859b030e 0x1d42728daa802b 0x307c1e0804080bf 0x546ce8a6700be) (w 0x147450f80070a72 0x1e1c69a40418042 0x41427280130056 0x19c439984b3057e))) (q (q (w 0x8040918ca3089a 0x1c29c8015009e 0x17e24782488057 0x4c01580c90215) (w 0x414027820109ca 0x1ccc651844d00be 0x14e400a81230ce2 0x1a400380210082)) (q (w 0x80402f810509ca 0x104651804f089a 0x1c00a86710e66 0xe22009c1230a72) (w 0x1c010802500b6 0x33841b182d4802b 0x1ccc02f80e9022a 0x113422c80af036e)))) (q (q (q (w 0x328c444827b0ce2 0x11e400a802d01e2 0x84091801303d2 0x291a009c0b7000e) (w 0x2c8a00ac3891626 0x47a009c0210026 0x24940fc84e10362 0x5d423c85290a4a)) (q (w 0x942598176804b 0x4c29c8175035e 0x8459180070042 0x11340a886368027) (w 0x15c171828d034e 0x1fc437d816f122a 0x14dc00d8007105e 0x4c05f863d005a))) (q (q (w 0x8602a80128037 0x4e41b4811505a9 0x1ac420489bf075e 0x4bc0b88693124a) (w 0x5bc0b98b23002e 0x6c0098007045e 0x2c8c09183f8804b 0x4c01080250036)) (q (w 0x22009c013017e 0x1c00f80b3014e 0x21ca00dc02d0026 0x7e272869308b2) (w 0x16bc0a3834703b6 0x3bc0f280071b3a 0x7141e5804b03ee 0x4c31a801b0026))))) (q (q (q (q (w 0x116413d857a8043 0x31c349808d0092 0x7dc0778d9d03ca 0x4c1e5804b028e) (w 0x4ec0774025800e 0xb631a80128057 0x8600d8021004a 0x2c1433b88970bf5)) (q (w 0x1c27284cd020a 0x51a012c0f51946 0x1fc0128013012a 0x10600d80210a6e) (w 0x10400288890389 0x6c010801301ea 0x6b4015404183b2 0x4c31a80408057))) (q (q (w 0x6c01080248083 0x6dc08a82f8804b 0x3ec062825b04f6 0x71465188890152) (w 0x12607a80f30026 0x3cc0e4825b0b01 0x1040128048809f 0x1f2010c01b0042)) (q (w 0x5ec06e80ef182a 0x12601a8062804b 0x840d2802b0049 0xb400980070082) (w 0x3600686388043 0x2cc0f283cb0065 0x4c2db87570042 0x9600981c50036)))) (q (q (q (w 0x79433583cb14a5 0x1c05984e513a2 0x84088801b0026 0x1c01281c5073a) (w 0xb24459402b8026 0x8405981e50796 0x6c012802b009e 0x32c31540258026)) (q (w 0x94010802f006a 0x1c00981ad0036 0x76a015c013038a 0x9400d802b009a) (w 0x941798a5c8057 0x4c0e280130056 0x6b405280d28057 0x14c02e87cc805f))) (q (q (w 0xee42f98b0d058e 0x1b8400686070caa 0x214c42a885b10ba 0x1e6c08983471026) (w 0x16dc503875706ea 0x34c0e284af1336 0x740d2802f0042 0x4c00d80250056)) (q (w 0x940158049000e 0x82003c02d0026 0x62003c007017e 0x9e43e68851084a) (w 0x76a006c1cd1be2 0x3cc00681b7027e 0x3a41a3816b000e 0x6640a6885c801b)))))) (q (q (q (q (q (w 0x3442a812110b6 0x5ac42b80e9068e 0x65c00f80de801b 0x36006816b1172) (w 0x15641da81f30b05 0x7940eb83970812 0x5ac003853b001a 0x2224006c0070f5e)) (q (w 0x1ba009c16b01ea 0x11640054019801a 0x76c0b580f51946 0x640b5800d068e) (w 0x2bca005c0e90026 0x217442b814d048a 0x48442d80b503fe 0x5d40b588550ca2))) (q (q (w 0x5dc6d98762801b 0x25200cc1ff058a 0x34074801902d6 0xdd43d480130016) (w 0x2e07780070f5e 0x26540d98cf707e1 0x79415a81d7072e 0x8a006c0a3000e)) (q (w 0x2c006807b0146 0xf0406c401381e6 0x804428813d10ae 0xfc200cc0a31026) (w 0x132a00dc3910aea 0x2bc051801b0d62 0x6dc0e680130032 0x3fc00680f300f6)))) (q (q (q (w 0x2224009c0070016 0x328a00cc0a301ea 0x4c00c801b815e 0x4e051800b01ea) (w 0x73408681a31be1 0x1c006807b036e 0x134c579400d81e6 0x216c42e88570142)) (q (w 0x660ba88550242 0x6c00fc0a30075 0x3d40518013001a 0x76400387af0016) (w 0x15641e384088017 0x37c2006c1d7072e 0x1db2009ce170aa2 0x21744288157092a))) (q (q (w 0x8605180128037 0x1df44cb85df0a9d 0x1c12d8c1f0792 0x28c29d80210146) (w 0x4fc07480070016 0x2c0038455036e 0x340f2807b01e6 0x2c0038455036e)) (q (w 0x36051853b01e6 0x1352010c27b0f69 0x204c009825b0036 0x840db808f068e) (w 0x3182009c0f30146 0x3384247882f0756 0x11640098cdb0d62 0x328c018844d003e))))) (q (q (q (q (w 0x3d4079800b000e 0x3a4051800d1026 0x3cc03c800a8027 0x7a00dc00d0146) (w 0x2c01081b700f6 0x6c00980f3000e 0x6da006c0a3001a 0x10b422a81e5024e)) (q (w 0x740908c6305a2 0x2c00380f3001a 0x2e00387af03b2 0x2f43ba400d816e) (w 0x22005c00b001a 0x18ec005400d88c6 0x2e0038633000e 0x3cc009c1910f5d))) (q (q (w 0x37200dc00b000e 0x2c00d81ef074a 0x6e00387af000e 0x30400380f30019) (w 0x6c009800b019e 0x1c319800b000e 0x7bc07983fc801b 0x1ebc003800d0016)) (q (w 0x2e6378007800e 0x1adc0f38dcd1c69 0x360e085b70dca 0xa44006820101dd) (w 0x2edc173828d0536 0x12bc48b88530382 0x204c003882f01b6 0xe3c189400d90ae)))) (q (q (q (w 0x176c2e7856105ce 0x217442a88f10382 0x3ac058401390a6 0x1c409086510037) (w 0x182c028401d82ea 0x24c06b89b10522 0x15942e78089062e 0x20bc42a88f10382)) (q (w 0x1d5c409885310b6 0x7e257899b0b6e 0x2c2440980730bf9 0x36843ad4021800e) (w 0x78418b820d1b72 0x1644ec81b70112 0x20bc42a86e10382 0x19742e5881310a6))) (q (q (w 0x2b6a011c5b70eae 0x9603087d3145a 0x18f431f80210045 0x860068539000e) (w 0x8e0038d1918dd 0xae14882ff05c1 0x31bc3e680810155 0x1c42981c100c2)) (q (w 0x169c01f89ae805b 0xbe313857308ea 0xa6c01780111361 0x6f44ec85f50056) (w 0x206c410897f0382 0xb440c89b3103e 0x266c48b85b70eae 0x1952008c007095e))))))) (q (q (q (q (q (q (w 0x1a8c41982bd1af2 0x19c5e280c70002 0x17d41dc809b00da 0x20f43dc883b1286) (w 0x4441a880f008a 0x12bc3cd87571336 0x1c01183750b6e 0xb9a000c021001a)) (q (w 0x12bc48b81c101b6 0x7ac5db4011800e 0xae0e085471b72 0x17c43ea80810c6d) (w 0x37343af802b0a5e 0x172c06d80110536 0x245c2db87570c7e 0x460038061095e))) (q (q (w 0xaec1f189b1005d 0x18e417282e7012e 0x218c435852f01b6 0x70403680730022) (w 0x12bc48b85b70eae 0x29040c94011800e 0x10dc13f85e5048e 0x9443087d3036e)) (q (w 0x1c008807300c2 0x132c22685e88023 0x1d442c484eb0962 0x103462f83c1102e) (w 0x1d5c01380370816 0x206c00385b7140e 0x33d440c897f1042 0x25fc0e089d9070a)))) (q (q (q (w 0x16dc3ab80111032 0x401080070046 0x28b45e24011801a 0x6840db80610f92) (w 0x10dc01b4025901e 0x20dc5e289d3004f 0x203c2db8757004a 0x840008011106a)) (q (w 0x60068539000e 0xe140808b8d109d 0x1d7c01585f10c6e 0x18f431f80731b9a) (w 0x1d5c48b82e70536 0x1c0e085b7095e 0x441780db0b96 0x64098853001a))) (q (q (w 0x6ec35b826d10ad 0x860e086b68023 0xaa012c0d10edd 0x1b435187610d56) (w 0x18fc0e085cb004a 0x9c3e6402b807a 0x1d5c0308c6f10aa 0x8c00688130b6e)) (q (w 0x204a013c00710a6 0x1d5c010801f0056 0x197425789170b6e 0x1cc1fa80468043) (w 0x9a400388130236 0x9c32e8021003e 0x8c006800110a6 0x9542e74001800e))))) (q (q (q (q (w 0x10241e083850b1e 0x2f144e98437080e 0x203c41a85b7140e 0x8c00088370f72) (w 0x215a000c007001a 0x44c174400d8026 0x4e41788130002 0xc5c07281e10289)) (q (w 0x1bec173828d0402 0x38d412c401f8fe2 0x373415d801f0022 0x1bec01282e705ca) (w 0x12da008c7f10dce 0x7e1ba87790cae 0xa4425382ff14d1 0x58c0368067135e))) (q (q (w 0x19a2010c0070376 0x12240ee84690742 0x25c04c8b3b094e 0x7c2d185a10042) (w 0x1ccc008825104aa 0x58c08980070ce2 0x215400982e910ae 0x2402008c0070fbe)) (q (w 0xe441c985bd092a 0x10dc0db8409011a 0x19743e6885b1b7e 0x1c319805900c2) (w 0x4c00380110fbe 0x1da008c82f1026 0x2c009801102a6 0x2c19882e88023)))) (q (q (q (w 0xb940f585d2803f 0x163412a824f062e 0x307c42a83c10b3e 0xdd43bc87f10df6) (w 0x215c003851d143e 0x7c174811302c6 0x86008800b10ba 0x36c42d81f110a1)) (q (w 0x2b9428340238c66 0xe14522848f08da 0x22e420486b10706 0x84011843319b6) (w 0x4c005801f0022 0x1882008c82f1026 0x20cc4a486f7081e 0x42009c9431076))) (q (q (w 0x2cc0aa401f8c76 0x1c025800903ee 0x12c0fb81548043 0xf2c18e4023800e) (w 0x7e008800b003e 0x4400f83cb0041 0x2f409040118016 0x6a00ec071003a)) (q (w 0x6bc0bb401b817a 0x7e0088175116e 0x7c090801b0ca1 0x4400e801102ea) (w 0x2f41438b7c8037 0x116400b808a803b 0x5d427783830266 0x19440908c630096)))))) (q (q (q (q (q (w 0xdd43d48018802f 0x216c0a683470c76 0xf4442a863310ae 0x2174631800b003a) (w 0x4409080bd0036 0x73c01480228033 0x2f400c85390002 0x6c00580110242)) (q (w 0x6bc00887710033 0x6600c801102ea 0x2f4008811d0171 0xf242b88016803f) (w 0x10dc00d801d003e 0x48400c800b0202 0x2f4000401b8022 0x6008801b0242))) (q (q (w 0x1fa407080b50c5d 0x1e9401180b9002e 0x4043288919086e 0x401481210032) (w 0x5da000c0110016 0x40218109020e 0x204c00580190022 0x5bc06a80088003)) (q (w 0x5e52d80068023 0x95c0fa84970f6d 0x6642881510fca 0x344c00c401b8636) (w 0x67c10080ec8033 0x5cc035816e803b 0xad40da8228803f 0x42010c155033e)))) (q (q (q (w 0x6431980010036 0x3ba008c6330002 0x3b4100819f07be 0x4416b86330002) (w 0xb5c00e4019800e 0x18cc0088019000a 0x18d400080bf000e 0x56c08184388023)) (q (w 0x40038009033e 0x1962008c6330022 0x214412b87e5092e 0x4400dcbdf0033) (w 0x38c00c40118002 0x2fc000801102e6 0x2008c6350002 0x66008817502de))) (q (q (w 0x20c3bb8d131275 0x440008019019a 0x21200cc06f0023 0xc1448987e50636) (w 0x402580090ce2 0x216c24a882f0032 0x214200ec8510022 0x30c0718cfb0cb2)) (q (w 0x44000801d02e6 0x21a00ec001017e 0x2b400e80110c76 0x62008c01d0002) (w 0x30406780090796 0x46000801d0022 0x440ba809d0001 0x2400f8a5a8023))))) (q (q (q (q (w 0x400d8001000e 0x40ad80088033 0x125c2aa87e08013 0x39c32c85c70302) (w 0x12bc3aa87f10df6 0x4319800713aa 0x6e00080191aca 0xa0451a8713036d)) (q (w 0x111c0e88394803b 0x7412682830bbe 0x4400387030c7a 0x16442c983cd0122) (w 0x76002819f09a2 0x344c0618cfb0cb1 0x140c07c401f82e6 0x63c4508cfb0cb2))) (q (q (w 0x244c3cd85010026 0x5bc708867106ea 0x14f431e4013803e 0x4003801d0026) (w 0x6c00880190b96 0x1400180070042 0xe2008c8510032 0x2b400886350c76)) (q (w 0x4642880110002 0x305c0aa40139a32 0x4c00880070096 0x82008c00102e6) (w 0x4c0088003000a 0x2b40084013800e 0x405f80010026 0x269c008c001013e)))) (q (q (q (w 0x4e0038a5b0002 0x362200cc30510b5 0xb5200dc01109ca 0x18f44e3811518a6) (w 0x1c9c492816d029e 0x362405d80af03c6 0x440008a4907a2 0x4c004801b0012)) (q (w 0x26000801107e6 0x2462081850c49 0x2004c0010026 0x464349401b9a9e) (w 0x6c0048011000e 0x18cc00a800c8037 0x1d543f886fb000e 0x95c4178011095e))) (q (q (w 0x36004801b0026 0x3441780190fc9 0x2600480130046 0x2400280b90025) (w 0x1400180070042 0x400480ad0012 0x430180108007 0x600080bf0006)) (q (w 0x40e240039646 0x2600087ae800b 0x1a006c00f0fe1 0x3e00087af00ca) (w 0x1f92008c0bf1a31 0x40e2882f001e 0x1a007c00310b6 0x36c006c001001a))))))))) (q (q (q (q (w 0x204c004882f10a6 0xbb200ac0050027 0x11341e0884f03ea 0x4cc0fd812b1a32) (w 0x125463180bd09e2 0x1dd4001885b10a2 0x43c00480150002 0x6600a882f10a2)) (q (w 0x6400584370621 0x214c001885b092a 0x20bc63188510012 0x3f2005c813002a) (w 0x1dd4002800b02ea 0x9040c64019802a 0x216c03081c10aba 0x4003885710a6))) (q (q (w 0x16143d7800f01ee 0x814285882f0282 0x543ba80050016 0x204c00c800f0002) (w 0x7c4006887e8017 0x34436401581b6 0x2441780db002a 0x1600288130006)) (q (w 0x214c0d381c10775 0x318422680090a6e 0xc42d8851092a 0x12bc397891701b6) (w 0x2f4417800b000e 0x204c00280010eea 0x3a001c001038a 0x4c3ba8e011b32)))) (q (q (w 0x71440980070006 0x35940ae40038002 0x344c69b40058096 0x26001800f032a) (w 0x400380bf0009 0x2400b4001801e 0x40018011000b 0x3000a)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h32 h55 h59 h61 h95 h96 h107 h109 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2566992 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3949,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1023,Z1985,(R u123 Z2954 123)⟩,⟨⟨Z391,Z4157,Z391,Z391⟩,Z1227,Z2166,(R Z3229 u128 128)⟩,⟨Z590,Z1402,(R u63 (R u43 Z2388 43) 63),Z3589⟩,⟨Z786,(R u98 Z1739 98),(R Z2697 u114 114),Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1064,Z2028,Z3003⟩,⟨(R u65 Z440 65),(R Z1260 u17 17),Z2240,Z3325⟩,⟨Z646,Z1452,(R (R Z2482 u111 111) u128 128),Z3684⟩,⟨Z821,(R u34 Z1801 34),Z2756,Z3861⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4053,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),Z2055,Z3083⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),(R u109 Z2309 109),Z3467⟩,⟨Z671,(R (R Z1497 u95 95) u125 125),Z2598,Z3760⟩,⟨Z935,Z1852,Z2795,Z3895⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4108,(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R Z1178 u71 71) u119 119),(R u34 Z2119 34),Z3195⟩,⟨Z541,(R Z1363 u59 59),(R u109 Z2356 109),Z3538⟩,⟨Z730,Z1545,Z2654,Z3800⟩,⟨Z970,(R u34 Z1916 34),(R (R Z2906 u119 119) u128 128),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3957,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1037,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2968⟩,⟨⟨(R Z400 u71 71),Z4162,(R Z400 u71 71),(R Z400 u71 71)⟩,(R Z1233 u96 96),(R (R u43 Z2193 43) u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z613,Z1414,(R u63 Z2402 63),Z3596⟩,⟨(R Z798 u32 32),(R u43 Z1754 43),(R (R Z2721 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨Z175,Z4031,Z175,Z175⟩,(R Z1072 u81 81),Z2040,(R Z3013 u114 114)⟩,⟨(R u65 Z447 65),Z1268,Z2261,Z3333⟩,⟨(R u109 Z651 109),(R Z1469 u61 61),(R (R Z2486 u111 111) u128 128),Z3706⟩,⟨(R Z828 u96 96),(R u34 Z1813 34),Z2767,Z3873⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4061,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1121 82),Z2060,(R Z3092 u59 59)⟩,⟨Z518,(R u82 Z1322 82),(R (R u109 Z2324 109) u111 111),Z3489⟩,⟨Z687,Z1506,(R (R Z2619 u55 55) u59 59),Z3764⟩,⟨Z948,(R u109 Z1880 109),(R Z2805 u114 114),Z3901⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4112,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1182,(R u34 Z2131 34),(R Z3200 u61 61)⟩,⟨Z550,Z1369,(R u109 Z2361 109),Z3547⟩,⟨(R (R Z771 u71 71) u95 95),(R Z1552 u96 96),Z2665,Z3806⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R Z2911 u128 128),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3965,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1044 u17 17),Z2014,Z2977⟩,⟨⟨(R Z404 u71 71),Z4167,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1239,(R u43 Z2224 43),(R u63 Z3269 63)⟩,⟨Z617,Z1424,Z2456,Z3633⟩,⟨Z805,Z1778,Z2736,Z3843⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,(R u18 Z1083 18),Z2044,(R u127 (R u123 Z3045 123) 127)⟩,⟨Z455,Z1280,Z2267,Z3341⟩,⟨Z656,(R Z1473 u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3721⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R Z2779 u50 50),Z3878⟩⟩,⟨⟨⟨(R Z244 u71 71),(R (R Z4070 u32 32) u96 96),(R Z244 u71 71),(R Z244 u71 71)⟩,(R u7 Z1135 7),Z2074,(R u123 Z3099 123)⟩,⟨Z524,(R u82 Z1329 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3496⟩,⟨Z718,Z1510,(R u123 Z2629 123),Z3784⟩,⟨Z953,(R u109 Z1892 109),(R Z2880 u55 55),Z3909⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4137,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1201,(R u98 Z2151 98),Z3221⟩,⟨(R Z562 u107 107),Z1381,(R u109 Z2365 109),Z3572⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u63 Z1571 63),Z2679,Z3813⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),Z2932,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3975,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,Z2020,Z2992⟩,⟨(R u1 Z424 1),Z1248,(R u43 Z2233 43),Z3318⟩,⟨Z626,Z1440,Z2472,Z3641⟩,⟨Z812,(R (R Z1793 u97 97) u107 107),(R (R Z2750 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,Z1100,Z2051,(R u127 (R u123 Z3057 123) 127)⟩,⟨Z497,Z1288,(R Z2272 u107 107),Z3462⟩,⟨(R u109 Z660 109),Z1490,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3747⟩,⟨Z917,(R u98 Z1839 98),Z2787,Z3883⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4076 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1151 u55 55),(R u109 Z2097 109),Z3111⟩,⟨(R u43 Z530 43),Z1341,Z2343,Z3521⟩,⟨Z722,Z1533,(R Z2643 u119 119),Z3791⟩,⟨Z963,(R Z1901 u97 97),Z2897,Z3916⟩⟩,⟨⟨⟨(R u7 Z357 7),Z4153,(R u7 Z357 7),(R u7 Z357 7)⟩,Z1214,(R u98 Z2158 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z571,(R Z1388 u95 95),Z2370,Z3578⟩,⟨Z779,(R u34 Z1720 34),Z2691,Z3826⟩,⟨(R u82 Z1009 82),Z1958,(R (R Z2938 u59 59) u61 61),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3952,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1025,(R (R Z2005 u111 111) u119 119),(R Z2963 u125 125)⟩,⟨⟨Z392,Z4158,Z392,Z392⟩,(R Z1229 u96 96),(R u43 Z2174 43),(R u63 Z3235 63)⟩,⟨Z595,Z1403,(R u63 Z2390 63),Z3591⟩,⟨Z790,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3831⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4018,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1065,Z2029,Z3004⟩,⟨(R u65 Z441 65),Z1262,Z2241,Z3327⟩,⟨Z647,Z1453,(R Z2483 u111 111),Z3686⟩,⟨(R Z824 u96 96),(R u34 Z1802 34),Z2757,Z3864⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4056,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),Z2056,Z3085⟩,⟨Z512,(R u18 Z1303 18),(R u109 Z2311 109),Z3469⟩,⟨Z674,(R Z1498 u125 125),Z2604,Z3761⟩,⟨Z937,Z1855,(R Z2800 u114 114),Z3896⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4109,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2122 34),Z3196⟩,⟨Z543,(R Z1364 u59 59),(R u109 Z2357 109),Z3539⟩,⟨(R u7 Z735 7),Z1546,Z2655,Z3801⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R (R Z2907 u119 119) u128 128),Z3924⟩⟩⟩,⟨⟨⟨⟨Z88,Z3958,Z88,Z88⟩,Z1038,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2969⟩,⟨⟨(R Z401 u71 71),Z4163,(R Z401 u71 71),(R Z401 u71 71)⟩,(R Z1234 u96 96),(R (R u43 Z2195 43) u59 59),(R u63 Z3265 63)⟩,⟨Z614,(R Z1415 u32 32),Z2435,Z3613⟩,⟨(R Z802 u32 32),(R u43 Z1763 43),(R (R Z2722 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨Z176,Z4033,Z176,Z176⟩,(R Z1074 u81 81),Z2041,(R Z3015 u114 114)⟩,⟨(R u65 Z449 65),Z1273,Z2262,Z3335⟩,⟨Z652,(R Z1470 u61 61),(R Z2487 u128 128),Z3716⟩,⟨(R Z829 u96 96),(R u98 Z1826 98),Z2768,Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4063,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1126,Z2063,(R Z3093 u59 59)⟩,⟨(R u43 Z519 43),(R u82 Z1323 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3491⟩,⟨Z700,Z1507,(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨Z949,Z1881,Z2859,Z3902⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4113,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1186,(R u34 Z2134 34),(R Z3201 u61 61)⟩,⟨Z555,(R u123 Z1371 123),(R u109 Z2362 109),Z3553⟩,⟨(R (R Z772 u71 71) u111 111),(R u63 Z1566 63),(R Z2670 u50 50),Z3808⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),Z2912,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3966 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1046 u17 17),Z2016,Z2978⟩,⟨(R u1 Z420 1),Z1242,(R u43 Z2228 43),(R u63 Z3270 63)⟩,⟨Z618,Z1428,Z2458,Z3635⟩,⟨Z807,Z1779,Z2745,Z3847⟩⟩,⟨⟨⟨Z187,Z4041,Z187,Z187⟩,(R u18 Z1087 18),Z2045,(R u127 (R u123 Z3049 123) 127)⟩,⟨Z460,(R Z1283 u81 81),Z2268,Z3384⟩,⟨(R u109 Z657 109),Z1478,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3722⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2781,Z3880⟩⟩,⟨⟨⟨Z275,(R (R Z4073 u32 32) u96 96),Z275,Z275⟩,Z1140,(R u43 Z2080 43),(R u123 Z3100 123)⟩,⟨(R u43 Z525 43),(R u82 Z1331 82),Z2329,Z3498⟩,⟨Z719,Z1519,Z2630,Z3786⟩,⟨Z960,(R u109 Z1893 109),(R Z2881 u55 55),Z3912⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4138,(R u7 Z320 7),(R u7 Z320 7)⟩,(R Z1203 u32 32),(R u98 Z2152 98),Z3222⟩,⟨(R Z563 u107 107),(R u123 Z1382 123),Z2367,Z3574⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u63 Z1572 63),Z2680,Z3816⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),(R (R Z2933 u59 59) u61 61),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3976,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1057,Z2021,Z2997⟩,⟨(R u1 Z426 1),Z1251,Z2235,Z3319⟩,⟨Z630,(R Z1442 u96 96),Z2474,Z3661⟩,⟨Z814,(R (R Z1796 u97 97) u107 107),(R (R Z2752 u119 119) u125 125),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4048,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1103 82),Z2052,(R u127 (R u123 Z3062 123) 127)⟩,⟨Z498,(R u18 Z1290 18),(R Z2273 u107 107),Z3463⟩,⟨(R u109 Z663 109),(R Z1494 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3756⟩,⟨Z922,(R u98 Z1840 98),Z2788,Z3884⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z4077 u32 32) u96 96),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1156,(R u109 Z2109 109),(R Z3123 u128 128)⟩,⟨(R u43 Z531 43),Z1342,Z2345,Z3524⟩,⟨Z723,Z1534,Z2647,Z3793⟩,⟨(R Z966 u81 81),(R u34 Z1906 34),Z2898,Z3917⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4154,(R u7 Z361 7),(R u7 Z361 7)⟩,Z1215,(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z575,Z1394,Z2371,Z3579⟩,⟨Z781,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2692,Z3827⟩,⟨(R u82 Z1011 82),(R u7 Z1965 7),(R u123 Z2941 123),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R (R Z2006 u71 71) u111 111),Z2965⟩,⟨⟨Z395,Z4160,Z395,Z395⟩,(R Z1230 u96 96),(R u43 Z2179 43),(R u63 Z3236 63)⟩,⟨Z597,Z1404,(R u63 (R u43 Z2399 43) 63),Z3593⟩,⟨Z792,Z1746,Z2700,Z3833⟩⟩,⟨⟨⟨Z159,(R (R Z4019 u32 32) u96 96),Z159,Z159⟩,Z1069,Z2031,Z3007⟩,⟨(R u65 Z443 65),Z1264,Z2242,Z3328⟩,⟨(R u109 Z648 109),Z1455,(R (R Z2484 u111 111) u128 128),Z3688⟩,⟨(R Z826 u96 96),(R u34 Z1810 34),Z2761,Z3866⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4059,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1119 82),Z2057,Z3087⟩,⟨Z513,(R u82 Z1316 82),(R u109 Z2320 109),Z3470⟩,⟨Z675,(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3762⟩,⟨(R Z938 u17 17),Z1868,(R Z2802 u114 114),Z3897⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4110,(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2125 34),(R Z3198 u61 61)⟩,⟨Z544,(R Z1366 u59 59),(R u109 Z2358 109),Z3540⟩,⟨Z747,(R Z1547 u96 96),Z2656,Z3803⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128),(R (R Z3925 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3959,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1039,Z2011,Z2971⟩,⟨⟨(R Z402 u71 71),Z4164,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1235,(R (R u43 Z2196 43) u59 59),(R u63 Z3266 63)⟩,⟨Z615,(R Z1420 u32 32),Z2448,Z3620⟩,⟨(R Z803 u32 32),(R u43 Z1764 43),(R (R Z2724 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨Z184,Z4034,Z184,Z184⟩,(R u18 Z1077 18),Z2042,(R Z3016 u114 114)⟩,⟨(R u65 Z450 65),Z1274,Z2265,Z3337⟩,⟨(R u109 Z653 109),(R Z1471 u61 61),Z2488,Z3718⟩,⟨(R u18 Z891 18),(R u98 Z1827 98),Z2773,Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4064,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1129,Z2064,(R Z3094 u59 59)⟩,⟨(R u43 Z521 43),(R u82 Z1325 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3493⟩,⟨Z711,Z1508,(R u123 Z2622 123),Z3773⟩,⟨Z950,(R u109 Z1886 109),Z2872,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4135,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1189,(R u98 Z2145 98),(R Z3202 u61 61)⟩,⟨(R Z560 u107 107),(R u123 Z1376 123),(R u109 Z2363 109),Z3559⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 Z1568 63),(R Z2673 u50 50),Z3809⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),Z2920,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3969,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1051,Z2017,(R Z2990 u50 50)⟩,⟨(R u1 Z421 1),Z1245,(R u43 Z2229 43),(R u63 Z3272 63)⟩,⟨Z621,Z1430,Z2459,Z3637⟩,⟨Z808,Z1782,(R (R Z2747 u119 119) u125 125),Z3848⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4044,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1089 18),Z2046,(R u127 (R u123 Z3051 123) 127)⟩,⟨Z486,(R Z1285 u81 81),Z2269,Z3385⟩,⟨Z658,Z1479,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3724⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2782,Z3881⟩⟩,⟨⟨⟨Z287,(R (R Z4074 u32 32) u96 96),Z287,Z287⟩,(R u7 Z1141 7),(R (R Z2089 u33 33) u45 45),(R u123 Z3101 123)⟩,⟨(R u43 Z528 43),(R u82 Z1332 82),Z2341,Z3500⟩,⟨Z720,Z1520,(R u123 Z2634 123),Z3787⟩,⟨Z961,Z1894,(R Z2883 u55 55),Z3913⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4139,(R u7 Z322 7),(R u7 Z322 7)⟩,Z1211,(R u98 Z2154 98),Z3223⟩,⟨(R Z564 u107 107),(R u123 Z1383 123),Z2368,Z3575⟩,⟨Z777,(R u63 Z1573 63),Z2683,Z3817⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R (R Z2934 u59 59) u61 61),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,Z2025,Z2998⟩,⟨(R u65 Z434 65),Z1254,Z2236,Z3321⟩,⟨Z632,(R Z1446 u96 96),Z2476,Z3670⟩,⟨Z816,Z1799,Z2753,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4049,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1107 82),Z2053,(R u123 (R Z3068 u107 107) 123)⟩,⟨(R Z506 u66 66),(R u18 Z1293 18),(R Z2274 u107 107),Z3464⟩,⟨(R u109 Z664 109),(R (R Z1495 u95 95) u125 125),Z2594,Z3758⟩,⟨Z926,(R u98 Z1841 98),Z2793,Z3885⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4078 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,(R (R Z1176 u71 71) u95 95),(R (R Z2114 u97 97) u107 107),Z3177⟩,⟨(R u43 Z532 43),Z1344,Z2349,Z3531⟩,⟨Z724,Z1535,Z2652,Z3794⟩,⟨(R Z967 u81 81),(R u34 Z1910 34),Z2901,Z3918⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4155,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1218,(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z584,Z1397,Z2374,Z3582⟩,⟨Z782,(R u98 Z1735 98),Z2693,Z3828⟩,⟨(R u82 Z1012 82),(R u7 Z1971 7),(R u123 Z2942 123),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3956,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1032,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2966⟩,⟨⟨Z399,Z4161,Z399,Z399⟩,(R Z1232 u96 96),(R (R u43 Z2191 43) u59 59),(R u63 Z3246 63)⟩,⟨Z612,Z1410,(R u63 (R u43 Z2401 43) 63),Z3594⟩,⟨Z795,Z1752,Z2706,Z3835⟩⟩,⟨⟨⟨Z172,Z4030,Z172,Z172⟩,(R Z1070 u81 81),Z2039,Z3010⟩,⟨(R u65 Z446 65),Z1267,Z2243,Z3331⟩,⟨Z650,Z1464,(R (R Z2485 u111 111) u128 128),Z3697⟩,⟨(R Z827 u96 96),(R u34 Z1811 34),Z2762,Z3868⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4060,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1120 82),Z2059,Z3088⟩,⟨Z517,(R u82 Z1319 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3488⟩,⟨Z681,Z1500,(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R Z940 u17 17),(R (R Z1877 u33 33) u45 45),(R Z2804 u114 114),Z3900⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4111,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2128 34),(R Z3199 u61 61)⟩,⟨Z546,(R Z1367 u59 59),(R u109 Z2359 109),Z3543⟩,⟨Z751,(R Z1548 u96 96),Z2664,Z3805⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3964,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1043,Z2013,Z2972⟩,⟨⟨(R Z403 u71 71),Z4165,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1236,Z2223,(R u63 Z3267 63)⟩,⟨Z616,Z1423,Z2450,Z3632⟩,⟨Z804,(R u43 Z1766 43),(R (R Z2726 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨Z185,(R (R Z4035 u32 32) u96 96),Z185,Z185⟩,(R u18 Z1081 18),Z2043,(R Z3017 u114 114)⟩,⟨(R u65 Z452 65),Z1277,Z2266,Z3339⟩,⟨(R u109 Z654 109),(R Z1472 u61 61),Z2499,Z3719⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1828 98),(R Z2778 u50 50),Z3876⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4067 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u7 Z1132 7),(R u43 Z2067 43),(R Z3096 u59 59)⟩,⟨(R u43 Z522 43),(R u82 Z1328 82),(R (R u109 Z2327 109) u125 125),Z3495⟩,⟨Z713,Z1509,(R u123 Z2628 123),Z3774⟩,⟨Z951,(R u109 Z1887 109),Z2878,Z3906⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4136,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1192,(R u98 Z2148 98),Z3220⟩,⟨(R Z561 u107 107),(R u123 Z1377 123),(R u109 Z2364 109),Z3560⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u63 Z1569 63),Z2678,Z3810⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z2922,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3972,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1052,Z2019,(R Z2991 u50 50)⟩,⟨(R u1 Z423 1),Z1247,(R u43 Z2230 43),Z3317⟩,⟨Z624,Z1436,Z2460,Z3639⟩,⟨Z810,Z1791,(R (R Z2748 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4045,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1094 18),Z2047,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z495,(R Z1286 u81 81),(R Z2270 u107 107),Z3439⟩,⟨(R u109 Z659 109),Z1481,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3745⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1838 98),Z2783,Z3882⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4075 u32 32) u96 96),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u7 Z1146 7),(R u109 Z2096 109),(R u123 Z3105 123)⟩,⟨Z529,(R u82 Z1334 82),Z2342,Z3505⟩,⟨Z721,Z1532,(R u123 Z2640 123),Z3789⟩,⟨Z962,(R u109 Z1898 109),(R Z2884 u55 55),Z3914⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4140,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1212,(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z565,(R u123 Z1387 123),Z2369,Z3577⟩,⟨Z778,(R u34 Z1719 34),Z2690,Z3823⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),(R (R Z2935 u59 59) u61 61),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3979,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1063,Z2026,Z3001⟩,⟨(R u65 Z437 65),(R Z1256 u17 17),Z2239,Z3323⟩,⟨Z645,Z1447,Z2479,Z3683⟩,⟨Z818,(R u34 Z1800 34),Z2755,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4050 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1109 82),Z2054,Z3071⟩,⟨(R Z509 u66 66),(R u18 Z1297 18),(R u109 Z2307 109),Z3465⟩,⟨Z665,(R (R Z1496 u95 95) u125 125),Z2597,Z3759⟩,⟨Z934,Z1850,Z2794,Z3886⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4105,(R u7 Z307 7),(R u7 Z307 7)⟩,(R (R Z1177 u95 95) u119 119),Z2117,Z3194⟩,⟨Z539,Z1355,(R Z2354 u45 45),Z3536⟩,⟨(R u7 Z729 7),Z1536,Z2653,Z3799⟩,⟨(R Z969 u81 81),(R u34 Z1911 34),Z2904,Z3919⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4156,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1224,(R u98 Z2163 98),(R Z3228 u125 125)⟩,⟨Z588,Z1398,Z2375,Z3585⟩,⟨Z784,(R u98 Z1736 98),(R Z2696 u114 114),Z3829⟩,⟨Z1021,(R Z1979 u55 55),Z2948,(R (R Z3946 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
