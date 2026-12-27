import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2546771 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115557187757) (lf 16980484301) (lf 141838208024582)) (node (lf 1237015) (lf 14698520779) (lf 210015311609918) (lf 1237015)) (node (lf 3825606697) (lf 14832803989) (lf 3424599) (lf 3825606697)) (node (lf 7852204085) (lf 121510733389981) (lf 1785946) (lf 7852204085))) (node (node (lf 7305658333200028598407) (lf 4362592311) (lf 134156727894226) (lf 7305658333200028598407)) (node (lf 10537361555) (lf 14832738445) (lf 3326211) (lf 10537361555)) (node (lf 12550774955) (lf 118211594469526) (lf 3514795) (lf 12550774955)) (node (lf 11437260579116744491030) (lf 6510338135) (lf 136351656640566) (lf 11437260579116744491030))) (node (node (lf 112711552966797) (lf 12953551024) (lf 139104933028021) (lf 112711552966797)) (node (lf 51131384602653) (lf 123709085556881) (lf 3359023) (lf 51131384602653)) (node (lf 2886000655) (lf 1117015867454570708) (lf 3252619) (lf 2886000655)) (node (lf 136901614297269) (lf 15101296848) (lf 133055269191766) (lf 136901614297269))) (node (node (lf 1204243) (lf 14362927238) (lf 136905573990584) (lf 1204243)) (node (lf 1297089473536073744) (lf 120410953375891) (lf 3440961) (lf 1297089473536073744)) (node (lf 1466419) (lf 120960977551514) (lf 3539327) (lf 1466419)) (node (lf 103916399648923) (lf 136904835670185) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 9799024774) (lf 139100906021045) (lf 7315726417) (lf 9799024774)) (node (lf 14429642899) (lf 6241755211) (lf 8658067521) (lf 14429642899)) (node (lf 11342766217) (lf 48934106488855) (lf 3359067) (lf 11342766217)) (node (lf 16443154611) (lf 139103322218701) (lf 2064508) (lf 16443154611))) (node (node (lf 2885804043) (lf 1581121) (lf 2007157) (lf 2885804043)) (node (lf 102814874558611) (lf 1504253957957566478) (lf 3514795) (lf 102814874558611)) (node (lf 7315267629) (lf 66526963769431) (lf 3424615) (lf 7315267629)) (node (lf 101167352135830) (lf 778327) (lf 119859250413626) (lf 101167352135830))) (node (node (lf 139279) (lf 1679561) (lf 1135043461982617780) (lf 139279)) (node (lf 990878240020267148) (lf 123159329734800) (lf 3522863) (lf 990878240020267148)) (node (lf 1360121175145234446) (lf 1794139) (lf 3473785) (lf 1360121175145234446)) (node (lf 136902151184565) (lf 1982691) (lf 133055537627226) (lf 136902151184565))) (node (node (lf 3422773267) (lf 15638012103) (lf 14020102025498824900700) (lf 3422773267)) (node (lf 1482925) (lf 1089988771796639890) (lf 3547567) (lf 1482925)) (node (lf 63225878470707) (lf 53332555816989) (lf 102264245534736) (lf 63225878470707)) (node (lf 103366643761306) (lf 1941675) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 10134560903) (lf 139101174472885) (lf 1657395038596497456) (lf 10134560903)) (node (lf 14429905047) (lf 14027432139) (lf 1056865) (lf 14429905047)) (node (lf 15637815465) (lf 12617996332616565440534) (lf 3490139) (lf 15637815465)) (node (lf 12685058197) (lf 139103053652125) (lf 119857237147676) (lf 12685058197))) (node (node (lf 10403029131) (lf 35737953509409) (lf 68727597867061) (lf 10403029131)) (node (lf 14698111123) (lf 6510223437) (lf 3211553) (lf 14698111123)) (node (lf 15906218155) (lf 123709622509781) (lf 3441009) (lf 15906218155)) (node (lf 35737953558581) (lf 53332287299617) (lf 138550948364346) (lf 35737953558581))) (node (node (lf 9731956871) (lf 1630279) (lf 13872528070710125199448) (lf 9731956871)) (node (lf 1261718) (lf 47834460741651) (lf 3211577) (lf 1261718)) (node (lf 532529) (lf 12765570287955624935450) (lf 3391869) (lf 532529)) (node (lf 1531963) (lf 196819158614054) (lf 136354475212896) (lf 1531963))) (node (node (lf 10403111059) (lf 15638143177) (lf 139104664395965) (lf 10403111059)) (node (lf 3691323431) (lf 7852466261) (lf 3162443) (lf 3691323431)) (node (lf 102816619585683) (lf 68725987057693) (lf 123154966773776) (lf 102816619585683)) (node (lf 35738222026797) (lf 1859755) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 13355835527) (lf 139100905906333) (lf 134706483716307) (lf 13355835527)) (node (lf 50031738724379) (lf 14832771277) (lf 3187075) (lf 50031738724379)) (node (lf 1400875) (lf 972895731106496662) (lf 3408225) (lf 1400875)) (node (lf 31339772698647) (lf 9298167940976811278492) (lf 102266795671606) (lf 31339772698647))) (node (node (lf 13624270987) (lf 96718788228421268019740704) (lf 136905641320629) (lf 13624270987)) (node (lf 120409073868947) (lf 6510223377) (lf 3309861) (lf 120409073868947)) (node (lf 12684992653) (lf 136903762043081) (lf 3539313) (lf 12684992653)) (node (lf 66524816023605) (lf 106390194929471083827036192) (lf 136352327729216) (lf 66524816023605))) (node (node (lf 936828446616682632) (lf 5839052807) (lf 136905641107641) (lf 936828446616682632)) (node (lf 35736342732817) (lf 120410953392339) (lf 3522875) (lf 35736342732817)) (node (lf 4362477585) (lf 121510733373595) (lf 3408255) (lf 4362477585)) (node (lf 11584834534455804051498) (lf 860201) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 14161240211) (lf 1663051) (lf 139104597278908) (lf 14161240211)) (node (lf 3691307015) (lf 14295916693) (lf 3457359) (lf 3691307015)) (node (lf 837769598330101906) (lf 123709890977949) (lf 1490998) (lf 837769598330101906)) (node (lf 68723570860077) (lf 1941613) (lf 68723570860077) (lf 68723570860077))))) (node (node (node (node (lf 1138823) (lf 106115557187741) (lf 16980484269) (lf 1138823)) (node (lf 47832446984211) (lf 14698504331) (lf 8658067577) (lf 47832446984211)) (node (lf 7046897705) (lf 9003002018649834406036) (lf 3473751) (lf 7046897705)) (node (lf 7852236853) (lf 139103053766813) (lf 1835104) (lf 7852236853))) (node (node (lf 92918464454791) (lf 532543) (lf 134156727894194) (lf 92918464454791)) (node (lf 10537361547) (lf 15906480269) (lf 3350935) (lf 10537361547)) (node (lf 12550758539) (lf 1777753) (lf 3539297) (lf 12550758539)) (node (lf 101717107957911) (lf 794719) (lf 138550679928886) (lf 101717107957911))) (node (node (lf 918828892453707914) (lf 12953518256) (lf 1135043461982863540) (lf 918828892453707914)) (node (lf 103914386186381) (lf 123709085524113) (lf 3440943) (lf 103914386186381)) (node (lf 1360121175547920422) (lf 1117012018962530504) (lf 3375481) (lf 1360121175547920422)) (node (lf 106115288719529) (lf 15101264080) (lf 136353804124246) (lf 106115288719529))) (node (node (lf 1812127763) (lf 1646665) (lf 136904768684216) (lf 1812127763)) (node (lf 160532187676712) (lf 133605092909203) (lf 3473729) (lf 160532187676712)) (node (lf 32439284441139) (lf 120410617757850) (lf 1179664) (lf 32439284441139)) (node (lf 102816351084699) (lf 15638003880) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 1105927) (lf 139100906021037) (lf 1657395038865129552) (lf 1105927)) (node (lf 118209782145171) (lf 6241787981) (lf 1056889) (lf 118209782145171)) (node (lf 15637749927) (lf 12617996333166656897094) (lf 3391835) (lf 15637749927)) (node (lf 12685090997) (lf 123709890863261) (lf 100066027552796) (lf 12685090997))) (node (node (lf 5033287691) (lf 35738222010417) (lf 68727597867123) (lf 5033287691)) (node (lf 120407060603027) (lf 1504253957957533710) (lf 3547567) (lf 120407060603027)) (node (lf 7315365933) (lf 66526426882121) (lf 3457383) (lf 7315365933)) (node (lf 101167352037526) (lf 1843297) (lf 123157785346106) (lf 101167352037526))) (node (node (lf 122891) (lf 1745097) (lf 2039929) (lf 122891)) (node (lf 990895282651873420) (lf 123159329702032) (lf 3424567) (lf 990895282651873420)) (node (lf 1450033) (lf 51133398278219) (lf 3187075) (lf 1450033)) (node (lf 136902151184553) (lf 7047012391) (lf 136354072559706) (lf 136902151184553))) (node (node (lf 5570256915) (lf 14564335817) (lf 14020102025498824769596) (lf 5570256915)) (node (lf 12081004712) (lf 1089990970819895442) (lf 3178821) (lf 12081004712)) (node (lf 102816619602099) (lf 68725718605853) (lf 105562780467216) (lf 102816619602099)) (node (lf 846779546229620890) (lf 15906660523) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 11208302727) (lf 106115557073053) (lf 1990771) (lf 11208302727)) (node (lf 118209782145159) (lf 14832738507) (lf 1056833) (lf 118209782145159)) (node (lf 12416524425) (lf 119311441748167) (lf 3539291) (lf 12416524425)) (node (lf 16443220149) (lf 9298167940976811344076) (lf 123155772080156) (lf 16443220149))) (node (node (lf 13624254603) (lf 96718788228421268288241712) (lf 13724936101522781667380) (lf 13624254603)) (node (lf 12550627467) (lf 663629) (lf 3178789) (lf 12550627467)) (node (lf 12685025453) (lf 136903762043093) (lf 3457393) (lf 12685025453)) (node (lf 35737953558569) (lf 106390194929471084095537232) (lf 117660629778496) (lf 35737953558569))) (node (node (lf 79174434898054) (lf 5839069255) (lf 13872528070710125199416) (lf 79174434898054)) (node (lf 1261710) (lf 63228026216531) (lf 3326265) (lf 1261710)) (node (lf 401425) (lf 12765570287405265141786) (lf 3416479) (lf 401425)) (node (lf 33539064487979) (lf 1908841) (lf 138553498501216) (lf 33539064487979))) (node (node (lf 12013723795) (lf 14564270217) (lf 139104127525053) (lf 12013723795)) (node (lf 3691307015) (lf 14564368595) (lf 3342667) (lf 3691307015)) (node (lf 133603213631667) (lf 123709890978005) (lf 136349106503696) (lf 133603213631667)) (node (lf 35738222026781) (lf 1663147) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 11208417415) (lf 9298010295745849426076) (lf 134706483716275) (lf 11208417415)) (node (lf 50031738707987) (lf 15906513101) (lf 3195139) (lf 50031738707987)) (node (lf 3959791659) (lf 118761685926038) (lf 3440993) (lf 3959791659)) (node (lf 11437260579666835947558) (lf 9298154428528259072156) (lf 105565330604086) (lf 11437260579666835947558))) (node (node (lf 11476885643) (lf 106115557171377) (lf 139104664576213) (lf 11476885643)) (node (lf 120409073868939) (lf 663569) (lf 3326245) (lf 120409073868939)) (node (lf 15906349229) (lf 136904298930389) (lf 3359091) (lf 15906349229)) (node (lf 66524816023593) (lf 123709890961617) (lf 138551351017536) (lf 66524816023593))) (node (node (lf 936845489248256140) (lf 581639) (lf 136904835801273) (lf 936845489248256140)) (node (lf 53328528777233) (lf 133605092925651) (lf 3350935) (lf 53328528777233)) (node (lf 106114751766673) (lf 120410684874907) (lf 3441023) (lf 106114751766673)) (node (lf 11584834534455804051482) (lf 8121032745) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 14161436819) (lf 6107537483) (lf 139104060407996) (lf 14161436819)) (node (lf 100616656707719) (lf 14832836821) (lf 3490127) (lf 100616656707719)) (node (lf 1089971177462849682) (lf 139103053766869) (lf 1523770) (lf 1089971177462849682)) (node (lf 68723570860061) (lf 8389501005) (lf 68723570860061) (lf 68723570860061))))) (node (node (node (node (lf 1204359) (lf 139101174472891) (lf 15906480301) (lf 1204359)) (node (lf 47832446984199) (lf 119860459298954) (lf 1056893) (lf 47832446984199)) (node (lf 11879653543) (lf 1761367) (lf 3490135) (lf 11879653543)) (node (lf 12416622771) (lf 139103322218709) (lf 1982578) (lf 12416622771))) (node (node (lf 110512261177481) (lf 516155) (lf 134156727763122) (lf 110512261177481)) (node (lf 12550643867) (lf 5436432399) (lf 3449251) (lf 12550643867)) (node (lf 102266125508746) (lf 53332287348821) (lf 3162467) (lf 102266125508746)) (node (lf 828762948696850582) (lf 6376087639) (lf 105565599039546) (lf 828762948696850582))) (node (node (lf 1171471) (lf 696397) (lf 1117027414004367540) (lf 1171471)) (node (lf 121508719730843) (lf 123159329734856) (lf 3457327) (lf 121508719730843)) (node (lf 1360121175547920398) (lf 1117015867454570696) (lf 3424633) (lf 1360121175547920398)) (node (lf 136902151184567) (lf 1859683) (lf 138552827412566) (lf 136902151184567))) (node (node (lf 3422740499) (lf 14027399367) (lf 2072701) (lf 3422740499)) (node (lf 1417385) (lf 133605361344659) (lf 3506497) (lf 1417385)) (node (lf 32439150206995) (lf 1810525) (lf 85771570872336) (lf 32439150206995)) (node (lf 103366643826858) (lf 1941731) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 1543626759) (lf 139100906021021) (lf 1657395038865129520) (lf 1543626759)) (node (lf 12282159239) (lf 7315529805) (lf 8658034785) (lf 12282159239)) (node (lf 12416589993) (lf 12617996333166656897046) (lf 3440987) (lf 12416589993)) (node (lf 12416622741) (lf 139103322218653) (lf 105563585773596) (lf 12416622741))) (node (node (lf 2885902347) (lf 35738222010401) (lf 66528306159701) (lf 2885902347)) (node (lf 102814874558603) (lf 1504253957554880526) (lf 3383707) (lf 102814874558603)) (node (lf 11879686315) (lf 66526963769429) (lf 3244397) (lf 11879686315)) (node (lf 100617260679318) (lf 53332555800609) (lf 133053390143546) (lf 100617260679318))) (node (node (lf 122887) (lf 1745101) (lf 66528306077785) (lf 122887)) (node (lf 990895282651824268) (lf 1728595) (lf 3506487) (lf 990895282651824268)) (node (lf 4362477609) (lf 12765570287955625001034) (lf 3219847) (lf 4362477609)) (node (lf 864792845495992488) (lf 196819561496614) (lf 138553095848026) (lf 864792845495992488))) (node (node (lf 10134659219) (lf 15638077641) (lf 14020102025498287898684) (lf 10134659219)) (node (lf 1368103) (lf 1089990970954113170) (lf 3227973) (lf 1368103)) (node (lf 133602945179827) (lf 68725987057749) (lf 117657408552976) (lf 133602945179827)) (node (lf 102816283967642) (lf 15906463915) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 10134610055) (lf 139101174472877) (lf 63228563054643) (lf 10134610055)) (node (lf 963870385950048390) (lf 15906480331) (lf 8657838145) (lf 963870385950048390)) (node (lf 15637881001) (lf 119311441748119) (lf 3318163) (lf 15637881001)) (node (lf 16443154581) (lf 8265136760400524181660) (lf 136349911810076) (lf 16443154581))) (node (node (lf 10403045515) (lf 96718788228421268288241696) (lf 139104933028083) (lf 10403045515)) (node (lf 14698111115) (lf 6510223433) (lf 3195173) (lf 14698111115)) (node (lf 11879686285) (lf 123709622509769) (lf 3482023) (lf 11879686285)) (node (lf 66524816023607) (lf 106390194929471084095537184) (lf 119859653066816) (lf 66524816023607))) (node (node (lf 1187857) (lf 598087) (lf 13872528070710125068344) (lf 1187857)) (node (lf 1228942) (lf 50033618214931) (lf 3359035) (lf 1228942)) (node (lf 4362477613) (lf 121510733439179) (lf 3359103) (lf 4362477613)) (node (lf 33539064487963) (lf 991337) (lf 138554706460786) (lf 33539064487963))) (node (node (lf 14161207443) (lf 15638012041) (lf 139104597410012) (lf 14161207443)) (node (lf 450599) (lf 14832804051) (lf 3359055) (lf 450599)) (node (lf 133602945163411) (lf 123709890977997) (lf 138548129792016) (lf 133602945163411)) (node (lf 68723839311931) (lf 15235375275) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 13355901063) (lf 9298023808193998979228) (lf 134706483585203) (lf 13355901063)) (node (lf 50031738707979) (lf 14027432077) (lf 3227907) (lf 50031738707979)) (node (lf 3959775243) (lf 972895731106496662) (lf 3473761) (lf 3959775243)) (node (lf 11437260579666835947542) (lf 9298167940976408625308) (lf 119858981978166) (lf 11437260579666835947542))) (node (node (lf 13624369291) (lf 106115490054320) (lf 139104664576181) (lf 13624369291)) (node (lf 8043618171440365453450) (lf 6510223437) (lf 3162411) (lf 8043618171440365453450)) (node (lf 15906218125) (lf 136904298930377) (lf 3424627) (lf 15906218125)) (node (lf 11511308765289750364200) (lf 123709823844560) (lf 119861129461846) (lf 11511308765289750364200))) (node (node (lf 936845489248256136) (lf 118210990497927) (lf 136905574121688) (lf 936845489248256136)) (node (lf 53330676293661) (lf 133605361361107) (lf 3375425) (lf 53330676293661)) (node (lf 106114751733905) (lf 120960977617098) (lf 3473791) (lf 106114751733905)) (node (lf 11584834534455803985946) (lf 8121032777) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 98966516703378) (lf 6107521035) (lf 1056863) (lf 98966516703378)) (node (lf 11275657350) (lf 16443449557) (lf 3342675) (lf 11275657350)) (node (lf 1089973376486105234) (lf 121510733455517) (lf 1572928) (lf 1089973376486105234)) (node (lf 68723839311901) (lf 8389500973) (lf 68723839311901) (lf 68723839311901))))) (node (node (node (node (lf 1204363) (lf 103916399665309) (lf 138554371571884) (lf 1204363)) (node (lf 12282159251) (lf 1679437) (lf 8658067553) (lf 12282159251)) (node (lf 12416524455) (lf 48934106587159) (lf 3539287) (lf 12416524455)) (node (lf 12685058227) (lf 123709890928797) (lf 2031736) (lf 12685058227))) (node (node (lf 109962438189190) (lf 516151) (lf 133605831098546) (lf 109962438189190)) (node (lf 14698127515) (lf 1504253957957566534) (lf 3482023) (lf 14698127515)) (node (lf 4094009387) (lf 53332287348809) (lf 3342691) (lf 4094009387)) (node (lf 101167352135846) (lf 778331) (lf 117660227125306) (lf 101167352135846))) (node (node (lf 1140973575) (lf 178126521466952) (lf 1135041812513849524) (lf 1140973575)) (node (lf 846763051944411276) (lf 114912656949392) (lf 3506479) (lf 846763051944411276)) (node (lf 1360121175547887630) (lf 1117015867454554312) (lf 3449251) (lf 1360121175547887630)) (node (lf 136901614297257) (lf 23757471843) (lf 123159932829786) (lf 136901614297257))) (node (node (lf 5570224147) (lf 14564270279) (lf 68727329366077) (lf 5570224147)) (node (lf 1482921) (lf 981902380739747986) (lf 3522881) (lf 1482921)) (node (lf 32439284424723) (lf 68725987057755) (lf 100065222246416) (lf 32439284424723)) (node (lf 103366643826842) (lf 1941707) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 9597689991) (lf 106115557138589) (lf 1657395038864932912) (lf 9597689991)) (node (lf 14429642887) (lf 7315628109) (lf 8658034753) (lf 14429642887)) (node (lf 11879653513) (lf 12617996333166656798742) (lf 3473755) (lf 11879653513)) (node (lf 16443187381) (lf 139103053717661) (lf 117658213859356) (lf 16443187381))) (node (node (lf 9597722763) (lf 35738221944865) (lf 68727597867093) (lf 9597722763)) (node (lf 12550627475) (lf 1712209) (lf 3244315) (lf 12550627475)) (node (lf 12684992683) (lf 66526963769417) (lf 3375473) (lf 12684992683)) (node (lf 1515577) (lf 53332555735073) (lf 136351925076026) (lf 1515577))) (node (node (lf 9731956875) (lf 14228750536) (lf 66527500640313) (lf 9731956875)) (node (lf 10335993998) (lf 50033618231379) (lf 3522871) (lf 10335993998)) (node (lf 401449) (lf 12765570287955625000986) (lf 3375485) (lf 401449)) (node (lf 1116994424628740264) (lf 196819561267238) (lf 133055940280416) (lf 1116994424628740264))) (node (node (lf 10403094675) (lf 14027399305) (lf 139104664527069) (lf 10403094675)) (node (lf 3691323431) (lf 1744981) (lf 3342661) (lf 3691323431)) (node (lf 133603213615283) (lf 68725987057741) (lf 119856431841296) (lf 133603213615283)) (node (lf 1548349) (lf 1859787) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11208351879) (lf 139101174472861) (lf 1666395641519685682) (lf 11208351879)) (node (lf 1269787) (lf 13758980237) (lf 3162371) (lf 1269787)) (node (lf 15637749897) (lf 118761685926086) (lf 3375457) (lf 15637749897)) (node (lf 1499191) (lf 9298167940976811344028) (lf 138548935098396) (lf 1499191))) (node (node (lf 11476787339) (lf 96718788228421268288176160) (lf 136905641320661) (lf 11476787339)) (node (lf 14698373275) (lf 794705) (lf 3227941) (lf 14698373275)) (node (lf 15906250925) (lf 136904298930391) (lf 3506545) (lf 15906250925)) (node (lf 66524279136297) (lf 106390194929471084095471648) (lf 123158187999296) (lf 66524279136297))) (node (node (lf 792713258540826760) (lf 712775) (lf 13872528070709319761976) (lf 792713258540826760)) (node (lf 10335993998) (lf 12470512453668838203410) (lf 3391803) (lf 10335993998)) (node (lf 4362477609) (lf 121510733439131) (lf 3383707) (lf 4362477609)) (node (lf 32439015923739) (lf 860233) (lf 138555109113976) (lf 32439015923739))) (node (node (lf 12013756563) (lf 8560262142083443769480) (lf 139104597409980) (lf 12013756563)) (node (lf 319495) (lf 16443416787) (lf 3440975) (lf 319495)) (node (lf 133603213598867) (lf 139103322218715) (lf 1277980) (lf 133603213598867)) (node (lf 68723570860085) (lf 129757540335786) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 13356032135) (lf 4362592315) (lf 133605898215603) (lf 13356032135)) (node (lf 10404224881745549475850) (lf 15906611405) (lf 3293443) (lf 10404224881745549475850)) (node (lf 1342104577746755594) (lf 118761685827734) (lf 3490145) (lf 1342104577746755594)) (node (lf 11437260579666835849238) (lf 6510338139) (lf 123157516910646) (lf 11437260579666835849238))) (node (node (lf 112710479093899) (lf 12953551032) (lf 139104933028053) (lf 112710479093899)) (node (lf 1286173) (lf 6510223377) (lf 3309867) (lf 1286173)) (node (lf 8707709976289488486540) (lf 1008925627905638600) (lf 3342709) (lf 8707709976289488486540)) (node (lf 106115288719541) (lf 15101296856) (lf 123159664394326) (lf 106115288719541))) (node (node (lf 936845489248239752) (lf 13423403142) (lf 136905574121656) (lf 936845489248239752)) (node (lf 53330676293649) (lf 133605361377491) (lf 3408193) (lf 53330676293649)) (node (lf 97318323159184) (lf 120960977617050) (lf 3506559) (lf 97318323159184)) (node (lf 103916399648939) (lf 8121032745) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 116560313360530) (lf 1486237360156401674) (lf 778303) (lf 116560313360530)) (node (lf 1384489) (lf 16443482325) (lf 3359063) (lf 1384489)) (node (lf 4094107701) (lf 139103053766861) (lf 1753174) (lf 4094107701)) (node (lf 106115557187765) (lf 1639378441399271468) (lf 106115557187765) (lf 106115557187765))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15aa2ecc1530ae1 0xa9a2edc15302a2 0x93a2eec2b70746 0x94418b45df84d6) (w 0x178e2ed84108bc3 0x130e29485470985 0x13722f2c3d50ba1 0x48c00445e78aae)) (q (w 0x139e25584e68bd3 0x13022a2c5470a89 0x151c28d45eb8aae 0x17be1ea84508bdb) (w 0x1cc2f8c0150011 0x12b42aa84808be7 0x17d62ab8516895b 0x145c2fbc5570aa9))) (q (q (w 0x17ee1dc85f98902 0x14aa26ac55709a9 0x17dc2a1452b894e 0x17bc2fec4810bef) (w 0x13062f384c08bff 0x14ba2efc2910bbd 0x180e2aa86018aae 0x12dc296c5410a59)) (q (w 0x13b225bc0e307fe 0xffe12383ff0a5a 0x14ba276c0f50285 0x54411c452d8bd6) (w 0x157e2af84808c0b 0x10422f1c3d50bc5 0x5dc004444f889e 0x182604880d68c0f)))) (q (q (q (w 0x8ca305c1b50335 0x63c224460d83ea 0x994135831e8c1f 0x184e0c281788c23) (w 0x32a26ac4d509b9 0xbcc2ef4615842e 0xd841af83bf0782 0x186621a84248c2f)) (q (w 0x147a30dc21f046d 0x187e272861d8a42 0x14d427c4621876e 0x1204155855d09f3) (w 0x13ee29084fa8c47 0x84407544c7898e 0x129625284ca8c4b 0x132e2a8855309bd))) (q (q (w 0x2a605480ad0011 0x332056c5570a11 0x154c26b44df842e 0x1426056854e89af) (w 0x13ba313c0a30011 0x18a625d82470946 0x93a2adc55b0901 0xc5a315c389070a)) (q (w 0xea42de462d85be 0x129c262462f874e 0x18ce27181470c63 0x18d605880b50011) (w 0x13fa31bc5470a01 0xa6c23a44ff8aae 0x14e231cc24f088a 0x157231dc4110956))))) (q (q (q (q (w 0x131624084c50a6a 0x12ac2644535828e 0x13da31fc1470c7b 0xaac18784f78c6e) (w 0x190e1bf824e8c83 0x1542322c4ff0a2d 0x153425a46478aa6 0xeda25ac0e309a2)) (q (w 0x91a254c4a90a3e 0x128c25d44d189d6 0x10d423044a381c6 0x192610281e68977) (w 0x8da325c03703d9 0xb8418d464d8c3e 0x2cc05780088c9f 0x194e0b985848ca3))) (q (q (w 0x2232ac4350845 0x18cc11b465782e2 0x196605880d08c67 0x142a32dc55709e9) (w 0x120c2dc450b8aa6 0x10d422e465d8912 0x122c24985b88cbf 0x121c24185d08cc3)) (q (w 0x122c24885d08cc7 0x16dc24685b88ccb 0x125424785d08ccf 0x12142c446678cce) (w 0x7d40f985968cd3 0x8dc2f385548cd7 0x19b60fe85e78902 0x6f2337c3d5079d)))) (q (q (q (w 0x129c29944b5896a 0x174c1b585c68ce3 0x3a40e746738b26 0x1dc0bd467581ca) (w 0x14f233bc1e503d2 0x155c29d453d8a8e 0x5c60b881e68a77 0x155e23584cb0469)) (q (w 0x86a33cc0f50b39 0x150c22b467b8316 0x23c04480088cfb 0x6140c581e68cff) (w 0x1a0e09680ea8d03 0x12cc342c54b092d 0x8da343c0e30002 0x2344c1450982))) (q (q (w 0x2224bc499092e 0x1a2e0468499810e 0x161a346c42b082d 0x86c11e468f836a) (w 0x1a4e05b835e8d23 0x5ea34ac3a30b05 0x1c40044697830e 0x12ae25584d88d33)) (q (w 0xf4226cc42b08d5 0x54c208469b81ea 0x180427a469d857e 0x14cc25384e289eb) (w 0x138e0ae80ea894f 0x14ce01d803701a5 0xdec3214601824a 0x1a7e03a80d08c87)))))) (q (q (q (q (q (w 0x3aa350c3d304ed 0x7a2351c2090416 0x2e41af46a586ae 0x11ec0c984748d4f) (w 0x11d40c984448d53 0x61c0bc46ab88f6 0x1abe07a819a8d5b 0x13c2358c2ff08f5)) (q (w 0x9cc02f44f18a96 0x1ad622484228d67 0x97a35bc331049d 0xc8418d86b984ce) (w 0x1af603c80088d77 0x14a235fc2df06c5 0x5f40d445298a8e 0x1b061ba824e8a8f))) (q (q (w 0x93a361c1fb0b19 0xcd412746c585f6 0x99412746c78662 0x1b2e19e824e8d93) (w 0x111a366c2f5049d 0x1b3e22e8463031e 0x7b2368c3730d81 0xf4c23146d382c2)) (q (w 0x4541f146d5835e 0x118a36bc45d08c2 0x18ec26446d98222 0x18ee08380fc8993) (w 0x1b760d686db8352 0x90236fc3a70b01 0x57c370c2430316 0x162371c0e701d2)))) (q (q (q (w 0x13c02d815d004e 0x434284ea8dcb 0x61c11f44eb848e 0x1a1a342c61302f2) (w 0x11220b1c16302ce 0xc6a373c4710326 0x4340e746bd8d7a 0x1ba6120823f039f)) (q (w 0x86c33a81330485 0x5ec0f686eb8dd2 0x2402780370dc6 0x9b412746ed81a6) (w 0xddc1ba86ed0d9e 0xc541e183bf06f2 0xb8431a80d10122 0x1bb636f82df05b2))) (q (q (w 0xc5a377c04f01a5 0xdd41b983c30d92 0x1b7c37683750d8e 0xa4413586b68d93) (w 0x1b241ae83c1077e 0x6b235bc6df0dda 0x1b8c31c86eb02fa 0x29c16f83570782)) (q (w 0xcdc17980d1016e 0x84c0664639866a 0x1bb61e284228d93 0x14419086390dbd) (w 0x6418f8005002e 0x18e635b808f01aa 0xefa35bc1730359 0xd0c378c3c30532))))) (q (q (q (q (w 0x93a379c249049a 0xea42bf46f58586 0x34231cc6390def 0x5cc0f646f98be2) (w 0x1bf60e1823e8df7 0x8fa314c62901c5 0xefa37fc2430266 0x11d2380c3c104d6)) (q (w 0x4440af470385fa 0x10d423a47058dfe 0x1c2607a81468e0f 0x1c2e2de80990b1d) (w 0x16ea012c025049d 0xed2386c487092a 0x9341cc464d8c9a 0xafc1dc4397872e))) (q (q (w 0x14de29085368733 0xd82387c2df0635 0x1c4e1bf87118502 0xf861f0833908b9) (w 0x45622e811508c1 0x1c5619082670635 0xd7a38bc2fd0891 0x109a38cc3630526)) (q (w 0xb041e0471b82e6 0x12042fb84548e3b 0xed238fc42b0bef 0x142c2ac45f98bf2) (w 0x9ec13e84ea8e43 0x13ae05b81e684f7 0x2dc1b183f503d9 0x1b2e19d86ca87eb)))) (q (q (q (w 0x1c8e12782d90509 0x17c02d800f004d 0x147e29b851e8e4b 0x34a29bc1730845) (w 0x72c0754727814e 0x14042f683b48e53 0x17b615b840a8a03 0xee2395c1230df5)) (q (w 0x85c11f472d856a 0x1cc62ac84808e5f 0x156218ec25f0639 0x154624085510aa6) (w 0x13bc123455388d2 0x13be0e180ea848f 0x15562aa85f50765 0x181a282c5210a09))) (q (q (w 0x12ac2b045598246 0x133e27484ce8beb 0x676240819d0ac2 0x7618b801d0635) (w 0x682274c1fb03b5 0x97c18b4733899e 0xcdc36b4735803a 0x1ce600d80fc8e6f)) (q (w 0x1ce239dc1a70352 0x11240d381a901ce 0xbdc36b47398c1e 0x180e30184808e7b) (w 0x69a39fc1c701d5 0x77c0bc47418386 0x1d1622c81a88e87 0x1d1e140837506b9))))))) (q (q (q (q (q (q (w 0x11aa085c10b07c5 0x1d2e36b87498852 0xeca3a6c02b04fd 0xd72322c30f0c8a) (w 0x624224474f8502 0xffa224c421084e 0xcdc39a41298252 0x15562aa848087ff)) (q (w 0xb5616a82cf04f5 0xd8a288c5210a21 0x17d424045218176 0x1d4619887348beb) (w 0x11d22fac5f503b5 0xd3a21dc43b070a 0x11d2390c4810e42 0x95c2ee47538c56))) (q (q (w 0x1d5e03980088eab 0x1d66068803501a9 0x11823adc03d0509 0x8a42ed475d838a) (w 0x1b9e17f86e68ebf 0x18322f7c48b0bdd 0x884305460d843e 0xe6624883988c17)) (q (w 0x19323b0c387077d 0xe84322464d892a 0x19b6244866c8c8b 0x224fc49f0001) (w 0x126c00044a18942 0x624e80008937 0x38a24ec4b301c5 0x158424040e38972)))) (q (q (q (w 0x12062ae84808967 0x12f225cc54b0a49 0x153424d44bd8a96 0x62a080008937) (w 0x134a24fc515093d 0x136c25044d389b6 0x136e244860c8943 0xabc160848b0bc5)) (q (w 0x13a604c84e88a2b 0x6b2009c01301f9 0x5404a4525802e 0x1403a86dc8a83) (w 0x153625684dc8a97 0x157621182f7084d 0x28c069802f0191 0x178e10982408ac3))) (q (q (w 0xb9a306c50b0e61 0x1ec173476380ea 0x1b40c8807e8ecb 0x1b606880c90196) (w 0x1c720c8c4a10a4d 0x153411c45278716 0x1da616684248ecf 0x6a2376c1610dd9)) (q (w 0x69a0bac175010e 0x7bc120476b820a 0x96c155476d8296 0x14241a74047808e) (w 0x1dbe0d7823e8a13 0x11aa3b8c1c90e51 0x14260fd80990a12 0x223b9c15b01d5))))) (q (q (q (q (w 0x9ea3bac051009e 0x3523bbc25904a6 0xdac284477980a2 0xff41fd86288a13) (w 0x8fc099815e8c53 0x95c311477b8486 0x1df621f84748c47 0x129e11c84a70821)) (q (w 0x152a3bfc1c302bd 0x1bc03f454b80f6 0xc82037c0cd0196 0xadc2aa47818032) (w 0xe3c1c8824e8f07 0x1c0e17d87028f0b 0x40422947878d56 0xbaa080c3df0822))) (q (q (w 0x1e2618f831700ea 0x1e2e04b82cd069d 0xa9a3c6c43d0845 0x1282145c28b0512) (w 0xaac153802b001a 0x19c16b84fd0f1f 0xa9a033c30b061e 0x4a216bc2ab0e9a)) (q (w 0xf542058411051e 0x1d36141836089fb 0x8140f447918176 0x1e5634b81e88f27) (w 0x974127479783da 0x1e6e26e82388f33 0x1d1c1b0807905d1 0x1e7612683750502)))) (q (q (q (w 0x136a3cfc0770351 0x186a3d0c1570376 0x8ca2a6c1f50a9a 0x10bc31481bb02ae) (w 0x1e8e236846b0862 0x1e96100812103d1 0xace15983fb0815 0x1e9e12582650f11)) (q (w 0x69a3d4c2cd082d 0x23c00447ab82e6 0xe041be824e8f5b 0x974047831e86fb) (w 0x13c426843818012 0x97418f42d785ae 0x12a6254855e84bb 0x1b2278c1c50479))) (q (q (w 0x6140be42f985f2 0x93a3d7c1ad0356 0xeca19cc3390666 0x1b3a1b6c36d064a) (w 0x2ac1af47b185fe 0x186e0fa861a8157 0x1ece201820b08f5 0x1ed6220820908f1)) (q (w 0x1ede125826d0d9d 0x22250c4a109e5 0x64c223417182e2 0x100c10c847a89e7) (w 0xf8c07384468f73 0x1ef613c83f68f77 0x9ea3dfc16b01d5 0x108a129c2530106)))))) (q (q (q (q (q (w 0x45407547458e8a 0xa7c14a835c8f83 0x1f0e1bf8706852b 0x1f16124824d067d) (w 0xce23e3c1350199 0x79a14ac2df052a 0x5bc21247c982e6 0xa543e147cb8872)) (q (w 0x128413f42958672 0xac006824505a2 0x177415580670616 0x191428b865b09fe) (w 0xe52015c2b70766 0x10d43838477041a 0x10843b2842280cf 0x9fe0b9873a848b))) (q (q (w 0x1b5a168c11107c5 0x11da250c24b087e 0x9b422e45dd8806 0x93a3b2c46f0c8b) (w 0xd82321c6430efa 0x1004355437d86fa 0x85431246ab849e 0x1df612583948c4b)) (q (w 0x5560aa81570945 0xf6e1ed80f10799 0xc6a3e1c1c5047d 0x10823e6c2e30116) (w 0x2e41b147cf886e 0xb8c18d40b985ca 0xf601e80d28fa3 0xee2366c2930d99)))) (q (q (q (w 0xca41dc47d38a3e 0x2ae17280aa8fab 0x10423ebc2f305d5 0xafc1cc851f8a3e) (w 0x1f66169830c8733 0x10423edc2d30615 0x21c06847dd87aa 0x1aae31586aa8fbf)) (q (w 0x18aa3f0c161034d 0x1f8e1e183c1067a 0x7723f2c43d08f1 0xbfc27941dd8956) (w 0x111a279c461047e 0x1fa622f87e785fa 0x18a23f5c15d0ee5 0x10bc31447ed84c6))) (q (q (w 0x10ac2f747ef8862 0xd3a3f8c51b0a8a 0x23c06b47f38132 0x127425e811e8feb) (w 0xd9c310861a897b 0x18860fe85a28c37 0xf761ee83df0c51 0x93a1efc12303d9)) (q (w 0xd8a3fbc38b070e 0x18842c547f9816e 0x1082310c38b0712 0x3aa3fdc2fd05e6) (w 0x1ffe10787fd8426 0x1b02400c2f305cd 0x29406946c185f6 0x1d8e17987629007))))) (q (q (q (q (w 0xd12402c16f03c9 0x178a1a0c3410496 0x83c11f434582b6 0x4cc09b847a8bc7) (w 0x5bc21c842288f7 0x11362268468900f 0x1b5a234c7b108b9 0x5123d8c6cf0f76)) (q (w 0x13240a347bb8c7a 0x20263eb831e8993 0x109c210818902f1 0x4c609880ea9017) (w 0x109a32cc0890cb1 0x624213480d85be 0x1a1a407c2df0842 0x5e42134811824e))) (q (q (w 0xf1a407c2df101e 0x7fc0bd41918322 0x101a409c1e903da 0x2240684815853e) (w 0x20661f1845e902f 0x151a40dc0b501a5 0x1ebc07e80e7020e 0x11dc14f8394820f)) (q (w 0x54c2b4454788f2 0x207e0b48416903b 0x66a410c63d0285 0x13040a1482382d2) (w 0x9c4134831e8983 0x209e0248146904b 0xc8418d80190d71 0xd8414f83f68d73)))) (q (q (q (w 0x5c3d748298502 0x1c04a482b820e 0xbd41b0482d8006 0x35a417c52105d2) (w 0x3b43f048318d16 0x18f4255814303b2 0x69c04687568fc3 0xbd417448338356)) (q (w 0x3940828690906b 0x23407e80e70d23 0xfda41bc1a9034e 0x11dc14981870e86) (w 0xfda3a1c40108ea 0x11d423b835503be 0x11d623986a486ab 0x11d423c81e106c1))) (q (q (w 0x184c1aa83e707d2 0xce4138824508be 0x108403d8743049e 0xd563fd84350846) (w 0x3ac201820b08ed 0x118408a8613030a 0x108c210807b06aa 0x95c1554355886a)) (q (w 0x1c3415b841087cf 0x1a9615d841088eb 0xcfa262c4c50291 0x23c3b1836106ea) (w 0x1fec0688271049e 0x89c2cd470d8842 0xfcc38647438446 0x39c0bc81e30ab2)))))))) (q (q (q (q (q (q (q (w 0x108403d827107c6 0x90c10e470d8846 0x3d429a40c98192 0xa7c15180c8843b) (w 0x14d607a859e8547 0x15e241cc2bb0ae1 0xa5c064483b844e 0x1fc15183f70526)) (q (w 0x39422d835503d2 0xf8c07381790222 0x9c4127842300f6 0xcfa064c4210ff6) (w 0x164a14bc3570782 0xd9c1a742a383fa 0x14e431e8708907b 0x11d441c84108a73))) (q (q (w 0x167c41e85a288eb 0x14bc29c80ad0b3a 0x1d7c2498475012e 0x1143a180510afa) (w 0xc5406a80350012 0xb341aa8245066e 0x108c210807b0ff6 0x11d416f829688eb)) (q (w 0x3240f0823d07a6 0x108c03d80e702f2 0x1c3422d83e30222 0xa5e21087fb04e2) (w 0x1a5419b80b70489 0x5e438680c9052e 0x1ec13883e301ce 0x3263fd84230842)))) (q (q (q (w 0x2dc36087110d95 0x1a5419e8337048a 0xdd41b042978ff6 0x1b2c05b833d8502) (w 0x1ec064845f0c26 0x1aba22dc4210846 0xdbc16b4475844e 0x124415b802b06da)) (q (w 0x145c23a859f0b46 0x140c27f84cf09f2 0xc8c12b830b0a0e 0x116c19f82630afe) (w 0xd54209834905be 0x6bc3fd82cd02c2 0x32422f8613052e 0xae211842100f6))) (q (q (w 0x16221b6c0a501a1 0x116e2c0836f86ce 0x13fe24882b70766 0x174c11384850ab5) (w 0x1334252861d09fe 0x1ca223ac32308ea 0x15e2266c1850f4a 0x91419b847588ea)) (q (w 0x6bc30982970056 0x5841aa80c908be 0x1fec211842100f6 0x326135833e8057) (w 0x78c0bc80e90249 0xa6c1b083f70076 0x3241dd86cb0bbe 0x108c210807b05be))))) (q (q (q (q (w 0x11d2064c02b0ff6 0xcdc34a8161035e 0x42c0288020824b 0x3ac011812508be) (w 0xd5440385590242 0x108418983150846 0xa6c14883f70596 0x3241228337058a)) (q (w 0x86015826b0ff6 0x5e430980e71031 0x1ec015826b0042 0x1eb2010c4230842) (w 0x184c09d81e90166 0x4fc10081cc8047 0x48436b88250046 0x11840c280eb0c26))) (q (q (w 0x108c210807b022a 0x7a2011c02108ba 0x4dc09983f70eb6 0xcc142402b8242) (w 0xac011813d07ee 0x48436b824905be 0x11840c280eb0c26 0x108c210807b022a)) (q (w 0x13340e640238042 0x1ec309818506b6 0xce24885ec8057 0x4ec064c0b703d1) (w 0x8c122802b07ee 0x3ac09086d70496 0x118408a8613030a 0x108c210807b0042)))) (q (q (q (w 0x8e24f84be8043 0x3aa015c0b703d9 0xbfc22241258402 0x12e41e3413d88ee) (w 0x108c2ae860e827f 0xa5e169850882f3 0x1eca189c18b03c9 0x4f61058403027a)) (q (w 0x6b21adc6b10889 0x614189444580ee 0xd6e1ad84428627 0x11d61b383690b2d) (w 0x15ea25fc6510b55 0x6fc07544cd844a 0x140e050881689ff 0xe2c1e0829d0199))) (q (q (w 0x141e0578816819b 0x1ae2284c2230af9 0x2429cc0191012 0x105a2acc0b3016e) (w 0x5ec0f3453b8a76 0x107e20f80208b2f 0xbcc22c82eb03ca 0x35400c8321063e)) (q (w 0x19440648507011e 0x714120812d03d2 0x142426687710402 0x165e34085968bbf) (w 0x5e22f6c1c309fd 0x5e60b981e507e2 0x11d42c883710b99 0x1adc33a815e88eb)))))) (q (q (q (q (q (w 0xc8418f82f305d6 0x14400c8017016e 0x141c04780d501a2 0xdc0f4460f821a) (w 0x2233ac0b301a6 0x81412086750c1e 0x133428385df0a12 0xc7c0bc87d68c1f)) (q (w 0x142418986e90642 0x6430785070bbe 0x23c06880b701aa 0x6b441d4179899a) (w 0x434096815e8bbf 0x14428481790482 0x177a0bcc08f01aa 0x34400b817903c2))) (q (q (w 0x5e6266808f01aa 0xefc2efc6f10735 0x344048883a8c1f 0x5e428380090166) (w 0x17cc0f34179899a 0x10d423b45f381a6 0xaec02486408d63 0x1a0a320c47f04ae)) (q (w 0x14043ec46c1821a 0x17414e80428a03 0x101c1fb470980ae 0x1c3601c80371052) (w 0x8fa2f9c6750be5 0x10a43b4471183fe 0x924125839a8e53 0x11d623a86728eb7)))) (q (q (q (w 0x90a339c75b0e01 0xb0437a47698396 0x1184138810a8faf 0x42c231480788be) (w 0x201c22382fd0496 0xb2412482ca8217 0xb2e15b83b68593 0xf2217ec3d50819)) (q (w 0x81411e44478836 0x110410484769013 0x20660e58808902f 0xbac3c4800504bd) (w 0x131e26381469053 0x198c2e9848d0bad 0x20f60e284628cc7 0x161c41fc3290b05))) (q (q (w 0x210e0e182429083 0x111604384450fbd 0x2116125824d058d 0x11a623486cf077a) (w 0x1cd2367c8410afd 0x3aa134c31704d2 0x1cc0be4841842a 0x1822423c1ab034e)) (q (w 0x118c36748498ca2 0xd7c23a484b8646 0x1b1c1e1484d86ca 0x21463eb815e909f) (w 0x1d8a31cc6390d29 0x20fc2bf4315862a 0x136624184d88ec7 0x1e9a3ecc3a50fb1))))) (q (q (q (q (w 0x124416547a784d6 0x4f6074813c907f 0x1b922ffc48b0bfd 0x120c38f46e58006) (w 0x1e0e24887828e3f 0x155a080c48b0201 0xe7c30d45578912 0x1a2611186888c37)) (q (w 0x1c3210fc21f0a99 0x8943f0454d806a 0xace24282b28e1b 0x20fa1d2c3a50fb5) (w 0xe8c3c147db8746 0x186e24a861a8f07 0x13f210fc489043d 0x12415544898916))) (q (q (w 0xe861d082570572 0x1e0227ec55d0d69 0xd941af455d802a 0x1e0615c85748d6b) (w 0xf3a3f0c2b90ac9 0xa44142483f84ae 0x215610985ec90a7 0x5f60be800501f9)) (q (w 0x1cfa42bc0150355 0x2843ef473f8382 0x216e1ea85d690b3 0x1e7e043879f0fbd) (w 0xf0a42ec0a301a5 0x217e37983c10d8a 0x93417a82c70779 0xc402c43bd8496)))) (q (q (q (w 0x7ec26c48618dde 0x11ac3f7846c90c7 0x170421585c490cb 0x9d613a80268b83) (w 0x1b1a038c07103cd 0xf5435248678716 0x9fc08287aa90d3 0x21ae10085ec84ff)) (q (w 0x21b62ca836b0b95 0x114a437c2ff0f61 0xb7c00e487187aa 0x8040ff84e290e7) (w 0x1482271c23f0486 0xf241fb45218506 0x21de0b981e490eb 0x5cc3d5801b0351))) (q (q (w 0x3ec3df81a890f3 0xd6c23b401b8036 0xc8413386c490f7 0x21dc09e42678636) (w 0x215a09ec2010242 0x9ac23146c5802e 0x1b14004485784da 0x1ad616686b490fb)) (q (w 0x1366241855109b1 0x153c1a7872908d5 0x15462af84ad0a22 0x118a394c7e91079) (w 0x1a523f3c45f0fce 0xcdc1e147e98786 0x15fc363831690ff 0x7f434785569103))))))) (q (q (q (q (q (q (w 0x161c2be842b01b2 0x24423485790c72 0xd94440835701a2 0x16241bc857708fe) (w 0x1f5c2b1826d06ee 0x93c132862d0b0a 0x1a541ba86c706e6 0x1fa41d4857f0dbe)) (q (w 0x1a5436f83750d8e 0xf32234c3a90afe 0x10d422f447f8986 0x155e10281e48987) (w 0x158a3f4c20508ed 0x12342fd40db81b6 0x208e11288229103 0x8fa441c2250bf5))) (q (q (w 0x208425948858422 0x221e07a85a09043 0xb7c38c826706bd 0x994135862c84cf) (w 0x89424284808c5b 0x50c01488108e33 0x8942fa4811828e 0xf3421486ec8beb)) (q (w 0x129429484530c16 0x5bc3c646ed8a8a 0x222e09088769113 0x8da446c01501a1) (w 0x59c0d0488f82a2 0x6060c080e282cf 0x8ca40fc2d3103d 0x6d43b348918926)))) (q (q (q (w 0x224e0b984248ecf 0x114a44ac15b0481 0x17cc06845fd8bfa 0x5560aa853e8be7) (w 0xeca29fc32f0e59 0x2942f9444d889a 0xf5407a83cc8e5b 0x225e05186ee879b)) (q (w 0x226600480170d6d 0x12ca172c2e50849 0x56435241dd83ba 0xdc415c84a89137) (w 0x1f5c1e1489d8b1e 0x228609a80c6913f 0x1ea2451c2250959 0x10d423c47a98852))) (q (q (w 0x8941b484a8914b 0xdd61ba86ca914f 0x47407980ef02c5 0xcbc1d940ef8236) (w 0x22a60e4823e81e7 0x1fba455c36708d5 0x1b2c1e148ad829e 0xf0c1c586ca915f)) (q (w 0x18ac1df438b8782 0x3ac0b6873a9163 0x34c027868a9167 0x62408548b581a2) (w 0x62c23b4189900e 0x9c416848b7831e 0x1e12168c4bb0986 0x12ec26188a504e2))))) (q (q (q (q (w 0x22ee0b6878c9173 0x114c22b82f10865 0x61c0c581a68867 0x87e0a8821e917b) (w 0x172a45fc2c30c55 0xeda460c5d706ce 0x95c34d48c38572 0x107e20e841e8d37)) (q (w 0x230c1da83290ae5 0x16543f087d49187 0x175c3c087d48fc3 0x1e0646187e106e2) (w 0x117c17d8271067d 0x1a3c2bc427188c2 0x1a3e347857c8fab 0x1f023f0c1510bcd))) (q (q (w 0x180c20847c1886a 0x2316024856a9187 0x147e15b851f0fb5 0x231e2ba83670add) (w 0x23263ed861f0c09 0xd441a6806b092d 0x1ae026804b054a 0x131e07a84c707cd)) (q (w 0x6aa465c1610be9 0x51c11c80ed035e 0x233e43c8008919b 0x23462ca81fd0bad) (w 0x1ac221fc43f08c1 0x1d9a10cc4030432 0x1f823b3c48f02a2 0x5a42fa47e18926)))) (q (q (q (w 0x4257809e91a7 0x27e15a80f28003 0x18ca079c0f5107d 0x42400944af8446) (w 0x26c04e849e8027 0x127e21c845e8213 0x1712319c3690b19 0x16ba2b6c56d113a)) (q (w 0x3a40af483f90e2 0xdc43ed487181ce 0x20e42428622913b 0x2252311c5bf0ba6) (w 0x9c423c48d58402 0xae42b148d78882 0x36c2bb48d9876e 0x225610a889481b7))) (q (q (w 0x236e2c483710aed 0x15da1b7c36f11b1 0x5743b4489d913a 0x4443d5872891bb) (w 0x1eae0e180e7020a 0x51a46fc0490add 0x23862b788df02a6 0x1b3c15b845b0aa9)) (q (w 0x2940f445558756 0x239645e884691c7 0x239e1a888df0551 0x172c2e687f10b91) (w 0x15cc1d085c28b93 0x170c2e0846a8743 0xc0403f45c18b8a 0x222a065c0c70196)))))) (q (q (q (q (q (w 0x7c35d43018402 0x17ea2e6c1ab0642 0xdbc2c046bb856e 0x1fc610988a086df) (w 0x152c3d7801f020d 0x19f6256867c9143 0x19f22eec2150bb9 0xd6c2ee48e987aa)) (q (w 0x233a1adc2150806 0x1c6c075854b0386 0xec18083f11176 0x81443b817303ce) (w 0x6ac08287be9177 0x57a404c8090352 0x64c27848cf826e 0x180c35244f190e2))) (q (q (w 0x42c423460382a6 0x1a761ea869c8217 0x211a461c3d51185 0x15b20bec73b02fa) (w 0x15b625685170f02 0xc36280bd1061 0x17340d582df01fa 0x2f22e6c1750122)) (q (w 0x15341c947818006 0x20cc051856101a6 0x111c19f807f0492 0x5d422f883d086e) (w 0x24411f82130bc6 0x19042d3433f8356 0xdf42aa82250ad2 0x20cc05180d30072)))) (q (q (q (w 0x98419f834104ee 0x2043a0810f0592 0x6ac048884b011a 0x90c08883ab020a) (w 0x145c44e41118ef6 0x9862c480db095a 0x6aa088c4cd0222 0x5b404885cd0d22)) (q (w 0x36c2b6416d906e 0xcfe082884684ef 0x4442f182430ef6 0x13c422f411184c2) (w 0x133408842618e52 0xdf6027881a8223 0x1de201ec04f0079 0x225c0044447811a))) (q (q (w 0x1536223885909e3 0x61c41b456d8222 0x8fc121815b0436 0x352088c1110ada) (w 0x17363ba856d8122 0x32a320c8590011 0x28c069802f10aa 0x1552348c859037e)) (q (w 0x34405381c5099a 0x4443488641011a 0x84c3e382408e53 0x1fc124839301d6) (w 0xc7c2ae82db068e 0x7140df83ab0e52 0x34405388590386 0x190404680d50032))))) (q (q (q (q (w 0x1112320c1110d22 0x2f2348c00501fa 0x1ca606880d5006a 0x2f400482df0ab9) (w 0x24406880d5006a 0x1a442bd822504ee 0x4440e181c50c82 0x2405887de8c83)) (q (w 0x9a3e3c44706fa 0x9be02b805b04de 0x13c06980310ee6 0x111c34887738012) (w 0x4440e181bf0c82 0x206e01c80528c83 0x34c01787fd0195 0x1ff642c80090146))) (q (q (w 0x1a44418c82b01a9 0x29c2aa48338122 0x9dc3fe808d01a2 0x6fc419857b044a) (w 0x190408881c3038a 0x155622387fc84ef 0x1f7c05884750f05 0x70c13b8555099a)) (q (w 0x7141d586cf037e 0x9dc22387730222 0x20cc08881bf0386 0x2c608881c30c82) (w 0x9d2088c0490ae5 0x8940ed4275822e 0x76611281d883b7 0xf9a13bc22509d1)))) (q (q (q (w 0x124c44d43a98752 0xd6e074835a87cf 0x1812038c07300e1 0xe8c29f44e98926) (w 0xbf624582fc8a7f 0x1a7204fc48d013d 0xbcc1de45558916 0xef6112889085e7)) (q (w 0x1d9a10ec2270439 0x12441cc4605844e 0x190624a88c88733 0x14020eec22503b9) (w 0x1234226439f873e 0x1ae1d3806a889b 0x13a21d3c4930f45 0x123429f44e98446))) (q (q (w 0x27e1d1809e8a03 0x1eda1d1c4871155 0x124428f426b84d6 0x14fe11186408a3f) (w 0x20ba263c227098d 0x156406a46418072 0xd422acc50701a2 0x41405688cf0f7a)) (q (w 0x8f436785170b92 0x7840f1818906de 0x11d404b81a90356 0x220c4c3c90756) (w 0x3443ef80150c82 0x90a0f1c0b701a6 0x22d2130c2610e0a 0x3aa1b7c4470ca2))))))))) (q (q (q (q (q (q (q (q (w 0x1752320c1ff0f56 0x17241fc839f08da 0x191c43a81ef0b82 0x146409180390cea) (w 0x20436783b50932 0x11d406980d1002a 0x2340c4439f8756 0x626058839f0ca2)) (q (w 0x126605282030be5 0x126406d82610311 0x2c41b780b103c6 0x986059872a8313) (w 0x5d60ba88790012 0x2c40c4827f0485 0x90409a815e8313 0x29410188590196))) (q (q (w 0x93a28cc1bf0386 0xfe4202840b0d42 0x3ac13c812110ea 0xb24007801911ce) (w 0x19c418180d5056e 0x1f4046865b015a 0x194428b851d05da 0xe7c1da8097015e)) (q (w 0x146406d8475072e 0xeac36783410386 0x6240e281bf0886 0x2c2007c0b103c6) (w 0x17b2007c00f06de 0x624007807d8602 0x1564058400f8162 0x6a20c4c00f0122)))) (q (q (q (w 0x2440c4817300fa 0x1592007c0b1001e 0x3aa03ec56f06d2 0x1f0c0e181bf027a) (w 0x2c60078205047e 0xe620c4c871067d 0x16bc2b4815307aa 0xbb619f80ea8593)) (q (w 0x84412180b106b6 0x692181c00f047e 0x17b418141a581da 0xbb2181c00f06b6) (w 0x90c10882ed842a 0x2c418181c50f86 0xadc44140b1801e 0x57442142c98592))) (q (q (w 0xd060df88848607 0x3aa1b7c72f01b5 0xe821ccc8950606 0x146c32d854508aa) (w 0xd9421483b30a2e 0x9040af87b90bba 0x6bc0e180db042e 0x22ec15b82c906de)) (q (w 0xeac00780b10d9e 0xb2600783410732 0xb240e282d10485 0x2022058c00f0162) (w 0x172a09ec13d09de 0x1dfa164c56f0aaa 0x8fc12081370eea 0xd04102887b0a0e))))) (q (q (q (q (w 0x20ac0e1879e86df 0xe6604880d51066 0xdbe04880d506de 0x4f61a080910279) (w 0x35401a879f10f9 0x9021cfc09101a2 0x107410b8477119e 0x5c16f81ad017a)) (q (w 0xd43ba80090aba 0x70c04880d101aa 0x6b63488017873e 0xe7c0e1836f027a) (w 0x3c058839f038a 0x2c627a83a8801f 0x160a09ec0490822 0xa5c2c0436f801e))) (q (q (w 0x2c605886a4852f 0x16ac11280490c45 0x13e41d443a18ae2 0x10160df8710876b) (w 0x234069881b10e9 0x69c0d581df03c2 0x80408286f3080e 0xdbc11f82430ef6)) (q (w 0x21d433a82848403 0x9040af812d119e 0xdbc37981e3024a 0x49610081bf0386) (w 0x1bcc0f1c2c710bd 0x90c0c4877a8403 0x19cc0f14189824a 0xa1443a41e38de6)))) (q (q (q (w 0x4d409680cb0146 0x1ffc120815f119e 0xdbc37981e310b2 0x78e0c481bf0386) (w 0x34c06887df0be1 0x21d41ac8283080f 0x57e0af88cf025a 0xa0c34886f901a5)) (q (w 0x4bc09d83f706b2 0xde40af82410cf6 0xdbc0f182010e02 0x6240e183c9024a) (w 0x15ec14b8576824b 0x1c820afc5890856 0x21b42d782d3044a 0x57e0af85d70b96))) (q (q (w 0x57a0c4c36b09b1 0x8940c4415f812e 0x169c2de87ff0b1e 0x6260f785c50b86) (w 0x235418184ff09c5 0x1ffc10d41e3824a 0xc0c22380fd117a 0x8fc121813303c6)) (q (w 0x1fac12040fd824a 0x240af87de852f 0xd1409c826f009e 0x62411d844701d6) (w 0xc0c07e81bf052e 0x1f1c2c2812503c6 0x25c06840fd824a 0x23436280d4824b)))))) (q (q (q (q (q (w 0x19f438f885a82bf 0x78e09986408313 0x39c0c3c1870e75 0x83c08542978436) (w 0x90c09981e3052e 0x3f607e87c3038a 0x90a085c2af0751 0x8fc1028341067e)) (q (w 0x3f411f862501fa 0x4c43df8556852f 0x3aa098c87b0806 0xd0414b81c306b6) (w 0x814176429781fa 0xa5c0e287c30486 0x17b207ec0fd0682 0x158a14bc877025a))) (q (q (w 0xbb6256852f10d2 0x44419fc2bb0751 0xd662e183458ae6 0xbb624084f905da) (w 0x52c27f815b099a 0x1bf4120823f052e 0xaec058429781fa 0x15a41ea80b18092)) (q (w 0x21921adc5a70b5e 0xdbe131870106ca 0x13e42a7820106b2 0xc0c07f8719095a) (w 0x216c05843c9844a 0x7bc1e485c50aea 0xc0c1ad800f0742 0x3f414b823b04fe)))) (q (q (q (w 0x8ec09988b30296 0x19f2058c29701fa 0x1c9211dc7630bca 0x1f7213fc3c30d66) (w 0x19c411d827f055e 0xe862c482250e32 0x18a413b816504f5 0xf641eb804d05ae)) (q (w 0x10441d482a707f6 0x13e420782ef09ae 0xabc3eb87310ce2 0x165413f871904ae) (w 0xe842e885c30bae 0x4e42bd822505da 0x6bc00784ff0426 0x2c4121886b0386))) (q (q (w 0xdbc1004165852e 0xcac218862884ef 0xf5422b84530816 0x9fc15787d705de) (w 0x6bc37084ef0272 0x1c6433882430386 0x15fc11284ad0a86 0x12b411d854f04ee)) (q (w 0x89412181af03de 0x111c137423b8b12 0x9fc15782ab008a 0x1c6409c825709f2) (w 0x170c2eb80eb0ae6 0x53c2bd823b0ba2 0x1b84007816502a6 0x2c4121886b0386))))) (q (q (q (q (w 0x4f42b840b1852e 0x4e62df85e51072 0xc8c0a0810b0785 0x1c2c12b830f07a2) (w 0x18dc29484f90e1a 0x156c24084b30bea 0x1b9c12283c5044a 0x804125870106ee)) (q (w 0x20409c835b03de 0x4143a081ab02c2 0x8fc12182170296 0x22ec00781c30606) (w 0xa5a07ec0b101fa 0x2c41a080fd1082 0x3f60c485848163 0x42e2d383290b55))) (q (q (w 0x15dc2c288630b11 0xe7c058413986ca 0xde43d3824e827b 0x1bc41e183bf070e) (w 0x10ac2f285fc8283 0x53e2e785d10ba6 0x1ae405b82f305d5 0x35406885070eea)) (q (w 0x2c40488179029e 0x596007813d035e 0x59418085ed02e9 0x211c082817c82cb) (w 0x4140c3821a82eb 0x8fc12188e50266 0x594058816d02ca 0x150c0bc84ac82db)))) (q (q (q (w 0x6bc2d6842b107e 0x1044456840a82fb 0xefa0c3c3d508a6 0xc8c007814f0272) (w 0x12b42a781af01fa 0x5940b6817d044a 0x93a09cc5890162 0x61c131873505b6)) (q (w 0xc8c1e186f1055e 0x19c4256854311d2 0xb6c39a417d8e32 0x19cc31683c2830f) (w 0x1b1c39a4189866a 0x160a10dc2df0e8e 0x5e40d7857b02fa 0x4e400780b102da))) (q (q (w 0x61c307423b82ca 0x62410d88e90646 0x5e4007823b0ba6 0x2c40b681af0272) (w 0x90c10781748273 0x5b60b28139047e 0x3f40a783230281 0x4e4007857b044a)) (q (w 0x5b40d780b102ca 0x3ac0ae883881fb 0xf0c43383c08283 0x19c420882af0282) (w 0x83c00783d50e32 0x15ec121814b047e 0x5f42bd41418dfe 0x160c0588179035e))))))) (q (q (q (q (q (q (w 0x3c05881390282 0x161c2c4816501fa 0x4e616f835c81fb 0x4c20a0c8d501d5) (w 0x814202823f0386 0x4c607e88bb01fa 0x53e09883990161 0x3aa0b2c76b0e75)) (q (w 0x70c0d6416d8bba 0x4c4058814f027a 0x42c2d740b181fa 0x4f61b485ca8263) (w 0x15f2045c08b0c9d 0x2c4284414f8c9a 0x5cc36d86b682eb 0x1e7c31d844482f3))) (q (q (w 0x6b60bf862882fb 0x8da0e1c20d0e59 0x104c083420f8982 0x8ee3e98410820f) (w 0x15f40a882b71185 0x10ca0bac0b102ea 0x8d411c818302aa 0x6ac20981af08a6)) (q (w 0xf5433780ed0f5e 0x55631985b481db 0x15da0b8c20d02e1 0x5d42c3418381ba) (w 0x916346858882eb 0x109a137c72b0011 0x158a13bc07700f2 0x6bc0d240df81be)))) (q (q (q (w 0xa5e26a81da834b 0x1e6216dc1f30aed 0x1b1c00e831f05b2 0x7c18f42ed8d2a) (w 0xb7c3a382ec803f 0x2dc41842f38d2a 0x1434a82ed067a 0x1b7c37b809305e6)) (q (w 0xbce002853885db 0xc0612484010ea5 0xcdc19883150891 0xd6e21b87368657) (w 0xd76048863501a1 0x1ec21b7c26b058d 0xb8435342f785ee 0x1bdc176835c8733))) (q (q (w 0x2cc32542ed8dbe 0x1e1a1aec84902e6 0xefc19b86c70536 0x150c166853a8743) (w 0xc8c36384550e8e 0x1b5a1e4c69508fa 0x2dc2f943d790de 0x102e06c8562880b)) (q (w 0x1d1a219c08f0ef1 0xcc435586c705be 0x111628380088887 0x1f4222ac4690781) (w 0x102c2bb447d8112 0x130623e80088817 0x10a266c0b50e99 0x4d602c805d026a))))) (q (q (q (q (w 0x15ea26ac0f90d0d 0x115434a44d78cd6 0x138e132831688ab 0x1302277c6390af9) (w 0xa0414186c710e6 0x58a260c6950272 0x1bda0b1c11d0236 0x1b7c23484c18982)) (q (w 0x1f541e483be89eb 0x5a42c3842b0d2a 0x161427782ed0af2 0x13d437b85890af6) (w 0xefa1e4c4690dbe 0x11a437b8695066e 0x2cc37743c98792 0x18b416f873488d3))) (q (q (w 0x181c17244ef88aa 0x54277882d012a 0x101406880d30dce 0x115417686950776) (w 0xf2436f84c1016e 0x130617a87348777 0xbb434b85e903d9 0x1c3eb805285db)) (q (w 0x344069801505da 0x115434a8373080a 0xbb40644373816e 0x115430883f3011e) (w 0x2dc19e824f016e 0xd7c17082d90d2a 0xdcc37b80b706c2 0x3261e483bb0dbe)))) (q (q (q (w 0xcf436584ef0ded 0x1a5406486df016e 0xbdc1ff42d98792 0x18bc19b826b0dae) (w 0x1c8a170c69508aa 0x1e441af86f704d6 0x2dc1b9833d06c2 0xf2406482d905c2)) (q (w 0x1152064c4550d2a 0xddc06486950742 0x13d434a80c90dbe 0x1a3c2cd40c98dee) (w 0x6400a831e85b3 0x182418f825f0033 0x7242f142e18122 0x894465855085db))) (q (q (w 0x6400442f78192 0x924125839286e7 0x37e06f85828743 0xeee06480f50989) (w 0x184c00280730639 0xbfc212875d08c2 0x1e0412f431d85ea 0x24418f875b05c2)) (q (w 0x34400c862684bf 0x97e048825f01aa 0xf260fd809905ed 0x97c1e784d50b15) (w 0x26c1fe843104aa 0xe9c17183d5013a 0x1cd417b846d08d6 0x1d6c2c681f50f42)))))) (q (q (q (q (q (w 0x12cc27383650792 0x156c29487310c8e 0x32411281d1090a 0x2763f687f68137) (w 0x4fc1ed43a78f42 0x98c3f784d1027f 0x10bc1d3859b0fee 0x11b423583fb0862)) (q (w 0x12cc273841306ca 0x156c29487310c8e 0x128a1d3c0c9044a 0xbc412384d1027e) (w 0xacc16c88e908a6 0x166c3fb826307aa 0xe9c0fa81f703f2 0x12b42a1852f0826))) (q (q (w 0x894242855b0a52 0x11f412f80c90136 0xb0c1e1409b83a2 0x40c0848180827f) (w 0xaec1f38047077a 0xff409f857302b2 0x7d417b846d08d6 0x26c2dc85950fee)) (q (w 0x139c32384fb0a5e 0x1cc42af84ad0792 0x121411283650966 0x3e433740478192) (w 0x27c12a81090b3e 0x25c17087ef01c6 0x15f204dc3fd0862 0x11b4235809b0f42)))) (q (q (q (w 0x191c25984e705ee 0x14a42af861d0e62 0x38e06482250ab6 0xcb431484670201) (w 0xadc3c1809f0066 0x7d40fb85b707aa 0x1874297854301c6 0x324112855f095a)) (q (w 0x11c1d08587090a 0xbd42ef404786ca 0x272071c75b0e6a 0x3ac218842f01fe) (w 0x7bc109846d08d6 0xd943eb86e30dd2 0xf0c1c384850162 0x38c39886470192))) (q (q (w 0x3242428047044a 0x1140a9821c813b 0xb341a7809701a6 0xb0c1328573062e) (w 0x142c3fb85a10786 0x2c439880e3013a 0x11c242822506ca 0x3c40cf409d8192)) (q (w 0x11ac04d8579036e 0x191c25984cf08da 0x14a42af861d0e62 0x32404082250ab6) (w 0x2444b86e28137 0x26c0f780cb01c7 0x2c406980d1002a 0x1cd4166834f012e))))) (q (q (q (q (w 0x89424287310a16 0xbd41c982a10192 0x11c1b2873505c6 0x161c04e83a1072e) (w 0xb0c26087d6808f 0x8941e180f511c2 0x11e02385808137 0x27639b86450715)) (q (w 0x163436b81f50e91 0x672078c3650eb6 0xb342cd834f03aa 0xc5c040809103ea) (w 0x994308846b035e 0x2741e1842910ae 0x89439886470a16 0xf2407887f70192))) (q (q (w 0x894398864706ca 0x191c3a540f18192 0x3e606482250e62 0x7bc36b84390195) (w 0xe4c04b82a101f2 0x1cd416682f5069e 0x1cc4285836508fa 0x3c41d08397044a)) (q (w 0x1802078c0c9008e 0x121407840f9825e 0x1d6c18e860e81e3 0x42606488a28203) (w 0x214400480a30fe1 0x153c23581ef0482 0x72c047807f0212 0x27442b86110852)))) (q (q (q (w 0x4041c382ed0fee 0x11f40e883650786 0xfda080c04701e2 0x8fc12081cb0d06) (w 0x4242a7846b03de 0xe4c20c86cd053e 0x1b5c18e87350852 0x4041cb83a105da)) (q (w 0x11c07881d106ca 0x72c36c8768808f 0x1604242804681e3 0x225c1c040478b12) (w 0x42624585d68203 0x160424283c90aed 0x4be023836510ce 0xc8c11283650f05))) (q (q (w 0x11c09785830303 0x4be15b83b2808f 0x160a0e5c185047d 0x11c2c441d58f06) (w 0x7e63ea84e8808f 0x3d416685e10cdd 0x16e42c6859b0fe6 0x1cc428581f90192)) (q (w 0x156c29484b309ce 0x16320fcc0c9044a 0xb343f9859501da 0x24418f831b04a2) (w 0x139c2a1852903f2 0x12cc256855b0a16 0x74411283650e62 0x324023847d08ca)))))))) (q (q (q (q (q (q (q (w 0xe342c140ed8cc2 0x1604076804703f3 0x926124877c81db 0xd942af861d0595) (w 0x89406483ab0cce 0x24c12e40ed81da 0x164c30687f284ab 0x18ac12ec0c9044a)) (q (w 0x97e1b28735059a 0x157c28887f30aed 0x99418b82cd044a 0x97c12480c90786) (w 0x11c0fc804706ca 0x1f5c06c856e83f3 0xe141c683c30b22 0x19840fc85b50b8e))) (q (q (w 0x10420fcc04701da 0xf5419680330252 0x165404f82b70f06 0x145c29785110fe6) (w 0x32411284ad0abe 0x16d406e85908067 0xbd41ca82870066 0xd941248735059a)) (q (w 0x11c076866108ca 0x8ca04fc1f90756 0x40406f412982a2 0x27c3c2847d0756) (w 0x15f402380ed03f2 0x7341f288b6813f 0x3b6412809106aa 0x10d408a845d0c56)))) (q (q (q (w 0x92436b41018976 0x1e12080c4350202 0x45425d810101da 0x11c04f843508ba) (w 0x15940a988c2813f 0x157c28887f30b2a 0x11fa080c0c9044a 0x167404d83d501ea)) (q (w 0x18fc289409b8b96 0x15cc08887f302a6 0x4042458595110e 0x11c421183c50136) (w 0x1b8c18b86e9059a 0x1a1415787d704ca 0x8941b2847d0786 0x11c04f862b070a))) (q (q (w 0x97204dc0c903a2 0x2382019c6650066 0x19fa080c2c90a5a 0x3d408087290dca) (w 0xa8401985c70b3a 0xbd41ca82870532 0x92439a82cd05c6 0x119411283650136)) (q (w 0xce0e88047013e 0x85c23e80e30dd1 0x11c04f8033003a 0x22dc1f2878c8137) (w 0x85c39786e90d0a 0x27c019809b05c6 0x5a019c1d1008e 0x27c0e880330f9a))))) (q (q (q (q (w 0x7240b64017808e 0x10d4019c4bb022a 0x11c04f80170137 0x27e19a862a802f) (w 0x11e02380170b06 0x5e0238181002d 0x11e0648491025d 0x38e07587eb0ed1)) (q (w 0x19742eb848f0b75 0x14dc0b987388203 0x188430288d0825f 0xd74004416d8192) (w 0x2423485628303 0x102a0fcc57701b2 0x7e404780d500a2 0x9762be81f98a0e))) (q (q (w 0x1d4212fc0170af5 0x7c0bc428785ea 0x1f5411a401f8d6e 0xaec253416d82da) (w 0x16e416c88e882f3 0x20ec25984e702da 0x352080c0c90202 0x40404882611132)) (q (w 0xe6c283860f0646 0xe5c143825f072e 0x40612f825d0eb6 0x4220b6c223111d) (w 0x3244744109890a 0x159c15d88c2846b 0xf1407583cd02ba 0x3240a5855b0a52)))) (q (q (q (w 0xfdc0ef842284bb 0x1bfc37381ff04ba 0x8d40d78243047e 0x194436941df9076) (w 0x8d6040808f0342 0xc8412ec78b01a1 0xfc41e88251046a 0x97211ac0c9078a)) (q (w 0x97606484490656 0x20ec2d088870469 0x8d419181de846b 0x142c267852904ba) (w 0xd9439884b30ab6 0x20ec1cd8293053e 0x3241cb810901fa 0x5c080857b0c1e))) (q (q (w 0x16043ad8397050e 0x1d6c1ad860e81fb 0x3f61cb80fd066e 0x1d12080c0f50acd) (w 0x54428f41df862a 0x5cc0ef871a846b 0x97630e87da83bf 0x1cd2130c0a50fe9)) (q (w 0x1bb2143c2f505f6 0x176c11942b3836a 0x1cb409f87d503de 0x12b426e87f710ce) (w 0x2119c0c90212 0xd3c0d0827d00d2 0xc7c1668081069a 0x19bc128825b062e)))))) (q (q (q (q (q (w 0x8cc2dc859b01ea 0x156c28584a50a52 0x42405f83650e62 0x5c3a180c910ce) (w 0x73a000c0fd04be 0x1a6120823f0dc6 0x1fdc0008203027e 0x607e825f10ce)) (q (w 0x1f3412a80a904dd 0x3f400088670fee 0x1294357400184be 0x1f542bc80c90ab6) (w 0x166c16c86ae8153 0x3242ad84a50152 0xfc427e40a982c2 0x2fe0f381ed040e))) (q (q (w 0x79416683f10891 0x2fc04b80c5069e 0x2a2084c0c906ca 0x1cc428581090e86) (w 0x32414387430cc6 0x41d0825f01fa 0x2a612f80fd0932 0x21da084c347003d)) (q (w 0x4bc05f83f1018a 0x5cc1d080fd050e 0xbd417f8892817f 0x405f80a8825f) (w 0x10740f6400184be 0x99402983170246 0xe2c09f80d1002a 0x1fdc0528803013a)))) (q (q (q (w 0x3f4000825f066e 0x2400c8260813b 0xb8c20c83f70246 0x752054c7350dae) (w 0x1d0c1b280a90646 0x1cd420c86d68153 0x405480fc817f 0xe4c12f8293053e)) (q (w 0x2a604e83a1050e 0x11ac04b81ef0195 0xb8c2148439069e 0x191c39a86d7059a) (w 0x1e0c39883230a16 0x16642d58487044e 0x3f400b83650b62 0xe8414383930542))) (q (q (w 0x12640648001013a 0x1b5a00bc0fd0152 0x17a41fb40a985fe 0x7c05f87cd0126) (w 0x21dc06286fa803f 0x3f400f81df07e2 0xe4c149829f0742 0x404e8017025e)) (q (w 0x156a000c58104be 0x8842be40178192 0x24e1ea82b2803f 0x3d40498111028d) (w 0x8e426e84e10bd6 0x198409f868f0ebe 0x24e000862b066a 0x27615d80490991))))) (q (q (q (q (w 0x15f205fc56b0bb6 0x5e42b340938126 0xf540a8813f0faa 0x16842cd862b013e) (w 0x24e00086610126 0x1f5c2cd80f5017d 0x16e404f83d50786 0x19841c2809303f2)) (q (w 0x24e3a1800104be 0x179427080f50565 0x2fe0da853f09d2 0x2fc2e8868f0a7d) (w 0x8d205fc66706ca 0x2fc2d0859f07aa 0x160a05fc09306ca 0x15f404980bf0306))) (q (q (w 0x24c0e1825e8127 0x81437440938002 0x32425640bf9112 0x155c20d87e8818b) (w 0x1c8207ec3f107ca 0x3f405f41118192 0x24e000809304be 0x3b205fc10d05a1)) (q (w 0x18ac25d845d022a 0x40498435066e 0x160c06d851e81db 0xf4c08b805f0bb6) (w 0x3f6150829906ca 0x3d424980df095d 0x4362ed859f0b6e 0x11408680db029d)))) (q (q (q (w 0xc8c212831501aa 0x1aba08bc0c90bb6 0x1934291859b099e 0x11408680db008e) (w 0x45c0b081e101a6 0xc8c0f787430bb6 0x6bc089805f0192 0xd9405f80fd0986)) (q (w 0x4541ca82a10532 0x151c104820b01d6 0x97c0768249050e 0x11e0498001086a) (w 0x1fa414f83390065 0x24c21a825f008e 0xc4c07540338002 0xf841aa840307d6))) (q (q (w 0x8343c284351172 0xe441c7838d00ce 0x412f80930066 0x1f3412a81808067) (w 0x97c000862b013e 0x24408440478066 0x24e105888a80cf 0x4bc023824900cd)) (q (w 0x1f22023c03304be 0x97c023820d014a 0x6a2023c0010066 0x24c39f84bb062a) (w 0x97c21a81731126 0x60008033008e 0x439a82871051 0x11e064830a8067))))))) (q (q (q (q (q (q (w 0xd42033c0c90771 0x3241a740938192 0x3f6064834c81db 0xeca084c0c9076d) (w 0x324187410d8192 0x45e06483108227 0xd4a097c0c90619 0x324154414f8192)) (q (w 0x60606482aa82f3 0xab20c1c0c9054d 0x32433641a98192 0x75606485f8839f) (w 0x1c7a0efc0c90c99 0x3240ce41e18192 0x80e06485f6833b 0x1cc2103c0c90965))) (q (q (w 0x3242af42098192 0x8d606484808467 0xa2a124c0c90f1d 0x32416b42558192) (w 0x97e06485fa84b7 0x12a2130c0c90fe5 0x3242ff426f8192 0xa1e064855284fb)) (q (w 0x17d2145c0c909b1 0x324440429f8192 0x87e064821e854f 0x1132154c0c90bcd) (w 0x32445342ab8192 0xb0e0648820855b 0x131a10ec0c90439 0x3240ee42cb8192)))) (q (q (q (w 0xb4606488d883bb 0x1f8216bc0c90c09 0x32446942e18192 0x3e064800e85e3) (w 0x2c217bc0c90c05 0x32411d40b18192 0x5d606481748477 0x230a17fc0c90d75)) (q (w 0x1b4401940c98192 0xc2e28281128067 0x1602186c18b0f81 0xbca187c11705a6) (w 0xddc3d342f3802a 0xc7612881808623 0x14bc084828f081d 0x2332147c2bd0a2e))) (q (q (w 0x43215ec4e70c7a 0x123419482330c3a 0xcae05983de8643 0xb8214dc29b10e9) (w 0xc7418c42e18446 0xc760fe816c8633 0x4421a3c5250db9 0xb4c0a7434d85a6)) (q (w 0x62e0c58478829f 0xa121a7c4930af9 0xc4c33b42858526 0xb663ea82d88527) (w 0x22c21a8c7d70781 0x9a422e4353827e 0xd761bb858086b7 0x14c36e807701ad))))) (q (q (q (q (w 0x21e0438007000a 0x3b21c0c0c50f35 0xc4c230439385a6 0x19c411a43978882) (w 0xe04338844e8743 0xdac1e443a7846a 0xede28281168767 0x127a1dcc1510701)) (q (w 0xafc08443bd8392 0x4dc3588292857f 0xadc0334293825a 0xf2627d823280cf) (w 0xbd41ab807905cd 0xc94193824685eb 0x904360823e848f 0x121c1b8826e86af))) (q (q (w 0x7cc1a782a886e3 0x8ca06cc22901b2 0x97a185c2570616 0x10ac143425f844a) (w 0xf1c07b83d0850f 0xf1e37f834e81ef 0x1e521e7c3350885 0x81a1e8c32b0246)) (q (w 0x50a1edc0f50e66 0x78c121414382a2 0x10a0f1c1c50f86 0x10e02e805f005e) (w 0xd5a02ec7610589 0x8340f4872f0d02 0x834471405f814a 0xf7e0f782e0858b)))) (q (q (q (w 0x18dc0ea86b5025d 0x124400743e1802e 0xa4414d400f8b06 0xa6e1d084108523) (w 0x8ca1d0c08d0cad 0x1f9a1fdc34f0a12 0x103c1e982af0fc6 0xe443a83f9081a)) (q (w 0x31406f852f01a6 0x48c059815105c2 0x14241a7867503de 0xfe62be80b30dde) (w 0x48c1fc879303c5 0x2cc0d1816b02e6 0xb842be41238742 0x5ce19d843e82d7))) (q (q (w 0x20e2151c2a30b6d 0x2fc42343a1856e 0x1f5c1c543f9820a 0xcec37a4387870e) (w 0x149c1c383bf0782 0xff615d8180870f 0x78e3e1820503c5 0x8fa1ffc48b0b0d)) (q (w 0x2c20dfc1bf117a 0x48c0d540b187fe 0x3ec0e3840f834e 0x106603880d681f7) (w 0x5b220dc4350841 0x89c276416d8926 0xafe24882be8847 0xc72033c49100cd)))))) (q (q (q (q (q (w 0x1244147431d8926 0x50e1118142851f 0x5f211dc4910475 0x89406c417d800a) (w 0xa4e099829281b3 0x83a064c48b0191 0x92c02e420f8446 0xf4600383d080bb)) (q (w 0xaf2159c48f0565 0xd3c11b42238446 0x89c1dd42378452 0xa1e2418286857b) (w 0xf3a17fc49105fd 0x93402e43bb866e 0xf3e040812e80bb 0x1f92217c0b70c2d))) (q (q (w 0xbc06544318422 0xd9428582608197 0xfe2104c20905a6 0x3ac07380b1038a) (w 0x19a40f182430682 0x7141e380b1038a 0x13dc08940e78162 0x64c4034113867e)) (q (w 0x90c09980eb037e 0x64e05887c3038a 0x2042bf83230615 0x71412181050356) (w 0x2c40c980f1066e 0x95c08940e781ce 0x44e2b485a70092 0x204089822501cd)))) (q (q (q (w 0x41419183370356 0x90c0c9830301e2 0x2c605881c503c6 0x39e2b885d9104d) (w 0x164a007c0b1001d 0x174c2d585c70766 0x16241b885768163 0x44e1e4833e820b)) (q (w 0x4220c9c3b50469 0x186c2b7410988b6 0x6ae2b4856b0aea 0x1c1a07dc0fb01d5) (w 0x6aa0dfc8a50276 0xb920d5c571056e 0x95c02341c582ee 0xd8441a8362808f))) (q (q (w 0xcbc0d683a283c7 0xbec05441ad865a 0xb9615d82ca8153 0xa0c18d869906bd) (w 0x7609c82df003a 0xaa212dc28904b5 0x1743eb42898ebe 0x176293884f0d8e)) (q (w 0xb2a17dc00f0af1 0xf8a165c04902a6 0x1f742dc430384da 0xc0c1e1432f869e) (w 0x1ac42c240e581ca 0xd0609981370607 0x207c2b38049067d 0x143c28684f90a7a))))) (q (q (q (q (w 0x15ba130c2d304c2 0x9842ce88df05ca 0x52c22e84290aee 0x11ec1bb838d06ca) (w 0xd040ad800f01ca 0x11ec1c6857684c3 0x1604112820885cb 0xd04130834f05ca)) (q (w 0x11ea104c47b06ee 0x9e443a422586ba 0x7942bd426181fa 0x143429e841702c2) (w 0x89416986b104c2 0x11742148365025a 0x394099813708f6 0x3962bf83410412))) (q (q (w 0x1e2431582650785 0x4cc09b86b101ca 0x39623d8377070a 0x4b62b582bb065d) (w 0x85412080e50dd1 0x10a072c00f01d2 0x452012c15d004a 0x85c3744043886a)) (q (w 0x3c41d4115801e 0x4de0c7818a8267 0x1c420c5c2ff0ba1 0x12c15e418f8392) (w 0x20c0b3404b823a 0x229418684ba823b 0x160c06e857c82cf 0x157400440dd8aee)))) (q (q (q (w 0x59e0df81668413 0x7720dfc1ff1009 0x206210ac29f01de 0x8960df80eb017e) (w 0x10d425d86cb04e1 0x29c446872684c3 0x9c63af838084cb 0x8ea13cc21f0b11)) (q (w 0xe9c153423b82a2 0xa9e0a882290a12 0x19a172c7470d8d 0xa1a186c4e90c3e) (w 0x31428b810d0812 0x1b2c21a8300865f 0x1ab437384248683 0x92c199818686bb))) (q (q (w 0xd7e2718734830f 0x352020c0410d91 0x4cc2844361811e 0x121c1b3826e8747) (w 0x4960408124874f 0x10cc44b85030011 0xefc38e86ca876b 0xf264548356878f)) (q (w 0x1dba063c18d018d 0x3bc10a819d03de 0x81c31e8145028e 0x6bc10a819e81df) (w 0x52c120824303de 0x3be10384cf01de 0xdc20c6c28d096d 0x1940114215856e)))))))))) (q (q (q (q (w 0x1961a581828047 0xc241248255048d 0x32e06580d28487 0xacc29885150781) (w 0x161c1ea857901ea 0x19c428a42498afa 0x122c22b85490782 0x6bc1cf425587aa)) (q (w 0x1b1c191824904aa 0x92600083370b0e 0x3d411381530139 0x3c38e85790ac6) (w 0xcd410d80010492 0x161c1ea848b0d8e 0xe8c13e409d866e 0x161435585890856))) (q (q (w 0xcd4191809d0b0e 0x15f204ec3370662 0x872099c2210266 0x15f40a8834f0092) (w 0x6bc1dc42218af2 0xd3c1d18221073e 0x7e62be80a503f2 0x7e406b800500a5)) (q (w 0x35c1b9867f00aa 0x15633f809d03f2 0x1542b184330889 0x7e610e857880ab) (w 0x34c06880450122 0x2cc2be8151069e 0x18b4368405580aa 0xd4c1d985888443)))) (q (w 0x15f41a780d90ac6 0x7cc178858502a2 0x2d405185810aee 0xd3c2bc80d3012e) (w 0x27402a857b0afa 0x558ada 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,133605495619799),(7,1581239),(9,1368201),(11,28186771518),(12,118761685377159),(13,6899911046515666509959),(14,1094495670428696791),(15,12885418039),(16,1121530463943147702),(17,1346604327673872390),(18,524949448326762068645235622033),(21,120409074057386),(25,1013431426690506952),(30,13624287371),(32,8117490736470296862868),(33,1139547611231617193),(35,188022394642514),(37,70372704051211),(42,1013428126544412811),(46,123709487816849),(47,139101174456477),(50,12322843926036675690566),(51,193520556769312),(52,1116998823077920912),(53,14353125185400743796751),(54,990908476791406732),(55,8117522258919379148940),(56,103366643605651),(62,8043483056850581823504),(67,12282126480),(69,986407080079843475),(73,1558296054712582170),(77,1139547611231617217),(78,15101272279),(79,1139534415615697111),(84,136904030462152),(85,1094495670428213395),(86,3383643),(88,623995230308496479277219315808),(92,1094495119531794579),(95,1139547611231297705),(98,27717009470),(99,6936809037162194616460),(100,66525822697520),(101,6936786505969716838539),(102,1013422628717961364),(109,85771571437601),(110,123158188490785),(111,123154966519841),(113,1121502422168338577),(114,1139534415279956141),(115,11142842306008380325926),(118,1558296054712647706),(119,477883543078046462000966582286),(120,136903694753961),(121,196819561406519),(123,1612483287807737863),(124,12685099179),(125,9187320822455069933703),(126,1558296054712647754),(128,100065222123536),(130,9297861628023166976032),(131,6863013036624933077107),(132,106394770266955611009318944),(133,8265105217604838694970),(134,12987084341976316444752),(136,4722780864068645797914),(137,576508585220120590),(138,1139547058120065181),(139,1540278906820018198),(142,93694961032858202682998803),(145,1121499123834839191),(146,221207),(148,11806492703664705601592),(150,13577920636520598339632),(151,1540279456911474710),(152,9150593984536695742522),(153,516151),(154,62871669594184056575180936),(155,139102986379445),(156,1094495670428688586),(158,9150566911255912357917),(159,123709555286161),(160,869297544500674705),(161,166030618214438),(167,12765664862997775466522),(170,8043645193034236928064),(175,12349530247),(177,2176963526717664985094),(178,101167352135857),(179,1139547611231650008),(181,12885393440),(182,175926223011872),(184,76471457997153916479946886),(185,1139547610023633080),(186,136351723815009),(188,183623811153934),(190,1499283),(192,183623811121166),(193,183623811153990),(195,136905506873557),(196,9298253511568553222300),(197,9150593932853072347168),(198,4575283467173063131176),(199,136902151200949),(200,513464784553852934),(201,576508586428448782),(206,4722645736836559159318),(210,824256598410469415),(212,183623408467982),(213,5111721883151362353668155370635280),(214,63140865400600512799391786807671070760),(223,1094480824873951402),(225,16980074653),(226,1099011914439549075),(229,106115490029747),(231,4611978786491248934941),(234,4722803382616941117472),(236,1414163272303001642),(237,1414163272303001626),(238,576493741612023834),(239,240188176162134634838995894304),(240,4612231017210124419128),(241,8929210537655118545042),(252,100064148455438),(256,1117016417008943248),(257,4722911482202137542712),(259,28992077886),(260,968389378404638858),(263,38688024574640084572487712),(266,563003283896270877),(268,1139547611231264925),(269,1094498419207758024),(270,70372435558414),(271,68723839295520),(272,8966131051249733918929),(273,1072111387911986405949902684174),(274,76473745663654827530748074),(281,28723642430),(282,28455206974),(283,11806208975238779502624),(285,3837359664879322538016),(289,826973266125254944301038886930),(290,13651725588179337232434),(291,1837521980254511180),(297,225331384385906641607801888774),(301,826972057088732343382844178502),(302,235851754471456),(303,4722803380417380966432),(304,76473745663670222505738424),(306,14698127495),(307,1094495120403939478),(308,128107601912018),(309,1135044011537080521),(311,4722803382616404246560),(312,5313238789718943399968),(314,15637487750),(315,133605830647955),(316,138542827659296),(317,3357685765020355543046),(319,8301971678660090011788),(322,121510666264714),(323,4612231017211466842174),(324,5313238789718943432736),(325,4612231017210392854588),(327,1855536377958367264),(328,133054934393002),(329,76473745411448850015985837),(330,9335174031209609765079),(331,1445688469694595098),(333,576517932277284912),(335,576493741612089370),(337,8265006121920630620221),(339,4722911471756240232480),(340,4722659250934311682080),(341,7708187196958688130282974519984208),(342,38689205305889983759122461),(350,70372435509262),(351,1585320401322639377),(353,576494840385454118),(354,139100771664029),(356,13577920650814249771098),(357,47834124967953),(360,12987156416613120180256),(362,3357699280217485934598),(363,66524816007200),(364,136352328237113),(365,85766269542459),(368,4362567712),(370,1013430327245988050),(374,136902151151773),(376,4722884429816101527578),(377,1089990971020664967),(378,121510397894811),(379,70375724007441),(380,8117517738275576651916),(381,1581110),(382,202318260568112),(383,53332220035104),(384,139104597319885),(385,1139547610761625714),(389,576509136654024726),(390,436897546729095200),(391,12618554794363857715222),(392,76473487328188397346496713),(393,102816753819818),(394,119861331779735),(396,100953275899650757286821902),(398,1441220604597633053),(400,4464548965584940433470),(405,12550815883),(407,2596457950851484426744752039985214),(412,136903762043084),(414,123709756645530),(415,183624280449038),(416,1139547611231690969),(418,1504338624648249431),(419,100617260548239),(422,38689869393186286123597850),(423,1572993),(424,123709823811729),(425,139103322177681),(426,1139547611231699126),(427,106115490021547),(428,1504338629346066552),(429,1121530462131118290),(430,614091709883496945490031198354),(431,118761685926097),(432,14429569159),(438,12550643862),(439,9298280542511763652752),(442,1121520017106231513),(446,14698029195),(448,4722659250934043246624),(451,136904298438801),(453,136904298856605),(457,12765664863547799822362),(459,9335174016364055011498),(460,990912328974688403),(463,14429913271),(464,15033565265),(465,63),(466,12618090910408166268998),(467,4612122917624391122976),(468,183624280965134),(473,8965694149300729634845),(474,14429692049),(475,1932092074401251350),(476,576496490592534560),(477,1139534415481479383),(478,1121529913448865973),(483,136904298954897),(484,136902151209131),(486,196820702347319),(487,1540314091594899538),(488,1089973926375932043),(491,9298280542512569057480),(493,576494840855281686),(494,4612231013912730566708),(495,12684107808),(496,4442229027421021012352150330933270),(499,202317119365137),(506,1022437526030737586),(509,3506368),(510,183623139598350),(511,2031745),(514,14698381499),(515,12282183818),(517,85771571175457),(519,1121499123901980838),(524,846779544618819726),(525,1139547611231699154),(527,1121529912039489715),(529,166029947174954),(535,123709823869115),(536,1139544311153041589),(537,14429593735),(541,1139544312227045589),(547,12282110087),(557,138553095626845),(570,1135030266030686301),(580,111225750742062851882090568),(587,213856219643910),(588,12953542813),(589,216055242899462),(590,213308745809960),(592,139104932790485),(594,3449143),(597,3547451),(602,4427475312559356477480),(604,3187043),(605,1139547611231617208),(606,2140056523923073073162),(607,1008891537675518010),(613,3121473),(614,14765744267),(615,3547447),(616,213310893555784),(617,3350841),(619,1135009371148263485),(621,11806479192865622130736),(623,9335043399328464011404),(627,3547457),(629,120409141239986),(632,86321461862534),(633,76171514204262965718819000),(636,3481935),(637,3514703),(640,1585333595798052896),(641,14429692051),(642,3514711),(643,14429937811),(644,1572927),(648,3514715),(656,120410617634955),(660,3449191),(661,3481959),(665,1400971),(666,123157516910631),(670,3449203),(672,963870385950048399),(677,14161469587),(678,12282208401),(682,202318260477969),(683,1139516821147631786),(686,118211594018951),(688,120956816359563),(715,73146948904731627220058258),(742,118209782104209),(748,123154966773809),(749,12886081585),(759,206716307144792),(761,12617998490),(771,1094477525801844870),(773,11437526296992653131814),(778,9335043399328464060556),(780,1139547611231568050),(782,3514721),(786,139101174472872),(789,139103322218696),(792,3481903),(795,3449175),(798,3547439),(801,9335174027361318961352),(804,1139516821147631770),(808,12550627462),(809,102816619585650),(810,1139547611231699122),(811,842273747645841542),(812,14698602643),(815,1139547611231748312),(820,2064513),(823,196820702117926),(824,3481969),(825,1135030815786868892),(826,12617998475),(827,8929070911221921120426),(828,119858981978151),(831,14429642890),(834,869296994879168658),(836,38688024574640084572438542),(837,12282159242),(841,120960977617083),(843,1089975025887764626),(845,196819158753335),(847,14161232019),(849,139100906021032),(852,139104060407989),(856,1139547611231781052),(860,118211594076303),(862,7969961798984629567622),(863,1094495120404332698),(865,7084252354570109820987),(867,123709622509772),(869,136904298930380),(871,136354475982937),(872,123709890977992),(874,136903694032953),(875,136905573990600),(881,12953493648),(883,136355885326525),(884,1116998823077920948),(885,76171477090079192823267484),(887,10335953035),(888,15101264077),(889,136354543091917),(896,15101296841),(897,139104060383445),(899,1139547611231781084),(900,53199082445646305766228104),(903,1094495120471548054),(905,139102919434394),(906,118211594494102),(907,1135043461982658740),(910,123709823754385),(915,14698127502),(918,12617998493),(919,139101174431901),(926,1121515068766970056),(935,120960977617101),(938,183624952111178),(939,98416425255046),(940,1228939),(943,9664208945),(946,76473745636648624875774153),(948,136902151110825),(950,12952510513),(952,136902151184556),(954,9799082127),(955,3357699280767241740306),(961,53332488683582),(971,8929066404872709161106),(974,1089994819580379341),(975,12349530259),(978,106115422855322),(979,1089990971021205705),(980,1666466566462398514),(982,118207634620554),(985,139102986395821),(986,1139547609687875765),(989,1950092726733455374),(994,123159866687693),(995,14698340497),(997,1121529911972421813),(999,1121529913046376658),(1002,136351656190009),(1003,123709286916241),(1004,12618090910408166268950),(1005,193520556802080),(1006,1657395039737348144),(1007,12282183827),(1009,139104932864208),(1019,123709890822301),(1020,120410617757883),(1021,133605831155925),(1023,106115557032093),(1024,981904030141407378),(1029,8966135548799832473746),(1030,1094498968963571890),(1031,73450582456316567458594962),(1032,6125441223305713281887692984041478),(1033,73147133372170714242826386),(1034,138554371711148),(1035,1139547610761617589),(1038,102264245534769),(1041,11437499272096421175334),(1046,117659959222411),(1053,1491007),(1058,14295900304),(1062,9298167934925336166493),(1065,119860794843274),(1067,136903225057464),(1068,12282208403),(1070,10537255051),(1071,1117016417009008840),(1072,936828446616674440),(1075,1013431426757615773),(1080,12148154512),(1082,133056746307754),(1087,136904298914000),(1096,11806208975238779568176),(1098,139101174341777),(1099,10537279627),(1103,123709555376273),(1104,8929174500610688868502),(1106,1139547611231649980),(1111,136904298856652),(1115,139104060121269),(1119,1139534415615631505),(1120,9298276025712023183453),(1122,105562780467215),(1123,9298140877039728304144),(1130,106115422855313),(1131,76473745578097979550007477),(1133,138548934877277),(1134,136902151053457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546771,get4 s2546771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e406cc09101a1 0x11402780350ebe 0x1562be834f00aa 0x7e602a867f01a1) (w 0x89e02a867f01a9 0x7e411380190d79 0x15604e80550cfe 0xa2c3b6848b0fb9)) (q (w 0x162406285850a5e 0xd9431582af0002 0x4fc1df83c30da2 0x15424583a3013a) (w 0x3260a980c883f3 0x322110c2210001 0x158c1e182af0746 0x32604e858703f2))) (q (q (w 0x3c4072839701d5 0x15404e82050792 0x7240a040e58192 0x3c411084f306de) (w 0x15404e83c30de2 0x2741df80e50192 0x27411083be8193 0x50604e83be81cb)) (q (w 0xa641b78311058d 0x7ec04c82f083f3 0x15dc2c08589090a 0x4fc02e86d10c56) (w 0x3942c2814103f2 0x1540078579013a 0x2741e180c90af6 0xb341bb824480bb)))) (q (q (q (w 0x5a4019835f0f4e 0x5c29e857b0b0a 0x3c2bc80c901ca 0xe8c02e85870916) (w 0xf0c02a809d077e 0xb540c14033813a 0xc2c08b83270762 0x8cc28284fb04ae)) (q (w 0xeb418380ec80bb 0x77411782c2813b 0x13412c81808193 0xc941d680fd04f6) (w 0x272072c3270762 0x11c072811700c6 0x13402e404784ae 0x11c1d883070752))) (q (q (w 0x8cc27d85050a22 0x176032810c808f 0x1ac0d480f705a9 0xac41d784d10972) (w 0x1874295805d056a 0x14241fd82350a22 0x13ec12b82cf05a6 0x160c114849507f6)) (q (w 0x18e1da857e80bb 0x37c11480dd00ba 0x1424023806280bb 0x8a406e849500ba) (w 0x4ba023c0df0b06 0x13ec282851101ca 0x144004823300c2 0x344069857f0102))))) (q (q (q (q (w 0x12542a6883b076a 0xf3c2bf405d912e 0x14141d683b501aa 0x20ec24a82330222) (w 0x28400480510a9a 0x11c02e80970146 0x37c2c1822901ba 0x1761aa8584808f)) (q (w 0xc2c2bf83b10325 0x1254040857f1076 0x37c2a68727008a 0x3742c180a701a2) (w 0xed402385810452 0x11e11480df01ba 0x1612031c3830c29 0xf741554065901a))) (q (q (w 0x114c1d883ad065a 0x150c28b842b03c2 0x1ae24380c50a9e 0x5a426780f50341) (w 0x204c243857b040e 0x18c35f85890b0a 0x34401780390102 0x1c9c0538009006e)) (q (w 0x15e42c182650cb2 0x11c2be800f1076 0x10cc32c8008806f 0xdc06d803986fa) (w 0x12441ed40378b06 0x15e40b4800f0af2 0x354040883b001e 0x3c2c280b30af6)))) (q (q (q (w 0x18e2c1804f01a6 0xf1430c83cd0b0d 0x1624166880b0d0a 0x5c1d981110a52) (w 0x3c2bd883b0af2 0x2406980b3012e 0x16041b4849100c6 0x10cc004804f0b06)) (q (w 0x13ec191831880c7 0x1e415b82330f06 0x22406a80d1008a 0x20ec2bb836900c6) (w 0x11c2be8491001e 0x18e01b85810b06 0xadc04ec49104dd 0x37624885828143))) (q (q (w 0x8fc12082930dd1 0x37e0748205001e 0x1ac41aa83eb0449 0x37e06f8205001e) (w 0x39610283c903c9 0x81400783570ced 0x37c10280e50396 0x167c165857081bf)) (q (w 0x3c03440e58742 0xc4c1f488b680d3 0x3c06f823f0dd2 0x5402940df840a) (w 0x344069882d00a7 0x1ae406b40f7801e 0x4be019857e8223 0x16120c1c00f0dd1)))))) (q (q (q (q (q (w 0xf1420a8193884e 0x22fc1e341a9859a 0xb2c2b141cb8fc6 0x19a43f181cb055e) (w 0x3c2bc80330afe 0x37606e83ff069e 0x15f20f0c2bb0595 0x3740944047808e)) (q (w 0x7ee06e82328253 0x5e2110c0dd0535 0x12408041798eee 0x89616f85848203) (w 0x16120b7c16f0b09 0x10842c24227887a 0x8ce2128584845f 0x8e2122c6070b09))) (q (q (w 0x104c0bd423981ba 0x92620982ea82f7 0x114212ac4350b09 0xb742c2425981ba) (w 0x9f620982e884df 0x1612146c2e30b09 0x3742064293883a 0x43606e810c8533)) (q (w 0x161214dc0dd08d5 0x5dc2c242ab886e 0xac606e841082ef 0x6720eac0dd03a9) (w 0x1c1c2c2419d81ba 0xad621d85848567 0x80a062c0dd0189 0x374103420381ba)))) (q (q (q (w 0x5e06e8016840f 0x161211ac0dd0469 0x104c1354295852a 0x2e605c858484d7) (w 0x161215dc4130f39 0x2ac2c242cb8ff6 0xb3e06e86888157 0x161216ac80f0b09)) (q (w 0x104c2cb40218042 0xb7e32a858485bb 0xa7a171c7cb0b09 0x99c2c2429f81ba) (w 0xba6209887484cf 0x1612154c0dd0551 0x12ec2c242eb914a 0xab606e82ac860f))) (q (q (w 0x872161c0dd0585 0x3740ee421d81ba 0xb4606e82d083bb 0xbda178c0dd05e1) (w 0x104c45042f781ba 0x86e10d85848613 0x5d20c4c1890b09 0x374107417581ba)) (q (w 0xbce20982f2841f 0x161213bc2770b09 0x37415e40018002 0x4e609c8584857b) (w 0x1a5a10cc2190b09 0x104c1eb43118826 0xc6620f85848627 0xd3205fc0bf0b09))))) (q (q (q (q (w 0x104c33b433581ba 0xd3606e83808697 0x1612111c0dd0445 0x197c2c2434f8836) (w 0xc2e06e830a86ab 0xf421afc3bd0b09 0x37412f436f8826 0xdc606e83e084bf)) (q (w 0xa42084c0dd0211 0x104c3cb42918826 0x374058858486e7 0x44e06e81128163) (w 0x78a1c0c7cf0b09 0x742c241e38826 0xe5e2188584803b 0x1612144c0dd0511))) (q (q (w 0x7142c240438086 0x12e06e804a838b 0x1612130c2610b09 0xd742c241bf837e) (w 0xea606e83b886bb 0xcba138c0dd04e1 0x374153432f81ba 0x59e0b38584854f)) (q (w 0x3ba1d6c70f0b09 0x61c2c240ef81ba 0xd061a08584830f 0x16120fcc41303f1) (w 0x374064409b8136 0x3762ed81468193 0x13c209ec13d0ba1 0x26419a43af8866)))) (q (q (q (w 0x93c14e806c8133 0x1f6431b80168763 0x96619782588767 0x137203bc0770465) (w 0x12410e432f818a 0xbc604b82f08773 0x6721dec08101a1 0x20ec2c08335024a)) (q (w 0x6bc2bd8169001e 0x17c007872f0af2 0xe341b2857f008e 0xd84004405f8706) (w 0xe3c28182490412 0x32a092c05f0706 0x28c42e802f018e 0x17c281872f024a))) (q (q (w 0x17e1c68047042e 0x214216827b01f9 0xecc10185110106 0x98c00f82d303f6) (w 0xf0c191844b10be 0x11c45787d50b0e 0xcd200fc1970afe 0x218409a40c7812e)) (q (w 0x142406387de81fb 0x111c07e804f0012 0x1f5c2bf801f0af2 0x102c023835304e6) (w 0x18ac2c083530d8e 0xddc1c4857d0816 0x17c1b28047070a 0x37c04c857a803f))))))) (q (q (q (q (q (q (w 0x4cc01985770afe 0x15e402f83650b02 0x31e1bb801f001e 0x266007883b0131) (w 0x3ac0e486cf0f05 0x160c120823f02ba 0xc8207ec00f1076 0x1da40128587055e)) (q (w 0x3f410880eb02ba 0x2642c0837b06fe 0x18c2bf80df0af6 0x22542c185771076) (w 0x17c063800f06ca 0x36c2c14025803e 0x9602f80c7004a 0x19413b807304cd))) (q (q (w 0x124111405f85aa 0x1ce46085d080cb 0x224204cc1850479 0x1b0c2dd40c7865e) (w 0xdac1c940fd89ae 0x4ce1d485a4824b 0x169209ac3b703f5 0x1b5a07ec0fd09ae)) (q (w 0x92c39e418584aa 0x65e03a831505ce 0x16742c58369057d 0x36a0cec59f0ace) (w 0x4043dd406380c6 0x602080c2c3040e 0xd940b3417982f2 0x70400d840e8393)))) (q (q (q (w 0x49c25e401b81d2 0x6e00d80fa81d3 0x23c07dc05101ad 0x6dc0d682588407) (w 0x3c0fb857900d6 0x11c215828b050e 0x153c2bd85810b12 0x161c1d580c50a86)) (q (w 0x6b628185cc80d7 0x720dbc71d0d8d 0xea20fbc22505ca 0x7a2104c22905b2) (w 0xe8c0fd420b8416 0x81e1d1820683f7 0x51a108c39109bd 0xe8c0a241478746))) (q (q (w 0x5261d18148828b 0x8da114c3a30471 0xe8c44842378746 0x67e1d1819e8473) (w 0x6820cdc3a30335 0xe8c0e741a18746 0x7561d181d4839f 0x3120efc3a303bd)) (q (w 0xe8c3c140c58746 0x5e1d180168483 0x27211ac3a30469 0xe8c408409d8746) (w 0x98e1d1828a84b3 0xb0a13bc3a30551 0xe8c17b427b8746 0xa2e1d182fe850f))))) (q (q (q (q (w 0xd32154c3a30669 0xe8c18542bf8746 0xb4e1d183708587 0x412073c3a301cd) (w 0xe8c08941058746 0x62e1d1818a8227 0xa22050c3a30141 0xe8c08e42898746)) (q (w 0xb561d183a8823b 0x882138c3a304e1 0xe8c07742218746 0x8561d1821481df) (w 0x372064c3a30191 0xe8c09440dd8746 0x4061d181008253 0xeca09ac3a30269))) (q (q (w 0xe8c1d342e58746 0x31e1d180c685cf 0x1aa099c3a30265 0xe8c104406b8746) (w 0xbde00786848413 0x32a17fc00f0dd5 0x20c12140cb800e 0x2cc05180fc8487)) (q (w 0xc5615f857c8617 0xb60ec802d03b5 0x16242c083670481 0x140c1d788c68483) (w 0x1cbc09b81148643 0x19fa012c025022b 0x18a09bc0d510ba 0x126403540638756)))) (q (q (q (w 0x432012c02508b6 0x1ffc22d80f10646 0xd406582b9042e 0x9417682f30012) (w 0xeac01b80c50a2e 0xed409b85630a06 0xd4065402580c6 0x6407580090426)) (q (w 0xbb409b850301e2 0x2b4076406b80c6 0x160422d810d0a2e 0x8fc04b80c30422) (w 0x15743b880d1059a 0x158402080090cfe 0xc8c199833900fe 0x9400082ed00d6))) (q (q (w 0x4dc15c83ab006e 0x18c1da85630a06 0x158417c83168083 0x24128802f006a) (w 0xc8c27d80190302 0x10408a824103f6 0x11401280010572 0x140c1da8563026e)) (q (w 0x661d5803700c6 0x22012c0330b05 0x141c25f802f8dde 0x6da01bc43303a2) (w 0x1b2020c353013e 0x772031c33110ce 0x81c25581db02c6 0x27e00580ff00d7)))))) (q (q (q (q (q (w 0x1da00cc0190049 0x3e41ab4025851a 0x64019804680ef 0x2b613980588033) (w 0x16402d810f004d 0x16e38a824e804f 0xfe051803f00c5 0x1b1a031c0790491)) (q (w 0x1e61e083bf0582 0x30e191828b0b05 0x3b60d7801908c6 0xc7a078c4010565) (w 0xa2c0c0832304a2 0x13ec00c85b7056e 0x5840d440f983f6 0x3fe07a869b0342))) (q (q (w 0xbc2086c26f0701 0xc9c12d410f83de 0x95c3ed82b7064a 0xa9404941378eaa) (w 0x2ac0044093813a 0x58e265829a8157 0x6820c0c1af057d 0xcb424441a983ae)) (q (w 0xadc14587db0a02 0x4ae095818c836f 0x6ec11582fd0562 0x24a0c6c3d50372) (w 0x24e0fd851106d2 0x1f6c19183650039 0x55c114401d80ce 0xce40b340678366)))) (q (q (q (w 0x7242d8415781e2 0xa2c173809d0646 0xd6a0dcc5a9056e 0x6ee1128255052a) (w 0x4fe1df813f0da1 0x72609f8375078d 0x7461e08701058d 0x6a607a81a90579)) (q (w 0x76e191813f0ad1 0x2720eec1e10ad1 0x43c068421186ca 0x6840d78081047e) (w 0xbda087c1691046 0x85e16f834f00f6 0x43a055c2650155 0xe84108422981ea))) (q (q (w 0x15ea108c37d099a 0x8ae10384cf0452 0x3c2d48679021d 0x78a11fc207099e) (w 0x1e00380b50506 0x2d600e81370afd 0x72124c3290515 0x6da00ec1fb0c3a)) (q (w 0x31429781fb0c3a 0xc8423a41b788ca 0x740db87db0aaa 0x187411582490afe) (w 0x6de062852f03f6 0x13ec15680b50279 0x18743ed82b70b5e 0x84405540b583f6))))) (q (q (q (q (w 0x2d42ca811500e6 0x6dc0c587db06ca 0x160c0fd861d0456 0xd74113818280e7) (w 0xfbc17b81390466 0x3c02f82250cb2 0x2ae367825e80bf 0xc0c31280bf0ed1)) (q (w 0xa2a05ac21707ca 0x7ec30e84fb026e 0x8ac1a4801d0afe 0xc840a983b8803b) (w 0x7ec30e87db08ea 0x21407f8134817f 0x1a6c025811d0322 0x81c26780f504ae))) (q (q (w 0x15fc08ac0170a52 0x740dc80bf026b 0x761158073016a 0x15fc1da80390161) (w 0x16ac29a811501ce 0x81c31e80b5003a 0x76115800f00e6 0x15e201cc09501a1)) (q (w 0x51a00ec00f003a 0x1594024815301ea 0x187446d82d080e7 0xddc1dd83be812b) (w 0x17c00081408163 0x19bc2c3405f8456 0x5c294825701ea 0x7402f80b58afe)))) (q (q (q (w 0x2fe1a0809a80bf 0x2c40e882bb01e1 0x26a058c1c906ee 0xcdc02083bf03f2) (w 0x1aa403b404190fe 0x1de0e884010522 0x3dc11f80970551 0x15fc058807706ca)) (q (w 0x2fc0e587e30082 0x622020c01d00be 0x17e0fb821b06f2 0x10ac14381db0bdd) (w 0x8a42d885af07aa 0x3142a18207099e 0x26e1ea80f280ef 0x2c62bf82290b5e))) (q (q (w 0x26e00b85290135 0x26e04d81e10ae5 0x1a6c16180850321 0x26c09f83230096) (w 0x133c2bf80f5023a 0x15ec00b8529040e 0x10400e807700be 0x133c01980b080ef)) (q (w 0x26e00b8529040e 0x25c075809f0011 0x1b40128213007e 0x1c5c17f81ef0af6) (w 0x1a40e88331053a 0x1e41df83c10dc6 0x7405a809b0002 0xee2012c04100ee)))))))) (q (q (q (q (q (q (q (w 0x43c01fc569103a 0x72410384cf01ea 0x15fc08a81dc80d3 0x17e0e4806900be) (w 0xcdc43f81f9077d 0x3ac0ad827e80d3 0x1f5c1cd835f0542 0x237433980a907c6)) (q (w 0xefa03bc387078e 0x4d403cc3370002 0x17c1158077007e 0x7600e8041004a) (w 0x3ba012c0190afd 0x644042804d0352 0x5c294804b0d36 0x81c26780f5023a))) (q (q (w 0x10610384cf0452 0x34a026c6cf0481 0x17e00c80d10a82 0x7401280410af5) (w 0x1062be801d85f6 0x97a04dc01d008d 0x7bc13b409f8652 0x33c02282bc8153)) (q (w 0x1ac058c09703ae 0x182c0cf8081010a 0x53410384cf01ea 0x15f2035c1b5018e) (w 0x1aa05ac01d05ae 0x15ec05880c903a6 0x133c0cd819f0102 0x2d401280f5040e)))) (q (q (q (w 0x1ae2c38041036a 0x118c23087a904d1 0x55c0dd80008163 0x4740428258816b) (w 0x3a205fc0f50342 0x31e10e84230052 0x5fc0638169017d 0x544170806705aa)) (q (w 0x133c31e80c509ba 0x98417540bf840e 0xb8416a81ef035e 0x6bc058857e8193) (w 0x66c0d083230486 0x5a407a828b0fb6 0x742d285b7056e 0x81c26780c50a2e))) (q (q (w 0x5c29e81fb09f6 0x8840958298819f 0x14bc23280ed07a6 0x3a60bf8151018a) (w 0xb5407480bf0afd 0x31426e82e100ce 0x4542d240cf819e 0x100418140e9803a)) (q (w 0x3a417080c903de 0x1ac06780b50afe 0x49c011811e8193 0x66c0cf8029001a) (w 0x3d410e84231046 0x322011c1510252 0x6c406340298136 0x4cc0a882e100ce))))) (q (q (q (q (w 0x31426e801d0b4a 0x2c2063c2070c7a 0x2fc0d7857f066e 0x15f400b853d05aa) (w 0xa400e80c702d2 0x6bc0b940b180d6 0x1f8c011803f0fae 0x1374014801d0b4a)) (q (w 0x81c267863d018a 0x3424b403f80d6 0x3d410e811d0342 0xb40ec811b093a) (w 0x8c11681b30362 0x360b4802502a2 0x74058803f0afa 0x133c31e80c509ba))) (q (q (w 0x1f8a011c2070956 0x1b2c0c2835504da 0xa401182550602 0x9e42be402380d6) (w 0x8e0638023003a 0x137400640298136 0x12ac267863d018a 0x9ac189400d840e)) (q (w 0xb619b887f077e 0x214070849b0961 0x4740d0804b03c2 0x81c26783ab01ea) (w 0x8c2bd8169004a 0x8c2bd800d0052 0xadc17385b4801b 0x4542bd40298b76)))) (q (q (q (w 0x360068023004a 0x15e2011c0290b6d 0x5d42c14029801a 0xb540d28142807f) (w 0x1ae0f782ce8097 0x54416a86d50441 0xc7c184831a8163 0xa4048828b0646)) (q (w 0x5b412e84e4817f 0x31e00e847501fa 0x5fc09881f10969 0xa2c15382210206) (w 0x3415b82d505c2 0x3260208151017e 0x91c1ec84d30379 0xa3c15b828b0442))) (q (q (w 0x31416a82e102fe 0x32422580cf82a2 0x3405f857f0082 0x1dd42ed8222817f) (w 0x160a064c091008a 0x5d401440bf817e 0x3f41b281de81c3 0x16c19180a70e9e)) (q (w 0x6ec11283ad04ce 0x16e0c38091003a 0x6b40d58065040d 0x7405a8091018e) (w 0x2fc01480e100b6 0x16e202dc04102a2 0x742d282b7013e 0x42c1ea823a80cb)))))) (q (q (q (q (q (w 0xadc055409f8b5e 0x15fc03282b7013e 0x34067406580b6 0x15fc032844b0082) (w 0xc3a02dc58300b6 0x27e040806584ae 0x1c041e0824d0761 0x29e1bc80a703a2)) (q (w 0xa1c06e83cb07f9 0xb82055c56b118a 0x2444b857b05b6 0xa4020844702fa) (w 0x81c06480d4817f 0xa4043801d0122 0x13e40c683448053 0x8d417082d50ce2))) (q (q (w 0xa42bf857b043e 0xa1a014c041017e 0x7405540c78796 0xff41e581468157) (w 0x3262b483e70092 0xa74037819508bd 0x93c3fb83d3019a 0xabc42288570442)) (q (w 0x31c0a3406f8716 0x1bc2b2804907fa 0x19c402d80c903e6 0x9c40d7801d0bb6) (w 0x13e4055828903de 0xa405f82350c62 0x16e1c385768053 0x41c0038081061d)))) (q (q (q (w 0x9400c817d0012 0x15e2037c00d0af2 0x1ba05fc00d007e 0x940fd850504ae) (w 0x340148579088e 0xb2c237835080df 0x31e1a9822f07ee 0xad43eb80ad0685)) (q (w 0xd4c40080c707ca 0xec018803d0f8e 0x111c004804f0dde 0x69c00980568077) (w 0xa7c0d7816102ca 0x137401d830b0252 0xc404b857b018a 0x5f4004804f0dde))) (q (q (w 0x111c00c801d00de 0x10400680290af2 0xf541434013817e 0x8d427c83450ac6) (w 0x4e0098029004a 0x9d419d87d700b1 0x9a01dc45f08c2 0xaac12a87d70ce6)) (q (w 0x13c37780310076 0xe1c0e4879f0012 0x116444f4027888e 0x68c11940318556) (w 0x5f405e403b832e 0xec06880d5006a 0x6403780270062 0xe1c00685790392))))) (q (q (q (q (w 0x9e01480130136 0x1b4051815f0011 0x215c16387f7053a 0xc61c5884510b2) (w 0x3342c4801f03a1 0x8e406481ef03ea 0x6bc00e85db0156 0x216401881c100fe)) (q (w 0xe2c422800d0af2 0x18c433880270136 0x31426e823509f2 0x15aa00fc0130052) (w 0x162201ac01d0226 0x10a401a812902c6 0x1141b2803b03de 0x21742b087590196))) (q (q (w 0x3ac10c80090146 0x71c0d780250032 0x216401881c100fe 0x29c00f838b108a) (w 0x15e4009809b004e 0x136a01ac00d0052 0x5842c481f5052e 0x35404b83470afa)) (q (w 0x3ac046821901a2 0x7400f80350bb6 0x7040e381af0af6 0x4c04d80270062) (w 0x3600680290af2 0x34009c40b0af9 0x36014801d004e 0xb4a00ec2a90b01)))) (q (q (q (w 0x152c0f1401f877a 0x7c2bf402786c6 0xa60b7800c803f 0x32018c1ff0019) (w 0x91400640358242 0xf605d800c8077 0x32020c0b70019 0x29400640578166)) (q (w 0x1b6057800c80b3 0x32037c1e50019 0x7ac006407f83d2 0x28e0f3800c8137) (w 0x32052c20d0019 0x194c00640a783da 0x2b6102800c8157 0x32057c1770019))) (q (q (w 0xfd400640b38ca2 0x2e605c800c816f 0x3205dc7a50019 0x1ed400640bd8f66) (w 0x31e2f9800c817f 0x32064c2dd0019 0x141c00640cb902e 0x33e290800c819b)) (q (w 0x32038c0710019 0x155c00640dd85c6 0x3a6351800c81c3 0x32076c8d50019) (w 0x1cb400640ef82e2 0x3ce24c800c81e3 0x3207ec34b0019 0x1a4c00641038656))))))) (q (q (q (q (q (q (w 0x42e202800c820f 0x32087c2c50019 0x19d4006411386de 0x46e1cc800c822b) (w 0x3208ec7f90019 0x1064006411f8246 0x48e1b9800c8243 0x32093c4eb0019)) (q (w 0x714006412b885e 0x4ce0df800c8263 0x3209ac6490019 0x63c00640df81be) (w 0x4e60e1800c826f 0x32015c02b0019 0x195c006413d86da 0x6e00d800c827f))) (q (q (w 0x320a0c20b0019 0xa8c2e9400d806e 0x167417385a2806f 0x1284031414d856e) (w 0x73c2c440638636 0x56405480fc82a7 0x2741b2807d017e 0x11d400e407d8742)) (q (w 0xc4404c817a8153 0x2fe19f856a8133 0x9ea071c0ed01c5 0x18c40a2415781ea) (w 0x3fc08b4145846a 0x544033825881ff 0x1140a2406782da 0x46404c80e0822f)))) (q (q (q (w 0x2660a381490296 0x18f406284dd00cd 0x14cc1744067840e 0x4dc07140e18506) (w 0x1fc09d881481c7 0x133401e853301c2 0x100c14282e8826f 0x2f600d8035017a)) (q (w 0xf4070847300fd 0x50201ec533099a 0x1c402540e1806a 0x7bc03781190012) (w 0x342025c13f05c2 0xba029c0d300a6 0xbe06684330166 0x1be2db81550fb5))) (q (q (w 0x3e2017c02f0afd 0x11405181ef05c2 0x22408880d700f6 0x23c061806280f7) (w 0xc8c05840638166 0x1ec09140898516 0x18e020806280f7 0x15fc080811900f6)) (q (w 0x2242df407b8bb6 0xbcc06a40898b66 0x36402b80410012 0x1ec04380890122) (w 0x14d2017c02f0742 0xd9403dc4e504ba 0x41c08c8237041e 0x1c403a802b03de))))) (q (q (q (q (w 0x1aa038c1510eae 0x1c4068406b8232 0x1c608980090afa 0x5440b6807b041d) (w 0x9f40f7810706ca 0x190c0bd824b0146 0x15f408c83ed0196 0x1c4002812303c6)) (q (w 0x1c601783050e26 0x1414004809f01f5 0x46408b407b83f6 0x5b40f7807f0242) (w 0x139c03d806f02a2 0x1c40fd82070c3a 0x1c609c802f0226 0x14d433c80930aed))) (q (q (w 0x81c31e8143028a 0x235c07e407b82a2 0x7bc0d7807b0232 0x139c2be816d05aa) (w 0x1c404b8041040e 0x1c601783050272 0x1ee038811300a5 0x27408c807d02a9)) (q (w 0x1ec02080590202 0x1c42ed83a101ca 0xfcc0534071805e 0xf4013813f00f7) (w 0x13c08f80d6804f 0x12c037403d8206 0x7ec103861d0c7a 0x23407d404b804e)))) (q (q (q (w 0xbc182803d0096 0x2ca01ec13900e2 0x13e02b8041017a 0x1ba025c0ef0095) (w 0x4540f780a50512 0x9c0fd861d0096 0x9c070801a804f 0xc14038804f007a)) (q (w 0x8542db4027805e 0x5440a9402f8b76 0x7bc0b5402f805e 0x9c017857701e2) (w 0xbe02880d2804f 0x187417087db006d 0x16423a802303f6 0x162418e85768047))) (q (q (w 0xf60898008806f 0x15f2013c047004d 0x13e013804b8412 0x9e0278027007d) (w 0x9a01fc181073d 0x95c07f4027808e 0x7ec2828064809f 0x33401e40658afe)) (q (w 0x2134050858280df 0x37c07980d100ea 0x9c007803d004e 0x27407a80e680e3) (w 0x7ec30e8475033a 0x1f61d082070c7a 0x32411e887102f5 0x1fe00780ad026a)))))) (q (q (q (q (q (w 0x5140fd80950bb1 0x464079820300fe 0x23c06b80450246 0x9c0078071000a) (w 0xe8408280e4800b 0x3cc007857f01be 0x9c038802f000a 0x12038c0b3000b)) (q (w 0xda404e406380c6 0x1fe062852f0592 0x15c429a80490131 0x674039806300fe) (w 0x187403680590742 0x104103863d03f6 0x1c4219800f000a 0x10402c807d004e))) (q (q (w 0x1c4219800f000a 0x2a42bf4049804e 0x10402c804901be 0x160138005012e) (w 0x23742c482630b0d 0x7bc018884d01d6 0x3cc063805300ea 0x3c08980bb007a)) (q (w 0x344069801501be 0x740124031804e 0x10402c8475012e 0x9c002803101be) (w 0x46c2668008800b 0x22c09b8008803b 0x1b1c00e837700de 0x1ea00ec005067a)))) (q (q (q (w 0x1a7c08e80d10eae 0x101c00e8007007a 0x1ba003c01d000e 0x204032401d81b2) (w 0x1e003801d01a2 0x14a00ec5db0201 0xe003802f0006 0xc4c1df40078166)) (q (w 0x15fc04082c30646 0x1c028843301aa 0x10402c81cb0ce6 0x12a013c0050006) (w 0xc60138007088e 0x54427380c10471 0x942bb82070552 0x111c16c857d0b02))) (q (q (w 0x25c01380310166 0x9e001804100b2 0x1b2c163876503a1 0x1f8c429829105d2) (w 0xc02b8041000a 0xd400d801c8063 0x2fa00dc0310232 0xb401b857f118a)) (q (w 0x81c27d84e70026 0x1c00d800507f6 0x1e013800300b2 0x16400985db0629) (w 0x1c16c80270006 0xfc0c683588037 0x14bc096828904e2 0x176c1fd80c509f6))))) (q (q (q (q (w 0x16400984650036 0x1e00380270006 0x176c2bb81530af9 0x9c00380590026) (w 0x4e06f80078006 0x1cc2c081250b11 0x3c034857f0af2 0x81c31e81fb0a22)) (q (w 0x4c0718059012e 0x1c00280030082 0xb9412983a48037 0xd941df83230af2) (w 0x14442c0814f0552 0x3c2bf81fb0a0a 0x25c379824f05de 0x6c02c80050ce6))) (q (q (w 0x4c00380b30016 0x1401980030082 0xfac17a809a8007 0x73423b802901ba) (w 0xc1c021816701d2 0x1b2a002c05d04aa 0x129402740078602 0x4bc005c5290c6e)) (q (w 0x99c06787ac8027 0x6e0208225019a 0x6433f83df0229 0x29c022806a803b) (w 0x44418c80d70146 0xc2be81510032 0x642be801d0046 0x76001801b016a)))) (q (q (q (w 0x1041b183190055 0x1c0c159810f072a 0xfbc1f283f10f8a 0xb82013c05d000a) (w 0x49c0f7857d008e 0xec00a80d28053 0x20b402080030052 0x5402080d0802b)) (q (w 0x2c28d4015803a 0x11c15b814d0212 0x8a005c3bd0b06 0x9c00a800b008e) (w 0x2e001801d0afe 0x2c2be80190411 0x160c023830c802b 0x2c16c80150d9e))) (q (q (w 0x7842b1400b8afa 0x7602a800a802b 0xc12a80070009 0x2140cc8066800b) (w 0xb5400981b10106 0x15f400e857f002e 0x7f402d40078016 0x16240f081290ac6)) (q (w 0x7606284dd004a 0x66406a8045028d 0x7411880130102 0x1410380170c7a) (w 0x2c2be80070032 0xbc01c40058af2 0x102c02880b28017 0x20409e80d101aa))))))))) (q (q (q (q (w 0x81c07a84cf033e 0x1416c857d000e 0xd1c06a40058af2 0xc05581030d16) (w 0x72403b4005800a 0xac1498106800f 0xfcc0868021073a 0x52009c3ef0502)) (q (w 0xc640818009005e 0x104009811d0172 0x15fc06f800301e6 0x60a009c005001e) (w 0x140568001072e 0x1e2000c0030036 0x4c400540178036 0x4ac08580f70dce))) (q (q (w 0x14001800f0082 0x86071807c803b 0x3cc05a801b001e 0x82011c003000a) (w 0x3c01180df0026 0x1f2009c00501e6 0x11d400787db001a 0x6c00080c50a2e)) (q (w 0x4c002800301e6 0x36020801e8003 0x160c006847503a9 0x4c00080df0d9e) (w 0x52000c00501e6 0x5c06f857f000e 0x5e2003c003000a 0x1604022800b00c2)))) (q (q (q (w 0x3c2bf80d301ee 0x4640ab400b855e 0x52c0ae80eb0266 0x14406a80110e12) (w 0xc079820101da 0x240038033000a 0x13e4005805700da 0x93c177885f046a)) (q (w 0x37c079801d0ce6 0x1400380330de6 0x3c2bc8001000f 0x2dc0c94001800a) (w 0x17c06880af00ea 0x36c07240098082 0x4079802501c6 0x132005c005001e))) (q (w 0x2406f85830032 0xc002800f0002 0x3c2bc80070016 0xa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h55 h59 h61 h76 h79 h80 h95 h111 h117 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u23 := (R (R (R Z3922 u12 12) u76 76) u87 87)
  have u39 := (R (R (R Z3928 u12 12) u76 76) u103 103)
  have u51 := (R (R (R Z3934 u12 12) u76 76) u115 115)
  have u56 := (R (R (R Z3936 u12 12) u76 76) u120 120)
  have good : Claims4 f s2546771 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1528,(R u117 Z2787 117),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z512,(R u117 Z1886 117),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z512⟩,⟨(R u18 Z981 18),(R u98 Z2161 98),Z3719,(R u18 Z981 18)⟩,⟨(R u18 Z1303 18),Z2364,(R (R Z3930 u12 12) u76 76),(R u18 Z1303 18)⟩⟩,⟨⟨Z139,(R u63 Z1560 63),(R (R Z2959 u123 123) u125 125),Z139⟩,⟨(R u79 Z645 79),(R u98 Z1949 98),Z3327,(R u79 Z645 79)⟩,⟨(R u117 Z1058 117),(R (R Z2222 u111 111) u123 123),Z3763,(R u117 Z1058 117)⟩,⟨(R Z1367 u59 59),(R u63 Z2388 63),Z4048,(R Z1367 u59 59)⟩⟩,⟨⟨Z293,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3004,Z293⟩,⟨Z687,Z2052,Z3536,Z687⟩,⟨(R u23 Z1141 23),(R Z2272 u76 76),Z3854,(R u23 Z1141 23)⟩,⟨Z1424,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4121,Z1424⟩⟩,⟨⟨Z406,(R (R (R Z1798 u97 97) u103 103) u115 115),(R (R Z3120 u123 123) u128 128),Z406⟩,⟨(R (R Z802 u12 12) u15 15),Z2103,Z3616,(R (R Z802 u12 12) u15 15)⟩,⟨Z1235,(R (R Z2326 u111 111) u125 125),Z3886,Z1235⟩,⟨Z1479,Z2693,Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1533,(R u56 Z2871 56),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z551 79),(R u34 Z1910 34),(R u63 Z3268 63),(R u79 Z551 79)⟩,⟨(R u82 Z999 82),Z2179,Z3733,(R u82 Z999 82)⟩,⟨(R u82 Z1323 82),Z2369,(R (R Z3939 u12 12) u76 76),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1606,Z2965,(R u1 Z206 1)⟩,⟨Z650,(R (R u39 Z1982 39) u55 55),Z3337,Z650⟩,⟨(R u18 Z1089 18),Z2229,Z3787,(R u18 Z1089 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u39 Z2399 39) 63),Z4055,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),(R u98 Z1735 98),(R Z3017 u114 114),(R u39 (R u23 Z310 23) 39)⟩,⟨(R Z719 u80 80),(R (R Z2061 u103 103) u120 120),Z3543,(R Z719 u80 80)⟩,⟨(R (R u23 Z1155 23) u55 55),Z2276,Z3862,(R (R u23 Z1155 23) u55 55)⟩,⟨Z1433,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),Z4130,Z1433⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1828 98),(R Z3198 u61 61),(R u1 Z423 1)⟩,⟨(R u82 Z910 82),(R Z2114 u97 97),Z3620,(R u82 Z910 82)⟩,⟨Z1248,Z2333,Z3902,Z1248⟩,⟨(R (R Z1497 u95 95) u125 125),(R u119 (R u117 Z2730 117) 119),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1539,(R u56 (R Z2884 u55 55) 56),(R u65 Z116 65)⟩,⟨(R u79 Z557 79),(R u98 Z1932 98),(R u63 (R u56 Z3272 56) 63),(R u79 Z557 79)⟩,⟨(R u82 Z1009 82),(R Z2196 u59 59),Z3739,(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),Z2375,Z3951,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1623,Z2978,(R u65 Z225 65)⟩,⟨(R u79 Z657 79),(R u39 Z2013 39),Z3470,(R u79 Z657 79)⟩,⟨(R u82 Z1109 82),Z2250,Z3828,(R u82 Z1109 82)⟩,⟨Z1395,Z2453,Z4064,Z1395⟩⟩,⟨⟨(R u79 Z331 79),Z1746,(R Z3092 u59 59),(R u79 Z331 79)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2068,Z3582,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u56 (R u23 Z1191 23) 56),(R Z2300 u61 61),Z3874,(R u56 (R u23 Z1191 23) 56)⟩,⟨Z1447,(R (R (R u51 Z2620 51) u55 55) u59 59),Z4139,Z1447⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1839 98),Z3222,(R u65 Z443 65)⟩,⟨(R u51 Z926 51),(R u34 Z2131 34),Z3661,(R u51 Z926 51)⟩,⟨Z1273,Z2345,Z3909,Z1273⟩,⟨Z1502,(R u119 (R u117 Z2739 117) 119),Z1502,Z1502⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1546,Z2946,(R u65 Z127 65)⟩,⟨Z628,(R u98 Z1942 98),Z3318,Z628⟩,⟨Z1023,(R Z2218 u111 111),Z3759,Z1023⟩,⟨Z1349,Z2379,Z4034,Z1349⟩⟩,⟨⟨(R u65 Z233 65),Z1631,Z2995,(R u65 Z233 65)⟩,⟨Z663,(R u39 Z2020 39),Z3495,Z663⟩,⟨(R u82 Z1119 82),Z2257,Z3832,(R u82 Z1119 82)⟩,⟨Z1407,Z2460,Z4077,Z1407⟩⟩,⟨⟨(R Z401 u80 80),(R u39 Z1764 39),Z3113,(R Z401 u80 80)⟩,⟨Z791,Z2091,Z3596,Z791⟩,⟨(R u56 Z1202 56),Z2311,Z3882,(R u56 Z1202 56)⟩,⟨(R Z1469 u61 61),(R u56 (R u51 Z2654 51) 56),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u65 Z450 65),Z1852,(R (R Z3226 u125 125) u128 128),(R u65 Z450 65)⟩,⟨(R u51 Z937 51),(R u98 Z2152 98),Z3684,(R u51 Z937 51)⟩,⟨(R Z1282 u81 81),Z2359,(R (R Z3923 u12 12) u76 76),(R Z1282 u81 81)⟩,⟨Z1509,Z2753,Z1509,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1529,(R u117 Z2788 117),(R u65 Z24 65)⟩,⟨Z528,(R u117 Z1898 117),(R u63 Z3265 63),Z528⟩,⟨(R u18 Z985 18),Z2166,Z3721,(R u18 Z985 18)⟩,⟨(R u18 Z1306 18),Z2365,(R (R Z3931 u12 12) u76 76),(R u18 Z1306 18)⟩⟩,⟨⟨Z173,(R u63 (R u23 Z1562 23) 63),(R (R Z2960 u123 123) u125 125),Z173⟩,⟨(R u79 Z646 79),(R u98 Z1950 98),Z3328,(R u79 Z646 79)⟩,⟨(R u117 Z1069 117),Z2223,Z3764,(R u117 Z1069 117)⟩,⟨Z1370,(R u63 (R u39 Z2390 39) 63),Z4049,Z1370⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z3013 u114 114),(R Z298 u66 66)⟩,⟨Z705,Z2055,Z3539,Z705⟩,⟨(R (R u23 Z1151 23) u55 55),(R Z2273 u76 76),Z3858,(R (R u23 Z1151 23) u55 55)⟩,⟨Z1425,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4122,Z1425⟩⟩,⟨⟨(R u1 Z417 1),Z1799,(R (R Z3122 u123 123) u128 128),(R u1 Z417 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2106,Z3617,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1236,(R (R Z2328 u111 111) u125 125),(R (R Z3895 u12 12) u76 76),Z1236⟩,⟨Z1490,(R (R (R Z2696 u114 114) u115 115) u120 120),Z1490,Z1490⟩⟩⟩,⟨⟨⟨Z88,Z1535,(R u56 (R Z2880 u55 55) 56),Z88⟩,⟨Z554,(R u34 Z1916 34),(R u63 (R u56 Z3269 56) 63),Z554⟩,⟨(R u82 Z1000 82),(R Z2191 u59 59),Z3735,(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),Z2370,Z3944,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1617,Z2966,(R u1 Z207 1)⟩,⟨Z651,(R (R u39 Z1983 39) u55 55),Z3339,Z651⟩,⟨(R u18 Z1094 18),Z2231,Z3789,(R u18 Z1094 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2435,Z4056,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u39 (R u23 Z316 23) 39),(R u98 Z1736 98),Z3071,(R u39 (R u23 Z316 23) 39)⟩,⟨(R Z721 u80 80),(R (R Z2062 u103 103) u120 120),Z3575,(R Z721 u80 80)⟩,⟨Z1182,Z2281,Z3866,Z1182⟩,⟨Z1438,(R u51 Z2604 51),Z4131,Z1438⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1836 98),(R Z3200 u61 61),(R u1 Z424 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2115 u97 97),Z3632,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1262,Z2339,Z3903,Z1262⟩,⟨(R Z1498 u125 125),(R u117 Z2733 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1540,Z2912,(R u65 Z117 65)⟩,⟨Z558,(R u98 Z1936 98),(R u63 (R u56 Z3273 56) 63),Z558⟩,⟨(R u82 Z1010 82),Z2198,Z3741,(R u82 Z1010 82)⟩,⟨(R u82 Z1332 82),Z2376,Z3952,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1628,(R Z2990 u50 50),(R u65 Z227 65)⟩,⟨(R u79 Z658 79),(R u56 (R u39 Z2014 39) 56),Z3488,(R u79 Z658 79)⟩,⟨(R u82 Z1113 82),Z2252,Z3829,(R u82 Z1113 82)⟩,⟨Z1399,Z2456,Z4068,Z1399⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R u39 Z1751 39),(R Z3093 u59 59),(R (R Z349 u87 87) u103 103)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2076,Z3587,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u56 (R u23 Z1192 23) 56),(R Z2302 u61 61),Z3875,(R u56 (R u23 Z1192 23) 56)⟩,⟨Z1452,Z2647,Z4140,Z1452⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1840 98),Z3223,(R u65 Z446 65)⟩,⟨(R u23 Z934 23),(R u98 Z2145 98),Z3670,(R u23 Z934 23)⟩,⟨Z1274,Z2356,Z3916,Z1274⟩,⟨Z1503,(R u119 (R u117 Z2742 117) 119),Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1551,Z2947,(R u65 Z128 65)⟩,⟨Z637,(R u98 Z1943 98),Z3319,Z637⟩,⟨(R u23 Z1025 23),(R (R Z2219 u111 111) u123 123),Z3760,(R u23 Z1025 23)⟩,⟨(R Z1363 u59 59),Z2380,Z4035,(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z237 65),Z1643,Z2997,(R u65 Z237 65)⟩,⟨Z664,(R u56 (R u39 Z2021 39) 56),Z3496,Z664⟩,⟨(R u82 Z1120 82),Z2261,Z3833,(R u82 Z1120 82)⟩,⟨Z1412,Z2472,Z4078,Z1412⟩⟩,⟨⟨(R Z403 u80 80),(R u51 (R u39 Z1765 39) 51),Z3117,(R Z403 u80 80)⟩,⟨Z792,Z2093,Z3613,Z792⟩,⟨Z1222,Z2320,Z3883,Z1222⟩,⟨(R Z1470 u61 61),(R u51 Z2656 51),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u65 Z452 65),(R u39 Z1854 39),(R (R Z3227 u125 125) u128 128),(R u65 Z452 65)⟩,⟨Z951,(R u98 Z2154 98),Z3686,Z951⟩,⟨(R Z1285 u81 81),Z2361,(R (R Z3924 u12 12) u76 76),(R Z1285 u81 81)⟩,⟨Z1510,(R u56 Z2767 56),Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1530,(R u117 Z2789 117),(R u65 Z25 65)⟩,⟨Z532,(R (R Z1900 u97 97) u103 103),(R u63 (R u56 Z3266 56) 63),Z532⟩,⟨(R u82 Z997 82),Z2170,Z3722,(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),Z2367,(R (R Z3937 u12 12) u76 76),(R u82 Z1316 82)⟩⟩,⟨⟨Z186,(R u63 (R u23 Z1568 23) 63),(R (R Z2961 u123 123) u125 125),Z186⟩,⟨(R u79 Z647 79),(R u39 Z1962 39),Z3333,(R u79 Z647 79)⟩,⟨(R (R Z1070 u81 81) u87 87),Z2224,Z3765,(R (R Z1070 u81 81) u87 87)⟩,⟨(R Z1388 u95 95),(R u63 Z2394 63),Z4050,(R Z1388 u95 95)⟩⟩,⟨⟨Z300,(R u34 Z1723 34),(R Z3015 u114 114),Z300⟩,⟨Z707,(R (R Z2058 u103 103) u120 120),Z3540,Z707⟩,⟨(R (R u23 Z1153 23) u55 55),(R Z2274 u76 76),Z3860,(R (R u23 Z1153 23) u55 55)⟩,⟨Z1427,Z2488,Z4123,Z1427⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1826 98),Z3177,(R u1 Z420 1)⟩,⟨(R u82 Z906 82),Z2109,Z3618,(R u82 Z906 82)⟩,⟨Z1241,Z2329,Z3896,Z1241⟩,⟨(R (R Z1495 u95 95) u125 125),(R u119 (R u117 Z2727 117) 119),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1536,(R u56 (R Z2881 u55 55) 56),(R u1 Z99 1)⟩,⟨(R u79 Z555 79),(R u34 Z1917 34),(R u63 Z3270 63),(R u79 Z555 79)⟩,⟨(R u82 Z1007 82),(R Z2193 u59 59),Z3737,(R u82 Z1007 82)⟩,⟨(R u82 Z1328 82),Z2371,Z3946,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1618,Z2968,(R u1 Z211 1)⟩,⟨Z652,(R (R u39 Z1984 39) u55 55),Z3341,Z652⟩,⟨(R u82 Z1103 82),Z2235,Z3813,(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2448,Z4062,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u39 (R u23 Z319 23) 39),(R u98 Z1739 98),Z3085,(R u39 (R u23 Z319 23) 39)⟩,⟨(R Z723 u80 80),Z2064,Z3578,(R Z723 u80 80)⟩,⟨(R u23 Z1187 23),(R Z2297 u61 61),Z3868,(R u23 Z1187 23)⟩,⟨(R Z1441 u76 76),(R (R (R u51 Z2616 51) u55 55) u59 59),Z4132,(R Z1441 u76 76)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1837 98),(R Z3201 u61 61),(R u65 Z434 65)⟩,⟨Z917,(R Z2116 u97 97),Z3635,Z917⟩,⟨Z1265,Z2341,Z3907,Z1265⟩,⟨(R (R Z1499 u95 95) u125 125),(R u117 Z2736 117),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1541,Z2932,(R u65 Z125 65)⟩,⟨(R Z562 u76 76),(R u98 Z1937 98),(R u63 Z3274 63),(R Z562 u76 76)⟩,⟨(R u82 Z1011 82),Z2200,Z3756,(R u82 Z1011 82)⟩,⟨(R u82 Z1334 82),Z2377,Z3959,(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1629,Z2992,(R u65 Z231 65)⟩,⟨(R u79 Z659 79),(R u39 Z2016 39),Z3489,(R u79 Z659 79)⟩,⟨(R u82 Z1114 82),Z2254,Z3830,(R u82 Z1114 82)⟩,⟨Z1401,Z2458,Z4069,Z1401⟩⟩,⟨⟨Z353,(R u51 (R u39 Z1752 39) 51),(R Z3094 u59 59),Z353⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2077,Z3589,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u56 Z1197 56),Z2307,Z3880,(R u56 Z1197 56)⟩,⟨Z1453,(R u56 (R u51 Z2652 51) 56),Z4166,Z1453⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1841 98),(R (R Z3224 u125 125) u128 128),(R u65 Z447 65)⟩,⟨(R u51 (R u23 Z935 23) 51),(R u98 Z2148 98),Z3680,(R u51 (R u23 Z935 23) 51)⟩,⟨Z1277,Z2357,Z3917,Z1277⟩,⟨Z1504,(R u117 Z2745 117),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1552,Z2948,(R u65 Z129 65)⟩,⟨Z638,(R u98 Z1944 98),Z3321,Z638⟩,⟨(R u23 Z1037 23),(R Z2220 u123 123),Z3761,(R u23 Z1037 23)⟩,⟨(R Z1364 u59 59),Z2381,Z4040,(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1654 u95 95) u128 128),Z2998,(R u65 Z238 65)⟩,⟨Z669,(R u56 Z2025 56),Z3517,Z669⟩,⟨(R u82 Z1121 82),Z2266,Z3837,(R u82 Z1121 82)⟩,⟨(R Z1418 u12 12),(R (R Z2482 u111 111) u128 128),Z4114,(R Z1418 u12 12)⟩⟩,⟨⟨(R Z404 u80 80),Z1781,(R (R Z3118 u123 123) u128 128),(R Z404 u80 80)⟩,⟨Z793,Z2096,Z3614,Z793⟩,⟨Z1225,(R (R Z2323 u111 111) u125 125),Z3884,Z1225⟩,⟨(R Z1471 u61 61),(R u56 Z2664 56),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R u39 Z1867 39),(R u63 Z3235 63),(R (R Z506 u66 66) u76 76)⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),(R u98 Z2157 98),Z3706,(R (R (R Z966 u81 81) u87 87) u115 115)⟩,⟨(R Z1286 u81 81),Z2362,(R (R Z3925 u12 12) u76 76),(R Z1286 u81 81)⟩,⟨Z1516,(R u56 Z2768 56),Z1516,Z1516⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1532,(R (R Z2805 u114 114) u120 120),(R u65 Z28 65)⟩,⟨(R u79 Z550 79),Z1905,(R u63 Z3267 63),(R u79 Z550 79)⟩,⟨(R u82 Z998 82),Z2174,Z3724,(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),Z2368,(R (R Z3938 u12 12) u76 76),(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u63 (R u23 Z1571 23) 63),(R (R Z2964 u123 123) u125 125),(R (R Z191 u66 66) u76 76)⟩,⟨(R u79 Z648 79),(R (R u39 Z1979 39) u55 55),Z3335,(R u79 Z648 79)⟩,⟨(R u18 Z1081 18),Z2228,Z3774,(R u18 Z1081 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R u39 Z2396 39) 63),Z4054,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u39 Z307 39),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3016 u114 114),(R u39 Z307 39)⟩,⟨(R Z718 u80 80),(R (R Z2060 u103 103) u120 120),Z3542,(R Z718 u80 80)⟩,⟨(R (R u23 Z1154 23) u55 55),(R Z2275 u76 76),Z3861,(R (R u23 Z1154 23) u55 55)⟩,⟨Z1429,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4124,Z1429⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1827 98),Z3195,(R u1 Z421 1)⟩,⟨(R u82 Z907 82),(R Z2112 u97 97),Z3619,(R u82 Z907 82)⟩,⟨Z1247,Z2332,Z3901,Z1247⟩,⟨(R (R Z1496 u95 95) u125 125),(R u119 (R u117 Z2729 117) 119),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1538,(R u56 (R Z2883 u55 55) 56),(R u65 Z115 65)⟩,⟨(R u79 Z556 79),(R u34 Z1922 34),(R u63 Z3271 63),(R u79 Z556 79)⟩,⟨(R u82 Z1008 82),(R Z2195 u59 59),Z3738,(R u82 Z1008 82)⟩,⟨(R u82 Z1329 82),Z2374,Z3950,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1620,Z2977,(R u65 Z221 65)⟩,⟨(R u79 Z656 79),Z2011,Z3445,(R u79 Z656 79)⟩,⟨(R u82 Z1107 82),Z2240,Z3826,(R u82 Z1107 82)⟩,⟨Z1394,Z2450,Z4063,Z1394⟩⟩,⟨⟨(R u79 Z328 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3091,(R u79 Z328 79)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2065,Z3579,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u56 (R u23 Z1189 23) 56),(R Z2299 u61 61),Z3873,(R u56 (R u23 Z1189 23) 56)⟩,⟨(R Z1444 u76 76),(R (R (R u51 Z2619 51) u55 55) u59 59),Z4138,(R Z1444 u76 76)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1838 98),Z3220,(R u65 Z437 65)⟩,⟨(R u23 Z922 23),Z2117,Z3641,(R u23 Z922 23)⟩,⟨Z1268,Z2343,Z3908,Z1268⟩,⟨Z1500,(R u119 (R u117 Z2738 117) 119),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1542,(R (R Z2935 u59 59) u61 61),(R u65 Z126 65)⟩,⟨Z618,(R u98 Z1938 98),Z3317,Z618⟩,⟨(R u82 Z1012 82),(R (R Z2217 u111 111) u123 123),Z3758,(R u82 Z1012 82)⟩,⟨Z1341,Z2378,Z3960,Z1341⟩⟩,⟨⟨(R u65 Z232 65),Z1630,Z2994,(R u65 Z232 65)⟩,⟨(R u79 Z660 79),(R u56 (R u39 Z2019 39) 56),Z3491,(R u79 Z660 79)⟩,⟨(R u82 Z1115 82),Z2255,Z3831,(R u82 Z1115 82)⟩,⟨Z1403,Z2459,Z4070,Z1403⟩⟩,⟨⟨(R Z400 u80 80),(R u51 (R u39 Z1763 39) 51),(R Z3096 u59 59),(R Z400 u80 80)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2089 u33 33),Z3591,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u56 Z1200 56),Z2309,Z3881,(R u56 Z1200 56)⟩,⟨Z1464,(R u56 (R u51 Z2653 51) 56),Z4167,Z1464⟩⟩,⟨⟨(R u65 Z449 65),Z1850,(R (R Z3225 u125 125) u128 128),(R u65 Z449 65)⟩,⟨(R u51 (R u23 Z936 23) 51),(R u98 Z2151 98),Z3683,(R u51 (R u23 Z936 23) 51)⟩,⟨Z1280,Z2358,(R (R Z3918 u12 12) u76 76),Z1280⟩,⟨Z1507,(R (R u117 Z2751 117) u125 125),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 Z1557 63),Z2958,(R u65 Z130 65)⟩,⟨(R Z639 u15 15),(R u98 Z1948 98),Z3325,(R Z639 u15 15)⟩,⟨(R (R Z1048 u17 17) u53 53),(R (R Z2221 u111 111) u123 123),Z3762,(R (R Z1048 u17 17) u53 53)⟩,⟨(R Z1366 u59 59),(R u63 Z2385 63),Z4041,(R Z1366 u59 59)⟩⟩,⟨⟨Z282,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3003,Z282⟩,⟨Z671,(R u56 Z2031 56),Z3524,Z671⟩,⟨Z1126,(R Z2271 u76 76),Z3849,Z1126⟩,⟨Z1421,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4115,Z1421⟩⟩,⟨⟨(R Z405 u80 80),(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R Z3119 u123 123) u128 128),(R Z405 u80 80)⟩,⟨Z797,Z2102,Z3615,Z797⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z2325 u111 111) u125 125),Z3885,(R (R Z1231 u87 87) u120 120)⟩,⟨Z1478,(R u56 Z2665 56),Z1478,Z1478⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R (R Z1877 u33 33) u53 53),(R u63 Z3246 63),(R (R Z509 u66 66) u76 76)⟩,⟨Z970,(R u98 Z2160 98),Z3716,Z970⟩,⟨(R u18 Z1299 18),Z2363,(R (R Z3929 u12 12) u76 76),(R u18 Z1299 18)⟩,⟨Z1527,(R (R Z2778 u50 50) u53 53),Z1527,Z1527⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
